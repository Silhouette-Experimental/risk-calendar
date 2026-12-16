//! Serialized report installation, handoff and settlement for one asset.
//!
//! The caller supplies true, nondecreasing times and serializes these operations
//! with transport handoff. A2 includes transport and settlement. The caller must
//! suspend issues if the lifetime, state or clock guarantees are lost.

use maker_risk::book::{AdmitError, Book, Id};
use maker_risk::{
    Action, Bound, Lots, Millis, Mismatch, Overlay, Segment, Source, Stamp, Step, Terms,
    Trajectory, Windows,
};

/// One complete report. Installation validates the borrowed schedule once.
#[derive(Clone, Copy, Debug)]
pub struct Report<'a> {
    pub revision: u64,
    pub segments: &'a [Segment],
    pub published_at: Millis,
    pub lease: Millis,
    pub horizon: Millis,
    pub stale: Overlay,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decision {
    Installed,
    Replay,
    Stale,
    Conflict,
    Invalid,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Normal,
    Restricted,
    Suspended,
}

// `skip_while` would need an Aeneas iterator model. The index bounds the
// remaining reads when comparing trajectories with redundant segment starts.
fn next_change(segments: &[Segment], i: usize) -> usize {
    let overlay = segments[i].overlay;
    let mut next = i + 1;
    // Keep the indexed borrow out of the `&&` loop guard so Aeneas can
    // end it within the loop body.
    while next < segments.len() {
        if segments[next].overlay != overlay {
            break;
        }
        next += 1;
    }
    next
}

fn same_report(a: Source<'_>, b: Source<'_>) -> bool {
    if a.published_at != b.published_at
        || a.lease != b.lease
        || a.horizon != b.horizon
        || a.stale != b.stale
    {
        return false;
    }
    // Compare the changes of the two trajectories, not their storage addresses.
    // Indexed cursors avoid an Aeneas model for zipped filtered iterators.
    let left = a.trajectory.segments();
    let right = b.trajectory.segments();
    let mut i = 0;
    let mut j = 0;
    // Check the right cursor in the body instead of borrowing both slices
    // in a compound Aeneas loop guard.
    while i < left.len() {
        if j == right.len() {
            return false;
        }
        if left[i] != right[j] {
            return false;
        }
        i = next_change(left, i);
        j = next_change(right, j);
    }
    j == right.len()
}

// Use `reservations` in the signatures below: a parameter named `book`
// shadows the book module in the Lean emitted by Aeneas.

// Between changes in limits the survivor set can only shrink. Gross uses
// remainders, but partial fills do not change the original quote terms or clip.
fn survivors_fit<const N: usize>(reservations: &Book<N>, at: u128, limits: Overlay) -> bool {
    let mut gross = 0_i128;
    // An indexed scan instead of `filter_map` gives Aeneas a slot-count bound
    // and keeps each entry read independent of the next one.
    let mut i = 0;
    while i < N {
        match reservations.entry_at(i) {
            Some(entry) if at <= entry.deadline() => {
                let commitment = entry.commitment();
                if !limits.clip.caps(&commitment.size) {
                    return false;
                }
                if let Terms::Quote { validity, distance } = commitment.terms {
                    if !limits.validity.caps(&validity) || !limits.distance.floors(&distance) {
                        return false;
                    }
                    gross += i128::from(entry.remaining().0);
                }
            }
            _ => {}
        }
        i += 1;
    }
    limits.gross.caps_total(gross)
}

// Keep this scan separate: Aeneas treats consecutive loops with early
// returns in `compatibility` as nested loops.
fn latest_deadline<const N: usize>(
    reservations: &Book<N>,
    start: u128,
    buf: Millis,
) -> Option<u128> {
    let mut last = start;
    // The indexed loop replaces `try_fold` so Aeneas can track the greatest
    // deadline in the checked prefix without an iterator model.
    let mut slot = 0;
    while slot < N {
        if let Some(entry) = reservations.entry_at(slot) {
            let issued = u128::from(entry.issued_at().0);
            let deadline = entry.deadline();
            let validity = match entry.commitment().terms {
                Terms::Quote { validity, .. } => validity.0,
                Terms::Close => 0,
            };
            // An inherited book may have used another buffer. Never retime an issue.
            let expected = issued + u128::from(validity) + u128::from(buf.0);
            if issued > start || deadline < start || deadline != expected {
                return None;
            }
            if deadline > last {
                last = deadline;
            }
        }
        slot += 1;
    }
    Some(last)
}

fn lease_live(source: &Source<'_>, now: Millis) -> bool {
    u128::from(now.0) <= u128::from(source.published_at.0) + u128::from(source.lease.0)
}

fn compatibility<const N: usize>(
    reservations: &Book<N>,
    local: Overlay,
    source: Source<'_>,
    now: Millis,
    windows: Windows,
) -> Mode {
    let start = u128::from(now.0);
    let Some(last) = latest_deadline(reservations, start, windows.buf) else {
        return Mode::Suspended;
    };
    let band_end = start + u128::from(windows.ahead.0);
    // One exclusive stop replaces the disjunctive loop guard for Aeneas.
    // Each inclusive endpoint is a sum of at most three u64 values.
    let stop = last.max(band_end) + 1;
    let hi = reservations.ledger().hi();
    let lo = reservations.ledger().lo();
    let published = u128::from(source.published_at.0);
    // The lease is tested at check time. The forecast includes its endpoint.
    let fallback = if lease_live(&source, now) {
        published + u128::from(source.horizon.0) + 1
    } else {
        start
    };
    let segments = source.trajectory.segments();
    let mut i = source.trajectory.predecessor(now);
    let mut at = start;
    let mut mode = Mode::Normal;
    // Merge the horizon cut with the segment starts by index instead of
    // chaining iterators: Aeneas needs the current segment and a finite suffix.
    // Aeneas cannot extract an early return inside the loop. Record the mode
    // and advance to the exclusive stop on failure instead.
    while at < stop {
        let limits = local.join(source.view(now, at, segments[i].overlay));
        let mut fits = true;
        // Inventory can outlive every entry. Never filter the band by deadline.
        if at <= band_end {
            // Combine booleans instead of chaining calls with `&&` so Aeneas
            // can end each borrow before the next check.
            let upper_ok = limits.band.caps_total(hi);
            let lower_ok = limits.band.caps_total(-lo);
            fits = upper_ok && lower_ok;
        }
        if fits && at <= last {
            fits = survivors_fit(reservations, at, limits);
        }
        if fits {
            let next = i + 1;
            let from = if next < segments.len() {
                u128::from(segments[next].from.0)
            } else {
                stop
            };
            if at < fallback && fallback < from {
                at = fallback;
            } else {
                i = next;
                at = from;
            }
        } else {
            mode = Mode::Restricted;
            at = stop;
        }
    }
    mode
}

/// One asset's book and limits. `local` is the join of the current base,
/// operator and guard overlays. Until the first report, only cancels pass.
pub struct Maker<'a, const N: usize> {
    book: Book<N>,
    windows: Windows,
    local: Overlay,
    installed: Option<(u64, Source<'a>)>,
    mode: Mode,
    // Armed by a successful compatibility check on a live lease.
    watch_expiry: bool,
}

impl<'a, const N: usize> Maker<'a, N> {
    /// The first installation suspends issues if any pending deadline is
    /// inconsistent with its original terms and `windows.buf`.
    #[must_use]
    pub fn new(reservations: Book<N>, windows: Windows, local: Overlay) -> Self {
        Self {
            book: reservations,
            windows,
            local,
            installed: None,
            mode: Mode::Restricted,
            watch_expiry: false,
        }
    }

    #[must_use]
    pub fn book(&self) -> &Book<N> {
        &self.book
    }

    #[must_use]
    pub fn installed(&self) -> Option<(u64, Source<'a>)> {
        self.installed
    }

    #[must_use]
    pub fn mode(&self) -> Mode {
        self.mode
    }

    /// A newer valid report takes effect even if the book is incompatible.
    /// No other decision changes the report, lease, mode or reservations.
    #[must_use]
    pub fn install(&mut self, now: Millis, report: Report<'a>) -> Decision {
        if report.published_at > now {
            return Decision::Invalid;
        }
        let Some(trajectory) = Trajectory::new(report.segments) else {
            return Decision::Invalid;
        };
        let source = Source {
            trajectory,
            published_at: report.published_at,
            lease: report.lease,
            horizon: report.horizon,
            stale: report.stale,
        };
        if let Some((revision, old)) = self.installed {
            if report.revision < revision {
                return Decision::Stale;
            }
            if report.revision == revision {
                return if same_report(old, source) {
                    Decision::Replay
                } else {
                    Decision::Conflict
                };
            }
        }
        self.installed = Some((report.revision, source));
        self.recheck(now);
        Decision::Installed
    }

    /// Replace the complete local join and check it against the same live book.
    pub fn set_local(&mut self, now: Millis, local: Overlay) -> Mode {
        self.local = local;
        self.recheck(now)
    }

    /// Recheck both compatibility conditions, including the current fallback.
    /// Settlement alone never restores normal operation.
    pub fn recheck(&mut self, now: Millis) -> Mode {
        if self.mode != Mode::Suspended {
            self.mode = match self.installed {
                Some((_, source)) => {
                    let mode = compatibility(&self.book, self.local, source, now, self.windows);
                    self.watch_expiry = mode == Mode::Normal && lease_live(&source, now);
                    mode
                }
                None => Mode::Restricted,
            };
        }
        self.mode
    }

    /// Stop all issues, including reducing closes. Keep booking confirmations.
    pub fn suspend(&mut self) {
        self.mode = Mode::Suspended;
    }

    /// Call only after reconciling the book and restoring A2, A3 and A4.
    /// An overdue reservation still prevents resumption.
    pub fn resume_after_reconciliation(&mut self, now: Millis) -> Mode {
        self.mode = Mode::Restricted;
        self.recheck(now)
    }

    /// Check and reserve at the actual serialized handoff, not at proposal time.
    /// The result identifies a reservation, not permission to send later.
    /// An uncertain send retains that reservation and its original deadline.
    /// If a live lease lapses with outstanding reservations, normal issues
    /// require a fresh compatibility check under the fallback.
    pub fn handoff(&mut self, now: Millis, action: Action) -> Result<Option<Id>, AdmitError> {
        let (applied, limits) = match (action, self.installed) {
            (Action::CancelQuote | Action::CancelOrders, _) => return Ok(None),
            (_, Some((revision, source))) if self.mode != Mode::Suspended => {
                let mut limits = self
                    .local
                    .join(source.overlay_for(now, self.windows, &action));
                if self.watch_expiry && !lease_live(&source, now) {
                    self.watch_expiry = false;
                    let ledger = self.book.ledger();
                    // hi - lo sums all positive remainders, including closes.
                    // Scanning slots would exceed the two-visit handoff budget.
                    let pending = ledger.hi() != ledger.lo();
                    if pending || !ledger.within(&source.stale) {
                        self.mode = Mode::Restricted;
                    }
                }
                if self.mode == Mode::Restricted {
                    // Proposition 2: zero band and gross allow only reducing
                    // closes, still subject to the effective clip cap.
                    limits = limits.join(Overlay {
                        band: Bound::Finite(Lots(0)),
                        gross: Bound::Finite(Lots(0)),
                        ..Overlay::FREE
                    });
                }
                (revision, limits)
            }
            _ => (0, Overlay::TOP),
        };
        let stamp = Stamp {
            applied,
            dispatch_by: now,
        };
        let (_, id) = self
            .book
            .reserve(&limits, action, stamp, now, self.windows.buf)?;
        Ok(id)
    }

    /// Apply a confirmed fill or final drop once to its own ID. A cancel request,
    /// uncertain delivery or local timeout is not evidence of a drop.
    pub fn confirm(&mut self, id: Id, step: Step) -> Result<(), Mismatch> {
        self.book.apply(id, step)
    }
}
