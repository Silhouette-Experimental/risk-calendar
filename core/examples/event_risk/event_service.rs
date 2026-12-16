//! The service turns overlapping event windows into one schedule for the maker.
//! In this example, related events share the largest increase in minimum quote
//! distance. Increases from different groups add up. The kernel receives the
//! resulting limits without the event names or groups.

#[cfg(test)]
mod tests;

use std::collections::BTreeMap;

use maker_risk::{Bound, CentiBp, Lots, Millis, Overlay, Segment};

use crate::wire::TrajectoryPacket;

/// The Fed announces its rate decision before the press conference starts.
/// We schedule them separately so each can have its own risk window and limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EventKind {
    UsFomcDecision,
    UsFomcPresser,
    UsCpi,
    OpecPlusDecision,
    EquityEarningsRelease(&'static str),
    EquityEarningsCall(&'static str),
}

/// `catalyst_of` groups the decision and press conference under `UsFomc`.
/// When their windows overlap, only the larger increase in quote distance applies.
///
/// We use `Earnings("NVDA")` for both NVIDIA's results and the call to discuss
/// them. If the calendar covered several quarters, we'd need the reporting period
/// too, just as we'd need the meeting date to distinguish FOMC meetings.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CatalystId {
    UsFomc,
    UsCpi,
    OpecPlus,
    Earnings(&'static str),
}

pub fn catalyst_of(kind: &EventKind) -> CatalystId {
    // A new event kind needs an explicit grouping decision. A catch-all arm
    // would let it inherit a rule intended for a different event.
    match *kind {
        EventKind::UsFomcDecision | EventKind::UsFomcPresser => CatalystId::UsFomc,
        EventKind::UsCpi => CatalystId::UsCpi,
        EventKind::OpecPlusDecision => CatalystId::OpecPlus,
        EventKind::EquityEarningsRelease(issuer) | EventKind::EquityEarningsCall(issuer) => {
            CatalystId::Earnings(issuer)
        }
    }
}

/// The four caps are absolute limits. `excess_dist` is an increase over the
/// base distance. With a 5 bp base, an extra 5 bp means quotes must be at
/// least 10 bp from the reference price. Only the final `Overlay` carries that
/// full distance.
#[derive(Clone, Copy, Debug)]
pub struct EventAdjustment {
    band: Bound<Lots>,
    gross: Bound<Lots>,
    clip: Bound<Lots>,
    validity: Bound<Millis>,
    excess_dist: Bound<CentiBp>,
}

impl EventAdjustment {
    pub const fn new(
        band: Bound<Lots>,
        gross: Bound<Lots>,
        clip: Bound<Lots>,
        validity: Bound<Millis>,
        excess_dist: Bound<CentiBp>,
    ) -> Self {
        Self {
            band,
            gross,
            clip,
            validity,
            excess_dist,
        }
    }

    fn join_same_catalyst(self, other: Self) -> Self {
        Self {
            band: self.band.min(other.band),
            gross: self.gross.min(other.gross),
            clip: self.clip.min(other.clip),
            validity: self.validity.min(other.validity),
            excess_dist: self.excess_dist.max(other.excess_dist),
        }
    }
}

/// One interval during which an event affects quotes. The limits apply at
/// `start` and cease at `end`. In `main.rs` the OPEC limits apply from 20 to
/// 35 s, then again from 40 to 45 s. They impose no restrictions in the gap.
pub struct ScheduledEvent {
    pub kind: EventKind,
    pub start: Millis,
    pub end: Millis,
    pub adjustment: EventAdjustment,
}

// A sum that exceeds u64::MAX stays at the largest finite distance. Wrapping
// would let quotes through at a smaller distance. Only an infinite floor rules
// out every finite distance.
fn add_excess(a: Bound<CentiBp>, b: Bound<CentiBp>) -> Bound<CentiBp> {
    match (a, b) {
        (Bound::Finite(x), Bound::Finite(y)) => Bound::Finite(CentiBp(x.0.saturating_add(y.0))),
        (Bound::Unbounded, _) | (_, Bound::Unbounded) => Bound::Unbounded,
    }
}

fn resolve_slice(base_floor: CentiBp, active: &[&ScheduledEvent]) -> Overlay {
    // At 5 s both FOMC entries use the same map key. The decision calls for
    // 10 bp extra and the press conference for 5 bp, so the group contributes
    // 10 bp. Taking the maximum also makes duplicate entries harmless.
    let mut by_catalyst: BTreeMap<CatalystId, EventAdjustment> = BTreeMap::new();
    for ev in active {
        by_catalyst
            .entry(catalyst_of(&ev.kind))
            .and_modify(|cur| *cur = cur.join_same_catalyst(ev.adjustment))
            .or_insert(ev.adjustment);
    }

    // At 22 s CPI and OPEC have different keys. Each contributes 5 bp, so the
    // floor is 5 bp of base plus 10 bp of increases. Joining their individual
    // 10 bp floors would give only 10 bp. Each cap still takes the smaller value.
    let mut out = Overlay {
        distance: Bound::Finite(base_floor),
        ..Overlay::FREE
    };
    for adj in by_catalyst.values() {
        out.band = out.band.min(adj.band);
        out.gross = out.gross.min(adj.gross);
        out.clip = out.clip.min(adj.clip);
        out.validity = out.validity.min(adj.validity);
        out.distance = add_excess(out.distance, adj.excess_dist);
    }
    out
}

pub fn publish(
    published_at: Millis,
    base_floor: CentiBp,
    events: &[ScheduledEvent],
) -> TrajectoryPacket {
    // Between consecutive start and end times the active events stay the same.
    // Time zero gives us an initial segment even if the calendar is empty.
    let mut cuts = vec![Millis(0)];
    for e in events {
        cuts.extend([e.start, e.end]);
    }
    cuts.sort();
    cuts.dedup();

    // Evaluate each interval at its left edge. At 30 s CPI has already ended,
    // so only OPEC contributes to the new segment.
    let mut segments: Vec<Segment> = cuts
        .into_iter()
        .map(|from| {
            let active: Vec<_> = events
                .iter()
                .filter(|e| e.start <= from && from < e.end)
                .collect();
            Segment {
                from,
                overlay: resolve_slice(base_floor, &active),
            }
        })
        .collect();
    // At 4 s the press conference starts, but the decision already sets tighter
    // limits. The maker needs a new segment only if at least one limit changes.
    segments.dedup_by_key(|s| s.overlay);

    TrajectoryPacket {
        published_at,
        segments,
    }
}
