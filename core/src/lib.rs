//! Publish one asset's calendar revision as a compressed schedule of absolute limits.
//! The upstream calendar chooses all three IDs. Only catalyst equality determines
//! which occurrences share an increase in minimum quote distance.

use std::num::NonZeroUsize;

use maker_risk::{Bound, CentiBp, Lots, Millis, Overlay, Segment};

mod heap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KindId(pub u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OccurrenceId(pub u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CatalystId(pub u64);

/// Each record consumes the next `step_count` entries of the flat step slice.
/// The counts must account for the entire slice, including identical replays.
/// A zero step count is unrepresentable: callers must construct via
/// `NonZeroUsize::new` or validate before building an `Occurrence`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Occurrence {
    pub id: OccurrenceId,
    pub kind: KindId,
    pub catalyst: CatalystId,
    pub step_count: NonZeroUsize,
}

/// Caps are absolute. `excess_dist` is an increase above the common base floor.
/// A step applies from `from` until the next step, or indefinitely for the last.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdjustmentStep {
    pub from: Millis,
    pub band: Bound<Lots>,
    pub gross: Bound<Lots>,
    pub clip: Bound<Lots>,
    pub validity: Bound<Millis>,
    pub excess_dist: Bound<CentiBp>,
}

impl AdjustmentStep {
    fn adjustment(self) -> Overlay {
        Overlay {
            band: self.band,
            gross: self.gross,
            clip: self.clip,
            validity: self.validity,
            distance: self.excess_dist,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PublishError {
    InvalidSteps,
    ConflictingOccurrence,
    CursorCapacity,
    TreeCapacity,
    OutputCapacity,
}

/// A generic binary combination on bounds.
///
/// The calendar uses this for excess-distance composition, but the trait is
/// intentionally not named after addition: other sensible compositions (RSS,
/// multiplication of multipliers, etc.) can implement the same interface for
/// their own scalar types.
///
/// Implementations should satisfy the usual semigroup laws on finite values:
/// - associativity: `(a ⊗ b) ⊗ c == a ⊗ (b ⊗ c)`
/// - commutativity: `a ⊗ b == b ⊗ a`
/// - monotonicity: `a ≤ b` implies `a ⊗ c ≤ b ⊗ c`
/// - dominance: `a ⊗ b` is an upper bound of `{a, b}`
///
/// `Unbounded` is treated as an absorbing top element: `top ⊗ a == top`.
///
/// This is not the same as [`Overlay::join`]: `join` merges whole overlays by
/// taking the strictest per-field bound, while `BoundCombine` lifts a single
/// scalar operation (addition, RSS, etc.) to bounds.
pub trait BoundCombine {
    fn combine(self, other: Self) -> Self;
}

impl BoundCombine for Bound<CentiBp> {
    /// Saturating addition of finite centi-basis-point distances.
    fn combine(self, other: Self) -> Self {
        match (self, other) {
            (Bound::Finite(x), Bound::Finite(y)) => {
                let sum = if x.0 <= u64::MAX - y.0 {
                    x.0 + y.0
                } else {
                    u64::MAX
                };
                Bound::Finite(CentiBp(sum))
            }
            (Bound::Unbounded, _) | (_, Bound::Unbounded) => Bound::Unbounded,
        }
    }
}

/// Scratch for one occurrence. Initialize with `Cursor::default()` or reuse
/// the workspace from a previous call. The publisher overwrites its contents.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Cursor {
    // Sort by occurrence ID, then catalyst ID. During the sweep, key is time.
    key: u64,
    record: usize,
    next: usize,
    end: usize,
    catalyst_leaf: usize,
    event_leaf: usize,
}

fn strictly_increasing(steps: &[AdjustmentStep], start: usize, end: usize) -> bool {
    steps[start..end]
        .windows(2)
        .all(|w| w[0].from.0 < w[1].from.0)
}

fn validate(
    occurrences: &[Occurrence],
    steps: &[AdjustmentStep],
    heap: &mut [Cursor],
) -> Result<(), PublishError> {
    if occurrences.len() > heap.len() {
        return Err(PublishError::CursorCapacity);
    }

    let mut start = 0;
    for (i, record) in occurrences.iter().enumerate() {
        let count = record.step_count.get();
        if count > steps.len() - start {
            return Err(PublishError::InvalidSteps);
        }
        let end = start + count;
        if steps[start].from.0 != 0 {
            return Err(PublishError::InvalidSteps);
        }
        if !strictly_increasing(steps, start, end) {
            return Err(PublishError::InvalidSteps);
        }
        heap[i] = Cursor {
            key: record.id.0,
            record: i,
            next: start,
            end,
            catalyst_leaf: 0,
            event_leaf: 0,
        };
        start = end;
    }
    if start != steps.len() {
        return Err(PublishError::InvalidSteps);
    }
    Ok(())
}

fn identical(occurrences: &[Occurrence], steps: &[AdjustmentStep], a: Cursor, b: Cursor) -> bool {
    let record_a = occurrences[a.record];
    let record_b = occurrences[b.record];
    if record_a.id != record_b.id
        || record_a.kind != record_b.kind
        || record_a.catalyst != record_b.catalyst
        || record_a.step_count != record_b.step_count
    {
        return false;
    }
    let count = record_a.step_count.get();
    steps[a.next..a.next + count] == steps[b.next..b.next + count]
}

fn replays_match(
    occurrences: &[Occurrence],
    steps: &[AdjustmentStep],
    heap: &[Cursor],
    first: Cursor,
    start: usize,
    end: usize,
) -> bool {
    heap[start..end]
        .iter()
        .all(|other| identical(occurrences, steps, first, *other))
}

fn deduplicate(
    occurrences: &[Occurrence],
    steps: &[AdjustmentStep],
    heap: &mut [Cursor],
) -> Result<usize, PublishError> {
    let len = occurrences.len();
    heap::sort_by_key(heap, len);
    let mut start = 0;
    let mut unique = 0;
    while start < len {
        let end = heap::key_end(heap, start, len);
        let mut first = heap[start];
        if !replays_match(occurrences, steps, heap, first, start + 1, end) {
            return Err(PublishError::ConflictingOccurrence);
        }
        first.key = occurrences[first.record].catalyst.0;
        heap[unique] = first;
        unique += 1;
        start = end;
    }
    Ok(unique)
}

// A tree with m leaves occupies 2*m slots, with root 1 and leaves m..2*m.
// The top tree has n leaves. A catalyst occupying records [start, end) uses
// top leaf n+start and a tree of end-start leaves at offset 2*(n+start).
// These trees are disjoint and end at or before 4*n. Unused top leaves stay free.
fn assign_leaves(heap: &mut [Cursor], n: usize) {
    heap::sort_by_key(heap, n);
    let mut start = 0;
    while start < n {
        let end = heap::key_end(heap, start, n);
        let group_size = end - start;
        for (offset, cursor) in heap[start..end].iter_mut().enumerate() {
            cursor.catalyst_leaf = n + start;
            cursor.event_leaf = group_size + offset;
            // Every first step starts at zero, so this is already a min-heap.
            cursor.key = 0;
        }
        start = end;
    }
}

fn add_excess(a: Bound<CentiBp>, b: Bound<CentiBp>) -> Bound<CentiBp> {
    a.combine(b)
}

// Recompute both children on the path to the root. Subtracting an old
// contribution cannot recover a sum that saturated or became infinite.
fn update_tree(tree: &mut [Overlay], offset: usize, mut node: usize, value: Overlay) -> Overlay {
    tree[offset + node] = value;
    while node > 1 {
        node /= 2;
        let left = tree[offset + 2 * node];
        let right = tree[offset + 2 * node + 1];
        let mut combined = left.join(right);
        if offset == 0 {
            // Only the top tree combines distinct catalysts by addition.
            combined.distance = add_excess(left.distance, right.distance);
        }
        tree[offset + node] = combined;
    }
    tree[offset + 1]
}

fn apply_at(
    steps: &[AdjustmentStep],
    heap: &mut [Cursor],
    tree: &mut [Overlay],
    mut pending: usize,
    now: Millis,
) -> usize {
    while pending > 0 {
        let mut cursor = heap[0];
        if cursor.key != now.0 {
            break;
        }
        let value = steps[cursor.next].adjustment();
        let cluster = update_tree(tree, 2 * cursor.catalyst_leaf, cursor.event_leaf, value);
        update_tree(tree, 0, cursor.catalyst_leaf, cluster);

        cursor.next += 1;
        if cursor.next < cursor.end {
            cursor.key = steps[cursor.next].from.0;
            heap[0] = cursor;
        } else {
            // Remove the cursor, not its leaf: the last adjustment persists.
            pending -= 1;
            heap.swap(0, pending);
        }
        heap::sift_down(heap, pending, 0);
    }
    pending
}

fn publish_pass(
    base_floor: CentiBp,
    occurrences: &[Occurrence],
    steps: &[AdjustmentStep],
    heap: &mut [Cursor],
    tree: &mut [Overlay],
    output: &mut [Segment],
    write: bool,
) -> Result<usize, PublishError> {
    validate(occurrences, steps, heap)?;
    let n = deduplicate(occurrences, steps, heap)?;
    if n > tree.len() / 4 {
        return Err(PublishError::TreeCapacity);
    }
    assign_leaves(heap, n);
    tree[..4 * n].fill(Overlay::FREE);

    let mut pending = n;
    let mut now = Millis(0);
    let mut previous = Overlay::FREE;
    let mut written = 0;
    loop {
        pending = apply_at(steps, heap, tree, pending, now);
        let mut overlay = if n == 0 { Overlay::FREE } else { tree[1] };
        overlay.distance = Bound::Finite(base_floor).combine(overlay.distance);
        if written == 0 || overlay != previous {
            if written == output.len() {
                return Err(PublishError::OutputCapacity);
            }
            if write {
                output[written] = Segment { from: now, overlay };
            }
            written += 1;
            previous = overlay;
        }
        if pending == 0 {
            return Ok(written);
        }
        now = Millis(heap[0].key);
    }
}

/// Validate and publish one complete revision. No input sorting or grouping is required.
/// Each occurrence needs a nonempty, strictly increasing step list starting at zero.
/// Identical occurrence replays count once; conflicting records invalidate the revision.
///
/// Supply one cursor per input record and four tree slots per distinct occurrence.
/// Both workspaces may be reused regardless of their previous contents. The output
/// needs one slot per compressed segment, including time zero even for an empty calendar.
///
/// On success, `output[..count]` is suitable for `Trajectory::new`. On error, output
/// is unchanged. For n input steps and m records, time is O(n log(m + 1) + 1)
/// and scratch space is O(m).
pub fn publish(
    base_floor: CentiBp,
    occurrences: &[Occurrence],
    steps: &[AdjustmentStep],
    cursors: &mut [Cursor],
    tree: &mut [Overlay],
    output: &mut [Segment],
) -> Result<usize, PublishError> {
    // A nonempty revision emits at most one segment per input step. For a
    // smaller buffer, check the compressed size before writing any segment.
    if output.len() < steps.len() {
        publish_pass(base_floor, occurrences, steps, cursors, tree, output, false)?;
    }
    publish_pass(base_floor, occurrences, steps, cursors, tree, output, true)
}
