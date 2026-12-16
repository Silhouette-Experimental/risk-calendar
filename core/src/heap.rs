//! Min-heap and run-grouping helpers for `Cursor`.
//!
//! The publisher uses the heap for three purposes:
//! 1. sort cursors by occurrence ID for deduplication,
//! 2. group cursors by catalyst ID for leaf assignment,
//! 3. drive the time sweep by the next step start.
//!
//! Keeping these operations in their own module isolates the Aeneas-specific
//! modeling from the rest of the publisher.

use crate::Cursor;

/// Sift down starting at `parent` to restore the min-heap invariant on
/// `heap[..len]` keyed by `Cursor::key`.
pub fn sift_down(heap: &mut [Cursor], len: usize, mut parent: usize) {
    while parent < len / 2 {
        let mut child = 2 * parent + 1;
        if child + 1 < len && heap[child + 1].key < heap[child].key {
            child += 1;
        }
        if heap[parent].key <= heap[child].key {
            break;
        }
        heap.swap(parent, child);
        parent = child;
    }
}

/// Sort `heap[..len]` in place by `Cursor::key` using heap-sort.
pub fn sort_by_key(heap: &mut [Cursor], len: usize) {
    let mut i = len / 2;
    while i > 0 {
        i -= 1;
        sift_down(heap, len, i);
    }
    let mut remaining = len;
    while remaining > 1 {
        remaining -= 1;
        heap.swap(0, remaining);
        sift_down(heap, remaining, 0);
    }
}

/// Return the first index after `start` whose key differs from `heap[start].key`.
/// The slice must be sorted by key.
pub fn key_end(heap: &[Cursor], start: usize, len: usize) -> usize {
    let key = heap[start].key;
    heap[start..len]
        .iter()
        .position(|c| c.key != key)
        .map(|offset| start + offset)
        .unwrap_or(len)
}
