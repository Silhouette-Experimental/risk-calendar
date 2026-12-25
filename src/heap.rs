//! Indexed min-heap and run-grouping helpers for `Cursor`.

use super::Cursor;

pub(crate) fn swap(heap: &mut [Cursor], i: usize, j: usize) {
    // Two copies avoid a separate Aeneas model for `slice::swap`.
    let a = heap[i];
    let b = heap[j];
    heap[i] = b;
    heap[j] = a;
}

// `sort_unstable_by_key` and `BinaryHeap` would require library models in
// Aeneas. The same indexed min-heap serves both sorts and the time sweep.
pub(crate) fn sift_down(heap: &mut [Cursor], len: usize, mut parent: usize) {
    while parent < len / 2 {
        let mut child = 2 * parent + 1;
        if child + 1 < len {
            let left = heap[child].key;
            let right = heap[child + 1].key;
            if right < left {
                child += 1;
            }
        }
        let parent_key = heap[parent].key;
        let child_key = heap[child].key;
        if parent_key <= child_key {
            break;
        }
        swap(heap, parent, child);
        parent = child;
    }
}

// Moving each minimum to the end puts equal keys together in descending order.
pub(crate) fn heap_sort(heap: &mut [Cursor], mut len: usize) {
    let mut i = len / 2;
    while i > 0 {
        i -= 1;
        sift_down(heap, len, i);
    }
    while len > 1 {
        len -= 1;
        swap(heap, 0, len);
        sift_down(heap, len, 0);
    }
}

pub(crate) fn key_end(heap: &[Cursor], start: usize, len: usize) -> usize {
    // Indexed runs avoid an Aeneas iterator model for `slice::chunk_by`.
    let key = heap[start].key;
    let mut end = start + 1;
    while end < len {
        if heap[end].key != key {
            break;
        }
        end += 1;
    }
    end
}
