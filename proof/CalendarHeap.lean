import Admission

open Aeneas Aeneas.Std Result

namespace CalendarHeap

open maker_risk maker_risk.risk_calendar maker_risk.risk_calendar.heap

/-- Heap comparisons use only the key; permutations preserve whole cursors. -/
def KeyGE (a b : Cursor) : Prop := b.key.val ≤ a.key.val

def key (xs : List Cursor) (i : Nat) : Nat :=
  match xs[i]? with
  | some x => x.key.val
  | none => 0

theorem key_eq {xs : List Cursor} {i : Nat} (hi : i < xs.length) :
    key xs i = xs[i].key.val := by
  simp [key, List.getElem?_eq_getElem hi]

/-- A permutation confined to the first `n` rows. The larger-prefix form
allows a sift on a shrinking heap to be composed with earlier permutations. -/
structure Reorders (xs ys : List Cursor) (n : Nat) : Prop where
  length_eq : ys.length = xs.length
  perm : ∀ m, n ≤ m → (ys.take m).Perm (xs.take m)
  drop_eq : ∀ m, n ≤ m → ys.drop m = xs.drop m

namespace Reorders

variable {xs ys zs : List Cursor} {n m : Nat}

theorem refl (xs : List Cursor) (n : Nat) : Reorders xs xs n :=
  ⟨rfl, fun _ _ => .refl _, fun _ _ => rfl⟩

theorem trans (h : Reorders xs ys n) (g : Reorders ys zs n) : Reorders xs zs n :=
  ⟨g.length_eq.trans h.length_eq, fun i hi => (g.perm i hi).trans (h.perm i hi),
    fun i hi => (g.drop_eq i hi).trans (h.drop_eq i hi)⟩

theorem mono (h : Reorders xs ys n) (hn : n ≤ m) : Reorders xs ys m :=
  ⟨h.length_eq, fun i hi => h.perm i (Nat.le_trans hn hi),
    fun i hi => h.drop_eq i (Nat.le_trans hn hi)⟩

theorem whole (h : Reorders xs ys n) : ys.Perm xs := by
  have hp := (h.perm n (Nat.le_refl n)).append_right (ys.drop n)
  rw [List.take_append_drop, h.drop_eq n (Nat.le_refl n), List.take_append_drop] at hp
  exact hp

theorem key_eq (h : Reorders xs ys n) {i : Nat} (hi : n ≤ i) :
    key ys i = key xs i := by
  have he := congrArg (fun l : List Cursor => l[0]?) (h.drop_eq i hi)
  simp only [List.getElem?_drop, Nat.add_zero] at he
  unfold key
  rw [he]

end Reorders

private theorem swap_head (xs : List Cursor) (x : Cursor) (i : Nat) (hi : i < xs.length) :
    (xs[i] :: xs.set i x).Perm (x :: xs) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons y xs ih =>
    cases i with
    | zero => exact .swap _ _ _
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      change (xs[i] :: y :: xs.set i x).Perm (x :: y :: xs)
      exact (List.Perm.swap _ _ _).trans
        ((List.Perm.cons y (ih i hi')).trans (.swap _ _ _))

private theorem swap_perm (xs : List Cursor) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) :
    ((xs.set i xs[j]).set j xs[i]).Perm xs := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases i <;> cases j
    · exact .refl _
    · exact swap_head xs x _ (Nat.lt_of_succ_lt_succ hj)
    · exact swap_head xs x _ (Nat.lt_of_succ_lt_succ hi)
    · exact .cons x (ih _ _ (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj))

private theorem take_set (xs : List Cursor) (n i : Nat) (x : Cursor) :
    (xs.set i x).take n = (xs.take n).set i x := by
  induction xs generalizing n i with
  | nil => simp
  | cons y xs ih => cases n <;> cases i <;> simp [List.set, ih]

private theorem drop_set (xs : List Cursor) (n i : Nat) (x : Cursor) (hi : i < n) :
    (xs.set i x).drop n = xs.drop n := by
  induction xs generalizing n i with
  | nil => simp
  | cons y xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases i with
      | zero => rfl
      | succ i => exact ih n i (by omega)

private theorem key_set (xs : List Cursor) (i k : Nat) (x : Cursor) (hi : i < xs.length) :
    key (xs.set i x) k = if k = i then x.key.val else key xs k := by
  induction xs generalizing i k with
  | nil => simp at hi
  | cons y xs ih =>
    cases i with
    | zero => cases k <;> simp [List.set, key]
    | succ i =>
      cases k with
      | zero => simp [List.set, key]
      | succ k => simpa [List.set, key] using ih i k (Nat.lt_of_succ_lt_succ hi)

/-- Both reads precede either write, including when the indices coincide. -/
def Swapped (xs ys : List Cursor) (i j : Nat) : Prop :=
  ∃ (hi : i < xs.length) (hj : j < xs.length),
    ys = (xs.set i xs[j]).set j xs[i]

namespace Swapped

variable {xs ys : List Cursor} {i j n : Nat}

theorem reorders (h : Swapped xs ys i j) (hi : i < n) (hj : j < n) :
    Reorders xs ys n := by
  obtain ⟨hi', hj', rfl⟩ := h
  refine ⟨by simp, ?_, ?_⟩
  · intro m hm
    rw [take_set, take_set]
    have hti : i < (xs.take m).length := by rw [List.length_take]; omega
    have htj : j < (xs.take m).length := by rw [List.length_take]; omega
    simpa only [List.getElem_take] using swap_perm (xs.take m) i j hti htj
  · intro m hm
    rw [drop_set _ _ _ _ (show j < m by omega), drop_set _ _ _ _ (show i < m by omega)]

theorem keys (h : Swapped xs ys i j) (k : Nat) :
    key ys k = if k = j then key xs i else if k = i then key xs j else key xs k := by
  obtain ⟨hi, hj, rfl⟩ := h
  have hj' : j < (xs.set i xs[j]).length := by simpa using hj
  rw [key_set _ _ _ _ hj', key_set _ _ _ _ hi, key_eq hi, key_eq hj]

end Swapped

theorem swap_spec (heap : Slice Cursor) (i j : Std.Usize)
    (hi : i.val < heap.val.length) (hj : j.val < heap.val.length) :
    risk_calendar.heap.swap heap i j ⦃ out => Swapped heap.val out.val i.val j.val ⦄ := by
  unfold risk_calendar.heap.swap
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have ea : a = heap.val[i.val] := by subst ha; rfl
  have eb : b = heap.val[j.val] := by subst hb; rfl
  step as ⟨s, hs⟩
  have e₁ : s.val = heap.val.set i.val b := by simp [hs]
  have hlen : s.val.length = heap.val.length := by simp [e₁]
  step as ⟨t, ht⟩
  have e₂ : t.val = s.val.set j.val a := by simp [ht]
  exact ⟨hi, hj, by rw [e₂, e₁, ea, eb]⟩

/-- The half-open run is nonempty, has a constant key, and stops at the
first different key or the end of the supplied prefix. -/
def KeyRun (xs : List Cursor) (start len stop : Nat) : Prop :=
  start < stop ∧ stop ≤ len ∧
    (∀ i, start ≤ i → i < stop → key xs i = key xs start) ∧
    (stop < len → key xs stop ≠ key xs start)

theorem key_end_spec (heap : Slice Cursor) (start len : Std.Usize)
    (hstart : start.val < len.val) (hlen : len.val ≤ heap.val.length) :
    key_end heap start len ⦃ stop => KeyRun heap.val start.val len.val stop.val ⦄ := by
  unfold key_end
  have hs : start.val < heap.val.length := by omega
  step as ⟨c, hc⟩
  have ec : c.key.val = key heap.val start.val := by
    subst hc
    exact (key_eq hs).symm
  step as ⟨i, hi⟩
  have ei : i.val = start.val + 1 := by scalar_tac
  unfold key_end_loop
  apply loop.spec_decr_nat (fun (j : Std.Usize) => len.val - j.val)
    (fun (j : Std.Usize) => start.val < j.val ∧ j.val ≤ len.val ∧
      ∀ k, start.val ≤ k → k < j.val → key heap.val k = key heap.val start.val)
  · intro j hj
    obtain ⟨hlo, hup, same⟩ := hj
    simp only [key_end_loop.body]
    split
    · next hlt =>
      have hjl : j.val < len.val := by scalar_tac
      have hjb : j.val < heap.val.length := by omega
      step as ⟨d, hd⟩
      have ed : d.key.val = key heap.val j.val := by
        subst hd
        exact (key_eq hjb).symm
      split
      · next hne =>
        simp only [WP.spec_ok]
        have hne' : d.key.val ≠ c.key.val := by simpa [UScalar.eq_equiv] using hne
        rw [ed, ec] at hne'
        exact ⟨hlo, hup, same, fun _ => hne'⟩
      · next he =>
        have he' : d.key.val = c.key.val := by simpa [UScalar.eq_equiv] using he
        rw [ed, ec] at he'
        step as ⟨j', hj'⟩
        have ej : j'.val = j.val + 1 := by scalar_tac
        refine ⟨by omega, by omega, ?_, by omega⟩
        intro k hk hk'
        by_cases e : k = j.val
        · rw [e]; exact he'
        · exact same k hk (by omega)
    · next hge =>
      simp only [WP.spec_ok]
      have h : len.val ≤ j.val := by scalar_tac
      exact ⟨hlo, hup, same, fun hlt => (by omega)⟩
  · refine ⟨by omega, by omega, ?_⟩
    intro k hk hk'
    rw [show k = start.val by omega]

def Child (p c : Nat) : Prop := c = 2 * p + 1 ∨ c = 2 * p + 2

private theorem child_lt {p c : Nat} (h : Child p c) : p < c := by
  unfold Child at h
  omega

/-- All parent edges starting at index `first` satisfy min-heap order. -/
def HeapFrom (xs : List Cursor) (n first : Nat) : Prop :=
  ∀ p c, first ≤ p → Child p c → c < n → key xs p ≤ key xs c

def MinHeap (xs : List Cursor) (n : Nat) : Prop := HeapFrom xs n 0

theorem root_min {xs : List Cursor} {n : Nat} (h : MinHeap xs n)
    (i : Nat) (hi : i < n) : key xs 0 ≤ key xs i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hz : i = 0
    · rw [hz]
    have hp : (i - 1) / 2 < i := by omega
    have edge : Child ((i - 1) / 2) i := by unfold Child; omega
    exact Nat.le_trans (ih _ hp (by omega)) (h _ _ (Nat.zero_le _) edge hi)

theorem root_min_mem {xs : List Cursor} {n : Nat} (h : MinHeap xs n)
    {x : Cursor} (hx : x ∈ xs.take n) : key xs 0 ≤ x.key.val := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hl := hi
  rw [List.length_take] at hl
  have hib : i < xs.length := by omega
  simpa only [List.getElem_take, key_eq hib] using root_min h i (by omega)

/-- Replacing the root leaves every other parent edge in order. -/
theorem heap_after_root_set {xs : List Cursor} {n : Nat} (h : MinHeap xs n)
    (hx : 0 < xs.length) (x : Cursor) : HeapFrom (xs.set 0 x) n 1 := by
  intro p c hp edge hc
  have hpc := child_lt edge
  rw [key_set _ _ _ _ hx, key_set _ _ _ _ hx,
    ite_eq_right (show p ≠ 0 by omega), ite_eq_right (show c ≠ 0 by omega)]
  exact h p c (Nat.zero_le _) edge hc

/-- Removing the minimum exchanges it with the last active row. -/
theorem heap_after_root_swap {xs ys : List Cursor} {k : Nat}
    (h : MinHeap xs (k + 1)) (hs : Swapped xs ys 0 k) : HeapFrom ys k 1 := by
  intro p c hp edge hc
  have hpc := child_lt edge
  simpa [hs.keys, show p ≠ 0 by omega, show c ≠ 0 by omega,
    show p ≠ k by omega, show c ≠ k by omega] using
    h p c (Nat.zero_le _) edge (by omega)

private def BestChild (xs : List Cursor) (n p m : Nat) : Prop :=
  Child p m ∧ m < n ∧ ∀ c, Child p c → c < n → key xs m ≤ key xs c

/-- Only the moving parent may violate heap order. Its own parent must
also be below both of its children, so either child can move up safely. -/
private def Sifting (xs : List Cursor) (n first p : Nat) : Prop :=
  first ≤ p ∧
    (∀ a b, first ≤ a → a ≠ p → Child a b → b < n → key xs a ≤ key xs b) ∧
    (∀ a b, first ≤ a → Child a p → Child p b → b < n → key xs a ≤ key xs b)

private theorem sift_start {xs : List Cursor} {n p : Nat}
    (h : HeapFrom xs n (p + 1)) : Sifting xs n p p := by
  refine ⟨Nat.le_refl _, ?_, ?_⟩
  · intro a b ha hne edge hb
    exact h a b (by omega) edge hb
  · intro a b ha hap _ _
    have := child_lt hap
    omega

private theorem sift_stop {xs : List Cursor} {n first p : Nat}
    (h : Sifting xs n first p)
    (hp : ∀ c, Child p c → c < n → key xs p ≤ key xs c) : HeapFrom xs n first := by
  intro a b ha edge hb
  by_cases e : a = p
  · subst a
    exact hp b edge hb
  · exact h.2.1 a b ha e edge hb

private theorem sift_move {xs ys : List Cursor} {n first p m : Nat}
    (h : Sifting xs n first p) (best : BestChild xs n p m)
    (hlt : key xs m ≤ key xs p) (hs : Swapped xs ys p m) : Sifting ys n first m := by
  obtain ⟨hfirst, good, above⟩ := h
  obtain ⟨hpm, hmn, least⟩ := best
  have hpm' := child_lt hpm
  have hne : p ≠ m := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro a b ha ham hab hb
    have hab' := child_lt hab
    by_cases e : a = p
    · subst a
      by_cases eb : b = m
      · subst b
        simpa [hs.keys, hne] using hlt
      · simpa [hs.keys, hne, eb, show b ≠ p by omega] using least b hab hb
    · have hbm : b ≠ m := by unfold Child at hab hpm; omega
      by_cases eb : b = p
      · subst b
        simpa [hs.keys, e, ham, hne] using above a m ha hab hpm hmn
      · simpa [hs.keys, e, ham, hbm, eb] using good a b ha e hab hb
  · intro a b ha ham hmb hb
    have e : a = p := by unfold Child at ham hpm; omega
    subst a
    have hmb' := child_lt hmb
    simpa [hs.keys, hne, show b ≠ p by omega, show b ≠ m by omega] using
      good m b (by omega) (by omega) hmb hb

/-- The conditional expression in `sift_down_loop.body`. In particular the
right child is read only when it belongs to the active prefix. -/
private theorem choose_spec (s : Slice Cursor) (n p l r : Std.Usize)
    (hn : n.val ≤ s.val.length) (hl : l.val = 2 * p.val + 1)
    (hr : r.val = 2 * p.val + 2) (hln : l.val < n.val) :
    (if r < n then do
       let a ← Slice.index_usize s l
       let b ← Slice.index_usize s r
       if b.key < a.key then ok r else ok l
     else ok l) ⦃ m => BestChild s.val n.val p.val m.val ⦄ := by
  split
  · next hright =>
    have hrn : r.val < n.val := by scalar_tac
    have hlb : l.val < s.val.length := by omega
    have hrb : r.val < s.val.length := by omega
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : key s.val l.val = a.key.val := by subst ha; exact key_eq hlb
    have eb : key s.val r.val = b.key.val := by subst hb; exact key_eq hrb
    split
    · next hlt =>
      simp only [WP.spec_ok]
      have hlt' : b.key.val < a.key.val := by scalar_tac
      refine ⟨Or.inr hr, hrn, ?_⟩
      intro c edge _
      have e : c = l.val ∨ c = r.val := by unfold Child at edge; omega
      rcases e with rfl | rfl <;> omega
    · next hge =>
      simp only [WP.spec_ok]
      have hge' : a.key.val ≤ b.key.val := by scalar_tac
      refine ⟨Or.inl hl, hln, ?_⟩
      intro c edge _
      have e : c = l.val ∨ c = r.val := by unfold Child at edge; omega
      rcases e with rfl | rfl <;> omega
  · next hright =>
    simp only [WP.spec_ok]
    have hrn : n.val ≤ r.val := by scalar_tac
    refine ⟨Or.inl hl, hln, ?_⟩
    intro c edge hc
    have e : c = l.val := by unfold Child at edge; omega
    rw [e]

set_option maxHeartbeats 1000000 in
/-- Restore the parent at `parent` when all later parents are ordered.
This also covers empty heaps and parents with no children. -/
theorem sift_down_spec (heap : Slice Cursor) (len parent : Std.Usize)
    (hlen : len.val ≤ heap.val.length)
    (hheap : HeapFrom heap.val len.val (parent.val + 1)) :
    sift_down heap len parent ⦃ out => Reorders heap.val out.val len.val ∧
      HeapFrom out.val len.val parent.val ⦄ := by
  unfold sift_down sift_down_loop
  apply loop.spec_decr_nat
    (fun ((_, p) : Slice Cursor × Std.Usize) => len.val - p.val)
    (fun ((s, p) : Slice Cursor × Std.Usize) => Reorders heap.val s.val len.val ∧
      Sifting s.val len.val parent.val p.val)
  · rintro ⟨s, p⟩ ⟨hp, hs⟩
    have hlen' : len.val ≤ s.val.length := by rw [hp.length_eq]; exact hlen
    simp only [sift_down_loop.body]
    step as ⟨half, hhalf⟩
    have ehalf : half.val = len.val / 2 := by scalar_tac
    split
    · next hparent =>
      have hph : p.val < half.val := by scalar_tac
      have hbound : 2 * p.val + 2 ≤ len.val := by omega
      step as ⟨twice, htwice⟩
      have et : twice.val = 2 * p.val := by scalar_tac
      step as ⟨l, hl⟩
      have el : l.val = 2 * p.val + 1 := by scalar_tac
      step as ⟨r, hr⟩
      have er : r.val = 2 * p.val + 2 := by scalar_tac
      refine WP.spec_bind (choose_spec s len p l r hlen' el er (by omega)) ?_
      intro m hm
      have hpm := child_lt hm.1
      have hmn := hm.2.1
      have hpb : p.val < s.val.length := by omega
      have hmb : m.val < s.val.length := by omega
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have ea : key s.val p.val = a.key.val := by subst ha; exact key_eq hpb
      have eb : key s.val m.val = b.key.val := by subst hb; exact key_eq hmb
      split
      · next hle =>
        simp only [WP.spec_ok]
        have hle' : key s.val p.val ≤ key s.val m.val := by rw [ea, eb]; scalar_tac
        refine ⟨hp, sift_stop hs ?_⟩
        intro c edge hc
        exact Nat.le_trans hle' (hm.2.2 c edge hc)
      · next hgt =>
        have hgt' : key s.val m.val ≤ key s.val p.val := by rw [ea, eb]; scalar_tac
        step with swap_spec s p m hpb hmb as ⟨t, ht⟩
        have hperm := ht.reorders (n := len.val) (by omega) hmn
        exact ⟨hp.trans hperm, sift_move hs hm hgt' ht, by omega⟩
    · next hparent =>
      simp only [WP.spec_ok]
      have hph : half.val ≤ p.val := by scalar_tac
      refine ⟨hp, sift_stop hs ?_⟩
      intro c edge hc
      unfold Child at edge
      omega
  · exact ⟨.refl _ _, sift_start hheap⟩

/-- After advancing or removing the root cursor, one sift restores the heap. -/
theorem sift_root_spec (heap : Slice Cursor) (len : Std.Usize)
    (hlen : len.val ≤ heap.val.length) (hheap : HeapFrom heap.val len.val 1) :
    sift_down heap len 0#usize ⦃ out => Reorders heap.val out.val len.val ∧
      MinHeap out.val len.val ⦄ := by
  have hz : (0#usize).val = 0 := by scalar_tac
  simpa only [hz, MinHeap] using
    sift_down_spec heap len 0#usize hlen (by rw [hz]; exact hheap)

/-- Bottom-up heap construction, starting at any already ordered suffix. -/
theorem heap_sort_loop0_spec (heap : Slice Cursor) (len i : Std.Usize)
    (hlen : len.val ≤ heap.val.length) (hheap : HeapFrom heap.val len.val i.val) :
    heap_sort_loop0 heap len i ⦃ out => Reorders heap.val out.val len.val ∧
      MinHeap out.val len.val ⦄ := by
  unfold heap_sort_loop0
  apply loop.spec_decr_nat (fun ((_, j) : Slice Cursor × Std.Usize) => j.val)
    (fun ((s, j) : Slice Cursor × Std.Usize) => Reorders heap.val s.val len.val ∧
      HeapFrom s.val len.val j.val)
  · rintro ⟨s, j⟩ ⟨hp, hs⟩
    have hlen' : len.val ≤ s.val.length := by rw [hp.length_eq]; exact hlen
    simp only [heap_sort_loop0.body]
    split
    · next hpos =>
      step as ⟨k, hk⟩
      have ek : k.val + 1 = j.val := by scalar_tac
      have hrest : HeapFrom s.val len.val (k.val + 1) := by rw [ek]; exact hs
      step with sift_down_spec s len k hlen' hrest as ⟨t, ht, hheap'⟩
      exact ⟨hp.trans ht, hheap', by omega⟩
    · next hzero =>
      simp only [WP.spec_ok]
      have hz : j.val = 0 := by scalar_tac
      rw [hz] at hs
      exact ⟨hp, hs⟩
  · exact ⟨.refl _ _, hheap⟩

/-- Each extracted minimum is no larger than any row preceding it. This
includes both order within the suffix and its relation to the active heap. -/
private def SortedTail (xs : List Cursor) (n k : Nat) : Prop :=
  ∀ j, k ≤ j → j < n → ∀ x ∈ xs.take (j + 1), key xs j ≤ x.key.val

private theorem SortedTail.extend {xs ys : List Cursor} {n k : Nat}
    (ht : SortedTail xs n (k + 1)) (hh : MinHeap xs (k + 1))
    (hp : Reorders xs ys (k + 1)) (he : key ys k = key xs 0) : SortedTail ys n k := by
  intro j hj hjn x hx
  have hx' := (hp.perm (j + 1) (by omega)).mem_iff.mp hx
  by_cases e : j = k
  · subst j
    rw [he]
    exact root_min_mem hh hx'
  · rw [hp.key_eq (show k + 1 ≤ j by omega)]
    exact ht j (by omega) hjn x hx'

private theorem SortedTail.ordered {xs : List Cursor} {n k : Nat}
    (ht : SortedTail xs n k) (hk : k ≤ 1) : (xs.take n).Pairwise KeyGE := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hl := hj
  rw [List.length_take] at hl
  have hib : i < xs.length := by omega
  have hjb : j < xs.length := by omega
  have hmem : xs[i] ∈ xs.take (j + 1) := by
    have h : i < (xs.take (j + 1)).length := by rw [List.length_take]; omega
    exact List.mem_iff_getElem.mpr ⟨i, h, by rw [List.getElem_take]⟩
  simpa only [KeyGE, List.getElem_take, key_eq hjb] using
    ht j (by omega) (by omega) _ hmem

set_option maxHeartbeats 1000000 in
theorem heap_sort_loop1_spec (heap : Slice Cursor) (len : Std.Usize)
    (hlen : len.val ≤ heap.val.length) (hheap : MinHeap heap.val len.val) :
    heap_sort_loop1 heap len ⦃ out => Reorders heap.val out.val len.val ∧
      (out.val.take len.val).Pairwise KeyGE ⦄ := by
  unfold heap_sort_loop1
  apply loop.spec_decr_nat (fun ((_, k) : Slice Cursor × Std.Usize) => k.val)
    (fun ((s, k) : Slice Cursor × Std.Usize) => Reorders heap.val s.val len.val ∧
      k.val ≤ len.val ∧ MinHeap s.val k.val ∧ SortedTail s.val len.val k.val)
  · rintro ⟨s, k⟩ ⟨hp, hk, hh, ht⟩
    have hlen' : len.val ≤ s.val.length := by rw [hp.length_eq]; exact hlen
    simp only [heap_sort_loop1.body]
    split
    · next hmore =>
      have hk' : 1 < k.val := by scalar_tac
      step as ⟨j, hj⟩
      have ej : j.val + 1 = k.val := by scalar_tac
      rw [← ej] at hh ht
      have hz : (0#usize).val = 0 := by scalar_tac
      step with swap_spec s 0#usize j (by omega) (by omega) as ⟨u, hu⟩
      have hswap : Swapped s.val u.val 0 j.val := by simpa only [hz] using hu
      have hpu := hswap.reorders (n := j.val + 1) (by omega) (by omega)
      have hju : j.val ≤ u.val.length := by rw [hpu.length_eq]; omega
      step with sift_root_spec u j hju (heap_after_root_swap hh hswap) as ⟨v, hv, hh'⟩
      have hm := hpu.trans (hv.mono (Nat.le_succ _))
      have hmin : key v.val j.val = key s.val 0 := by
        rw [hv.key_eq (Nat.le_refl j.val), hswap.keys]
        simp
      exact ⟨hp.trans (hm.mono (by omega)), by omega, hh', ht.extend hh hm hmin,
        by omega⟩
    · next hdone =>
      simp only [WP.spec_ok]
      have hk' : k.val ≤ 1 := by scalar_tac
      exact ⟨hp, ht.ordered hk'⟩
  · refine ⟨.refl _ _, Nat.le_refl _, hheap, ?_⟩
    intro j hj hjn
    omega

/-- The translated heapsort terminates, sorts exactly the requested prefix
in descending key order, and leaves the scratch suffix untouched. -/
theorem heap_sort_spec (heap : Slice Cursor) (len : Std.Usize)
    (hlen : len.val ≤ heap.val.length) :
    heap_sort heap len ⦃ out =>
      (out.val.take len.val).Perm (heap.val.take len.val) ∧
      out.val.drop len.val = heap.val.drop len.val ∧
      (out.val.take len.val).Pairwise KeyGE ∧ out.val.Perm heap.val ⦄ := by
  unfold heap_sort
  step as ⟨half, hhalf⟩
  have ehalf : half.val = len.val / 2 := by scalar_tac
  have hleaves : HeapFrom heap.val len.val half.val := by
    intro p c hp edge hc
    unfold Child at edge
    omega
  step with heap_sort_loop0_spec heap len half hlen hleaves as ⟨s, hs, hh⟩
  have hlen' : len.val ≤ s.val.length := by rw [hs.length_eq]; exact hlen
  step with heap_sort_loop1_spec s len hlen' hh as ⟨t, ht, ordered⟩
  have hp := hs.trans ht
  exact ⟨hp.perm _ (Nat.le_refl _), hp.drop_eq _ (Nat.le_refl _), ordered, hp.whole⟩

end CalendarHeap
