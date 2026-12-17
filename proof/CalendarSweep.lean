import CalendarInput
import CalendarTree

open Aeneas Aeneas.Std Result

namespace CalendarSweep

open maker_risk maker_risk.schedule maker_risk.risk_calendar maker_risk.risk_calendar.heap CalendarInput CalendarTree

/-! The layout is immutable. Heap positions change during the sweep, but the
pair of assigned leaves continues to identify the original layout row. -/

abbrev topSlot (xs : List Cursor) (i : Nat) := (cursor xs i).catalyst_leaf.val
abbrev eventSlot (xs : List Cursor) (i : Nat) := (cursor xs i).event_leaf.val

def address (c : Cursor) := 2 * c.catalyst_leaf.val + c.event_leaf.val

def seed (base : Nat) : Risk.Overlay := { Risk.free with dist := .fin base }

def withBase (base : Nat) (a : Risk.Overlay) : Risk.Overlay :=
  RiskCalendar.Events.stack U64.max (seed base) a

def root (n : Nat) (a : Cells) := if n = 0 then Risk.free else a 1

/-! ## Folding the frontier of a one-based tree -/

private def span (lo : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => lo :: span (lo + 1) m

private theorem mem_span (lo m j : Nat) :
    j ∈ span lo m ↔ lo ≤ j ∧ j < lo + m := by
  induction m generalizing lo with
  | zero => simp [span]
  | succ m ih =>
    rw [span, List.mem_cons, ih]
    omega

private theorem span_nodup (lo m : Nat) : (span lo m).Nodup := by
  induction m generalizing lo with
  | zero => exact .nil
  | succ m ih =>
    rw [span, List.nodup_cons, mem_span]
    exact ⟨by omega, ih _⟩

private theorem span_snoc (lo m : Nat) :
    span lo (m + 1) = span lo m ++ [lo + m] := by
  induction m generalizing lo with
  | zero => simp [span]
  | succ m ih =>
    rw [span, ih, span, List.cons_append]
    rw [show lo + 1 + m = lo + (m + 1) by omega]

private theorem combine_assoc (off : Nat) (x y z : Risk.Overlay) :
    combine off (combine off x y) z = combine off x (combine off y z) := by
  by_cases h : off = 0
  · simp only [combine, ite_eq_left h, RiskCalendar.Events.stack_assoc]
  · simp only [combine, ite_eq_right h, Risk.join_assoc]

private theorem combine_comm (off : Nat) (x y : Risk.Overlay) :
    combine off x y = combine off y x := by
  by_cases h : off = 0
  · simp only [combine, ite_eq_left h, RiskCalendar.Events.stack_comm U64.max x y]
  · simp only [combine, ite_eq_right h, Risk.join_comm x y]

private theorem combine_swap (off : Nat) (x y z : Risk.Overlay) :
    combine off (combine off x y) z = combine off (combine off x z) y := by
  rw [combine_assoc, combine_comm off y z, ← combine_assoc]

private theorem slide (off : Nat) (ys : List Risk.Overlay) (a b : Risk.Overlay) :
    ys.foldl (combine off) (combine off a b) =
      combine off (ys.foldl (combine off) a) b := by
  induction ys generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, combine_swap off a b x, ih]

/-- Expanding node k replaces the frontier [k,2k) by [k+1,2k+2).
No power-of-two assumption or identity law for unbounded inputs is needed. -/
theorem frontier {off n : Nat} {a : Cells} (h : Consistent off n a)
    (hn : 0 < n) (b : Risk.Overlay) :
    combine off b (a (off + 1)) =
      ((span n n).map (fun j => a (off + j))).foldl (combine off) b := by
  suffices ∀ k, 0 < k → k ≤ n → combine off b (a (off + 1)) =
      ((span k k).map (fun j => a (off + j))).foldl (combine off) b from
    this n hn (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk hkn
    by_cases hz : k = 0
    · subst k; rfl
    have hp : 0 < k := by omega
    have old : span k k = k :: span (k + 1) (k - 1) := by
      conv => lhs; arg 2; rw [show k = (k - 1) + 1 by omega]
      rw [span]
    have new : span (k + 1) (k + 1) =
        (span (k + 1) (k - 1) ++ [2 * k]) ++ [2 * k + 1] := by
      rw [span_snoc]
      have e : span (k + 1) k = span (k + 1) (k - 1) ++ [2 * k] := by
        have e' := span_snoc (k + 1) (k - 1)
        rw [show k - 1 + 1 = k by omega, show k + 1 + (k - 1) = 2 * k by omega] at e'
        exact e'
      rw [e, show k + 1 + k = 2 * k + 1 by omega]
    rw [ih hp (by omega), old, new]
    simp only [List.map_cons, List.map_append, List.map_nil, List.foldl_cons,
      List.foldl_append, List.foldl_nil]
    rw [slide, h k hp (by omega), children, combine_assoc]

private theorem fold_join (ys : List Risk.Overlay) (a : Risk.Overlay) :
    ys.foldl Risk.join a = Risk.join a (Risk.joinAll ys) := by
  induction ys generalizing a with
  | nil => exact ((Risk.join_comm a Risk.free).trans (Risk.free_join a)).symm
  | cons x xs ih =>
    exact (ih (Risk.join a x)).trans (Risk.join_assoc a x (Risk.joinAll xs))

private theorem join_same {xs ys : List Risk.Overlay}
    (h : ∀ x, x ∈ xs ↔ x ∈ ys) : Risk.joinAll xs = Risk.joinAll ys :=
  Risk.le_antisymm (Risk.joinAll_mono fun x hx => (h x).mp hx)
    (Risk.joinAll_mono fun x hx => (h x).mpr hx)

private theorem perm_front {x : Nat} {xs : List Nat} (h : x ∈ xs) :
    ∃ rest, xs.Perm (x :: rest) := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨ys, .refl _⟩
    obtain ⟨rest, hr⟩ := ih h
    exact ⟨y :: rest, (List.Perm.cons y hr).trans (.swap _ _ _)⟩

private theorem fold_perm (a : Cells) {xs ys : List Nat} (h : xs.Perm ys)
    (b : Risk.Overlay) :
    (xs.map a).foldl (combine 0) b = (ys.map a).foldl (combine 0) b := by
  induction h generalizing b with
  | nil => rfl
  | cons x _ ih => exact ih (combine 0 b (a x))
  | swap x y xs =>
    simp only [List.map_cons, List.foldl_cons]
    exact congrArg (fun z => (xs.map a).foldl (combine 0) z) (combine_swap 0 b _ _)
  | trans _ _ ih₁ ih₂ => exact (ih₁ b).trans (ih₂ b)

private theorem fold_free (a : Cells) (js : List Nat) (b : Risk.Overlay)
    (hb : RiskCalendar.Events.representable U64.max b.dist)
    (hf : ∀ j ∈ js, a j = Risk.free) : (js.map a).foldl (combine 0) b = b := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons, List.foldl_cons, hf j (by simp), combine_top,
      RiskCalendar.Events.stack_free hb]
    exact ih (fun k hk => hf k (List.mem_cons_of_mem _ hk))

/-- Match occupied top leaves with distinct catalyst keys, and discard only
unoccupied FREE leaves. Equal overlay values are not deduplicated. -/
private theorem sparse_fold (a f : Cells) (R : Nat → Nat → Prop)
    (one : ∀ i j k l, R i k → R j l → (i = j ↔ k = l))
    (value : ∀ i k, R i k → a i = f k)
    (js ks : List Nat) (hj : js.Nodup) (hk : ks.Nodup)
    (cover : ∀ k ∈ ks, ∃ j ∈ js, R j k)
    (gap : ∀ j ∈ js, (∀ k ∈ ks, ¬ R j k) → a j = Risk.free)
    (b : Risk.Overlay) (hb : RiskCalendar.Events.representable U64.max b.dist) :
    (js.map a).foldl (combine 0) b = (ks.map f).foldl (combine 0) b := by
  induction ks generalizing js b with
  | nil => exact fold_free a js b hb (fun j h => gap j h (by simp))
  | cons k ks ih =>
    obtain ⟨j, hm, hr⟩ := cover k (by simp)
    obtain ⟨rest, hp⟩ := perm_front hm
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp (hp.nodup_iff.mp hj)
    obtain ⟨hnk, hdk⟩ := List.nodup_cons.mp hk
    rw [fold_perm a hp, List.map_cons, List.map_cons, List.foldl_cons,
      List.foldl_cons, value j k hr]
    refine ih rest hd hdk ?_ ?_ (combine 0 b (f k)) (RiskCalendar.Events.stack_closed _ _ _)
    · intro l hl
      obtain ⟨i, hi, hri⟩ := cover l (List.mem_cons_of_mem _ hl)
      rcases List.mem_cons.mp (hp.mem_iff.mp hi) with e | e
      · have he := (one i j l k hri hr).mp e
        subst l; exact (hnk hl).elim
      · exact ⟨i, e, hri⟩
    · intro i hi none
      apply gap i (hp.mem_iff.mpr (List.mem_cons_of_mem _ hi))
      intro l hl hri
      rcases List.mem_cons.mp hl with rfl | hl
      · have he := (one i j l l hri hr).mpr rfl
        subst i; exact hn hi
      · exact none l hl hri

/-! ## The two levels of the shared workspace -/

variable {d : Data} {base n : Nat} {p : Revision base} {xs : List Cursor}

private theorem slots {i l r : Nat} (loc : Location d xs n i l r) :
    n ≤ topSlot xs i ∧ topSlot xs i < 2 * n ∧
    r - l ≤ eventSlot xs i ∧ eventSlot xs i < 2 * (r - l) ∧
    2 * topSlot xs i + 2 * (r - l) ≤ 4 * n ∧ 0 < r - l := by
  have hl := loc.lower
  have hu := loc.upper
  have hb := loc.bound
  unfold topSlot eventSlot
  rw [loc.top, loc.leaf]
  omega

private theorem address_ne (lay : Layout d p xs n) {i j : Nat}
    (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    address (cursor xs i) ≠ address (cursor xs j) := by
  obtain ⟨_, _, x⟩ := lay.locations i hi
  obtain ⟨_, _, y⟩ := lay.locations j hj
  exact x.distinct_leaves y hne

/-- `v i` is the last adjustment consumed for row i, or FREE before its
first step. Exhausted rows still have leaves and participate in both folds. -/
structure Forest (d : Data) (xs : List Cursor) (n : Nat) (a v : Cells) : Prop where
  upper : Consistent 0 n a
  lower : ∀ i l r, Location d xs n i l r → Consistent (2 * topSlot xs i) (r - l) a
  leaves : ∀ i, i < n → a (2 * topSlot xs i + eventSlot xs i) = v i
  links : ∀ i, i < n → a (topSlot xs i) = a (2 * topSlot xs i + 1)
  gaps : ∀ j, n ≤ j → j < 2 * n → (∀ i, i < n → j ≠ topSlot xs i) → a j = Risk.free

def groupValue (d : Data) (xs : List Cursor) (n : Nat) (v : Cells) (k : Nat) :
    Risk.Overlay :=
  Risk.joinAll (((List.range n).filter (fun i => (d.entry xs i).catalyst = k)).map v)

def modelValue (d : Data) (p : Revision base) (xs : List Cursor) (n : Nat)
    (v : Cells) : Risk.Overlay :=
  (p.keys.map (groupValue d xs n v)).foldl (RiskCalendar.Events.stack U64.max) (seed base)

private theorem group_mem (d : Data) (xs : List Cursor) (n : Nat) (v : Cells)
    (k : Nat) (o : Risk.Overlay) :
    o ∈ ((List.range n).filter (fun i => (d.entry xs i).catalyst = k)).map v ↔
      ∃ i, i < n ∧ (d.entry xs i).catalyst = k ∧ v i = o := by
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, and_assoc]

namespace Forest

variable {a v : Cells}

theorem initial (lay : Layout d p xs n) (free : ∀ j, j < 4 * n → a j = Risk.free) :
    Forest d xs n a (fun _ => Risk.free) := by
  have consistent (off m : Nat) (hb : off + 2 * m ≤ 4 * n) : Consistent off m a := by
    intro j hj hm
    rw [free _ (by omega), children, free _ (by omega), free _ (by omega)]
    by_cases hz : off = 0
    · rw [hz, combine_top]
      exact (RiskCalendar.Events.stack_free (a := Risk.free) (limit := U64.max) (Nat.zero_le _)).symm
    · rw [combine_cluster hz, Risk.free_join]
  refine ⟨consistent 0 n (by omega), ?_, ?_, ?_, ?_⟩
  · intro i l r loc
    have := slots loc
    exact consistent _ _ (by omega)
  · intro i hi
    obtain ⟨_, _, loc⟩ := lay.locations i hi
    have := slots loc
    exact free _ (by omega)
  · intro i hi
    obtain ⟨_, _, loc⟩ := lay.locations i hi
    have := slots loc
    rw [free _ (by omega), free _ (by omega)]
  · intro j _ hj _; exact free _ (by omega)

/-- Each lower root is the ordinary join of exactly its catalyst's rows. -/
theorem cluster_root (h : Forest d xs n a v) (lay : Layout d p xs n)
    {i : Nat} (hi : i < n) :
    a (2 * topSlot xs i + 1) = groupValue d xs n v (d.entry xs i).catalyst := by
  obtain ⟨l, r, loc⟩ := lay.locations i hi
  have hb := loc.bound
  have hs := slots loc
  have hn : 2 * topSlot xs i ≠ 0 := by omega
  have op : combine (2 * topSlot xs i) = Risk.join := by
    funext x y; exact combine_cluster hn x y
  have he := frontier (h.lower i l r loc) (by omega) Risk.free
  rw [op, Risk.free_join, fold_join, Risk.free_join] at he
  rw [he, groupValue]
  apply join_same
  intro o
  rw [List.mem_map, group_mem]
  have cell (j : Nat) (hl : l ≤ j) (hu : j < r) :
      a (2 * topSlot xs i + ((r - l) + (j - l))) = v j := by
    have hj : j < n := by omega
    obtain ⟨l', r', y⟩ := lay.locations j hj
    have hk := (loc.members j hj).mpr ⟨hl, hu⟩
    obtain ⟨el, er⟩ := y.same_interval loc hk
    have ht : topSlot xs j = topSlot xs i := (y.top_iff loc).mpr hk
    have hf : eventSlot xs j = (r - l) + (j - l) := by
      unfold eventSlot; rw [y.leaf, el, er]
    have hv := h.leaves j hj
    rw [ht, hf] at hv
    exact hv
  constructor
  · rintro ⟨u, hu, ho⟩
    rw [mem_span] at hu
    let j := l + (u - (r - l))
    have hl : l ≤ j := by unfold j; omega
    have hr : j < r := by unfold j; omega
    have hj : j < n := by omega
    refine ⟨j, hj, (loc.members j hj).mpr ⟨hl, hr⟩, ?_⟩
    rw [← cell j hl hr, show (r - l) + (j - l) = u by unfold j; omega]
    exact ho
  · rintro ⟨j, hj, hk, ho⟩
    obtain ⟨hl, hr⟩ := (loc.members j hj).mp hk
    exact ⟨(r - l) + (j - l), (mem_span _ _ _).mpr ⟨by omega, by omega⟩,
      (cell j hl hr).trans ho⟩

/-- The top root stacks one lower root per distinct key. The base is added
once, after the tree fold, including when there are no occurrences. -/
theorem top_root (h : Forest d xs n a v) (lay : Layout d p xs n) :
    withBase base (root n a) = modelValue d p xs n v := by
  have front : withBase base (root n a) =
      ((span n n).map a).foldl (combine 0) (seed base) := by
    by_cases hz : n = 0
    · subst n
      exact RiskCalendar.Events.stack_free (a := seed base) (limit := U64.max) p.ok.1
    · have he := frontier h.upper (by omega) (seed base)
      simp only [Nat.zero_add] at he
      rw [root, ite_eq_right hz]
      exact he
  rw [front]
  let R := fun j k => ∃ i, i < n ∧ topSlot xs i = j ∧ (d.entry xs i).catalyst = k
  refine sparse_fold a (groupValue d xs n v) R ?_ ?_ (span n n) p.keys
    (span_nodup _ _) p.keys_unique ?_ ?_ (seed base) p.ok.1
  · rintro _ _ _ _ ⟨i, hi, rfl, rfl⟩ ⟨j, hj, rfl, rfl⟩
    obtain ⟨_, _, x⟩ := lay.locations i hi
    obtain ⟨_, _, y⟩ := lay.locations j hj
    exact x.top_iff y
  · rintro _ _ ⟨i, hi, rfl, rfl⟩
    exact (h.links i hi).trans (h.cluster_root lay hi)
  · intro k hk
    obtain ⟨i, hi, he⟩ := (lay.keys k).mp hk
    obtain ⟨_, _, loc⟩ := lay.locations i hi
    have := slots loc
    exact ⟨topSlot xs i, (mem_span _ _ _).mpr ⟨by omega, by omega⟩, i, hi, rfl, he⟩
  · intro j hj none
    rw [mem_span] at hj
    apply h.gaps j hj.1 (by omega)
    intro i hi he
    exact none _ ((lay.keys _).mpr ⟨i, hi, rfl⟩) ⟨i, hi, he.symm, rfl⟩

private theorem consistent_on {off m : Nat} {b : Cells} (h : Consistent off m a)
    (same : ∀ j, off ≤ j → j < off + 2 * m → b j = a j) : Consistent off m b := by
  intro j hj hm
  rw [same _ (by omega) (by omega), h j hj hm]
  unfold children
  rw [same _ (by omega) (by omega), same _ (by omega) (by omega)]

private theorem outside_replace (off i m : Nat) (a : Cells) (o : Risk.Overlay)
    (hi : i < 2 * m) (j : Nat) (hj : j < off ∨ off + 2 * m ≤ j) :
    CalendarTree.replace off i a o j = a j := by
  refine replace_other _ _ _ _ _ (by omega) ?_
  intro q hq
  have := hq.bounds
  omega

/-- The lower write changes one occurrence. The upper write installs its
new root; neither write touches another catalyst's subtree. -/
theorem update (h : Forest d xs n a v) (lay : Layout d p xs n)
    {i l r : Nat} (loc : Location d xs n i l r) (o : Risk.Overlay)
    {b c : Cells}
    (hb : b = CalendarTree.replace (2 * topSlot xs i) (eventSlot xs i) a o)
    (hc : c = CalendarTree.replace 0 (topSlot xs i) b (b (2 * topSlot xs i + 1))) :
    Forest d xs n c (put v i o) := by
  have hi : i < n := Nat.lt_of_lt_of_le loc.upper loc.bound
  have hs := slots loc
  have oldTop (j : Nat) (hj : j < 2 * n) : b j = a j := by
    rw [hb]
    exact outside_replace _ _ (r - l) _ _ (by omega) _ (.inl (by omega))
  have oldLower (j : Nat) (hj : 2 * n ≤ j) : c j = b j := by
    rw [hc]
    exact outside_replace _ _ n _ _ (by omega) _ (.inr (by omega))
  have remote {j u w : Nat} (y : Location d xs n j u w)
      (hne : topSlot xs j ≠ topSlot xs i) (z : Nat)
      (hz : 2 * topSlot xs j ≤ z) (hz' : z < 2 * topSlot xs j + 2 * (w - u)) :
      b z = a z := by
    have diff := loc.disjoint_trees y (fun e => hne ((y.top_iff loc).mpr e.symm))
    rw [hb]
    apply outside_replace _ _ (r - l) _ _ (by omega)
    change 2 * topSlot xs i + 2 * (r - l) ≤ 2 * topSlot xs j ∨
      2 * topSlot xs j + 2 * (w - u) ≤ 2 * topSlot xs i at diff
    omega
  have topLeaf (j : Nat) (hj : n ≤ j) (hj' : j < 2 * n) :
      c j = if j = topSlot xs i then b (2 * topSlot xs i + 1) else a j := by
    have he := replace_leaf (n := n) (i := topSlot xs i) (by omega) hj 0 b
      (b (2 * topSlot xs i + 1))
    simp only [Nat.zero_add] at he
    rw [hc, he, oldTop j hj']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hc]
    apply consistent_replace (i := topSlot xs i) _ (by omega)
    exact consistent_on h.upper (fun j _ hj => oldTop j (by omega))
  · intro j u w y
    have hy := slots y
    have lower : Consistent (2 * topSlot xs j) (w - u) b := by
      by_cases he : topSlot xs j = topSlot xs i
      · obtain ⟨eu, ew⟩ := y.same_interval loc ((y.top_iff loc).mp he)
        rw [he, eu, ew, hb]
        exact consistent_replace (h.lower i l r loc) (by omega) _
      · exact consistent_on (h.lower j u w y) (remote y he)
    exact consistent_on lower (fun z hz _ => oldLower z (by omega))
  · intro j hj
    obtain ⟨u, w, y⟩ := lay.locations j hj
    have hy := slots y
    rw [oldLower _ (by omega), put]
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl, hb, replace_at]
    · rw [ite_eq_right e]
      by_cases ht : topSlot xs j = topSlot xs i
      · obtain ⟨eu, ew⟩ := y.same_interval loc ((y.top_iff loc).mp ht)
        have ne := address_ne lay hj hi e
        change 2 * topSlot xs j + eventSlot xs j ≠
          2 * topSlot xs i + eventSlot xs i at ne
        have hne : eventSlot xs j ≠ eventSlot xs i := by omega
        rw [ht, hb, replace_leaf (n := r - l) (by omega) (by omega),
          ite_eq_right hne, ← ht]
        exact h.leaves j hj
      · rw [remote y ht _ (by omega) (by omega)]
        exact h.leaves j hj
  · intro j hj
    obtain ⟨u, w, y⟩ := lay.locations j hj
    have hy := slots y
    rw [topLeaf _ (by omega) (by omega), oldLower _ (by omega)]
    by_cases ht : topSlot xs j = topSlot xs i
    · rw [ite_eq_left ht, ht]
    · rw [ite_eq_right ht, remote y ht _ (by omega) (by omega)]
      exact h.links j hj
  · intro j hj hj' none
    rw [topLeaf j hj hj', ite_eq_right (none i hi)]
    exact h.gaps j hj hj' none

end Forest

/-! ## Per-row progress and the active heap -/

def count (d : Data) (xs : List Cursor) (i : Nat) := (d.entry xs i).steps.length

def sample (d : Data) (xs : List Cursor) (i j : Nat) :=
  point d.steps ((cursor xs i).next.val + j)

def values (d : Data) (xs : List Cursor) (k : Nat → Nat) : Cells := fun i =>
  if k i = 0 then Risk.free else (sample d xs i (k i - 1)).2

def bump (k : Nat → Nat) (i : Nat) : Nat → Nat := fun j =>
  if j = i then k i + 1 else k j

theorem values_bump (d : Data) (xs : List Cursor) (k : Nat → Nat) (i : Nat) :
    values d xs (bump k i) = put (values d xs k) i (sample d xs i (k i)).2 := by
  funext j
  by_cases he : j = i
  · subst j; simp [values, bump, put]
  · simp only [values, bump, put, ite_eq_right he]

private theorem end_eq (lay : Layout d p xs n) (hf : d.Flat) {i : Nat} (hi : i < n) :
    (cursor xs i).next.val + count d xs i = (cursor xs i).end.val := by
  unfold count Data.entry Data.named
  rw [d.row_length]
  exact ((lay.refers i hi).bounds hf).2.2.1

private theorem sample_eq (lay : Layout d p xs n) {i j : Nat} (hi : i < n)
    (hj : j < count d xs i) : (d.entry xs i).steps[j] = sample d xs i j :=
  (lay.refers i hi).get j hj

private theorem sample_lt (lay : Layout d p xs n) (hf : d.Flat) {i j u : Nat}
    (hi : i < n) (hju : j < u) (hu : u < count d xs i) :
    (sample d xs i j).1 < (sample d xs i u).1 := by
  have he := end_eq lay hf hi
  exact lay.change_times hf hi _ _ (by omega) (by omega) (by omega)

/-- During a batch, processed starts are below `hi` and unread starts are
at least `lo`. At a batch boundary the two bounds coincide. -/
structure Progress (d : Data) (xs : List Cursor) (n lo hi : Nat) (k : Nat → Nat) : Prop where
  bound : ∀ i, i < n → k i ≤ count d xs i
  past : ∀ i, i < n → ∀ j, j < k i → (sample d xs i j).1 < hi
  future : ∀ i, i < n → ∀ j, k i ≤ j → j < count d xs i → lo ≤ (sample d xs i j).1

structure Live (d : Data) (xs : List Cursor) (i j : Nat) (c : Cursor) : Prop where
  bound : j < count d xs i
  record : c.record = (cursor xs i).record
  finish : c.end = (cursor xs i).end
  top : c.catalyst_leaf = (cursor xs i).catalyst_leaf
  leaf : c.event_leaf = (cursor xs i).event_leaf
  index : c.next.val = (cursor xs i).next.val + j
  time : c.key.val = (point d.steps c.next.val).1

namespace Live

variable {i j : Nat} {c : Cursor}

theorem addr (h : Live d xs i j c) : address c = address (cursor xs i) := by
  unfold address; rw [h.top, h.leaf]

theorem key (h : Live d xs i j c) : c.key.val = (sample d xs i j).1 := by
  rw [h.time, h.index]; rfl

theorem bounds (h : Live d xs i j c) (lay : Layout d p xs n) (hf : d.Flat) (hi : i < n) :
    c.next.val < c.end.val ∧ c.end.val ≤ d.steps.val.length ∧
      c.end.val = (cursor xs i).next.val + count d xs i := by
  have he := end_eq lay hf hi
  have hb := ((lay.refers i hi).bounds hf).2.1
  have hj := h.bound
  rw [h.index, h.finish]
  omega

end Live

structure PendingRows (d : Data) (xs : List Cursor) (n : Nat) (k : Nat → Nat)
    (cs : List Cursor) : Prop where
  unique : (cs.map address).Nodup
  sound : ∀ c ∈ cs, ∃ i, i < n ∧ Live d xs i (k i) c
  complete : ∀ i, i < n → k i < count d xs i → ∃ c ∈ cs, Live d xs i (k i) c

def remaining : List Cursor → Nat
  | [] => 0
  | c :: cs => (c.end.val - c.next.val) + remaining cs

def work (h : Slice Cursor) (q : Nat) := remaining (h.val.take q)

private theorem remaining_perm {cs us : List Cursor} (hp : cs.Perm us) :
    remaining cs = remaining us := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [remaining, ih]
  | swap => simp only [remaining]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

namespace PendingRows

variable {k : Nat → Nat} {cs us : List Cursor}

theorem perm (h : PendingRows d xs n k cs) (hp : us.Perm cs) : PendingRows d xs n k us := by
  refine ⟨(hp.map address).nodup_iff.mpr h.unique,
    fun c hc => h.sound c (hp.mem_iff.mp hc), ?_⟩
  intro i hi hj
  obtain ⟨c, hc, hl⟩ := h.complete i hi hj
  exact ⟨c, hp.mem_iff.mpr hc, hl⟩

theorem initial (lay : Layout d p xs n) (hf : d.Flat) :
    PendingRows d xs n (fun _ => 0) (xs.take n) := by
  have live (i : Nat) (hi : i < n) : Live d xs i 0 (cursor xs i) := by
    have hb := (lay.refers i hi).bounds hf
    have he := end_eq lay hf hi
    have hn := hb.1
    exact ⟨by omega, rfl, rfl, rfl, rfl, by omega, lay.first_time hf hi⟩
  refine ⟨?_, ?_, ?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hj' : j < n := by
      rw [List.length_map, List.length_take] at hj; omega
    have hi' : i < n := by omega
    have hib := Nat.lt_of_lt_of_le hi' lay.bound
    have hjb := Nat.lt_of_lt_of_le hj' lay.bound
    simpa only [List.getElem_map, List.getElem_take, cursor_eq hib, cursor_eq hjb]
      using address_ne lay hi' hj' (by omega)
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := (mem_take_iff lay.bound c).mp hc
    exact ⟨i, hi, live i hi⟩
  · intro i hi _
    exact ⟨_, (mem_take_iff lay.bound _).mpr ⟨i, hi, rfl⟩, live i hi⟩

/-- The active prefix contains the next step of every unfinished row.
Strictly increasing row times then bound every later unread step as well. -/
theorem minimum (lay : Layout d p xs n) (hf : d.Flat) {ys : List Cursor} {q : Nat}
    (h : PendingRows d xs n k (ys.take q)) (hb : q ≤ ys.length)
    (heap : CalendarHeap.MinHeap ys q) {i j : Nat} (hi : i < n)
    (hl : k i ≤ j) (hj : j < count d xs i) :
    0 < q ∧ keyAt ys 0 ≤ (sample d xs i j).1 := by
  obtain ⟨c, hc, live⟩ := h.complete i hi (by omega)
  obtain ⟨u, hu, _⟩ := (mem_take_iff hb c).mp hc
  have hm := CalendarHeap.root_min_mem heap hc
  rw [keyAt_eq (show 0 < ys.length by omega), live.key] at hm
  refine ⟨by omega, ?_⟩
  by_cases he : k i = j
  · rw [he] at hm; exact hm
  · exact Nat.le_trans hm (Nat.le_of_lt (sample_lt lay hf hi (by omega) hj))

end PendingRows

/-- The root cursor either advances once or is removed. The permutation
allows the last active cursor to have been swapped into the root. -/
def Taken (d : Data) (xs : List Cursor) (i j : Nat) (rest us : List Cursor) : Prop :=
  (∃ c, Live d xs i (j + 1) c ∧ us.Perm (c :: rest)) ∨
    (j + 1 = count d xs i ∧ us.Perm rest)

private theorem consume {k : Nat → Nat} {c : Cursor} {rest us : List Cursor} {i : Nat}
    (lay : Layout d p xs n) (hf : d.Flat) (hi : i < n)
    (live : Live d xs i (k i) c) (h : PendingRows d xs n k (c :: rest))
    (taken : Taken d xs i (k i) rest us) :
    PendingRows d xs n (bump k i) us ∧ remaining us < remaining (c :: rest) := by
  have hn := List.nodup_cons.mp h.unique
  have other (b : Cursor) (hb : b ∈ rest) : address b ≠ address c := by
    intro e
    exact hn.1 (List.mem_map.mpr ⟨b, hb, e⟩)
  have sound (b : Cursor) (hb : b ∈ rest) :
      ∃ j, j < n ∧ Live d xs j (bump k i j) b := by
    obtain ⟨j, hj, hl⟩ := h.sound b (List.mem_cons_of_mem _ hb)
    have ne : j ≠ i := by
      intro e; subst j
      exact other b hb (hl.addr.trans live.addr.symm)
    exact ⟨j, hj, by simpa only [bump, ite_eq_right ne] using hl⟩
  have complete (j : Nat) (hj : j < n) (ne : j ≠ i)
      (hj' : bump k i j < count d xs j) :
      ∃ b ∈ rest, Live d xs j (bump k i j) b := by
    have e : bump k i j = k j := by simp [bump, ne]
    rw [e] at hj' ⊢
    obtain ⟨b, hb, hl⟩ := h.complete j hj hj'
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (address_ne lay hj hi ne (hl.addr.symm.trans live.addr)).elim
    · exact ⟨b, hb, hl⟩
  have eb := live.bounds lay hf hi
  have ei := live.index
  have step : bump k i i = k i + 1 := by simp [bump]
  rcases taken with ⟨b, hl, hp⟩ | ⟨last, hp⟩
  · have he := hl.addr.trans live.addr.symm
    have q : PendingRows d xs n (bump k i) (b :: rest) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, he]
        exact h.unique
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨i, hi, by rw [step]; exact hl⟩
        · exact sound x hx
      · intro j hj hj'
        by_cases e : j = i
        · subst j; exact ⟨b, by simp, by rw [step]; exact hl⟩
        · obtain ⟨x, hx, hx'⟩ := complete j hj e hj'
          exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩
    refine ⟨q.perm hp, ?_⟩
    have eb' := hl.bounds lay hf hi
    have ei' := hl.index
    rw [remaining_perm hp, remaining, remaining]
    omega
  · have q : PendingRows d xs n (bump k i) rest := by
      refine ⟨hn.2, sound, ?_⟩
      intro j hj hj'
      by_cases e : j = i
      · subst j; rw [step, last] at hj'; omega
      · exact complete j hj e hj'
    refine ⟨q.perm hp, ?_⟩
    rw [remaining_perm hp, remaining]
    omega

namespace Progress

variable {k : Nat → Nat} {t : Nat}

theorem consume (h : Progress d xs n t (t + 1) k) {i : Nat} (hi : i < n)
    (hj : k i < count d xs i) (he : (sample d xs i (k i)).1 = t) :
    Progress d xs n t (t + 1) (bump k i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj'
    by_cases e : j = i
    · subst j; simp [bump]; omega
    · simp only [bump, ite_eq_right e]; exact h.bound j hj'
  · intro j hj' u hu
    by_cases e : j = i
    · subst j
      simp only [bump, ite_true] at hu
      by_cases eq : u = k i
      · rw [eq, he]; omega
      · exact h.past i hi u (by omega)
    · simp only [bump, ite_eq_right e] at hu
      exact h.past j hj' u hu
  · intro j hj' u hu hb
    apply h.future j hj' u _ hb
    unfold bump at hu
    split at hu
    · subst j
      exact Nat.le_trans (Nat.le_succ _) hu
    · exact hu

end Progress

/-- `xs` is the prepared layout, not the current order of the heap. -/
structure Sweep (d : Data) (xs : List Cursor) (n lo hi : Nat)
    (heap : Slice Cursor) (tree : Slice Overlay) (q : Nat) : Prop where
  capacity : 4 * n ≤ tree.val.length
  pending : q ≤ n
  bound : q ≤ heap.val.length
  order : CalendarHeap.MinHeap heap.val q
  rows : ∃ k, Progress d xs n lo hi k ∧ PendingRows d xs n k (heap.val.take q) ∧
    Forest d xs n (view tree) (values d xs k)

namespace Sweep

variable {heap : Slice Cursor} {tree : Slice Overlay} {q lo hi : Nat}

theorem initial (lay : Layout d p heap.val n) (hf : d.Flat)
    (ht : 4 * n ≤ tree.val.length) (free : ∀ j, j < 4 * n → view tree j = Risk.free) :
    Sweep d heap.val n 0 0 heap tree n := by
  refine ⟨ht, Nat.le_refl _, lay.bound, lay.time_heap, fun _ => 0, ?_,
    PendingRows.initial lay hf, ?_⟩
  · refine ⟨fun _ _ => Nat.zero_le _, ?_, fun _ _ _ _ _ => Nat.zero_le _⟩
    intro i _ j hj; omega
  · have he : values d heap.val (fun _ => 0) = fun _ => Risk.free := by
      funext i; simp [values]
    rw [he]
    exact Forest.initial lay free

theorem root_live (h : Sweep d xs n lo hi heap tree q) (hq : 0 < q) :
    ∃ i, i < n ∧ ∃ j, j < count d xs i ∧
      keyAt heap.val 0 = (sample d xs i j).1 ∧ lo ≤ keyAt heap.val 0 := by
  obtain ⟨k, prog, rows, _⟩ := h.rows
  have hm := (mem_take_iff h.bound (cursor heap.val 0)).mpr ⟨0, hq, rfl⟩
  obtain ⟨i, hi', live⟩ := rows.sound _ hm
  refine ⟨i, hi', k i, live.bound, live.key, ?_⟩
  unfold keyAt
  rw [live.key]
  exact prog.future i hi' _ (Nat.le_refl _) live.bound

theorem begin_batch {t : Nat} (h : Sweep d xs n t t heap tree q) :
    Sweep d xs n t (t + 1) heap tree q := by
  obtain ⟨k, prog, rows, trees⟩ := h.rows
  refine ⟨h.capacity, h.pending, h.bound, h.order, k, ?_, rows, trees⟩
  exact ⟨prog.bound, fun i hi' j hj => Nat.lt_succ_of_lt (prog.past i hi' j hj), prog.future⟩

/-- Move the boundary across an interval containing no unread step. -/
theorem retime (h : Sweep d xs n lo hi heap tree q) (lay : Layout d p xs n)
    (hf : d.Flat) {t : Nat} (ht : hi ≤ t) (hm : 0 < q → t ≤ keyAt heap.val 0) :
    Sweep d xs n t t heap tree q := by
  obtain ⟨k, prog, rows, trees⟩ := h.rows
  refine ⟨h.capacity, h.pending, h.bound, h.order, k, ?_, rows, trees⟩
  refine ⟨prog.bound, ?_, ?_⟩
  · intro i hi' j hj
    exact Nat.lt_of_lt_of_le (prog.past i hi' j hj) ht
  · intro i hi' j hl hj
    have m := PendingRows.minimum lay hf rows h.bound h.order hi' hl hj
    exact Nat.le_trans (hm m.1) m.2

end Sweep

/-! ## Initializing the extracted tree slice -/

private theorem get_set {α : Type} (ys : List α) (i : Nat) (x : α)
    (hi : i < ys.length) (j : Nat) :
    (ys.set i x)[j]? = if j = i then some x else ys[j]? := by
  induction ys generalizing i j with
  | nil => simp at hi
  | cons y ys ih => cases i <;> cases j <;> simp_all [List.set]

structure Cleared (tree out : Slice Overlay) (n : Nat) : Prop where
  length_eq : out.val.length = tree.val.length
  free : ∀ j, j < 4 * n → view out j = Risk.free
  suffix : ∀ j, 4 * n ≤ j → out.val[j]? = tree.val[j]?

theorem clear_spec (tree : Slice Overlay) (n : Std.Usize)
    (ht : 4 * n.val ≤ tree.val.length) :
    risk_calendar.publish_pass_loop0 tree n 0#usize ⦃ out => Cleared tree out n.val ⦄ := by
  have hsize := (Slice.len tree).hBounds
  unfold risk_calendar.publish_pass_loop0
  apply loop.spec_decr_nat
    (fun ((_, j) : Slice Overlay × Std.Usize) => 4 * n.val - j.val)
    (fun ((a, j) : Slice Overlay × Std.Usize) =>
      a.val.length = tree.val.length ∧ j.val ≤ 4 * n.val ∧
      (∀ u, u < j.val → a.val[u]? = some Overlay.FREE) ∧
      (∀ u, j.val ≤ u → a.val[u]? = tree.val[u]?))
  · rintro ⟨a, j⟩ ⟨hlen, hj, free, rest⟩
    change a.val.length = tree.val.length at hlen
    change j.val ≤ 4 * n.val at hj
    simp only [risk_calendar.publish_pass_loop0.body]
    step as ⟨stop, hs⟩
    have es : stop.val = 4 * n.val := by scalar_tac
    split
    · next hlt =>
      have hl : j.val < 4 * n.val := by scalar_tac
      have hb : j.val < a.val.length := by omega
      have hw : Slice.update a j Overlay.FREE ⦃ b =>
          b.val = a.val.set j.val Overlay.FREE ⦄ := by
        step; simp_all
      step with hw as ⟨b, eb⟩
      step as ⟨j', hj'⟩
      have ej : j'.val = j.val + 1 := by scalar_tac
      refine ⟨by rw [eb, List.length_set, hlen], by omega, ?_, ?_, by omega⟩
      · intro u hu
        rw [eb, get_set _ _ _ hb]
        split
        · rfl
        · exact free u (by omega)
      · intro u hu
        rw [eb, get_set _ _ _ hb, ite_eq_right (show u ≠ j.val by omega)]
        exact rest u (by omega)
    · next hge =>
      simp only [WP.spec_ok]
      have he : j.val = 4 * n.val := by scalar_tac
      refine ⟨hlen, ?_, fun u hu => rest u (by omega)⟩
      intro u hu
      have hv : a.val[u]? = some Overlay.FREE := free u (by omega)
      simp only [view, hv, Option.map_some, Option.getD_some, Bridge.free_maps]
  · have hz : (0#usize).val = 0 := by scalar_tac
    refine ⟨rfl, by omega, ?_, fun _ _ => rfl⟩
    intro u hu; omega

/-- Entry point immediately after `CalendarInput.prepare_success`. -/
theorem setup_spec (d : Data) (hf : d.Flat) (p : Revision base)
    (heap : Slice Cursor) (tree : Slice Overlay) (n : Std.Usize)
    (lay : Layout d p heap.val n.val) (ht : 4 * n.val ≤ tree.val.length) :
    risk_calendar.publish_pass_loop0 tree n 0#usize ⦃ out =>
      Cleared tree out n.val ∧ Sweep d heap.val n.val 0 0 heap out n.val ⦄ := by
  refine WP.spec_mono (clear_spec tree n ht) ?_
  intro out h
  exact ⟨h, Sweep.initial lay hf (by rw [h.length_eq]; exact ht) h.free⟩

/-! ## Physical root replacement and removal -/

private theorem take_root {ys : List Cursor} {q : Nat}
    (hq : 0 < q) (hb : q ≤ ys.length) :
    ∃ rest, ys.take q = cursor ys 0 :: rest ∧
      ∀ c, (ys.set 0 c).take q = c :: rest := by
  cases ys with
  | nil => simp at hb; omega
  | cons y ys =>
    cases q with
    | zero => omega
    | succ q => exact ⟨ys.take q, rfl, fun _ => rfl⟩

private theorem take_snoc (ys : List Cursor) (j : Nat) (hj : j < ys.length) :
    ys.take (j + 1) = ys.take j ++ [cursor ys j] := by
  rw [cursor_eq hj]
  induction ys generalizing j with
  | nil => simp at hj
  | cons y ys ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hj' : j < ys.length := Nat.lt_of_succ_lt_succ hj
      exact congrArg (List.cons y) (ih j hj')

private theorem last_front (ys : List Cursor) (c : Cursor) :
    (c :: ys).Perm (ys ++ [c]) := by
  induction ys with
  | nil => exact .refl _
  | cons y ys ih => exact (List.Perm.swap _ _ _).trans (.cons y ih)

private theorem removed {ys zs rest : List Cursor} {j : Nat}
    (hs : CalendarHeap.Swapped ys zs 0 j)
    (he : ys.take (j + 1) = cursor ys 0 :: rest) : (zs.take j).Perm rest := by
  have hp := hs.reorders (n := j + 1) (by omega) (by omega)
  have hj : j < zs.length := by
    rw [hp.length_eq]
    obtain ⟨_, h, _⟩ := hs
    exact h
  have hlast : cursor zs j = cursor ys 0 := by
    obtain ⟨h₀, hj', rfl⟩ := hs
    have hb : j < (ys.set 0 ys[j]).length := by simpa using hj'
    rw [cursor_eq h₀]
    simp only [cursor, get_set _ _ _ hb, ite_true, Option.getD_some]
  have hperm := hp.perm (j + 1) (Nat.le_refl _)
  rw [take_snoc zs j hj, hlast, he] at hperm
  exact ((last_front (zs.take j) (cursor ys 0)).trans hperm).cons_inv

private theorem read_cursor (heap : Slice Cursor) (hq : 0 < heap.val.length) :
    Slice.index_usize heap 0#usize ⦃ c => c = cursor heap.val 0 ⦄ := by
  rw [cursor_eq hq]
  step
  simp_all

private theorem read_point (steps : Slice AdjustmentStep) (j : Std.Usize)
    (hj : j.val < steps.val.length) :
    Slice.index_usize steps j ⦃ a => toPoint a = point steps j.val ⦄ := by
  rw [point_eq _ _ hj]
  step
  simp_all

set_option maxHeartbeats 1000000 in
private theorem move_spec (lay : Layout d p xs n) (hf : d.Flat)
    (heap : Slice Cursor) (q j : Std.Usize) (c : Cursor) (rest : List Cursor)
    {i u : Nat} (hi : i < n) (live : Live d xs i u c)
    (hc : c = cursor heap.val 0) (hq : 0 < q.val) (hb : q.val ≤ heap.val.length)
    (hh : CalendarHeap.MinHeap heap.val q.val)
    (he : heap.val.take q.val = c :: rest)
    (hw : ∀ x, (heap.val.set 0 x).take q.val = x :: rest)
    (ej : j.val = c.next.val + 1) :
    (if j < c.end then do
       let a ← Slice.index_usize d.steps j
       let s ← Slice.update heap 0#usize { c with key := a.from, next := j }
       ok (s, q)
     else do
       let q' ← q - 1#usize
       let s ← risk_calendar.heap.swap heap 0#usize q'
       ok (s, q')) ⦃ z =>
      z.1.val.length = heap.val.length ∧ z.2.val ≤ q.val ∧
      CalendarHeap.HeapFrom z.1.val z.2.val 1 ∧
      Taken d xs i u rest (z.1.val.take z.2.val) ⦄ := by
  have bounds := live.bounds lay hf hi
  have ix := live.index
  have hz : (0#usize).val = 0 := by scalar_tac
  split
  · next hlt =>
    have hj : j.val < c.end.val := by scalar_tac
    step with read_point d.steps j (by omega) as ⟨a, ha⟩
    let c' : Cursor := { c with key := a.from, next := j }
    have hwrite : Slice.update heap 0#usize c' ⦃ s => s.val = heap.val.set 0 c' ⦄ := by
      step; simp_all
    step with hwrite as ⟨s, hs⟩
    have hl : Live d xs i (u + 1) c' := by
      refine ⟨by omega, live.record, live.finish, live.top, live.leaf, ?_, ?_⟩
      · change j.val = (cursor xs i).next.val + (u + 1); omega
      · exact congrArg Prod.fst ha
    refine ⟨by rw [hs, List.length_set], Nat.le_refl _, ?_, .inl ⟨c', hl, ?_⟩⟩
    · rw [hs]; exact CalendarHeap.heap_after_root_set hh (by omega) _
    · rw [hs, hw]
  · next hge =>
    have hj : c.end.val ≤ j.val := by scalar_tac
    step as ⟨q', hq'⟩
    have eq : q'.val + 1 = q.val := by scalar_tac
    step with CalendarHeap.swap_spec heap 0#usize q' (by omega) (by omega) as ⟨s, hs⟩
    have sw : CalendarHeap.Swapped heap.val s.val 0 q'.val := by simpa only [hz] using hs
    have hp := sw.reorders (n := q'.val + 1) (by omega) (by omega)
    rw [← eq] at hh he
    rw [hc] at he
    exact ⟨hp.length_eq, by omega, CalendarHeap.heap_after_root_swap hh sw,
      .inr ⟨by omega, removed sw he⟩⟩

/-! ## The extracted simultaneous-change loop -/

private structure Running (d : Data) (xs : List Cursor) (n t : Nat)
    (initial : Slice Cursor) (original : Slice Overlay) (q₀ : Nat)
    (heap : Slice Cursor) (tree : Slice Overlay) (q : Nat) : Prop where
  heap_length : heap.val.length = initial.val.length
  tree_length : tree.val.length = original.val.length
  sweep : Sweep d xs n t (t + 1) heap tree q
  progress : work heap q < work initial q₀ ∨ (heap = initial ∧ q = q₀)

/-- The state after draining one timestamp. The strict decrease is conditional
only on having started at a nonempty heap's minimum. -/
structure Drained (d : Data) (xs : List Cursor) (n t : Nat)
    (initial : Slice Cursor) (original : Slice Overlay) (q₀ : Nat)
    (heap : Slice Cursor) (tree : Slice Overlay) (q : Nat) : Prop where
  heap_length : heap.val.length = initial.val.length
  tree_length : tree.val.length = original.val.length
  sweep : Sweep d xs n (t + 1) (t + 1) heap tree q
  work_le : work heap q ≤ work initial q₀
  decrease : 0 < q₀ → keyAt initial.val 0 = t → work heap q < work initial q₀

private theorem Running.finish {initial heap : Slice Cursor} {original tree : Slice Overlay}
    {t q₀ q : Nat} (h : Running d xs n t initial original q₀ heap tree q)
    (lay : Layout d p xs n) (hf : d.Flat) (stop : 0 < q → keyAt heap.val 0 ≠ t) :
    Drained d xs n t initial original q₀ heap tree q := by
  have hm (hq : 0 < q) : t + 1 ≤ keyAt heap.val 0 := by
    obtain ⟨_, _, _, _, _, hl⟩ := h.sweep.root_live hq
    have := stop hq
    omega
  refine ⟨h.heap_length, h.tree_length, h.sweep.retime lay hf (Nat.le_refl _) hm, ?_, ?_⟩
  · rcases h.progress with hd | ⟨rfl, rfl⟩
    · exact Nat.le_of_lt hd
    · exact Nat.le_refl _
  · intro hp he
    rcases h.progress with hd | ⟨rfl, rfl⟩
    · exact hd
    · exact (stop hp he).elim

private theorem Running.work_le {initial heap : Slice Cursor} {original tree : Slice Overlay}
    {t q₀ q : Nat} (h : Running d xs n t initial original q₀ heap tree q) :
    work heap q ≤ work initial q₀ := by
  rcases h.progress with hd | ⟨rfl, rfl⟩
  · exact Nat.le_of_lt hd
  · exact Nat.le_refl _

set_option maxHeartbeats 1000000 in
/-- The two actual `update_tree` calls install the new event value and then
its catalyst root. This is also the intermediate-state specification for a
single change within a batch. -/
theorem update_pair_spec (lay : Layout d p xs n) (tree : Slice Overlay)
    {v : Cells} (trees : Forest d xs n (view tree) v) (ht : 4 * n ≤ tree.val.length)
    {i : Nat} (hi : i < n) (c : Cursor)
    (ct : c.catalyst_leaf.val = topSlot xs i) (ce : c.event_leaf.val = eventSlot xs i)
    (off : Std.Usize) (eo : off.val = 2 * c.catalyst_leaf.val) (o : Overlay) :
    (do
      let (cluster, tree₁) ← risk_calendar.update_tree tree off c.event_leaf o
      let (_, tree₂) ← risk_calendar.update_tree tree₁ 0#usize c.catalyst_leaf cluster
      ok tree₂) ⦃ out =>
      out.val.length = tree.val.length ∧
      Forest d xs n (view out) (put v i (Bridge.toOverlay o)) ∧
      view out (2 * topSlot xs i + 1) =
        groupValue d xs n (put v i (Bridge.toOverlay o)) (d.entry xs i).catalyst ∧
      withBase base (root n (view out)) = modelValue d p xs n (put v i (Bridge.toOverlay o)) ⦄ := by
  obtain ⟨l, r, loc⟩ := lay.locations i hi
  have hs := slots loc
  have hz : (0#usize).val = 0 := by scalar_tac
  have bound₁ : off.val + 2 * (c.event_leaf.val / 2) + 1 < tree.val.length := by omega
  refine WP.spec_bind (update_tree_spec tree off c.event_leaf o bound₁) ?_
  rintro ⟨cluster, tree₁⟩ ⟨hl, hv, hr⟩
  change tree₁.val.length = tree.val.length at hl
  change view tree₁ = CalendarTree.replace off.val c.event_leaf.val (view tree)
    (Bridge.toOverlay o) at hv
  change Bridge.toOverlay cluster = view tree₁ (off.val + 1) at hr
  have bound₂ : (0#usize).val + 2 * (c.catalyst_leaf.val / 2) + 1 < tree₁.val.length := by omega
  refine WP.spec_bind (update_tree_spec tree₁ 0#usize c.catalyst_leaf cluster bound₂) ?_
  rintro ⟨_, tree₂⟩ ⟨hl', hv', _⟩
  change tree₂.val.length = tree₁.val.length at hl'
  change view tree₂ = CalendarTree.replace (0#usize).val c.catalyst_leaf.val (view tree₁)
    (Bridge.toOverlay cluster) at hv'
  rw [eo, ct, ce] at hv
  rw [hr, eo, ct, hz] at hv'
  have h := trees.update lay loc (Bridge.toOverlay o) hv hv'
  apply (WP.spec_ok _).mpr
  exact ⟨hl'.trans hl, h, h.cluster_root lay hi, h.top_root lay⟩

set_option maxHeartbeats 1000000 in
/-- This loop terminates by the sum of unread steps, not by the number of
active cursors: advancing a nonfinal step leaves that number unchanged. -/
theorem apply_at_loop_spec (d : Data) (hf : d.Flat) (p : Revision base)
    (xs : List Cursor) (n : Nat) (lay : Layout d p xs n)
    (initial : Slice Cursor) (original : Slice Overlay) (pending : Std.Usize) (now : Millis)
    (start : Sweep d xs n now.val now.val initial original pending.val) :
    risk_calendar.apply_at_loop d.steps initial original pending now ⦃ r =>
      Drained d xs n now.val initial original pending.val r.2.1 r.2.2 r.1.val ⦄ := by
  unfold risk_calendar.apply_at_loop
  apply loop.spec_decr_nat
    (fun ((h, _, q, _) : Slice Cursor × Slice Overlay × Std.Usize × Millis) => work h q.val)
    (fun ((h, a, q, t) : Slice Cursor × Slice Overlay × Std.Usize × Millis) =>
      t = now ∧ Running d xs n now.val initial original pending.val h a q.val)
  · rintro ⟨heap, tree, q, t⟩ ⟨et, inv⟩
    change t = now at et
    subst t
    change Running d xs n now.val initial original pending.val heap tree q.val at inv
    have sw := inv.sweep
    have hb := sw.bound
    have ht := sw.capacity
    have hsize := (Slice.len tree).hBounds
    simp only [risk_calendar.apply_at_loop.body]
    split
    · next hpos =>
      have hq : 0 < q.val := by scalar_tac
      step with read_cursor heap (by omega) as ⟨c, hc⟩
      split
      · next hne =>
        simp only [WP.spec_ok]
        have ne : c.key.val ≠ now.val := by simpa [UScalar.eq_equiv] using hne
        apply inv.finish lay hf
        intro _
        unfold keyAt
        rw [← hc]; exact ne
      · next he =>
        have time : c.key.val = now.val := by simpa [UScalar.eq_equiv] using he
        obtain ⟨k, prog, rows, trees⟩ := sw.rows
        obtain ⟨rest, eq, set⟩ := take_root hq hb
        rw [← hc] at eq
        rw [eq] at rows
        obtain ⟨i, hi, live⟩ := rows.sound c (by simp)
        have bounds := live.bounds lay hf hi
        have sampleTime := live.key.symm.trans time
        have prog' := prog.consume hi live.bound sampleTime
        obtain ⟨l, r, loc⟩ := lay.locations i hi
        have hs := slots loc
        have ct : c.catalyst_leaf.val = topSlot xs i := congrArg UScalar.val live.top
        have ce : c.event_leaf.val = eventSlot xs i := congrArg UScalar.val live.leaf
        step with read_point d.steps c.next (by omega) as ⟨a, ha⟩
        step with adjustment_maps a as ⟨o, ho⟩
        have ev : Bridge.toOverlay o = (sample d xs i (k i)).2 := by
          rw [ho, ha, live.index]; rfl
        step as ⟨off, hoff⟩
        have eo : off.val = 2 * c.catalyst_leaf.val := by scalar_tac
        have bound₁ : off.val + 2 * (c.event_leaf.val / 2) + 1 < tree.val.length := by omega
        refine WP.spec_bind (update_tree_spec tree off c.event_leaf o bound₁) ?_
        rintro ⟨cluster, tree₁⟩ ⟨hl, hv, hr⟩
        change tree₁.val.length = tree.val.length at hl
        change view tree₁ = CalendarTree.replace off.val c.event_leaf.val (view tree)
          (Bridge.toOverlay o) at hv
        change Bridge.toOverlay cluster = view tree₁ (off.val + 1) at hr
        have hz : (0#usize).val = 0 := by scalar_tac
        have bound₂ : (0#usize).val + 2 * (c.catalyst_leaf.val / 2) + 1 < tree₁.val.length := by omega
        refine WP.spec_bind (update_tree_spec tree₁ 0#usize c.catalyst_leaf cluster bound₂) ?_
        rintro ⟨_, tree₂⟩ ⟨hl', hv', _⟩
        change tree₂.val.length = tree₁.val.length at hl'
        change view tree₂ = CalendarTree.replace (0#usize).val c.catalyst_leaf.val (view tree₁)
          (Bridge.toOverlay cluster) at hv'
        rw [eo, ct, ce, ev] at hv
        rw [hr, eo, ct, hz] at hv'
        have trees' : Forest d xs n (view tree₂) (values d xs (bump k i)) := by
          rw [values_bump]
          exact trees.update lay loc _ hv hv'
        have hsteps := (Slice.len d.steps).hBounds
        step as ⟨j, hj⟩
        have ej : j.val = c.next.val + 1 := by scalar_tac
        refine WP.spec_bind (move_spec lay hf heap q j c rest hi live hc hq hb sw.order eq set ej) ?_
        rintro ⟨heap₁, q'⟩ ⟨hlen, hq', heapFrom, taken⟩
        change heap₁.val.length = heap.val.length at hlen
        change q'.val ≤ q.val at hq'
        change CalendarHeap.HeapFrom heap₁.val q'.val 1 at heapFrom
        change Taken d xs i (k i) rest (heap₁.val.take q'.val) at taken
        obtain ⟨rows', decrease⟩ := consume lay hf hi live rows taken
        step with CalendarHeap.sift_root_spec heap₁ q' (by omega) heapFrom as ⟨heap₂, hp, hh⟩
        have perm := hp.perm q'.val (Nat.le_refl _)
        have hl₂ := hp.length_eq
        have hd : work heap₂ q'.val < work heap q.val := by
          unfold work
          rw [remaining_perm perm, eq]
          exact decrease
        have next : Sweep d xs n now.val (now.val + 1) heap₂ tree₂ q'.val := by
          refine ⟨by omega, Nat.le_trans hq' sw.pending, by omega, hh, bump k i,
            prog', rows'.perm perm, trees'⟩
        have run : Running d xs n now.val initial original pending.val heap₂ tree₂ q'.val :=
          ⟨hl₂.trans (hlen.trans inv.heap_length), hl'.trans (hl.trans inv.tree_length),
            next, .inl (Nat.lt_of_lt_of_le hd inv.work_le)⟩
        exact ⟨run, hd⟩
    · next hzero =>
      simp only [WP.spec_ok]
      have hq : q.val = 0 := by scalar_tac
      exact inv.finish lay hf (fun hp => by omega)
  · exact ⟨rfl, rfl, rfl, start.begin_batch, .inr ⟨rfl, rfl⟩⟩

/-! ## Relating a drained batch to the model schedule -/

private theorem read_index (ys : RiskCalendar.Events.Schedule) (a : Risk.Overlay) (t j : Nat)
    (hj : j < ys.length)
    (cut : ∀ u (hu : u < ys.length), (ys[u].1 ≤ t ↔ u ≤ j)) :
    RiskCalendar.Events.readFrom t a ys = ys[j].2 := by
  induction ys generalizing a j with
  | nil => simp at hj
  | cons x ys ih =>
    have hx : x.1 ≤ t := (cut 0 (by simp)).mpr (Nat.zero_le _)
    rw [RiskCalendar.Events.readFrom, ite_eq_left hx]
    cases j with
    | zero =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        have hn : ¬ y.1 ≤ t := by
          intro h
          have := (cut 1 (by simp)).mp h
          omega
        simp only [RiskCalendar.Events.readFrom, ite_eq_right hn, List.getElem_cons_zero]
    | succ j =>
      have hj' : j < ys.length := Nat.lt_of_succ_lt_succ hj
      refine ih x.2 j hj' ?_
      intro u hu
      exact (cut (u + 1) (Nat.succ_lt_succ hu)).trans (by omega)

/-- After a batch the leaf is the model's value at that instant, even if
its cursor left the heap on the last iteration. -/
theorem Progress.value {k : Nat → Nat} {t : Nat}
    (h : Progress d xs n (t + 1) (t + 1) k) (lay : Layout d p xs n)
    (hf : d.Flat) {i : Nat} (hi : i < n) :
    values d xs k i = (d.entry xs i).traj t := by
  have hb := h.bound i hi
  have he := end_eq lay hf hi
  have bounds := (lay.refers i hi).bounds hf
  have nz : k i ≠ 0 := by
    intro e
    have f := h.future i hi 0 (by omega) (by have := bounds.1; omega)
    have hz : (sample d xs i 0).1 = 0 := by
      unfold sample; rw [Nat.add_zero]; exact bounds.2.2.2.1
    omega
  have hj : k i - 1 < count d xs i := by omega
  have cut (u : Nat) (hu : u < (d.entry xs i).steps.length) :
      (d.entry xs i).steps[u].1 ≤ t ↔ u ≤ k i - 1 := by
    have hu' : u < count d xs i := hu
    have hs : (d.entry xs i).steps[u]'hu = sample d xs i u := sample_eq lay hi hu'
    rw [hs]
    by_cases e : u < k i
    · have := h.past i hi u e; omega
    · have := h.future i hi u (by omega) hu'; omega
  have er := read_index (d.entry xs i).steps Risk.free t (k i - 1) hj cut
  rw [sample_eq lay hi hj] at er
  rw [values, ite_eq_right nz]
  exact er.symm

theorem group_at (lay : Layout d p xs n) {v : Cells} {t : Nat}
    (hv : ∀ i, i < n → v i = (d.entry xs i).traj t) (k : Nat) :
    groupValue d xs n v k = p.charge t k := by
  unfold groupValue RiskCalendar.Events.Input.charge Risk.Traj.joinAll
  apply join_same
  intro o
  rw [group_mem, List.mem_map]
  constructor
  · rintro ⟨i, hi, hk, rfl⟩
    have hm := (lay.events _).mpr ⟨i, hi, rfl⟩
    exact ⟨(d.entry xs i).traj,
      (p.mem_cluster _ _).mpr ⟨_, hm, hk, rfl⟩, (hv i hi).symm⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨e, he, hk, rfl⟩ := (p.mem_cluster k f).mp hf
    obtain ⟨i, hi, rfl⟩ := (lay.events e).mp he
    exact ⟨i, hi, hk, hv i hi⟩

theorem model_at (lay : Layout d p xs n) {v : Cells} {t : Nat}
    (hv : ∀ i, i < n → v i = (d.entry xs i).traj t) :
    modelValue d p xs n v = p.aggregate t := by
  have he : groupValue d xs n v = p.charge t := funext (group_at lay hv)
  rw [modelValue, he, p.aggregate_fold]
  rfl

theorem cut_iff (lay : Layout d p xs n) (t : Nat) :
    t ∈ p.cuts ↔ t = 0 ∨ ∃ i, i < n ∧ ∃ j, j < count d xs i ∧
      (sample d xs i j).1 = t := by
  rw [p.mem_cuts]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨e, he, ht⟩
    obtain ⟨i, hi, rfl⟩ := (lay.events e).mp he
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp ht
    obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hx
    refine ⟨i, hi, j, hj, ?_⟩
    rw [← sample_eq lay hi hj, ej]
    exact ex
  · rintro ⟨i, hi, j, hj, ht⟩
    refine ⟨_, (lay.events _).mpr ⟨i, hi, rfl⟩, ?_⟩
    exact List.mem_map.mpr ⟨sample d xs i j,
      List.mem_iff_getElem.mpr ⟨j, hj, sample_eq lay hi hj⟩, ht⟩

/-- The next key is the least strictly later common cut, including starts
that leave the aggregate unchanged. -/
structure NextCut (p : Revision base) (t u : Nat) : Prop where
  later : t < u
  member : u ∈ p.cuts
  least : ∀ w ∈ p.cuts, t < w → u ≤ w

namespace Sweep

variable {heap : Slice Cursor} {tree : Slice Overlay} {q t : Nat}

theorem resolved (h : Sweep d xs n (t + 1) (t + 1) heap tree q)
    (lay : Layout d p xs n) (hf : d.Flat) :
    (∀ i, i < n → view tree (address (cursor xs i)) = (d.entry xs i).traj t) ∧
    (∀ i, i < n → view tree (2 * topSlot xs i + 1) =
      p.charge t (d.entry xs i).catalyst) ∧
    withBase base (root n (view tree)) = p.aggregate t := by
  obtain ⟨k, prog, _, trees⟩ := h.rows
  have hv (i : Nat) (hi : i < n) := prog.value lay hf hi
  refine ⟨?_, ?_, (trees.top_root lay).trans (model_at lay hv)⟩
  · intro i hi; exact (trees.leaves i hi).trans (hv i hi)
  · intro i hi; exact (trees.cluster_root lay hi).trans (group_at lay hv _)

theorem later_cut (h : Sweep d xs n (t + 1) (t + 1) heap tree q)
    (lay : Layout d p xs n) (hf : d.Flat) {u : Nat} (hu : u ∈ p.cuts) (hlt : t < u) :
    0 < q ∧ keyAt heap.val 0 ≤ u := by
  rcases (cut_iff lay u).mp hu with rfl | ⟨i, hi, j, hj, he⟩
  · omega
  obtain ⟨k, prog, rows, _⟩ := h.rows
  have hl : k i ≤ j := by
    by_cases e : j < k i
    · have := prog.past i hi j e; omega
    · omega
  rw [← he]
  exact PendingRows.minimum lay hf rows h.bound h.order hi hl hj

theorem next_cut (h : Sweep d xs n (t + 1) (t + 1) heap tree q)
    (lay : Layout d p xs n) (hf : d.Flat) (hq : 0 < q) :
    NextCut p t (keyAt heap.val 0) ∧
    Sweep d xs n (keyAt heap.val 0) (keyAt heap.val 0) heap tree q := by
  obtain ⟨i, hi, j, hj, he, hl⟩ := h.root_live hq
  refine ⟨⟨hl, (cut_iff lay _).mpr (.inr ⟨i, hi, j, hj, he.symm⟩), ?_⟩,
    h.retime lay hf hl (fun _ => Nat.le_refl _)⟩
  intro u hu hlt
  exact (h.later_cut lay hf hu hlt).2

theorem last_cut (h : Sweep d xs n (t + 1) (t + 1) heap tree q)
    (lay : Layout d p xs n) (hf : d.Flat) (hq : q = 0) :
    ∀ u ∈ p.cuts, u ≤ t := by
  intro u hu
  by_cases e : t < u
  · have := (h.later_cut lay hf hu e).1; omega
  · omega

theorem exhausted (h : Sweep d xs n (t + 1) (t + 1) heap tree q)
    (hq : q = 0) :
    ∃ k, (∀ i, i < n → k i = count d xs i) ∧
      Forest d xs n (view tree) (values d xs k) := by
  obtain ⟨k, prog, rows, trees⟩ := h.rows
  refine ⟨k, ?_, trees⟩
  intro i hi
  have hb := prog.bound i hi
  by_cases hl : k i < count d xs i
  · obtain ⟨c, hc, _⟩ := rows.complete i hi hl
    rw [hq, List.take_zero] at hc
    cases hc
  · omega

end Sweep

abbrev AppliedResult := Std.Usize × Slice Cursor × Slice Overlay

/-- Public contract for the outer loop. Its progress measure is `work`;
the initial empty-calendar iteration is permitted and has no successor. -/
structure Applied (d : Data) (p : Revision base) (xs : List Cursor) (n t : Nat)
    (heap : Slice Cursor) (tree : Slice Overlay) (q : Nat) (r : AppliedResult) : Prop where
  drained : Drained d xs n t heap tree q r.2.1 r.2.2 r.1.val
  leaves : ∀ i, i < n → view r.2.2 (address (cursor xs i)) = (d.entry xs i).traj t
  clusters : ∀ i, i < n → view r.2.2 (2 * topSlot xs i + 1) =
    p.charge t (d.entry xs i).catalyst
  aggregate : withBase base (root n (view r.2.2)) = p.aggregate t
  done : r.1.val = 0 → ∀ u ∈ p.cuts, u ≤ t
  next : 0 < r.1.val → NextCut p t (keyAt r.2.1.val 0) ∧
    Sweep d xs n (keyAt r.2.1.val 0) (keyAt r.2.1.val 0) r.2.1 r.2.2 r.1.val

theorem apply_at_spec (d : Data) (hf : d.Flat) (p : Revision base)
    (xs : List Cursor) (n : Nat) (lay : Layout d p xs n)
    (heap : Slice Cursor) (tree : Slice Overlay) (pending : Std.Usize) (now : Millis)
    (start : Sweep d xs n now.val now.val heap tree pending.val) :
    risk_calendar.apply_at d.steps heap tree pending now ⦃ r =>
      Applied d p xs n now.val heap tree pending.val r ⦄ := by
  unfold risk_calendar.apply_at
  refine WP.spec_mono (apply_at_loop_spec d hf p xs n lay heap tree pending now start) ?_
  intro r hr
  obtain ⟨leaves, clusters, aggregate⟩ := hr.sweep.resolved lay hf
  exact ⟨hr, leaves, clusters, aggregate, hr.sweep.last_cut lay hf,
    hr.sweep.next_cut lay hf⟩

/-- The first key agrees with the outer loop's initial zero timestamp. -/
theorem initial_key (lay : Layout d p xs n) (hn : 0 < n) : keyAt xs 0 = 0 :=
  lay.zero 0 hn

/-- The exact conditional root read used by `publish_pass_loop1.body`.
The empty calendar does not read a tree cell. -/
theorem read_root_spec (tree : Slice Overlay) (n : Std.Usize)
    (ht : 4 * n.val ≤ tree.val.length) :
    (if n = 0#usize then ok Overlay.FREE else Slice.index_usize tree 1#usize)
      ⦃ o => Bridge.toOverlay o = root n.val (view tree) ⦄ := by
  have hz : n = 0#usize ↔ n.val = 0 := by simp [UScalar.eq_equiv]
  split
  · next he =>
    simp only [WP.spec_ok, root, ite_eq_left (hz.mp he), Bridge.free_maps]
  · next he =>
    have hn := mt hz.mpr he
    have hb : 1 < tree.val.length := by omega
    rw [root, ite_eq_right hn, view_get tree 1 hb]
    step
    simp_all

/-- The extracted base-floor addition converts the root's excess distance
to the absolute floor without changing any cap. -/
theorem add_base_spec (b : CentiBp) (o : Overlay) :
    risk_calendar.add_excess (.Finite b) o.distance ⦃ x =>
      Bridge.toOverlay { o with distance := x } = withBase b.val (Bridge.toOverlay o) ⦄ := by
  refine WP.spec_mono (add_excess_spec (.Finite b) o.distance) ?_
  intro x hx
  change { Bridge.toOverlay o with dist := Bridge.toBound x } = _
  rw [hx]
  unfold withBase RiskCalendar.Events.stack seed
  let floor := RiskCalendar.Events.add U64.max (.fin b.val) (Bridge.toOverlay o).dist
  change { Bridge.toOverlay o with dist := floor } =
    { Risk.join Risk.free (Bridge.toOverlay o) with dist := floor }
  rw [Risk.free_join]

/-- Sampling after `apply_at` gives the model aggregate, before any decision
about compression, output capacity, or writing the segment. -/
theorem Applied.sample_spec {b : CentiBp} {p : Revision b.val} {n : Std.Usize}
    {t q : Nat} {heap : Slice Cursor} {tree : Slice Overlay} {r : AppliedResult}
    (h : Applied d p xs n.val t heap tree q r) :
    (do
      let o ← if n = 0#usize then ok Overlay.FREE else Slice.index_usize r.2.2 1#usize
      let x ← risk_calendar.add_excess (.Finite b) o.distance
      ok { o with distance := x }) ⦃ o => Bridge.toOverlay o = p.aggregate t ⦄ := by
  refine WP.spec_bind (read_root_spec r.2.2 n h.drained.sweep.capacity) ?_
  intro o ho
  refine WP.spec_bind (add_base_spec b o) ?_
  intro x hx
  apply (WP.spec_ok _).mpr
  rw [hx, ho, h.aggregate]

end CalendarSweep
