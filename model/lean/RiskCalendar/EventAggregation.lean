import Risk.Sources

open Risk

namespace RiskCalendar.Events

/-! Definitions E1–E3 of `docs/event-risk-trajectories.typ`. The generic lemmas below operate on
trajectories whose distance field is an increase above base. `Input` validates occurrence
records and constructs the groups and published schedule used by E1–E3. -/

abbrev Groups := List (List Traj)

def latest (cuts : List Nat) (t : Nat) : Nat :=
  (cuts.filter (· ≤ t)).foldr max 0

private theorem latest_bounds (cuts : List Nat) (t : Nat) :
    latest cuts t ≤ t ∧ ∀ b ∈ cuts, b ≤ t → b ≤ latest cuts t := by
  induction cuts with
  | nil => simp [latest]
  | cons a xs ih =>
    by_cases h : a ≤ t
    · have eq : latest (a :: xs) t = max a (latest xs t) := by simp [latest, h]
      rw [eq]
      refine ⟨by omega, ?_⟩
      intro b hb ht
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · have := ih.2 b hb ht; omega
    · have eq : latest (a :: xs) t = latest xs t := by simp [latest, h]
      rw [eq]
      refine ⟨ih.1, ?_⟩
      intro b hb ht
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · exact ih.2 b hb ht

/-- E1. A function that changes only at cuts equals its value at the last cut.
Extra cuts and repeated timestamps make no difference. -/
theorem slicing {α : Type} (f : Nat → α) (cuts : List Nat)
    (covers : ∀ n, f (n + 1) ≠ f n → n + 1 ∈ cuts) (t : Nat) : f (latest cuts t) = f t := by
  obtain ⟨ht, hb⟩ := latest_bounds cuts t
  suffices ∀ n, n ≤ t → latest cuts t ≤ n → f (latest cuts t) = f n from
    this t (Nat.le_refl _) ht
  intro n
  induction n with
  | zero => intro _ h; rw [show latest cuts t = 0 by omega]
  | succ n ih =>
    intro hn h
    by_cases eq : latest cuts t = n + 1
    · rw [eq]
    have same : f (n + 1) = f n := by
      apply Classical.byContradiction
      intro ne
      have := hb _ (covers n ne) hn
      omega
    exact (ih (by omega) (by omega)).trans same.symm

/-- Finite increases saturate at `limit`. Infinity still blocks every finite quote. -/
def add (limit : Nat) : Bound → Bound → Bound
  | .fin x, .fin y => .fin (min limit (x + y))
  | _, _ => .inf

def representable (limit : Nat) : Bound → Prop
  | .fin n => n ≤ limit
  | .inf => True

theorem add_assoc (limit : Nat) (a b c : Bound) :
    add limit (add limit a b) c = add limit a (add limit b c) := by
  cases a <;> cases b <;> cases c <;> simp [add] <;> omega

theorem add_comm (limit : Nat) (a b : Bound) : add limit a b = add limit b a := by
  cases a <;> cases b <;> simp [add, Nat.add_comm]

theorem add_zero {limit : Nat} {a : Bound} (h : representable limit a) :
    add limit a (.fin 0) = a := by
  cases a <;> simp [representable, add] at * <;> omega

theorem add_mono (limit : Nat) {a b : Bound} (h : a.le b) (c : Bound) :
    (add limit a c).le (add limit b c) := by
  cases a <;> cases b <;> cases c <;> simp [Bound.le, add] at * <;> omega

def stack (limit : Nat) (a b : Overlay) : Overlay :=
  { join a b with dist := add limit a.dist b.dist }

theorem stack_assoc (limit : Nat) (a b c : Overlay) :
    stack limit (stack limit a b) c = stack limit a (stack limit b c) := by
  simp [stack, join, Bound.lower_assoc, add_assoc]

theorem stack_comm (limit : Nat) (a b : Overlay) : stack limit a b = stack limit b a := by
  simp [stack, join_comm a b, add_comm limit a.dist b.dist]

theorem stack_free {limit : Nat} {a : Overlay} (h : representable limit a.dist) :
    stack limit a free = a := by
  have hz : add limit a.dist free.dist = a.dist := add_zero h
  simp [stack, join_comm a free, free_join, hz]

/-- The caps take their minimum across all groups. Each group's largest increase
contributes once to the floor, even if several groups have equal values. -/
def calendar (limit base : Nat) (groups : Groups) : Traj := fun t =>
  (groups.map (fun g => Traj.joinAll g t)).foldl (stack limit) { free with dist := .fin base }

def solo (limit base : Nat) (e : Traj) : Traj := fun t =>
  stack limit { free with dist := .fin base } (e t)

theorem calendar_singleton (limit base : Nat) (e : Traj) :
    calendar limit base [[e]] = solo limit base e := by
  funext t
  simp [calendar, solo, Traj.joinAll, joinAll, join_comm (e t) free, free_join]

theorem stack_closed (limit : Nat) (a b : Overlay) :
    representable limit (stack limit a b).dist := by
  change representable limit (add limit a.dist b.dist)
  cases a.dist <;> cases b.dist <;> simp [add, representable] <;> omega

theorem stack_mono_left (limit : Nat) {a b : Overlay} (h : le a b) (c : Overlay) :
    le (stack limit a c) (stack limit b c) := by
  have hc := (le_iff _ _).mp (join_mono h c)
  exact (le_iff _ _).mpr ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
    add_mono limit ((le_iff _ _).mp h).2.2.2.2 c.dist⟩

theorem stack_mono (limit : Nat) {a b x y : Overlay} (hab : le a b) (hxy : le x y) :
    le (stack limit a x) (stack limit b y) := by
  refine le_trans (stack_mono_left limit hab x) ?_
  rw [stack_comm limit b x, stack_comm limit b y]
  exact stack_mono_left limit hxy b

private theorem fold_tightens (limit : Nat) (xs : List Overlay) (a : Overlay)
    (h : representable limit a.dist) : le a (xs.foldl (stack limit) a) := by
  induction xs generalizing a with
  | nil => exact le_refl _
  | cons b xs ih =>
    have hstep : le a (stack limit a b) := by
      have hc := (le_iff _ _).mp (le_join_left a b)
      refine (le_iff _ _).mpr ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, ?_⟩
      change a.dist.le (add limit a.dist b.dist)
      cases ha : a.dist <;> cases b.dist <;> simp [ha, representable, add, Bound.le] at * <;> omega
    apply le_trans hstep
    exact ih _ (stack_closed limit a b)

/-! ## Step lists and common cuts -/

abbrev Schedule := List (Nat × Overlay)

def starts (xs : Schedule) : List Nat := xs.map Prod.fst

/-- Zero is present and starts are strictly increasing. -/
def Grid (ts : List Nat) : Prop := 0 ∈ ts ∧ ts.Pairwise (· < ·)

theorem Grid.first {ts : List Nat} (h : Grid ts) : ∃ tail, ts = 0 :: tail := by
  cases ts with
  | nil => cases h.1
  | cons u us =>
    rcases List.mem_cons.mp h.1 with he | hm
    · exact ⟨us, by rw [← he]⟩
    · exact (Nat.not_lt_zero u ((List.pairwise_cons.mp h.2).1 0 hm)).elim

def readFrom (t : Nat) (a : Overlay) : Schedule → Overlay
  | [] => a
  | p :: ps => if p.1 ≤ t then readFrom t p.2 ps else a

def eval (xs : Schedule) : Traj := fun t => readFrom t free xs

private theorem read_future (a : Overlay) {t : Nat} {xs : Schedule}
    (h : ∀ u ∈ starts xs, t < u) : readFrom t a xs = a := by
  cases xs with
  | nil => rfl
  | cons p ps =>
    have hp := h p.1 (List.mem_cons.mpr (.inl rfl))
    rw [readFrom, ite_eq_right (Nat.not_le_of_lt hp)]

/-- A step applies at its start and up to, but not including, the next start. -/
theorem eval_step {xs ys : Schedule} {u t : Nat} {b : Overlay}
    (hs : (starts (xs ++ (u, b) :: ys)).Pairwise (· < ·))
    (hu : u ≤ t) (hy : ∀ v ∈ starts ys, t < v) : eval (xs ++ (u, b) :: ys) t = b := by
  suffices ∀ a, readFrom t a (xs ++ (u, b) :: ys) = b from this free
  induction xs with
  | nil =>
    intro a
    rw [List.nil_append, readFrom, ite_eq_left hu]
    exact read_future b hy
  | cons p ps ih =>
    intro a
    change (p.1 :: starts (ps ++ (u, b) :: ys)).Pairwise (· < ·) at hs
    obtain ⟨hp, hr⟩ := List.pairwise_cons.mp hs
    have hpu := hp u (by simp [starts])
    rw [List.cons_append, readFrom, ite_eq_left (Nat.le_trans (Nat.le_of_lt hpu) hu)]
    exact ih hr p.2

/-- There is no implicit reset after the last start. -/
theorem eval_tail {xs : Schedule} {u t : Nat} {b : Overlay}
    (hs : (starts (xs ++ [(u, b)])).Pairwise (· < ·)) (hu : u ≤ t) :
    eval (xs ++ [(u, b)]) t = b :=
  eval_step hs hu (by simp [starts])

theorem eval_no_start (xs : Schedule) (n : Nat) (h : n + 1 ∉ starts xs) :
    eval xs (n + 1) = eval xs n := by
  suffices ∀ a, readFrom (n + 1) a xs = readFrom n a xs from this free
  induction xs with
  | nil => intro a; rfl
  | cons p ps ih =>
    intro a
    have hn : n + 1 ≠ p.1 := fun he => h (List.mem_cons.mpr (.inl he))
    have hr : n + 1 ∉ starts ps := fun hm => h (List.mem_cons_of_mem _ hm)
    have he : (p.1 ≤ n + 1) = (p.1 ≤ n) := propext (by omega)
    simp only [readFrom, he, ih hr]

private def insertTime (t : Nat) : List Nat → List Nat
  | [] => [t]
  | u :: us => if t < u then t :: u :: us else if t = u then u :: us else u :: insertTime t us

private theorem mem_insertTime (v t : Nat) (ts : List Nat) :
    v ∈ insertTime t ts ↔ v = t ∨ v ∈ ts := by
  induction ts with
  | nil => simp [insertTime]
  | cons u us ih =>
    by_cases h : t < u
    · rw [insertTime, ite_eq_left h, List.mem_cons]
    by_cases he : t = u
    · subst t
      rw [insertTime, ite_eq_right h, ite_eq_left rfl]
      exact ⟨Or.inr, fun hm => hm.elim (fun hv => List.mem_cons.mpr (.inl hv)) id⟩
    rw [insertTime, ite_eq_right h, ite_eq_right he]
    simp only [List.mem_cons, ih]
    exact or_left_comm

private theorem insertTime_sorted (t : Nat) {ts : List Nat} (hs : ts.Pairwise (· < ·)) :
    (insertTime t ts).Pairwise (· < ·) := by
  induction ts with
  | nil => simp [insertTime]
  | cons u us ih =>
    obtain ⟨hu, hr⟩ := List.pairwise_cons.mp hs
    by_cases h : t < u
    · rw [insertTime, ite_eq_left h]
      refine List.pairwise_cons.mpr ⟨?_, hs⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h
      · exact Nat.lt_trans h (hu v hv)
    by_cases he : t = u
    · rw [insertTime, ite_eq_right h, ite_eq_left he]; exact hs
    rw [insertTime, ite_eq_right h, ite_eq_right he]
    refine List.pairwise_cons.mpr ⟨?_, ih hr⟩
    intro v hv
    rcases (mem_insertTime v t us).mp hv with rfl | hv
    · omega
    · exact hu v hv

/-- Sort and deduplicate the supplied starts, including zero even for an empty calendar. -/
def commonCuts (ts : List Nat) : List Nat := ts.foldr insertTime [0]

theorem mem_commonCuts (v : Nat) (ts : List Nat) :
    v ∈ commonCuts ts ↔ v = 0 ∨ v ∈ ts := by
  induction ts with
  | nil => simp [commonCuts]
  | cons u us ih =>
    change v ∈ insertTime u (commonCuts us) ↔ _
    rw [mem_insertTime, ih, List.mem_cons]
    exact or_left_comm

theorem commonCuts_grid (ts : List Nat) : Grid (commonCuts ts) := by
  refine ⟨(mem_commonCuts 0 ts).mpr (.inl rfl), ?_⟩
  induction ts with
  | nil => simp [commonCuts]
  | cons u us ih => exact insertTime_sorted u ih

private theorem sorted_ext {xs ys : List Nat} (hx : xs.Pairwise (· < ·))
    (hy : ys.Pairwise (· < ·)) (same : ∀ u, u ∈ xs ↔ u ∈ ys) : xs = ys :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => (Nat.lt_asymm h h').elim) hx hy
    ((List.perm_ext_iff_of_nodup (hx.imp Nat.ne_of_lt) (hy.imp Nat.ne_of_lt)).mpr same)

def samples (ts : List Nat) (f : Traj) : Schedule := ts.map fun t => (t, f t)

theorem starts_samples (ts : List Nat) (f : Traj) : starts (samples ts f) = ts := by
  induction ts with
  | nil => rfl
  | cons u us ih => exact congrArg (List.cons u) ih

private theorem latest_future {ts : List Nat} {t : Nat} (h : ∀ u ∈ ts, t < u) :
    latest ts t = 0 := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    have hn := Nat.not_le_of_lt (h u (by simp))
    have he : latest (u :: us) t = latest us t := by simp [latest, hn]
    exact he.trans (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

private theorem read_samples (ts : List Nat) (f : Traj) (b t : Nat)
    (hs : ts.Pairwise (· < ·)) (hb : ∀ u ∈ ts, b ≤ u) :
    readFrom t (f b) (samples ts f) = f (max b (latest ts t)) := by
  induction ts generalizing b with
  | nil => simp [latest, samples, readFrom]
  | cons u us ih =>
    obtain ⟨hu, hr⟩ := List.pairwise_cons.mp hs
    by_cases h : u ≤ t
    · have he : latest (u :: us) t = max u (latest us t) := by simp [latest, h]
      rw [he, ← Nat.max_assoc, Nat.max_eq_right (hb u (by simp))]
      change readFrom t (f b) ((u, f u) :: samples us f) = _
      rw [readFrom, ite_eq_left h]
      exact ih u hr (fun v hv => Nat.le_of_lt (hu v hv))
    · have hf : ∀ v ∈ u :: us, t < v := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · omega
        · exact Nat.lt_trans (Nat.lt_of_not_ge h) (hu v hv)
      rw [latest_future hf, Nat.max_eq_left (Nat.zero_le _)]
      exact read_future _ (by rw [starts_samples]; exact hf)

theorem eval_samples {ts : List Nat} (h : Grid ts) (f : Traj) (t : Nat) :
    eval (samples ts f) t = f (latest ts t) := by
  obtain ⟨us, rfl⟩ := h.first
  have hr := read_samples (0 :: us) f 0 t h.2 (fun _ _ => Nat.zero_le _)
  rw [Nat.max_eq_right (Nat.zero_le _)] at hr
  have he : eval (samples (0 :: us) f) t = readFrom t (f 0) (samples (0 :: us) f) := by
    simp [eval, samples, readFrom]
  exact he.trans hr

/-- Keep the first output and discard only adjacent repetitions of the whole overlay. -/
def changes (a : Overlay) : Schedule → Schedule
  | [] => []
  | p :: ps => if p.2 = a then changes p.2 ps else p :: changes p.2 ps

def compress : Schedule → Schedule
  | [] => []
  | p :: ps => p :: changes p.2 ps

private theorem changes_sublist (a : Overlay) (xs : Schedule) : (changes a xs).Sublist xs := by
  induction xs generalizing a with
  | nil => exact .slnil
  | cons p ps ih =>
    rw [changes]
    split
    · exact .cons _ (ih _)
    · exact .cons_cons _ (ih _)

theorem compress_grid {xs : Schedule} (h : Grid (starts xs)) : Grid (starts (compress xs)) := by
  cases xs with
  | nil => exact h
  | cons p ps =>
    have sub : (compress (p :: ps)).Sublist (p :: ps) :=
      .cons_cons p (changes_sublist p.2 ps)
    obtain ⟨tail, he⟩ := h.first
    have hp : p.1 = 0 := (List.cons.inj he).1
    exact ⟨List.mem_cons.mpr (.inl hp.symm), h.2.sublist (sub.map Prod.fst)⟩

private theorem read_changes (t : Nat) (a : Overlay) (xs : Schedule)
    (hs : (starts xs).Pairwise (· < ·)) : readFrom t a (changes a xs) = readFrom t a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons p ps ih =>
    change (p.1 :: starts ps).Pairwise (· < ·) at hs
    obtain ⟨hp, hr⟩ := List.pairwise_cons.mp hs
    by_cases he : p.2 = a
    · subst a
      rw [changes, ite_eq_left rfl, ih _ hr]
      conv => rhs; rw [readFrom]
      split
      · rfl
      · next hn =>
        exact read_future _ (fun v hv => Nat.lt_trans (Nat.lt_of_not_ge hn) (hp v hv))
    · simp only [changes, ite_eq_right he, readFrom, ih _ hr]

/-- No two consecutive schedule entries carry the same overlay. -/
def Irredundant : Schedule → Prop
  | [] | [_] => True
  | a :: b :: xs => a.2 ≠ b.2 ∧ Irredundant (b :: xs)

private theorem changes_irredundant (p : Nat × Overlay) (xs : Schedule) :
    Irredundant (p :: changes p.2 xs) := by
  induction xs generalizing p with
  | nil => trivial
  | cons q qs ih =>
    by_cases he : q.2 = p.2
    · rw [changes, ite_eq_left he]
      simpa [Irredundant, he] using ih (p.1, q.2)
    · rw [changes, ite_eq_right he]
      exact ⟨Ne.symm he, ih q⟩

/-- Compressed schedules never contain two consecutive equal overlays. -/
theorem compress_irredundant (xs : Schedule) : Irredundant (compress xs) := by
  cases xs with
  | nil => trivial
  | cons p ps => exact changes_irredundant p ps

/-- Compression preserves every instant, including the unbounded final interval. -/
theorem eval_compress {xs : Schedule} (hs : (starts xs).Pairwise (· < ·)) :
    eval (compress xs) = eval xs := by
  funext t
  cases xs with
  | nil => rfl
  | cons p ps =>
    change (p.1 :: starts ps).Pairwise (· < ·) at hs
    have hr := (List.pairwise_cons.mp hs).2
    simp only [eval, compress, readFrom, read_changes t p.2 ps hr]

/-! ## Occurrences and validation

The three key types need only equality. Neither a kind nor an overlap of windows supplies
an occurrence or catalyst identity. Lists represent finite sets up to permutation. -/

structure Event (ι κ γ : Type) where
  id : ι
  kind : κ
  catalyst : γ
  steps : Schedule
  deriving DecidableEq

variable {ι κ γ α : Type} {U base : Nat}

def Event.traj (e : Event ι κ γ) : Traj := eval e.steps

def ValidSteps (limit : Nat) (xs : Schedule) : Prop :=
  Grid (starts xs) ∧ ∀ p ∈ xs, representable limit p.2.dist

def WellFormed (limit base : Nat) (es : List (Event ι κ γ)) : Prop :=
  base ≤ limit ∧ (∀ e ∈ es, ValidSteps limit e.steps) ∧
    ∀ e ∈ es, ∀ f ∈ es, e.id = f.id → e = f

instance (limit : Nat) (x : Bound) : Decidable (representable limit x) := by
  cases x <;> unfold representable <;> infer_instance

instance [DecidableEq ι] [DecidableEq κ] [DecidableEq γ] (limit base : Nat)
    (es : List (Event ι κ γ)) : Decidable (WellFormed limit base es) := by
  unfold WellFormed ValidSteps Grid
  infer_instance

theorem WellFormed.subset {es fs : List (Event ι κ γ)} (h : WellFormed U base fs)
    (sub : ∀ e ∈ es, e ∈ fs) : WellFormed U base es :=
  ⟨h.1, fun e he => h.2.1 e (sub e he),
    fun e he f hf => h.2.2 e (sub e he) f (sub f hf)⟩

private def dedup [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

private theorem mem_dedup [DecidableEq α] (x : α) (xs : List α) :
    x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [dedup]
    split
    · next h =>
      rw [ih]
      refine ⟨List.mem_cons_of_mem _, fun hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact h
      · exact hm
    · rw [List.mem_cons, List.mem_cons, ih]

private theorem dedup_nodup [DecidableEq α] (xs : List α) : (dedup xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [dedup]
    split
    · exact ih
    · next h => exact List.nodup_cons.mpr ⟨fun hm => h ((mem_dedup x xs).mp hm), ih⟩

/-- A normalized revision. The bound on the base applies even to an empty revision. -/
structure Input (ι κ γ : Type) (limit base : Nat) where
  events : List (Event ι κ γ)
  ok : WellFormed limit base events
  nodup : events.Nodup

theorem perm_front {x : α} {xs : List α} (h : x ∈ xs) : ∃ rest, xs.Perm (x :: rest) := by
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem h
  exact ⟨as ++ bs, List.perm_middle⟩

section Validation
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq γ]

/-- Check the entire revision before removing identical records. -/
def validate (limit base : Nat) (es : List (Event ι κ γ)) : Option (Input ι κ γ limit base) :=
  if h : WellFormed limit base es then
    some ⟨dedup es, h.subset (fun e he => (mem_dedup e es).mp he), dedup_nodup es⟩
  else none

theorem validate_none_iff (es : List (Event ι κ γ)) :
    validate U base es = none ↔ ¬ WellFormed U base es := by
  by_cases h : WellFormed U base es <;> simp [validate, h]

theorem validate_conflict {es : List (Event ι κ γ)} {e f : Event ι κ γ}
    (he : e ∈ es) (hf : f ∈ es) (hid : e.id = f.id) (hne : e ≠ f) :
    validate U base es = none :=
  (validate_none_iff es).mpr (fun hw => hne (hw.2.2 e he f hf hid))

theorem validate_mem {es : List (Event ι κ γ)} {p : Input ι κ γ U base}
    (h : validate U base es = some p) (e : Event ι κ γ) : e ∈ p.events ↔ e ∈ es := by
  unfold validate at h
  split at h
  · cases h; exact mem_dedup e es
  · cases h

end Validation

/-! ## Folding distinct catalysts -/

private theorem stack_swap (limit : Nat) (a x y : Overlay) :
    stack limit (stack limit a x) y = stack limit (stack limit a y) x := by
  rw [stack_assoc, stack_comm limit x y, ← stack_assoc]

private theorem fold_perm (limit : Nat) (f : α → Overlay) {xs ys : List α}
    (h : xs.Perm ys) (a : Overlay) :
    (xs.map f).foldl (stack limit) a = (ys.map f).foldl (stack limit) a :=
  (h.map f).foldl_eq' (fun x _ y _ z => stack_swap limit z x y) a

/-- Match each old key once. Extra keys tighten the result; matched keys may tighten too. -/
private theorem fold_keys_mono (limit : Nat) (f g : α → Overlay)
    (hfg : ∀ k, le (f k) (g k)) {xs ys : List α} {a b : Overlay}
    (hn : xs.Nodup) (sub : ∀ k ∈ xs, k ∈ ys) (hab : le a b)
    (hb : representable limit b.dist) :
    le ((xs.map f).foldl (stack limit) a) ((ys.map g).foldl (stack limit) b) := by
  induction xs generalizing ys a b with
  | nil => exact le_trans hab (fold_tightens limit _ _ hb)
  | cons x xs ih =>
    obtain ⟨hx, hr⟩ := List.nodup_cons.mp hn
    obtain ⟨rest, hp⟩ := perm_front (sub x (by simp))
    rw [fold_perm limit g hp b]
    refine ih (ys := rest) (a := stack limit a (f x)) (b := stack limit b (g x))
      hr ?_ (stack_mono limit hab (hfg x)) (stack_closed _ _ _)
    intro k hk
    have hm := hp.mem_iff.mp (sub k (List.mem_cons_of_mem _ hk))
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (hx hk).elim
    · exact hm

/-- Unbounded sum for the specification, with infinity absorbing. -/
def addExact : Bound → Bound → Bound
  | .fin x, .fin y => .fin (x + y)
  | _, _ => .inf

private theorem add_exact (limit : Nat) (a b c : Bound) :
    add limit (add limit a b) c = add limit a (addExact b c) := by
  cases a <;> cases b <;> cases c <;> simp [add, addExact] <;> omega

/-- Caps join and increases add. Saturating at every step equals saturating once. -/
private theorem fold_stack (limit : Nat) (xs : List Overlay) (a : Overlay)
    (ha : representable limit a.dist) :
    xs.foldl (stack limit) a = { join a (joinAll xs) with
      dist := add limit a.dist ((xs.map Overlay.dist).foldr addExact (.fin 0)) } := by
  induction xs generalizing a with
  | nil => simp [joinAll, join_comm a free, free_join, add_zero ha]
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (stack_closed limit a x)]
    simp [stack, joinAll, join, Bound.lower_assoc, add_exact]

theorem finite_total (limit base : Nat) (xs : List Nat) :
    add limit (.fin base) ((xs.map Bound.fin).foldr addExact (.fin 0)) =
      .fin (min limit (base + xs.foldr Nat.add 0)) := by
  have he : (xs.map Bound.fin).foldr addExact (.fin 0) = .fin (xs.foldr Nat.add 0) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.foldr_cons, ih]; rfl
  rw [he]; rfl

namespace Input

variable (p : Input ι κ γ U base)

def cuts : List Nat := commonCuts (p.events.flatMap fun e => starts e.steps)

theorem mem_cuts (t : Nat) :
    t ∈ p.cuts ↔ t = 0 ∨ ∃ e ∈ p.events, t ∈ starts e.steps := by
  rw [cuts, mem_commonCuts, List.mem_flatMap]

theorem cuts_grid : Grid p.cuts := commonCuts_grid _

theorem cuts_congr {q : Input ι κ γ U base} (same : ∀ e, e ∈ p.events ↔ e ∈ q.events) :
    p.cuts = q.cuts := by
  apply sorted_ext p.cuts_grid.2 q.cuts_grid.2
  intro t
  simp only [mem_cuts, same]

variable [DecidableEq γ]

def keys : List γ := dedup (p.events.map Event.catalyst)

def bucket (k : γ) : List (Event ι κ γ) := p.events.filter (fun e => e.catalyst = k)

def cluster (k : γ) : List Traj := (p.bucket k).map Event.traj

def groups : Groups := p.keys.map p.cluster

def charge (t : Nat) (k : γ) : Overlay := Traj.joinAll (p.cluster k) t

def aggregate : Traj := calendar U base p.groups

def publish : Schedule := compress (samples p.cuts p.aggregate)

theorem keys_unique : p.keys.Nodup := dedup_nodup _

theorem mem_keys (k : γ) : k ∈ p.keys ↔ ∃ e ∈ p.events, e.catalyst = k := by
  rw [keys, mem_dedup, List.mem_map]

theorem mem_bucket (k : γ) (e : Event ι κ γ) :
    e ∈ p.bucket k ↔ e ∈ p.events ∧ e.catalyst = k := by
  simp [bucket]

theorem mem_cluster (k : γ) (f : Traj) :
    f ∈ p.cluster k ↔ ∃ e ∈ p.events, e.catalyst = k ∧ e.traj = f := by
  simp only [cluster, List.mem_map, mem_bucket, and_assoc]

theorem mem_groups (g : List Traj) :
    g ∈ p.groups ↔ ∃ k ∈ p.keys, p.cluster k = g := List.mem_map

theorem event_grouped {e : Event ι κ γ} (he : e ∈ p.events) :
    p.cluster e.catalyst ∈ p.groups ∧ e.traj ∈ p.cluster e.catalyst :=
  ⟨(p.mem_groups _).mpr ⟨_, (p.mem_keys _).mpr ⟨e, he, rfl⟩, rfl⟩,
    (p.mem_cluster _ _).mpr ⟨e, he, rfl, rfl⟩⟩

theorem aggregate_fold (t : Nat) : p.aggregate t =
    (p.keys.map (p.charge t)).foldl (stack U) { free with dist := .fin base } := by
  have he : (p.keys.map p.cluster).map (fun g => Traj.joinAll g t) =
      p.keys.map ((fun g => Traj.joinAll g t) ∘ p.cluster) := by rw [List.map_map]
  exact congrArg (fun xs : List Overlay => xs.foldl (stack U) { free with dist := .fin base }) he

private theorem charge_max (t : Nat) (k : γ) : (p.charge t k).dist =
    ((p.bucket k).map (fun e => (e.traj t).dist)).foldr Bound.upper (.fin 0) := by
  unfold charge Traj.joinAll cluster
  induction p.bucket k with
  | nil => rfl
  | cons e es ih => exact congrArg (Bound.upper (e.traj t).dist) ih

private theorem join_charges (t : Nat) :
    joinAll (p.keys.map (p.charge t)) = joinAll (p.events.map (fun e => e.traj t)) := by
  apply le_antisymm
  · apply joinAll_le
    intro a ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    unfold charge Traj.joinAll
    apply joinAll_mono
    intro b hb
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
    obtain ⟨e, he, _, rfl⟩ := (p.mem_cluster k f).mp hf
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  · apply joinAll_le
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    have hk := (p.mem_keys e.catalyst).mpr ⟨e, he, rfl⟩
    have hm : p.charge t e.catalyst ∈ p.keys.map (p.charge t) :=
      List.mem_map.mpr ⟨_, hk, rfl⟩
    refine le_trans ?_ (le_joinAll hm)
    exact le_joinAll (List.mem_map.mpr ⟨e.traj, (p.event_grouped he).2, rfl⟩)

/-- Definition E2. Each cap is its minimum over all occurrences. The distance adds every
catalyst's largest increase to the base once and saturates at `U`. Infinity is absorbing;
`finite_total` gives the finite formula. -/
theorem aggregate_eq (t : Nat) : p.aggregate t =
    { joinAll (p.events.map fun e => e.traj t) with
      dist := add U (.fin base) ((p.keys.map fun k =>
        ((p.bucket k).map fun e => (e.traj t).dist).foldr Bound.upper (.fin 0)).foldr
          addExact (.fin 0)) } := by
  have hk : (p.keys.map (p.charge t)).map Overlay.dist = p.keys.map fun k =>
      ((p.bucket k).map fun e => (e.traj t).dist).foldr Bound.upper (.fin 0) := by
    rw [List.map_map]
    exact List.map_congr_left fun k _ => p.charge_max t k
  rw [aggregate_fold, fold_stack U _ { free with dist := .fin base } p.ok.1, join_charges, hk]
  rfl

/-- Every real change of the resolved inputs is covered by a constructed cut. -/
theorem coverage (n : Nat) (h : p.aggregate (n + 1) ≠ p.aggregate n) : n + 1 ∈ p.cuts := by
  apply Classical.byContradiction
  intro hn
  have he : p.charge (n + 1) = p.charge n := by
    funext k
    unfold charge Traj.joinAll
    apply congrArg joinAll
    apply List.map_congr_left
    intro f hf
    obtain ⟨e, hm, _, rfl⟩ := (p.mem_cluster k f).mp hf
    exact eval_no_start e.steps n (fun hs => hn ((p.mem_cuts _).mpr (.inr ⟨e, hm, hs⟩)))
  apply h
  simp only [aggregate_fold, he]

theorem publish_grid : Grid (starts p.publish) := by
  apply compress_grid
  rw [starts_samples]
  exact p.cuts_grid

/-- E1, including simultaneous starts, omitted outputs and the final interval. -/
theorem publish_correct : eval p.publish = p.aggregate := by
  have hs : Grid (starts (samples p.cuts p.aggregate)) := by
    rw [starts_samples]; exact p.cuts_grid
  unfold publish
  rw [eval_compress hs.2]
  funext t
  rw [eval_samples p.cuts_grid]
  exact slicing p.aggregate p.cuts p.coverage t

theorem publish_irredundant : Irredundant p.publish :=
  compress_irredundant _

theorem publish_empty (h : p.events = []) :
    p.publish = [(0, { free with dist := .fin base })] := by
  cases p with
  | mk es hw hn =>
    change es = [] at h
    subst es
    rfl

theorem charge_mono {q : Input ι κ γ U base} (sub : ∀ e ∈ p.events, e ∈ q.events)
    (t : Nat) (k : γ) : le (p.charge t k) (q.charge t k) := by
  unfold charge Traj.joinAll
  apply joinAll_mono
  intro a ha
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
  obtain ⟨e, he, hk, rfl⟩ := (p.mem_cluster k f).mp hf
  exact List.mem_map.mpr ⟨e.traj, (q.mem_cluster _ _).mpr ⟨e, sub e he, hk, rfl⟩, rfl⟩

/-- E2, insertion. Inclusion of whole records fixes the old assignments and step lists.
The new occurrence may join an old catalyst or introduce a new one. -/
theorem aggregate_mono {q : Input ι κ γ U base} (sub : ∀ e ∈ p.events, e ∈ q.events)
    (t : Nat) : le (p.aggregate t) (q.aggregate t) := by
  rw [p.aggregate_fold, q.aggregate_fold]
  refine fold_keys_mono U _ _ (p.charge_mono sub t) p.keys_unique ?_ (le_refl _) p.ok.1
  intro k hk
  obtain ⟨e, he, hkey⟩ := (p.mem_keys k).mp hk
  exact (q.mem_keys k).mpr ⟨e, sub e he, hkey⟩

theorem publish_mono {q : Input ι κ γ U base} (sub : ∀ e ∈ p.events, e ∈ q.events)
    (t : Nat) : le (eval p.publish t) (eval q.publish t) := by
  rw [p.publish_correct, q.publish_correct]
  exact p.aggregate_mono sub t

/-- Equal sets of records give the same compressed list, not just the same admission. -/
theorem publish_same {q : Input ι κ γ U base} (same : ∀ e, e ∈ p.events ↔ e ∈ q.events) :
    p.publish = q.publish := by
  have ha : p.aggregate = q.aggregate := funext fun t =>
    le_antisymm (p.aggregate_mono (fun e => (same e).mp) t)
      (q.aggregate_mono (fun e => (same e).mpr) t)
  unfold publish
  rw [p.cuts_congr same, ha]

omit p in
/-- Record order and identical replays change neither acceptance nor the published schedule. -/
theorem publish_congr [DecidableEq ι] [DecidableEq κ] {es fs : List (Event ι κ γ)}
    (same : ∀ e, e ∈ es ↔ e ∈ fs) :
    (validate U base es).map (·.publish) = (validate U base fs).map (·.publish) := by
  unfold validate
  by_cases h : WellFormed U base es
  · rw [dite_eq_left h, dite_eq_left (h.subset fun e => (same e).mpr)]
    exact congrArg some (publish_same _ fun e =>
      (mem_dedup e es).trans ((same e).trans (mem_dedup e fs).symm))
  · rw [dite_eq_right h, dite_eq_right fun hw => h (hw.subset fun e => (same e).mp)]

theorem publish_insert [DecidableEq ι] [DecidableEq κ] {q : Input ι κ γ U base}
    {es : List (Event ι κ γ)} {e : Event ι κ γ} (hp : validate U base es = some p)
    (hq : validate U base (e :: es) = some q) (t : Nat) :
    le (eval p.publish t) (eval q.publish t) := by
  apply p.publish_mono
  intro f hf
  exact (validate_mem hq f).mpr (List.mem_cons_of_mem _ ((validate_mem hp f).mp hf))

/-- E2, individual dominance: insertion applied to `{e} ⊆ E`. -/
theorem publish_dominates {e : Event ι κ γ} (he : e ∈ p.events) (t : Nat) :
    le (solo U base e.traj t) (eval p.publish t) := by
  let q : Input ι κ γ U base := ⟨[e], p.ok.subset (by simpa using he), by simp⟩
  have hq : q.aggregate = solo U base e.traj := by
    rw [← calendar_singleton]
    simp [aggregate, groups, keys, cluster, bucket, dedup, q]
  rw [p.publish_correct, ← hq]
  exact q.aggregate_mono (by simpa [q] using he) t

theorem publish_infinite {e : Event ι κ γ} (he : e ∈ p.events) {t : Nat}
    (hi : (e.traj t).dist = .inf) : (eval p.publish t).dist = .inf := by
  have hd := ((le_iff _ _).mp (p.publish_dominates he t)).2.2.2.2
  change (add U (.fin base) (e.traj t).dist).le (eval p.publish t).dist at hd
  rw [hi] at hd
  cases h : (eval p.publish t).dist with
  | fin n => rw [h] at hd; exact False.elim hd
  | inf => rfl

/-- E3 under the published schedule, with the same look-ahead and settlement buffer. -/
theorem published_admitted_solo {e : Event ι κ γ} (he : e ∈ p.events)
    {t ahead buf : Nat} {s : State} {c : Commit}
    (h : AdmAt (eval p.publish) t ahead buf s c) : AdmAt (solo U base e.traj) t ahead buf s c :=
  admAt_antitone (p.publish_dominates he) h

end Input

private def exampleEvent (k : Bool) : Event Bool Unit Bool :=
  ⟨k, (), k, [(0, { free with dist := .fin 500 })]⟩

private def exampleInput : Input Bool Unit Bool 1200 500 :=
  ⟨[exampleEvent false, exampleEvent true], by decide, by decide⟩

/-- Two distinct catalysts each require 10 bp alone. The capped combined floor is 12 bp,
so an 11 bp quote passes both individual timed checks and fails the calendar. An empty
calendar would pass the individual checks vacuously, so the statement excludes it. -/
theorem converse_fails :
    ∃ (p : Input Bool Unit Bool 1200 500) (s : State) (c : Commit), p.events ≠ [] ∧
      (∀ e ∈ p.events, AdmAt (solo 1200 500 e.traj) 0 1 0 s c) ∧
        ¬ AdmAt (eval p.publish) 0 1 0 s c := by
  let s : State := ⟨0, 0, 0, 0, 0⟩
  let c : Commit := ⟨.buy, 1, .quote 1 1100⟩
  have ok : Adm { free with dist := .fin 1000 } s c :=
    ⟨trivial, trivial, trivial, trivial, show (1000 : Int) ≤ 1100 by decide⟩
  have individual (k : Bool) : AdmAt (solo 1200 500 (exampleEvent k).traj) 0 1 0 s c := by
    have hs : solo 1200 500 (exampleEvent k).traj = fun _ => { free with dist := .fin 1000 } := by
      funext t
      have hr : (exampleEvent k).traj t = { free with dist := .fin 500 } := by
        simp [Event.traj, exampleEvent, eval, readFrom]
      exact congrArg (stack 1200 { free with dist := .fin 500 }) hr
    rw [hs]
    exact ⟨fun _ _ _ => ok.1, fun _ _ _ => ok.2⟩
  refine ⟨exampleInput, s, c, by simp [exampleInput], ?_, ?_⟩
  · intro e he
    simp [exampleInput] at he
    rcases he with rfl | rfl
    · exact individual false
    · exact individual true
  · intro h
    rw [Input.publish_correct] at h
    have hd := (h.2 0 (Nat.le_refl _) (Nat.zero_le _)).2.2.2
    change (1200 : Int) ≤ 1100 at hd
    omega

end RiskCalendar.Events
