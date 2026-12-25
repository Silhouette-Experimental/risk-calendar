import CalendarSweep
import Schedule

open Aeneas Aeneas.Std Result

namespace Calendar

open maker_risk maker_risk.schedule maker_risk.risk_calendar CalendarInput CalendarSweep

abbrev Points := RiskCalendar.Events.Schedule
abbrev Status := core.result.Result Std.Usize PublishError
abbrev Response := Status × Slice Cursor × Slice Overlay × Slice Segment

def decode (s : Segment) : Nat × Risk.Overlay := (s.from.val, Bridge.toOverlay s.overlay)

private theorem returns {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ x => P x ⦄) : ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact False.elim ((WP.spec_vis e k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

/-! ## The extracted comparison and output write -/

private theorem test_and (p q : Prop) [Decidable p] [Decidable q] :
    (if decide p = true then ok (decide q) else ok false : Result Bool) =
      ok (decide (p ∧ q)) := by
  by_cases h : p <;> simp [h]

private theorem bound_test (inst : core.cmp.PartialEq Std.U64 Std.U64)
    (h : ∀ x y, inst.eq x y = ok (decide (x = y))) (a b : Bound Std.U64) :
    Bound.Insts.CoreCmpPartialEqBound.eq inst a b =
      ok (decide (Bridge.toBound a = Bridge.toBound b)) := by
  cases a <;> cases b <;>
    simp [Bound.Insts.CoreCmpPartialEqBound.eq, Bound.read_discriminant,
      core.cmp.impls.PartialEqShared.eq, h, Bridge.toBound, UScalar.eq_equiv]

/-- Compression compares all five fields, including finite versus unbounded distance. -/
theorem overlay_ne_spec (a b : Overlay) :
    core.cmp.PartialEq.ne.trait_default Overlay.Insts.CoreCmpPartialEqOverlay a b
      ⦃ v => v = true ↔ Bridge.toOverlay a ≠ Bridge.toOverlay b ⦄ := by
  have he : Overlay.Insts.CoreCmpPartialEqOverlay.eq a b =
      ok (decide (Bridge.toOverlay a = Bridge.toOverlay b)) := by
    have hl := bound_test Lots.Insts.CoreCmpPartialEqLots (fun _ _ => rfl)
    have hm := bound_test Millis.Insts.CoreCmpPartialEqMillis (fun _ _ => rfl)
    have hd := bound_test CentiBp.Insts.CoreCmpPartialEqCentiBp (fun _ _ => rfl)
    simp only [Overlay.Insts.CoreCmpPartialEqOverlay.eq, hl, hm, hd, bind_ok, test_and]
    simp [Bridge.toOverlay]
  change (Overlay.Insts.CoreCmpPartialEqOverlay.eq a b >>= fun v => ok (!v))
    ⦃ v => v = true ↔ Bridge.toOverlay a ≠ Bridge.toOverlay b ⦄
  rw [he]
  by_cases h : Bridge.toOverlay a = Bridge.toOverlay b <;> simp [h, WP.spec_ok]

/-- The count is logical in both passes. Only the writing pass changes the slice. -/
structure Buffer (write : Bool) (initial out : Slice Segment) (k : Nat) (ys : Points) : Prop where
  length_eq : out.val.length = initial.val.length
  bound : k ≤ initial.val.length
  count : ys.length = k
  keep : write = false ∨ k = 0 → out = initial
  data : write = true → (out.val.take k).map decode = ys
  suffix : out.val.drop k = initial.val.drop k

private theorem set_split (xs : List Segment) (k : Nat) (x : Segment) (hk : k < xs.length) :
    (xs.set k x).take (k + 1) = xs.take k ++ [x] ∧
    (xs.set k x).drop (k + 1) = xs.drop (k + 1) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons y ys ih =>
    cases k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k =>
      obtain ⟨ht, hd⟩ := ih k (Nat.lt_of_succ_lt_succ hk)
      exact ⟨congrArg (List.cons y) ht, hd⟩

private theorem Buffer.push {write : Bool} {initial out : Slice Segment} {ys : Points}
    (w : Std.Usize) (x : Segment) (h : Buffer write initial out w.val ys)
    (hw : w.val < out.val.length) :
    (if write then Slice.update out w x else ok out) ⦃ out' =>
      Buffer write initial out' (w.val + 1) (ys ++ [decode x]) ⦄ := by
  have hb : w.val + 1 ≤ initial.val.length := by rw [← h.length_eq]; omega
  have hc : (ys ++ [decode x]).length = w.val + 1 := by simp [h.count]
  have hs : out.val.drop (w.val + 1) = initial.val.drop (w.val + 1) := by
    have he := congrArg (fun l : List Segment => l.drop 1) h.suffix
    simpa only [List.drop_drop, Nat.add_comm 1 w.val] using he
  split
  · next hy =>
    have spec : Slice.update out w x ⦃ z => z.val = out.val.set w.val x ⦄ := by
      step
      simp_all
    refine WP.spec_mono spec ?_
    intro z hz
    obtain ⟨ht, hd⟩ := set_split out.val w.val x hw
    refine ⟨by rw [hz, List.length_set, h.length_eq], hb, hc, ?_, ?_, ?_⟩
    · intro he
      rcases he with he | he
      · rw [hy] at he; cases he
      · omega
    · intro _
      rw [hz, ht, List.map_append, h.data hy]
      rfl
    · rw [hz, hd, hs]
  · next hn =>
    apply (WP.spec_ok _).mpr
    have hf : write = false := by cases write <;> simp_all
    exact ⟨h.length_eq, hb, hc, fun _ => h.keep (.inl hf),
      fun he => (hn he).elim, hs⟩

/-- A short writing pass has filled exactly the available prefix. A short counting
pass has the same logical prefix and has not changed any output cell. -/
def Emission (write : Bool) (initial : Slice Segment) (ys : Points)
    (status : Status) (out : Slice Segment) : Prop :=
  match status with
  | .Ok w => Buffer write initial out w.val ys
  | .Err e => e = .OutputCapacity ∧ initial.val.length < ys.length ∧
      Buffer write initial out initial.val.length (ys.take initial.val.length)

private theorem take_before (ys zs : Points) : (ys ++ zs).take ys.length = ys := by
  induction ys with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem Buffer.full {write : Bool} {initial out : Slice Segment}
    {k : Nat} {ys all : Points} {x : Nat × Risk.Overlay} {zs : Points}
    (h : Buffer write initial out k ys) (hk : k = out.val.length)
    (he : all = ys ++ x :: zs) : Emission write initial all (.Err .OutputCapacity) out := by
  have eq := hk.trans h.length_eq
  rw [he]
  refine ⟨rfl, ?_, ?_⟩
  · rw [List.length_append, List.length_cons, h.count]; omega
  · have ht : (ys ++ x :: zs).take initial.val.length = ys := by
      rw [← eq, ← h.count]
      exact take_before _ _
    rw [ht, ← eq]
    exact h

/-! ## The unvisited suffix of the common grid -/

variable {base : Nat} {p : Revision base}

private structure TailCuts (p : Revision base) (t : Nat) (ts : List Nat) : Prop where
  sorted : (t :: ts).Pairwise (· < ·)
  members : ∀ u, u ∈ ts ↔ u ∈ p.cuts ∧ t < u

private theorem first_cuts (p : Revision base) :
    ∃ ts, p.cuts = 0 :: ts ∧ TailCuts p 0 ts := by
  obtain ⟨ts, he⟩ := p.cuts_grid.first
  have hs := p.cuts_grid.2
  rw [he] at hs
  refine ⟨ts, he, hs, ?_⟩
  intro u
  rw [he, List.mem_cons]
  constructor
  · intro hu; exact ⟨.inr hu, (List.pairwise_cons.mp hs).1 u hu⟩
  · rintro ⟨h | h, hu⟩
    · omega
    · exact h

private theorem TailCuts.last {t : Nat} {ts : List Nat} (h : TailCuts p t ts)
    (done : ∀ u ∈ p.cuts, u ≤ t) : ts = [] := by
  cases ts with
  | nil => rfl
  | cons u us =>
    obtain ⟨hm, hl⟩ := (h.members u).mp (by simp)
    exact (Nat.not_le_of_lt hl (done u hm)).elim

private theorem TailCuts.advance {t u : Nat} {ts : List Nat} (h : TailCuts p t ts)
    (next : NextCut p t u) : ∃ us, ts = u :: us ∧ TailCuts p u us := by
  have hm := (h.members u).mpr ⟨next.member, next.later⟩
  cases ts with
  | nil => cases hm
  | cons v vs =>
    have hs := (List.pairwise_cons.mp h.sorted).2
    have hv := (h.members v).mp (by simp)
    have huv := next.least v hv.1 hv.2
    have he : u = v := by
      rcases List.mem_cons.mp hm with he | hm
      · exact he
      · have := (List.pairwise_cons.mp hs).1 u hm; omega
    subst v
    refine ⟨vs, rfl, hs, ?_⟩
    intro w
    constructor
    · intro hw
      exact ⟨((h.members w).mp (List.mem_cons_of_mem _ hw)).1,
        (List.pairwise_cons.mp hs).1 w hw⟩
    · rintro ⟨hw, hl⟩
      have hm' := (h.members w).mpr ⟨hw, Nat.lt_trans next.later hl⟩
      rcases List.mem_cons.mp hm' with he | hm'
      · omega
      · exact hm'

/-- The first sample is unconditional. Thereafter `previous` is the last
emitted value, which is also the most recently sampled value. -/
private def rest (p : Revision base) (k : Nat) (previous : Overlay) (ts : List Nat) : Points :=
  if k = 0 then RiskCalendar.Events.compress (RiskCalendar.Events.samples ts p.aggregate)
  else RiskCalendar.Events.changes (Bridge.toOverlay previous) (RiskCalendar.Events.samples ts p.aggregate)

private theorem rest_nil (p : Revision base) (k : Nat) (previous : Overlay) :
    rest p k previous [] = [] := by
  unfold rest
  split <;> rfl

private theorem rest_emit {k t : Nat} {prev o : Overlay} {ts : List Nat}
    (hv : Bridge.toOverlay o = p.aggregate t)
    (need : k = 0 ∨ Bridge.toOverlay o ≠ Bridge.toOverlay prev) :
    rest p k prev (t :: ts) = (t, Bridge.toOverlay o) ::
      RiskCalendar.Events.changes (Bridge.toOverlay o) (RiskCalendar.Events.samples ts p.aggregate) := by
  rw [hv] at need ⊢
  by_cases hz : k = 0
  · rw [rest, ite_eq_left hz]; rfl
  · have hn := need.resolve_left hz
    simp only [rest, ite_eq_right hz, RiskCalendar.Events.samples, List.map_cons,
      RiskCalendar.Events.changes, ite_eq_right hn]

private theorem rest_skip {k t : Nat} {prev : Overlay} {ts : List Nat}
    (hk : k ≠ 0) (he : p.aggregate t = Bridge.toOverlay prev) :
    rest p k prev (t :: ts) = rest p k prev ts := by
  simp only [rest, ite_eq_right hk, RiskCalendar.Events.samples, List.map_cons,
    RiskCalendar.Events.changes, he, ite_true]

/-! ## The extracted output loop -/

private abbrev LoopState := Slice Cursor × Slice Overlay × Slice Segment × Std.Usize ×
  Std.U64 × Overlay × Std.Usize

private def fuel : LoopState → Nat
  | (_, _, _, _, t, _, _) => U64.max - t.val

private def Invariant (d : Data) (p : Revision base) (xs : List Cursor) (n cap : Nat)
    (initial : Slice Segment) (write : Bool) : LoopState → Prop
  | (heap, tree, out, q, t, prev, w) =>
    heap.val.length = xs.length ∧ tree.val.length = cap ∧
    Sweep d xs n t.val t.val heap tree q.val ∧
    ∃ ts ys, TailCuts p t.val ts ∧ Buffer write initial out w.val ys ∧
      p.publish = ys ++ rest p w.val prev (t.val :: ts)

def LoopResult (p : Revision base) (hc tc : Nat) (initial : Slice Segment)
    (write : Bool) (r : Response) : Prop :=
  r.2.1.val.length = hc ∧ r.2.2.1.val.length = tc ∧
    Emission write initial p.publish r.1 r.2.2.2

private def Iteration (d : Data) (p : Revision base) (xs : List Cursor) (n cap : Nat)
    (initial : Slice Segment) (write : Bool) (t : Nat) : ControlFlow LoopState Response → Prop
  | .done r => LoopResult p xs.length cap initial write r
  | .cont s => Invariant d p xs n cap initial write s ∧ fuel s < U64.max - t

private theorem first_key (heap : Slice Cursor) (hh : 0 < heap.val.length) :
    Slice.index_usize heap 0#usize ⦃ c => c.key.val = keyAt heap.val 0 ⦄ := by
  rw [keyAt, cursor_eq hh]
  step
  simp_all

-- These two expressions are the common continuations in the extracted body.
private noncomputable def finish (z : AppliedResult) (out : Slice Segment)
    (prev : Overlay) (w : Std.Usize) : Result (ControlFlow LoopState Response) := do
  if z.1 = 0#usize then ok (.done (.Ok w, z.2.1, z.2.2, out))
  else
    let c ← Slice.index_usize z.2.1 0#usize
    ok (.cont (z.2.1, z.2.2, out, z.1, c.key, prev, w))

private noncomputable def emit (z : AppliedResult) (out : Slice Segment) (write : Bool)
    (now : Millis) (o : Overlay) (w : Std.Usize) : Result (ControlFlow LoopState Response) := do
  if w = Slice.len out then ok (.done (.Err .OutputCapacity, z.2.1, z.2.2, out))
  else
    let out' ← if write then Slice.update out w (⟨now, o⟩ : Segment) else ok out
    let w' ← w + 1#usize
    finish z out' o w'

section Loop

variable {d : Data} {xs : List Cursor} {n cap t q : Nat}
  {heap : Slice Cursor} {tree : Slice Overlay} {initial out : Slice Segment}
  {write : Bool} {ts : List Nat} {ys : Points} {z : AppliedResult}

private theorem finish_spec (prev : Overlay) (w : Std.Usize)
    (app : Applied d p xs n t heap tree q z)
    (hh : heap.val.length = xs.length) (ht : tree.val.length = cap)
    (cuts : TailCuts p t ts) (buf : Buffer write initial out w.val ys)
    (eq : p.publish = ys ++ rest p w.val prev ts) :
    finish z out prev w ⦃ f => Iteration d p xs n cap initial write t f ⦄ := by
  have hl := app.drained.heap_length.trans hh
  have ha := app.drained.tree_length.trans ht
  unfold finish
  split
  · next hz =>
    have hq : z.1.val = 0 := by simpa [UScalar.eq_equiv] using hz
    have he := cuts.last (app.done hq)
    rw [he, rest_nil, List.append_nil] at eq
    apply (WP.spec_ok _).mpr
    refine ⟨hl, ha, ?_⟩
    change Buffer write initial out w.val p.publish
    rw [eq]
    exact buf
  · next hn =>
    have hq : 0 < z.1.val := by scalar_tac
    obtain ⟨next, sw⟩ := app.next hq
    have hb := Nat.lt_of_lt_of_le hq app.drained.sweep.bound
    refine WP.spec_bind (first_key z.2.1 hb) ?_
    intro c hc
    rw [← hc] at next sw
    obtain ⟨us, he, tail⟩ := cuts.advance next
    rw [he] at eq
    have hmax : c.key.val ≤ U64.max := by scalar_tac
    have hlt := next.later
    apply (WP.spec_ok _).mpr
    refine ⟨⟨hl, ha, sw, us, ys, tail, buf, eq⟩, ?_⟩
    change U64.max - c.key.val < U64.max - t
    omega

private theorem emit_spec (now : Millis) (o : Overlay) (w : Std.Usize)
    (app : Applied d p xs n now.val heap tree q z)
    (hh : heap.val.length = xs.length) (ht : tree.val.length = cap)
    (cuts : TailCuts p now.val ts) (buf : Buffer write initial out w.val ys)
    (eq : p.publish = ys ++ (now.val, Bridge.toOverlay o) ::
      RiskCalendar.Events.changes (Bridge.toOverlay o) (RiskCalendar.Events.samples ts p.aggregate)) :
    emit z out write now o w ⦃ f => Iteration d p xs n cap initial write now.val f ⦄ := by
  have hlen : (Slice.len out).val = out.val.length := by simp
  have hsize := (Slice.len out).hBounds
  have he : w = Slice.len out ↔ w.val = out.val.length := by simp [UScalar.eq_equiv]
  unfold emit
  split
  · next full =>
    apply (WP.spec_ok _).mpr
    exact ⟨app.drained.heap_length.trans hh, app.drained.tree_length.trans ht,
      buf.full (he.mp full) eq⟩
  · next room =>
    have hne := mt he.mpr room
    have hb := buf.bound
    have hl := buf.length_eq
    have hw : w.val < out.val.length := by omega
    refine WP.spec_bind (Buffer.push w ⟨now, o⟩ buf hw) ?_
    intro out' buf'
    step as ⟨w', hw'⟩
    have ew : w'.val = w.val + 1 := by scalar_tac
    have hn : w'.val ≠ 0 := by omega
    rw [← ew] at buf'
    refine finish_spec o w' app hh ht cuts buf' ?_
    rw [rest, ite_eq_right hn, List.append_assoc]
    exact eq

set_option maxHeartbeats 1000000 in
private theorem body_spec (b : CentiBp) (p : Revision b.val) (n : Std.Usize)
    (hf : d.Flat) (lay : Layout d p xs n.val) (pending : Std.Usize) (now : Millis)
    (prev : Overlay) (w : Std.Usize)
    (inv : Invariant d p xs n.val cap initial write (heap, tree, out, pending, now, prev, w)) :
    risk_calendar.publish_pass_loop1.body b d.steps write n heap tree out pending now prev w
      ⦃ f => Iteration d p xs n.val cap initial write now.val f ⦄ := by
  unfold Invariant at inv
  obtain ⟨hh, ht, sw, ts, ys, cuts, buf, eq⟩ := inv
  simp only [risk_calendar.publish_pass_loop1.body]
  refine WP.spec_bind (apply_at_spec d hf p xs n.val lay heap tree pending now sw) ?_
  rintro ⟨q', heap', tree'⟩ app
  refine WP.spec_bind (read_root_spec tree' n app.drained.sweep.capacity) ?_
  intro rootValue hr
  refine WP.spec_bind (add_base_spec b rootValue) ?_
  intro distance hd
  let o := { rootValue with distance := distance }
  have hv : Bridge.toOverlay o = p.aggregate now.val :=
    hd.trans ((congrArg (withBase b.val) hr).trans app.aggregate)
  have save (need : w.val = 0 ∨ Bridge.toOverlay o ≠ Bridge.toOverlay prev) :
      emit (q', heap', tree') out write now o w
        ⦃ f => Iteration d p xs n.val cap initial write now.val f ⦄ := by
    apply emit_spec now o w app hh ht cuts buf
    rw [rest_emit hv need] at eq
    exact eq
  have zero : w = 0#usize ↔ w.val = 0 := by simp [UScalar.eq_equiv]
  split
  · next hz => exact save (.inl (zero.mp hz))
  · next hn =>
    have hw := mt zero.mpr hn
    refine WP.spec_bind (overlay_ne_spec o prev) ?_
    intro v he
    split
    · next changed => exact save (.inr (he.mp changed))
    · next same =>
      have ho : Bridge.toOverlay o = Bridge.toOverlay prev :=
        Classical.byContradiction (fun h => same (he.mpr h))
      rw [rest_skip hw (hv.symm.trans ho)] at eq
      exact finish_spec prev w app hh ht cuts buf eq

end Loop

set_option maxHeartbeats 1000000 in
/-- Each iteration drains every start at the current time before sampling. The next
heap minimum strictly increases, even when no output segment is emitted. -/
theorem publish_pass_loop1_spec (d : Data) (b : CentiBp) (p : Revision b.val)
    (heap : Slice Cursor) (tree : Slice Overlay) (out : Slice Segment) (write : Bool)
    (n : Std.Usize) (hf : d.Flat) (lay : Layout d p heap.val n.val)
    (sw : Sweep d heap.val n.val 0 0 heap tree n.val) :
    risk_calendar.publish_pass_loop1 b d.steps heap tree out write n n 0#u64 Overlay.FREE 0#usize
      ⦃ r => LoopResult p heap.val.length tree.val.length out write r ⦄ := by
  unfold risk_calendar.publish_pass_loop1
  apply loop.spec_decr_nat fuel (Invariant d p heap.val n.val tree.val.length out write)
  · rintro ⟨h, a, dest, q, t, prev, w⟩ inv
    refine WP.spec_mono (body_spec b p n hf lay q t prev w inv) ?_
    intro f post
    cases f with
    | done r => exact post
    | cont s =>
      change Invariant d p heap.val n.val tree.val.length out write s ∧
        fuel s < U64.max - t.val at post
      exact ⟨post.1, post.2⟩
  · obtain ⟨ts, he, cuts⟩ := first_cuts p
    have hz : (0#usize).val = 0 := by scalar_tac
    have ht : (0#u64).val = 0 := by scalar_tac
    dsimp only [Invariant]
    rw [hz, ht]
    refine ⟨rfl, rfl, sw, ts, [], cuts, ?_, ?_⟩
    · exact ⟨rfl, Nat.zero_le _, rfl, fun _ => rfl, fun _ => rfl, rfl⟩
    · rw [RiskCalendar.Events.Input.publish, he, rest, ite_eq_left rfl, List.nil_append]

/-! ## Validation, workspace capacity and the two publication passes -/

open Classical in
/-- The order of the tests is significant when more than one input condition fails. -/
noncomputable def plan (d : Data) (b : CentiBp) (hc tc : Nat) :
    core.result.Result (Revision b.val) PublishError :=
  if hc < d.size then .Err .CursorCapacity
  else if d.Flat then
    match RiskCalendar.Events.validate U64.max b.val d.events with
    | none => .Err .ConflictingOccurrence
    | some p => if 4 * p.events.length ≤ tc then .Ok p else .Err .TreeCapacity
  else .Err .InvalidSteps

theorem plan_ok {d : Data} {b : CentiBp} {hc tc : Nat} {p : Revision b.val}
    (hc' : d.size ≤ hc) (hf : d.Flat)
    (hp : RiskCalendar.Events.validate U64.max b.val d.events = some p)
    (ht : 4 * p.events.length ≤ tc) : plan d b hc tc = .Ok p := by
  simp only [plan, ite_eq_right (Nat.not_lt_of_ge hc'), ite_eq_left hf, hp, ite_eq_left ht]

theorem plan_ok_iff {d : Data} {b : CentiBp} {hc tc : Nat} {p : Revision b.val} :
    plan d b hc tc = .Ok p ↔ d.size ≤ hc ∧ d.Flat ∧
      RiskCalendar.Events.validate U64.max b.val d.events = some p ∧ 4 * p.events.length ≤ tc := by
  constructor
  · intro h
    unfold plan at h
    split at h
    · cases h
    · next hn =>
      split at h
      · next hf =>
        cases hp : RiskCalendar.Events.validate U64.max b.val d.events with
        | none => simp [hp] at h
        | some q =>
          simp only [hp] at h
          split at h
          · next ht =>
            cases h
            exact ⟨Nat.le_of_not_gt hn, hf, rfl, ht⟩
          · cases h
      · cases h
  · rintro ⟨hc', hf, hp, ht⟩
    exact plan_ok hc' hf hp ht

structure Pass (d : Data) (b : CentiBp) (hc tc : Nat) (initial : Slice Segment)
    (write : Bool) (r : Response) : Prop where
  heap_length : r.2.1.val.length = hc
  tree_length : r.2.2.1.val.length = tc
  outcome : (∃ e, plan d b hc tc = .Err e ∧ r.1 = .Err e ∧ r.2.2.2 = initial) ∨
    ∃ p, plan d b hc tc = .Ok p ∧ Emission write initial p.publish r.1 r.2.2.2

private theorem validation_error (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (tc : Nat) (e : PublishError) (s : Slice Cursor)
    (h : Validation d heap (.Err e, s)) : plan d b heap.val.length tc = .Err e := by
  cases e with
  | CursorCapacity =>
    have hc : heap.val.length < d.size := h.2.1
    rw [plan, ite_eq_left hc]
  | InvalidSteps =>
    have hc : d.size ≤ heap.val.length := h.2.1
    have hf : ¬ d.Flat := h.2.2
    rw [plan, ite_eq_right (Nat.not_lt_of_ge hc), ite_eq_right hf]
  | ConflictingOccurrence | TreeCapacity | OutputCapacity => exact False.elim h.2

open core.result.Result.Insts in
private theorem publish_error_residual (e : PublishError) :
    CoreOpsTry_traitFromResidualResult.from_residual Std.Usize
      (core.convert.FromSame PublishError) (.Err e) = ok (.Err e) := by
  change Aeneas.Std.bind (ok e) (fun v => ok (.Err v : Status)) = ok (.Err e)
  apply bind_ok

set_option maxHeartbeats 1000000 in
/-- One pass, for arbitrary initial scratch contents. Tree capacity depends on the
number of distinct occurrences, not the number of input records. -/
theorem publish_pass_spec (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (tree : Slice Overlay) (out : Slice Segment) (write : Bool) :
    risk_calendar.publish_pass b d.occurrences d.steps heap tree out write ⦃ r =>
      Pass d b heap.val.length tree.val.length out write r ⦄ := by
  unfold risk_calendar.publish_pass
  refine WP.spec_bind (validate_spec d heap) ?_
  rintro ⟨v, h₁⟩ hv
  dsimp only
  have hl₁ : h₁.val.length = heap.val.length := hv.1
  cases v with
  | Err e =>
    have bad := validation_error d b heap tree.val.length e h₁ hv
    change (Aeneas.Std.bind
        (ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e))) _)
      ⦃ r => Pass d b heap.val.length tree.val.length out write r ⦄
    simp only [bind_ok, publish_error_residual, WP.spec_ok]
    exact ⟨hl₁, rfl, .inl ⟨e, bad, rfl, rfl⟩⟩
  | Ok u =>
    have hc : d.size ≤ heap.val.length := hv.2.1
    have hf : d.Flat := hv.2.2.1
    have hi : d.Initial h₁.val := hv.2.2.2
    have hc₁ : d.size ≤ h₁.val.length := by rw [hl₁]; exact hc
    change (Aeneas.Std.bind (ok (core.ops.control_flow.ControlFlow.Continue u)) _)
      ⦃ r => Pass d b heap.val.length tree.val.length out write r ⦄
    simp only [bind_ok]
    refine WP.spec_bind (deduplicate_spec d b h₁ hf hi hc₁) ?_
    rintro ⟨v', h₂⟩ hd
    have hl₂ : h₂.val.length = heap.val.length := hd.1.trans hl₁
    cases v' with
    | Err e =>
      have he : e = .ConflictingOccurrence := hd.2.1
      have hn : RiskCalendar.Events.validate U64.max b.val d.events = none := hd.2.2.2
      have bad : plan d b heap.val.length tree.val.length = .Err e := by
        rw [plan, ite_eq_right (Nat.not_lt_of_ge hc), ite_eq_left hf, hn, he]
      change (Aeneas.Std.bind
          (ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e))) _)
        ⦃ r => Pass d b heap.val.length tree.val.length out write r ⦄
      simp only [bind_ok, publish_error_residual, WP.spec_ok]
      exact ⟨hl₂, rfl, .inl ⟨e, bad, rfl, rfl⟩⟩
    | Ok n =>
      obtain ⟨p, hp, norm⟩ := hd.2.2
      have hn : n.val = p.events.length := norm.count
      have hlen : (Slice.len tree).val = tree.val.length := by simp
      change (Aeneas.Std.bind (ok (core.ops.control_flow.ControlFlow.Continue n)) _)
        ⦃ r => Pass d b heap.val.length tree.val.length out write r ⦄
      simp only [bind_ok]
      step as ⟨room, hroom⟩
      have er : room.val = tree.val.length / 4 := by scalar_tac
      split
      · next short =>
        have hl : room.val < n.val := by scalar_tac
        have ht : ¬ 4 * p.events.length ≤ tree.val.length := by omega
        have bad : plan d b heap.val.length tree.val.length = .Err .TreeCapacity := by
          simp only [plan, ite_eq_right (Nat.not_lt_of_ge hc), ite_eq_left hf, hp,
            ite_eq_right ht]
        apply (WP.spec_ok _).mpr
        exact ⟨hl₂, rfl, .inl ⟨_, bad, rfl, rfl⟩⟩
      · next enough =>
        have hl : n.val ≤ room.val := by scalar_tac
        have ht : 4 * n.val ≤ tree.val.length := by omega
        have good := plan_ok hc hf hp (show 4 * p.events.length ≤ tree.val.length by omega)
        refine WP.spec_bind (assign_leaves_spec d p h₂ tree n norm ht) ?_
        rintro h₃ ⟨hl₃, lay⟩
        refine WP.spec_bind (setup_spec d hf p h₃ tree n lay ht) ?_
        rintro tree' ⟨clear, sw⟩
        refine WP.spec_mono (publish_pass_loop1_spec d b p h₃ tree' out write n hf lay sw) ?_
        rintro r ⟨hh, ha, result⟩
        exact ⟨hh.trans (hl₃.trans hl₂), ha.trans clear.length_eq, .inr ⟨p, good, result⟩⟩

/-! ## Why the direct writing pass cannot fail after a write -/

private theorem changes_length (a : Risk.Overlay) (ys : Points) :
    (RiskCalendar.Events.changes a ys).length ≤ ys.length := by
  induction ys generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h := ih x.2
    rw [RiskCalendar.Events.changes]
    split <;> simp only [List.length_cons] <;> omega

private theorem compress_length (ys : Points) :
    (RiskCalendar.Events.compress ys).length ≤ ys.length := by
  cases ys with
  | nil => exact Nat.le_refl _
  | cons x xs => exact Nat.succ_le_succ (changes_length x.2 xs)

private theorem perm_front {x : Nat} {xs : List Nat} (h : x ∈ xs) :
    ∃ rest, xs.Perm (x :: rest) := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨ys, .refl _⟩
    obtain ⟨rest, hr⟩ := ih h
    exact ⟨y :: rest, (List.Perm.cons y hr).trans (.swap _ _ _)⟩

private theorem length_inclusion {xs ys : List Nat} (hx : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hx
    obtain ⟨rest, hp⟩ := perm_front (sub x (by simp))
    rw [hp.length_eq, List.length_cons, List.length_cons]
    apply Nat.succ_le_succ
    apply ih hd
    intro y hy
    have hm := hp.mem_iff.mp (sub y (List.mem_cons_of_mem _ hy))
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (hn hy).elim
    · exact hm

private theorem start_in_steps {d : Data} (hf : d.Flat) {e : Event} (he : e ∈ d.events)
    {u : Nat} (hu : u ∈ RiskCalendar.Events.starts e.steps) :
    u ∈ d.steps.val.map (fun s => s.from.val) := by
  obtain ⟨i, hi, rfl⟩ := (d.mem_events _).mp he
  obtain ⟨x, hx, ex⟩ := List.mem_map.mp hu
  change x ∈ window d.steps (d.offset i) (d.record i).step_count.val at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have hj' := List.mem_range.mp hj
  have hb := (hf.1 i hi).2.1
  rw [Data.offset] at hb
  have hix : d.offset i + j < d.steps.val.length := by omega
  rw [point_eq _ _ hix] at ex
  exact List.mem_map.mpr ⟨d.steps.val[d.offset i + j], List.getElem_mem hix, ex⟩

/-- Zero is already a start of every nonempty revision. Deduplication and
compression can only reduce the number of distinct input timestamps. -/
theorem publish_length_bound {d : Data} {b : CentiBp} {p : Revision b.val}
    (hf : d.Flat) (hp : RiskCalendar.Events.validate U64.max b.val d.events = some p) :
    p.publish.length ≤ max 1 d.steps.val.length := by
  cases he : p.events with
  | nil => rw [p.publish_empty he, List.length_cons, List.length_nil]; omega
  | cons e es =>
    have hm : e ∈ p.events := by rw [he]; simp
    have hzero := (p.ok.2.1 e hm).1.1
    have nd : p.cuts.Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij
      exact Nat.ne_of_lt (List.pairwise_iff_getElem.mp p.cuts_grid.2 i j hi hj hij)
    have sub (u : Nat) (hu : u ∈ p.cuts) : u ∈ d.steps.val.map (fun s => s.from.val) := by
      rcases (p.mem_cuts u).mp hu with rfl | ⟨f, hfm, hfu⟩
      · exact start_in_steps hf ((RiskCalendar.Events.validate_mem hp e).mp hm) hzero
      · exact start_in_steps hf ((RiskCalendar.Events.validate_mem hp f).mp hfm) hfu
    have hc := length_inclusion nd sub
    rw [List.length_map] at hc
    have hl := compress_length (RiskCalendar.Events.samples p.cuts p.aggregate)
    rw [RiskCalendar.Events.samples, List.length_map] at hl
    unfold RiskCalendar.Events.Input.publish RiskCalendar.Events.samples
    omega

/-! ## Atomic public publication -/

variable {d : Data} {b : CentiBp} {hc tc : Nat} {initial : Slice Segment}
  {write : Bool} {r : Response}

def Failure (d : Data) (b : CentiBp) (hc tc oc : Nat) (e : PublishError) : Prop :=
  plan d b hc tc = .Err e ∨ ∃ p, plan d b hc tc = .Ok p ∧
    e = .OutputCapacity ∧ oc < p.publish.length

structure Published (d : Data) (b : CentiBp) (hc tc : Nat) (initial : Slice Segment)
    (r : Response) : Prop where
  heap_length : r.2.1.val.length = hc
  tree_length : r.2.2.1.val.length = tc
  success : ∀ k, r.1 = .Ok k → ∃ p, plan d b hc tc = .Ok p ∧
    Buffer true initial r.2.2.2 k.val p.publish
  error : ∀ e, r.1 = .Err e → r.2.2.2 = initial ∧ Failure d b hc tc initial.val.length e

theorem Pass.success (h : Pass d b hc tc initial write r) {k : Std.Usize}
    (hr : r.1 = .Ok k) : ∃ p, plan d b hc tc = .Ok p ∧
      Buffer write initial r.2.2.2 k.val p.publish := by
  rcases h.outcome with ⟨_, _, he, _⟩ | ⟨p, hp, ho⟩
  · rw [hr] at he; cases he
  · rw [hr] at ho
    exact ⟨p, hp, ho⟩

/-- An error is atomic in a counting pass. In a direct pass the only possible
shortage is a zero-length buffer for the empty risk_calendar. -/
private theorem Pass.failure (h : Pass d b hc tc initial write r) {e : PublishError}
    (hr : r.1 = .Err e)
    (safe : write = false ∨ ∀ p, plan d b hc tc = .Ok p →
      p.publish.length ≤ max 1 initial.val.length) :
    r.2.2.2 = initial ∧ Failure d b hc tc initial.val.length e := by
  rcases h.outcome with ⟨e', hp, he, same⟩ | ⟨p, hp, ho⟩
  · rw [hr] at he
    cases he
    exact ⟨same, .inl hp⟩
  · rw [hr] at ho
    change e = .OutputCapacity ∧ initial.val.length < p.publish.length ∧
      Buffer write initial r.2.2.2 initial.val.length
        (p.publish.take initial.val.length) at ho
    obtain ⟨he, short, buf⟩ := ho
    refine ⟨buf.keep ?_, .inr ⟨p, hp, he, short⟩⟩
    rcases safe with dry | bound
    · exact .inl dry
    · have := bound p hp
      exact .inr (by omega)

private theorem Pass.public (h : Pass d b hc tc initial true r)
    (safe : ∀ p, plan d b hc tc = .Ok p → p.publish.length ≤ max 1 initial.val.length) :
    Published d b hc tc initial r :=
  ⟨h.heap_length, h.tree_length, fun _ hr => h.success hr,
    fun _ hr => h.failure hr (.inr safe)⟩

/-- The first pass, when used, supplies the exact capacity check for the second.
Both passes accept arbitrary scratch contents and preserve scratch lengths. -/
theorem publish_spec (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (tree : Slice Overlay) (out : Slice Segment) :
    risk_calendar.publish b d.occurrences d.steps heap tree out ⦃ z =>
      Published d b heap.val.length tree.val.length out z ⦄ := by
  dsimp only [risk_calendar.publish]
  split
  · next small =>
    refine WP.spec_bind (publish_pass_spec d b heap tree out false) ?_
    rintro ⟨status, h, a, dest⟩ pass
    have hh : h.val.length = heap.val.length := pass.heap_length
    have ht : a.val.length = tree.val.length := pass.tree_length
    cases status with
    | Err e =>
      have bad := pass.failure (e := e) rfl (.inl rfl)
      change (Aeneas.Std.bind
          (ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e))) _)
        ⦃ z => Published d b heap.val.length tree.val.length out z ⦄
      simp only [bind_ok, publish_error_residual, WP.spec_ok]
      refine ⟨hh, ht, ?_, ?_⟩
      · intro k he; cases he
      · intro e' he
        cases he
        exact bad
    | Ok k =>
      obtain ⟨p, hp, buf⟩ := pass.success (k := k) rfl
      have same : dest = out := buf.keep (.inl rfl)
      subst dest
      change (Aeneas.Std.bind (ok (core.ops.control_flow.ControlFlow.Continue k)) _)
        ⦃ z => Published d b heap.val.length tree.val.length out z ⦄
      simp only [bind_ok]
      refine WP.spec_mono (publish_pass_spec d b h a out true) ?_
      intro z second
      rw [hh, ht] at second
      apply second.public
      intro q hq
      rw [hp] at hq
      cases hq
      have hb := buf.bound
      have hn := buf.count
      omega
  · next large =>
    have hb : d.steps.val.length ≤ out.val.length := by scalar_tac
    refine WP.spec_mono (publish_pass_spec d b heap tree out true) ?_
    intro z pass
    apply pass.public
    intro p hp
    obtain ⟨_, hf, hv, _⟩ := plan_ok_iff.mp hp
    have := publish_length_bound (b := b) hf hv
    omega

private theorem failure_unique {oc : Nat} {e f : PublishError}
    (h : Failure d b hc tc oc e) (g : Failure d b hc tc oc f) : e = f := by
  rcases h with he | ⟨p, hp, he, _⟩ <;> rcases g with hf | ⟨q, hq, hf, _⟩
  · rw [he] at hf; cases hf; rfl
  · rw [he] at hq; cases hq
  · rw [hp] at hf; cases hf
  · exact he.trans hf.symm

/-- Every specified failure occurs, with exactly the original output slice. -/
theorem publish_failure (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (tree : Slice Overlay) (out : Slice Segment) (e : PublishError)
    (bad : Failure d b heap.val.length tree.val.length out.val.length e) :
    risk_calendar.publish b d.occurrences d.steps heap tree out ⦃ z =>
      z.1 = .Err e ∧ z.2.2.2 = out ⦄ := by
  refine WP.spec_mono (publish_spec d b heap tree out) ?_
  intro z h
  cases hz : z.1 with
  | Err f =>
    obtain ⟨same, why⟩ := h.error f hz
    rw [failure_unique why bad]
    exact ⟨rfl, same⟩
  | Ok k =>
    obtain ⟨p, hp, buf⟩ := h.success k hz
    rcases bad with he | ⟨q, hq, _, short⟩
    · rw [hp] at he; cases he
    · rw [hp] at hq
      cases hq
      have hb := buf.bound
      have hn := buf.count
      omega

theorem publish_invalid (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (tree : Slice Overlay) (out : Slice Segment) (hc : d.size ≤ heap.val.length)
    (bad : ¬ d.Flat) :
    risk_calendar.publish b d.occurrences d.steps heap tree out ⦃ z =>
      z.1 = .Err .InvalidSteps ∧ z.2.2.2 = out ⦄ := by
  apply publish_failure
  left
  rw [plan, ite_eq_right (Nat.not_lt_of_ge hc), ite_eq_right bad]

theorem publish_conflict (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (tree : Slice Overlay) (out : Slice Segment) (hc : d.size ≤ heap.val.length)
    (hf : d.Flat) (bad : d.Conflict) :
    risk_calendar.publish b d.occurrences d.steps heap tree out ⦃ z =>
      z.1 = .Err .ConflictingOccurrence ∧ z.2.2.2 = out ⦄ := by
  apply publish_failure
  left
  rw [plan, ite_eq_right (Nat.not_lt_of_ge hc), ite_eq_left hf,
    (d.model_none_iff b hf).mpr bad]

theorem publish_cursor_capacity (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (tree : Slice Overlay) (out : Slice Segment) (short : heap.val.length < d.size) :
    risk_calendar.publish b d.occurrences d.steps heap tree out ⦃ z =>
      z.1 = .Err .CursorCapacity ∧ z.2.2.2 = out ⦄ := by
  apply publish_failure
  left
  rw [plan, ite_eq_left short]

theorem publish_tree_capacity (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (tree : Slice Overlay) (out : Slice Segment) {p : Revision b.val}
    (hf : d.Flat) (hp : RiskCalendar.Events.validate U64.max b.val d.events = some p)
    (hc : d.size ≤ heap.val.length) (short : tree.val.length < 4 * p.events.length) :
    risk_calendar.publish b d.occurrences d.steps heap tree out ⦃ z =>
      z.1 = .Err .TreeCapacity ∧ z.2.2.2 = out ⦄ := by
  apply publish_failure
  left
  simp only [plan, ite_eq_right (Nat.not_lt_of_ge hc), ite_eq_left hf, hp,
    ite_eq_right (Nat.not_le_of_lt short)]

theorem publish_output_capacity (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (tree : Slice Overlay) (out : Slice Segment) {p : Revision b.val}
    (hf : d.Flat) (hp : RiskCalendar.Events.validate U64.max b.val d.events = some p)
    (hc : d.size ≤ heap.val.length) (ht : 4 * p.events.length ≤ tree.val.length)
    (short : out.val.length < p.publish.length) :
    risk_calendar.publish b d.occurrences d.steps heap tree out ⦃ z =>
      z.1 = .Err .OutputCapacity ∧ z.2.2.2 = out ⦄ :=
  publish_failure d b heap tree out _ (.inr ⟨p, plan_ok hc hf hp ht, rfl, short⟩)

/-! ## From the returned prefix to the installed trajectory -/

private theorem drop_step (xs : List Segment) (i : Nat) (hi : i < xs.length) :
    xs.drop i = xs[i] :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

private theorem eval_drop (xs : List Segment) (i : Nat) (a : Risk.Overlay) (t : Nat)
    (hi : i ≤ xs.length) :
    Schedule.evalFrom xs i a t = RiskCalendar.Events.readFrom t a ((xs.drop i).map decode) := by
  rw [Schedule.evalFrom]
  by_cases hb : i < xs.length
  · rw [dite_eq_left hb, drop_step xs i hb, List.map_cons, RiskCalendar.Events.readFrom]
    change (if t < xs[i].from.val then a else
      Schedule.evalFrom xs (i + 1) (Bridge.toOverlay xs[i].overlay) t) =
      if xs[i].from.val ≤ t then
        RiskCalendar.Events.readFrom t (Bridge.toOverlay xs[i].overlay) ((xs.drop (i + 1)).map decode)
      else a
    by_cases hl : t < xs[i].from.val
    · rw [ite_eq_left hl, ite_eq_right (Nat.not_le_of_lt hl)]
    · rw [ite_eq_right hl, ite_eq_left (Nat.le_of_not_gt hl)]
      exact eval_drop xs (i + 1) _ t hb
  · rw [dite_eq_right hb, show i = xs.length by omega, List.drop_length]
    rfl
termination_by xs.length - i
decreasing_by omega

/-- The segment reader and the event step-list reader agree at every natural time. -/
theorem toTraj_decode (t : Trajectory) :
    Schedule.toTraj t = RiskCalendar.Events.eval (t.val.map decode) := by
  funext u
  have he := eval_drop t.val 0 Risk.free u (Nat.zero_le _)
  rw [List.drop_zero] at he
  exact he

theorem valid_of_grid {xs : List Segment}
    (h : RiskCalendar.Events.Grid (RiskCalendar.Events.starts (xs.map decode))) : Schedule.ValidSegs xs := by
  have adj : Schedule.AdjLT xs := by
    intro i hi
    have h₁ : i < (RiskCalendar.Events.starts (xs.map decode)).length := by
      simp only [RiskCalendar.Events.starts, List.length_map]; omega
    have h₂ : i + 1 < (RiskCalendar.Events.starts (xs.map decode)).length := by
      simp only [RiskCalendar.Events.starts, List.length_map]; exact hi
    have hl := List.pairwise_iff_getElem.mp h.2 i (i + 1) h₁ h₂ (Nat.lt_succ_self _)
    simpa only [RiskCalendar.Events.starts, List.getElem_map, decode] using hl
  cases xs with
  | nil => cases h.1
  | cons x xs =>
    obtain ⟨_, he⟩ := h.first
    have hz : x.from.val = 0 := (List.cons.inj he).1
    exact ⟨by simp, hz, adj⟩

private theorem take_trajectory (out : Slice Segment) (k : Nat) :
    ∃ t : Trajectory, t.val = out.val.take k := by
  have ht : (out.val.take k).length ≤ out.val.length := by rw [List.length_take]; omega
  have hb := Nat.le_trans ht (Slice.property out)
  exact ⟨Slice.from (out.val.take k) hb, Slice.from_val (out.val.take k) hb⟩

private theorem new_of_valid (t : Trajectory) (hv : Schedule.ValidSegs t.val) :
    Trajectory.new t = ok (some t) := by
  obtain ⟨r, hr, hs⟩ := returns (Schedule.trajectory_new_spec t)
  cases r with
  | none => exact (hs hv).elim
  | some u =>
    have he : u = t := hs.1
    rw [he] at hr
    exact hr

/-- The returned count identifies the entire canonical schedule. The unused
suffix is not part of the trajectory and retains its original contents. -/
structure Correct (p : Revision base) (initial out : Slice Segment) (k : Std.Usize) : Prop where
  length_eq : out.val.length = initial.val.length
  bound : k.val ≤ out.val.length
  count : k.val = p.publish.length
  points : (out.val.take k.val).map decode = p.publish
  suffix : out.val.drop k.val = initial.val.drop k.val
  valid : Schedule.ValidSegs (out.val.take k.val)
  trajectory : ∃ t : Trajectory, t.val = out.val.take k.val ∧
    Trajectory.new t = ok (some t) ∧ Schedule.toTraj t = p.aggregate

private theorem correct_of_buffer {out : Slice Segment} {k : Std.Usize}
    (h : Buffer true initial out k.val p.publish) : Correct p initial out k := by
  have he := h.data rfl
  have hg := p.publish_grid
  rw [← he] at hg
  have hv := valid_of_grid hg
  refine ⟨h.length_eq, by rw [h.length_eq]; exact h.bound, h.count.symm, he,
    h.suffix, hv, ?_⟩
  obtain ⟨t, ht⟩ := take_trajectory out k.val
  have hv' : Schedule.ValidSegs t.val := by rw [ht]; exact hv
  refine ⟨t, ht, new_of_valid t hv', ?_⟩
  rw [toTraj_decode, ht, he, p.publish_correct]

/-- Use this form when the caller has already sliced the output for installation. -/
theorem Correct.installed {out : Slice Segment} {k : Std.Usize}
    (h : Correct p initial out k) {t : Trajectory} (ht : t.val = out.val.take k.val) :
    Schedule.ValidSegs t.val ∧ Trajectory.new t = ok (some t) ∧
      Schedule.toTraj t = p.aggregate := by
  have hv : Schedule.ValidSegs t.val := by rw [ht]; exact h.valid
  refine ⟨hv, new_of_valid t hv, ?_⟩
  rw [toTraj_decode, ht, h.points, p.publish_correct]

theorem Correct.source {out : Slice Segment} {k : Std.Usize}
    (h : Correct p initial out k) {s : Source} (ht : s.trajectory.val = out.val.take k.val) :
    Schedule.ValidSegs s.trajectory.val ∧ (Schedule.toSource s).f = p.aggregate := by
  obtain ⟨hv, _, he⟩ := h.installed (t := s.trajectory) ht
  exact ⟨hv, he⟩

/-- The final emitted segment persists, including beyond the machine timestamp range. -/
theorem Correct.tail {out : Slice Segment} {k : Std.Usize} (h : Correct p initial out k)
    {xs : List Segment} {s : Segment} (last : out.val.take k.val = xs ++ [s])
    {t : Nat} (ht : s.from.val ≤ t) : p.aggregate t = Bridge.toOverlay s.overlay := by
  have he : p.publish = xs.map decode ++ [(s.from.val, Bridge.toOverlay s.overlay)] := by
    rw [← h.points, last, List.map_append]
    rfl
  have hs := p.publish_grid.2
  rw [he] at hs
  rw [← p.publish_correct, he]
  exact RiskCalendar.Events.eval_tail hs ht

/-- No additional capacity is needed for simultaneous starts, replays or skipped cuts. -/
theorem publish_success_spec (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (tree : Slice Overlay) (out : Slice Segment) {p : Revision b.val}
    (hf : d.Flat) (hp : RiskCalendar.Events.validate U64.max b.val d.events = some p)
    (hc : d.size ≤ heap.val.length) (ht : 4 * p.events.length ≤ tree.val.length)
    (ho : p.publish.length ≤ out.val.length) :
    risk_calendar.publish b d.occurrences d.steps heap tree out ⦃ z =>
      z.2.1.val.length = heap.val.length ∧ z.2.2.1.val.length = tree.val.length ∧
      ∃ k, z.1 = .Ok k ∧ Correct p out z.2.2.2 k ⦄ := by
  have good := plan_ok hc hf hp ht
  refine WP.spec_mono (publish_spec d b heap tree out) ?_
  intro z h
  refine ⟨h.heap_length, h.tree_length, ?_⟩
  cases he : z.1 with
  | Ok k =>
    obtain ⟨q, hq, buf⟩ := h.success k he
    rw [good] at hq
    cases hq
    exact ⟨k, rfl, correct_of_buffer buf⟩
  | Err e =>
    rcases (h.error e he).2 with bad | ⟨q, hq, _, short⟩
    · rw [good] at bad; cases bad
    · rw [good] at hq
      cases hq
      exact (Nat.not_lt_of_ge ho short).elim

/-- Existence of an actual successful translated call, not just a property
conditional on the call having returned. -/
theorem publish_success (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (tree : Slice Overlay) (out : Slice Segment) {p : Revision b.val}
    (hf : d.Flat) (hp : RiskCalendar.Events.validate U64.max b.val d.events = some p)
    (hc : d.size ≤ heap.val.length) (ht : 4 * p.events.length ≤ tree.val.length)
    (ho : p.publish.length ≤ out.val.length) :
    ∃ (k : Std.Usize) (heap' : Slice Cursor) (tree' : Slice Overlay) (out' : Slice Segment),
      risk_calendar.publish b d.occurrences d.steps heap tree out = ok (.Ok k, heap', tree', out') ∧
      heap'.val.length = heap.val.length ∧ tree'.val.length = tree.val.length ∧
      Correct p out out' k := by
  obtain ⟨⟨status, h, a, dest⟩, hr, hh, ha, k, hk, correct⟩ :=
    returns (publish_success_spec d b heap tree out hf hp hc ht ho)
  change status = .Ok k at hk
  subst status
  exact ⟨k, h, a, dest, hr, hh, ha, correct⟩

/-- Recover the accepted revision and its trajectory from a successful call,
without assuming input validity or any workspace bounds. -/
theorem publish_refines (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (tree : Slice Overlay) (out : Slice Segment) {k : Std.Usize}
    {heap' : Slice Cursor} {tree' : Slice Overlay} {out' : Slice Segment}
    (hr : risk_calendar.publish b d.occurrences d.steps heap tree out =
      ok (.Ok k, heap', tree', out')) :
    d.Flat ∧ ∃ p : Revision b.val, RiskCalendar.Events.validate U64.max b.val d.events = some p ∧
      Correct p out out' k := by
  have h := Bridge.of_spec (publish_spec d b heap tree out) hr
  obtain ⟨p, hp, buf⟩ := h.success k rfl
  obtain ⟨_, hf, hv, _⟩ := plan_ok_iff.mp hp
  exact ⟨hf, p, hv, correct_of_buffer buf⟩

/-- The empty revision needs no scratch and exactly one segment, at time zero. -/
theorem publish_empty (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (tree : Slice Overlay) (out : Slice Segment) (hn : d.size = 0)
    (hs : d.steps.val.length = 0) :
    risk_calendar.publish b d.occurrences d.steps heap tree out ⦃ z =>
      if out.val.length = 0 then z.1 = .Err .OutputCapacity ∧ z.2.2.2 = out
      else ∃ k, z.1 = .Ok k ∧ k.val = 1 ∧
        (z.2.2.2.val.take k.val).map decode = [(0, seed b.val)] ∧
        ∃ t : Trajectory, t.val = z.2.2.2.val.take k.val ∧
          Trajectory.new t = ok (some t) ∧ Schedule.toTraj t = fun _ => seed b.val ⦄ := by
  have hf : d.Flat := by
    refine ⟨?_, ?_⟩
    · intro i hi; omega
    · rw [hn, hs]; rfl
  have es : d.events = [] := by simp [Data.events, hn]
  have ha : d.Agrees := by simp [Data.Agrees, es]
  obtain ⟨p, hp⟩ := d.model_some b hf ha
  have ep : p.events = [] := by
    cases he : p.events with
    | nil => rfl
    | cons x xs =>
      have hm := (RiskCalendar.Events.validate_mem hp x).mp (by rw [he]; simp)
      rw [es] at hm
      cases hm
  have eq : p.publish = [(0, seed b.val)] := p.publish_empty ep
  have hc : d.size ≤ heap.val.length := by omega
  have ht : 4 * p.events.length ≤ tree.val.length := by simp [ep]
  have hl : p.publish.length = 1 := by rw [eq]; rfl
  by_cases hz : out.val.length = 0
  · simp only [ite_eq_left hz]
    exact publish_output_capacity d b heap tree out hf hp hc ht (by omega)
  · simp only [ite_eq_right hz]
    refine WP.spec_mono (publish_success_spec d b heap tree out hf hp hc ht (by omega)) ?_
    rintro z ⟨_, _, k, hk, correct⟩
    obtain ⟨t, et, hnew, he⟩ := correct.trajectory
    refine ⟨k, hk, correct.count.trans hl, correct.points.trans eq, t, et, hnew, ?_⟩
    rw [he, ← p.publish_correct, eq]
    funext u
    simp [RiskCalendar.Events.eval, RiskCalendar.Events.readFrom]

end Calendar
