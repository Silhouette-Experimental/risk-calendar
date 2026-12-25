import Schedule

open Aeneas Aeneas.Std Result
open maker_risk maker_risk.schedule maker_risk.risk_calendar Bridge Schedule

namespace ReportProof

private theorem returns {α : Type} {r : Result α} {P : α → Prop}
    (h : r ⦃ x => P x ⦄) : ∃ x, r = ok x ∧ P x := by
  cases r <;> simp [WP.spec_ok, WP.spec_div, WP.spec_vis] at h
  exact ⟨_, rfl, h⟩

/-! ## Extracted equality tests -/

private theorem eq_and {a b : Result Bool} {P Q : Prop}
    (ha : a ⦃ x => x = true ↔ P ⦄) (hb : b ⦃ x => x = true ↔ Q ⦄) :
    (do let x ← a; if x then b else ok false) ⦃ x => x = true ↔ P ∧ Q ⦄ := by
  obtain ⟨x, hx, hp⟩ := returns ha
  cases x <;> simp [hx, WP.spec_ok, ← hp]
  exact hb

private theorem ne_and {a b : Result Bool} {P Q : Prop}
    (ha : a ⦃ x => x = false ↔ P ⦄) (hb : b ⦃ x => x = true ↔ Q ⦄) :
    (do let x ← a; if x then ok false else b) ⦃ x => x = true ↔ P ∧ Q ⦄ := by
  obtain ⟨x, hx, hp⟩ := returns ha
  cases x <;> simp [hx, WP.spec_ok, ← hp]
  exact hb

private theorem ne_spec {α : Type} (inst : core.cmp.PartialEq α α) (x y : α)
    {P : Prop} (h : inst.eq x y ⦃ b => b = true ↔ P ⦄) :
    core.cmp.PartialEq.ne.trait_default inst x y ⦃ b => b = false ↔ P ⦄ := by
  change (do let b ← inst.eq x y; ok (!b)) ⦃ r => r = false ↔ P ⦄
  obtain ⟨b, hb, hp⟩ := returns h
  cases b <;> simp [hb, WP.spec_ok, ← hp]

private theorem millis_eq (x y : Millis) :
    Millis.Insts.CoreCmpPartialEqMillis.eq x y ⦃ b => b = true ↔ x.val = y.val ⦄ := by
  simp [Millis.Insts.CoreCmpPartialEqMillis.eq, WP.spec_ok, UScalar.eq_equiv]

private theorem bound_eq (inst : core.cmp.PartialEq Std.U64 Std.U64)
    (he : ∀ x y, inst.eq x y = ok (decide (x = y))) (x y : Bound Std.U64) :
    Bound.Insts.CoreCmpPartialEqBound.eq inst x y ⦃ b => b = true ↔ toBound x = toBound y ⦄ := by
  cases x <;> cases y <;>
    simp [Bound.Insts.CoreCmpPartialEqBound.eq, Bound.read_discriminant,
      core.cmp.impls.PartialEqShared.eq, he, WP.spec_ok, toBound, UScalar.eq_equiv]

private theorem overlay_eq (x y : Overlay) :
    Overlay.Insts.CoreCmpPartialEqOverlay.eq x y ⦃ b => b = true ↔ toOverlay x = toOverlay y ⦄ := by
  have lots := bound_eq Lots.Insts.CoreCmpPartialEqLots (fun _ _ => rfl)
  have millis := bound_eq Millis.Insts.CoreCmpPartialEqMillis (fun _ _ => rfl)
  have distance := bound_eq CentiBp.Insts.CoreCmpPartialEqCentiBp (fun _ _ => rfl)
  simp only [Overlay.Insts.CoreCmpPartialEqOverlay.eq, toOverlay, Risk.Overlay.mk.injEq]
  refine eq_and (lots x.band y.band) ?_
  refine eq_and (lots x.gross y.gross) ?_
  refine eq_and (lots x.clip y.clip) ?_
  exact eq_and (millis x.validity y.validity) (distance x.distance y.distance)

private theorem overlay_ne (x y : Overlay) :
    core.cmp.PartialEq.ne.trait_default Overlay.Insts.CoreCmpPartialEqOverlay x y
      ⦃ b => b = false ↔ toOverlay x = toOverlay y ⦄ :=
  ne_spec Overlay.Insts.CoreCmpPartialEqOverlay x y (overlay_eq x y)

private theorem segment_ne (x y : Segment) :
    core.cmp.PartialEq.ne.trait_default Segment.Insts.CoreCmpPartialEqSegment x y
      ⦃ b => b = false ↔ x.from.val = y.from.val ∧ toOverlay x.overlay = toOverlay y.overlay ⦄ :=
  ne_spec Segment.Insts.CoreCmpPartialEqSegment x y
    (eq_and (millis_eq x.from y.from) (overlay_eq x.overlay y.overlay))

/-! ## Skipping redundant starts -/

structure RunPrefix (t : Trajectory) (i j : Nat) (hi : i < t.val.length) : Prop where
  progress : i < j
  bound : j ≤ t.val.length
  same : ∀ k (hk : k < t.val.length), i ≤ k → k < j →
    toOverlay (t.val[k]'hk).overlay = toOverlay (t.val[i]'hi).overlay

/-- The half-open run `[i, j)` is constant. The next segment, if any, changes it. -/
def NextChange (t : Trajectory) (i j : Nat) (hi : i < t.val.length) : Prop :=
  RunPrefix t i j hi ∧ ∀ hj : j < t.val.length,
    toOverlay (t.val[j]'hj).overlay ≠ toOverlay (t.val[i]'hi).overlay

theorem next_change_spec (t : Trajectory) (i : Std.Usize) (hi : i.val < t.val.length) :
    handoff.next_change t i ⦃ j => NextChange t i.val j.val hi ⦄ := by
  have hlen : i < Slice.len t := by scalar_tac
  unfold handoff.next_change
  step as ⟨seg, hseg⟩
  step as ⟨n, hn⟩
  unfold handoff.next_change_loop
  apply loop.spec_decr_nat (fun j => t.val.length - j.val)
    (fun j : Std.Usize => RunPrefix t i.val j.val hi)
  · rintro j hp
    unfold handoff.next_change_loop.body
    dsimp only
    split
    · next hj =>
      step as ⟨cur, hcur⟩
      obtain ⟨diff, hd, he⟩ := returns (overlay_ne cur.overlay seg.overlay)
      simp only [hd, bind_ok]
      subst hcur hseg
      split
      · next hdiff =>
        simp only [WP.spec_ok]
        refine ⟨hp, fun _ heq => ?_⟩
        have := he.mpr heq
        simp [hdiff] at this
      · next hsame =>
        have hs := he.mp (by simpa using hsame)
        have hlt := hp.progress
        step as ⟨j', hj'⟩
        refine ⟨⟨by scalar_tac, by scalar_tac, ?_⟩, by scalar_tac⟩
        intro k hk hik hkj
        by_cases heq : k = j.val
        · subst k
          exact hs
        · exact hp.same k hk hik (by scalar_tac)
    · next hstop =>
      simp only [WP.spec_ok]
      exact ⟨hp, fun hj => by scalar_tac⟩
  · refine ⟨by scalar_tac, by scalar_tac, ?_⟩
    intro k hk hlo hhi
    have he : k = i.val := by scalar_tac
    subst k
    rfl

/-! ## From segment starts to trajectories -/

/-- Every cut is a `Millis`. For a model time beyond the clock's range,
the greatest representable time below it still has the same predecessor. -/
private theorem clock_floor (τ : Nat) :
    ∃ t : Millis, t.val ≤ τ ∧ ∀ x : Millis, x.val ≤ τ → x.val ≤ t.val := by
  induction τ with
  | zero => exact ⟨0#u64, Nat.le_refl _, fun _ hx => hx⟩
  | succ τ ih =>
    by_cases h : ∃ t : Millis, t.val = τ + 1
    · obtain ⟨t, ht⟩ := h
      exact ⟨t, by omega, fun _ hx => by omega⟩
    · obtain ⟨t, ht, hmax⟩ := ih
      refine ⟨t, Nat.le_succ_of_le ht, fun x hx => hmax x ?_⟩
      have hn : x.val ≠ τ + 1 := fun he => h ⟨x, he⟩
      omega

private theorem grid_at {t : Trajectory} (hv : ValidSegs t.val) (τ : Nat) :
    ∃ k, InSegment t τ k := by
  obtain ⟨now, hn, hmax⟩ := clock_floor τ
  obtain ⟨i, _, hi⟩ := returns (predecessor_spec t hv now)
  refine ⟨i.val, hi.bound, Nat.le_trans hi.lower hn, ?_⟩
  intro hj
  exact Nat.lt_of_not_ge (fun he => Nat.not_le_of_gt (hi.upper hj) (hmax _ he))

private theorem start_le {t : Trajectory} (hv : ValidSegs t.val) {i j : Nat}
    (hij : i ≤ j) (hj : j < t.val.length) :
    (t.val[i]'(Nat.lt_of_le_of_lt hij hj)).from.val ≤ (t.val[j]'hj).from.val := by
  by_cases he : i = j
  · subst i
    exact Nat.le_refl _
  · exact Nat.le_of_lt (adjLT_lt hv.2.2 (show i < j by omega) hj)

/-- Both cursors share the trajectory reconstructed from matched changes.
Before the first match it is `none`; after a match the last value extends
until the next genuine change, or forever at the end of the slice. -/
private structure Cursor (t : Trajectory) (i : Nat) (past : Nat → Option Risk.Overlay) : Prop where
  bound : i ≤ t.val.length
  before : ∀ τ, (∀ hi : i < t.val.length, τ < (t.val[i]'hi).from.val) →
    some (toTraj t τ) = past τ
  change : ∀ hi : i < t.val.length,
    some (toOverlay (t.val[i]'hi).overlay) ≠ past (t.val[i]'hi).from.val

private def record (past : Nat → Option Risk.Overlay) (s : Segment) : Nat → Option Risk.Overlay :=
  fun τ => if τ < s.from.val then past τ else some (toOverlay s.overlay)

variable {l r : Trajectory} {i j : Nat} {past : Nat → Option Risk.Overlay}

private theorem Cursor.first (hv : ValidSegs l.val) : Cursor l 0 (fun _ => none) := by
  obtain ⟨h0, hz, _⟩ := hv
  refine ⟨Nat.zero_le _, ?_, fun _ => by simp⟩
  intro τ h
  have := h h0
  omega

private theorem Cursor.advance (c : Cursor l i past) (hv : ValidSegs l.val)
    (hi : i < l.val.length) (h : NextChange l i j hi) :
    Cursor l j (record past (l.val[i]'hi)) := by
  refine ⟨h.1.bound, ?_, ?_⟩
  · intro τ hbefore
    unfold record
    split
    · next ht => exact c.before τ (fun _ => ht)
    · next ht =>
      obtain ⟨k, hk⟩ := grid_at hv τ
      have hik : i ≤ k := by
        by_contra hn
        have hki : k + 1 ≤ i := Nat.lt_of_not_ge hn
        exact ht (Nat.lt_of_lt_of_le (hk.upper (Nat.lt_of_le_of_lt hki hi))
          (start_le hv hki hi))
      have hkj : k < j := by
        by_contra hn
        have hjk : j ≤ k := Nat.le_of_not_gt hn
        exact Nat.not_lt_of_ge (Nat.le_trans (start_le hv hjk hk.bound) hk.lower)
          (hbefore (Nat.lt_of_le_of_lt hjk hk.bound))
      rw [toTraj_seg hv hk.bound hk.lower hk.upper, h.1.same k hk.bound hik hkj]
  · intro hj he
    have hlt := adjLT_lt hv.2.2 h.1.progress hj
    have hn := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
    simp only [record, ite_eq_right hn] at he
    exact h.2 hj (Option.some.inj he)

/-- If the trajectories agree, a change on the left cannot precede the
next change on the right. This also rules out an exhausted right cursor. -/
private theorem Cursor.cover (cl : Cursor l i past) (cr : Cursor r j past)
    (vl : ValidSegs l.val) (he : toTraj l = toTraj r) (hi : i < l.val.length) :
    ∃ hj : j < r.val.length, (r.val[j]'hj).from.val ≤ (l.val[i]'hi).from.val := by
  by_contra hn
  have hold := cr.before (l.val[i]'hi).from.val
    (fun hj => Nat.lt_of_not_ge (fun h => hn ⟨hj, h⟩))
  rw [← he, toTraj_seg vl hi (Nat.le_refl _) (vl.2.2 i)] at hold
  exact cl.change hi hold

private theorem Cursor.agree (cl : Cursor l i past) (cr : Cursor r j past)
    (vl : ValidSegs l.val) (vr : ValidSegs r.val) (he : toTraj l = toTraj r)
    (hi : i < l.val.length) (hj : j < r.val.length) :
    (l.val[i]'hi).from.val = (r.val[j]'hj).from.val ∧
      toOverlay (l.val[i]'hi).overlay = toOverlay (r.val[j]'hj).overlay := by
  obtain ⟨_, hji⟩ := cl.cover cr vl he hi
  obtain ⟨_, hij⟩ := cr.cover cl vr he.symm hj
  have ht := Nat.le_antisymm hij hji
  refine ⟨ht, ?_⟩
  rw [← toTraj_seg vl hi (Nat.le_refl _) (vl.2.2 i),
    ← toTraj_seg vr hj (Nat.le_refl _) (vr.2.2 j), ht, he]

private theorem Cursor.finished (c : Cursor l i past) (h : l.val.length ≤ i) (τ : Nat) :
    some (toTraj l τ) = past τ :=
  c.before τ (fun hi => (Nat.not_lt_of_ge h hi).elim)

/-! ## Replay comparison -/

theorem same_report_loop_spec (left right : Trajectory)
    (vl : ValidSegs left.val) (vr : ValidSegs right.val) :
    handoff.same_report_loop left right 0#usize 0#usize ⦃ b =>
      b = true ↔ toTraj left = toTraj right ⦄ := by
  unfold handoff.same_report_loop
  apply loop.spec_decr_nat (fun x => left.val.length - x.1.val)
    (fun ((i, j) : Std.Usize × Std.Usize) =>
      ∃ past, Cursor left i.val past ∧ Cursor right j.val past)
  · rintro ⟨i, j⟩ ⟨past, cl, cr⟩
    have hjle := cr.bound
    unfold handoff.same_report_loop.body
    dsimp only
    split
    · next hi =>
      have hil : i.val < left.val.length := by scalar_tac
      split
      · next hj =>
        simp [WP.spec_ok]
        intro he
        obtain ⟨hjr, _⟩ := cl.cover cr vl he hil
        scalar_tac
      · next hj =>
        have hjr : j.val < right.val.length := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        obtain ⟨diff, hd, hcmp⟩ := returns (segment_ne x y)
        simp only [hd, bind_ok]
        split
        · next hdiff =>
          simp [WP.spec_ok]
          intro he
          subst hx hy
          have := hcmp.mpr (cl.agree cr vl vr he hil hjr)
          simp [hdiff] at this
        · next hsame =>
          have he := hcmp.mp (by simpa using hsame)
          have hrecord : record past x = record past y := by
            funext τ
            simp only [record, he.1, he.2]
          obtain ⟨i', ei, ni⟩ := returns (next_change_spec left i hil)
          obtain ⟨j', ej, nj⟩ := returns (next_change_spec right j hjr)
          simp only [ei, ej, bind_ok, WP.spec_ok]
          have cl' : Cursor left i'.val (record past x) := by
            subst hx
            exact cl.advance vl hil ni
          have cr' : Cursor right j'.val (record past y) := by
            subst hy
            exact cr.advance vr hjr nj
          rw [hrecord] at cl'
          have hlt := ni.1.progress
          exact ⟨⟨_, cl', cr'⟩, by omega⟩
    · next hi =>
      simp only [WP.spec_ok, decide_eq_true_eq]
      constructor
      · intro hj
        have hl : left.val.length ≤ i.val := by scalar_tac
        have hr : right.val.length ≤ j.val := by scalar_tac
        funext τ
        exact Option.some.inj ((cl.finished hl τ).trans (cr.finished hr τ).symm)
      · intro he
        by_contra hj
        have hjr : j.val < right.val.length := by scalar_tac
        obtain ⟨hil, _⟩ := cr.cover cl vr he.symm hjr
        scalar_tac
  · exact ⟨_, Cursor.first vl, Cursor.first vr⟩

theorem toSource_eq_iff (a b : Source) :
    toSource a = toSource b ↔
      a.published_at.val = b.published_at.val ∧ a.lease.val = b.lease.val ∧
      a.horizon.val = b.horizon.val ∧ toOverlay a.stale = toOverlay b.stale ∧
      toTraj a.trajectory = toTraj b.trajectory := by
  simp only [toSource, Risk.Source.mk.injEq]
  constructor
  · rintro ⟨hf, hp, hl, hh, hs⟩
    exact ⟨hp, hl, hh, hs, hf⟩
  · rintro ⟨hp, hl, hh, hs, hf⟩
    exact ⟨hf, hp, hl, hh, hs⟩

/-- Total comparison for the equal-revision branch of `Maker.install`.
The source equality includes the published trajectory at every natural time. -/
theorem same_report_spec (a b : Source) (ha : ValidSegs a.trajectory.val)
    (hb : ValidSegs b.trajectory.val) :
    handoff.same_report a b ⦃ r => r = true ↔ toSource a = toSource b ⦄ := by
  have millis_ne (x y : Millis) :=
    ne_spec Millis.Insts.CoreCmpPartialEqMillis x y (millis_eq x y)
  simp only [handoff.same_report, schedule.Trajectory.segments, bind_ok, toSource_eq_iff]
  refine ne_and (millis_ne a.published_at b.published_at) ?_
  refine ne_and (millis_ne a.lease b.lease) ?_
  refine ne_and (millis_ne a.horizon b.horizon) ?_
  refine ne_and (overlay_ne a.stale b.stale) ?_
  exact same_report_loop_spec a.trajectory b.trajectory ha hb

theorem same_report_iff {a b : Source} (ha : ValidSegs a.trajectory.val)
    (hb : ValidSegs b.trajectory.val) :
    handoff.same_report a b = ok true ↔ toSource a = toSource b := by
  obtain ⟨r, h, hr⟩ := returns (same_report_spec a b ha hb)
  rw [h]
  simpa using hr

end ReportProof
