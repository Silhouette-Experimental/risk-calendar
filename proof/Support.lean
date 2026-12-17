import Schedule

open Aeneas Aeneas.Std Result
open maker_risk maker_risk.schedule maker_risk.risk_calendar Bridge

namespace Support

theorem returns {α : Type} {r : Result α} {P : α → Prop}
    (h : r ⦃ x => P x ⦄) : ∃ x, r = ok x ∧ P x := by
  cases r <;> simp [WP.spec_ok, WP.spec_div, WP.spec_vis] at h
  exact ⟨_, rfl, h⟩

theorem get_set {α : Type} (xs : List α) (i : Nat) (v : α) (hi : i < xs.length)
    (j : Nat) : (xs.set i v)[j]? = if j = i then some v else xs[j]? := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih => cases i <;> cases j <;> simp_all [List.set]

theorem successor {i n : Std.Usize} (hi : i < n) :
    ∃ j, (i + 1#usize : Result Std.Usize) = ok j ∧ j.val = i.val + 1 :=
  returns (by step*)

theorem wide_val (x : Std.U64) :
    (core.convert.num.FromU128U64.from x).val = x.val := by scalar_tac

theorem test_and (p q : Prop) [Decidable p] [Decidable q] :
    (if decide p = true then ok (decide q) else ok false : Result Bool) =
      ok (decide (p ∧ q)) := by
  by_cases h : p <;> simp [h]

theorem eq_and {a b : Result Bool} {P Q : Prop}
    (ha : a ⦃ x => x = true ↔ P ⦄) (hb : b ⦃ x => x = true ↔ Q ⦄) :
    (do let x ← a; if x then b else ok false) ⦃ x => x = true ↔ P ∧ Q ⦄ := by
  obtain ⟨x, hx, hp⟩ := returns ha
  cases x <;> simp [hx, WP.spec_ok, ← hp]
  exact hb

theorem ne_and {a b : Result Bool} {P Q : Prop}
    (ha : a ⦃ x => x = false ↔ P ⦄) (hb : b ⦃ x => x = true ↔ Q ⦄) :
    (do let x ← a; if x then ok false else b) ⦃ x => x = true ↔ P ∧ Q ⦄ := by
  obtain ⟨x, hx, hp⟩ := returns ha
  cases x <;> simp [hx, WP.spec_ok, ← hp]
  exact hb

theorem ne_of_eq {α : Type} (inst : core.cmp.PartialEq α α) (a b : α)
    (p : Prop) [Decidable p] (h : inst.eq a b = ok (decide p)) :
    core.cmp.PartialEq.ne.trait_default inst a b ⦃ r => r = true ↔ ¬ p ⦄ := by
  change (inst.eq a b >>= fun v => ok (!v)) ⦃ r => r = true ↔ ¬ p ⦄
  rw [h]
  by_cases hp : p <;> simp [hp, WP.spec_ok]

theorem ne_spec {α : Type} (inst : core.cmp.PartialEq α α) (x y : α)
    {P : Prop} (h : inst.eq x y ⦃ b => b = true ↔ P ⦄) :
    core.cmp.PartialEq.ne.trait_default inst x y ⦃ b => b = false ↔ P ⦄ := by
  change (do let b ← inst.eq x y; ok (!b)) ⦃ r => r = false ↔ P ⦄
  obtain ⟨b, hb, hp⟩ := returns h
  cases b <;> simp [hb, WP.spec_ok, ← hp]

theorem bound_test (inst : core.cmp.PartialEq Std.U64 Std.U64)
    (h : ∀ x y, inst.eq x y = ok (decide (x = y))) (a b : Bound Std.U64) :
    Bound.Insts.CoreCmpPartialEqBound.eq inst a b =
      ok (decide (toBound a = toBound b)) := by
  cases a <;> cases b <;>
    simp [Bound.Insts.CoreCmpPartialEqBound.eq, Bound.read_discriminant,
      core.cmp.impls.PartialEqShared.eq, h, toBound, UScalar.eq_equiv]

theorem overlay_eq_decide (a b : Overlay) :
    Overlay.Insts.CoreCmpPartialEqOverlay.eq a b =
      ok (decide (toOverlay a = toOverlay b)) := by
  have hl := bound_test Lots.Insts.CoreCmpPartialEqLots (fun _ _ => rfl)
  have hm := bound_test Millis.Insts.CoreCmpPartialEqMillis (fun _ _ => rfl)
  have hd := bound_test CentiBp.Insts.CoreCmpPartialEqCentiBp (fun _ _ => rfl)
  simp only [Overlay.Insts.CoreCmpPartialEqOverlay.eq, hl, hm, hd, bind_ok, test_and]
  simp [toOverlay]

theorem overlay_eq_spec (x y : Overlay) :
    Overlay.Insts.CoreCmpPartialEqOverlay.eq x y
      ⦃ b => b = true ↔ toOverlay x = toOverlay y ⦄ := by
  simp [overlay_eq_decide x y, WP.spec_ok]

theorem overlay_ne_spec (a b : Overlay) :
    core.cmp.PartialEq.ne.trait_default Overlay.Insts.CoreCmpPartialEqOverlay a b
      ⦃ v => v = true ↔ toOverlay a ≠ toOverlay b ⦄ :=
  ne_of_eq _ a b _ (overlay_eq_decide a b)

theorem overlay_ne_false (x y : Overlay) :
    core.cmp.PartialEq.ne.trait_default Overlay.Insts.CoreCmpPartialEqOverlay x y
      ⦃ b => b = false ↔ toOverlay x = toOverlay y ⦄ :=
  ne_spec Overlay.Insts.CoreCmpPartialEqOverlay x y (overlay_eq_spec x y)

theorem lease_live_spec (s : Source) (now : Millis) :
    handoff.lease_live s now ⦃ r => r = true ↔ now.val ≤ s.published_at.val + s.lease.val ⦄ := by
  unfold handoff.lease_live
  simp only [lift, bind_ok]
  step as ⟨endpoint, he⟩
  simp only [decide_eq_true_eq]
  constructor <;> intro h <;> scalar_tac

theorem lease_live_eq (s : Source) (now : Millis) :
    handoff.lease_live s now = ok (decide (now.val ≤ s.published_at.val + s.lease.val)) := by
  obtain ⟨b, hb, he⟩ := returns (lease_live_spec s now)
  rw [hb]
  cases b <;> simp_all

end Support
