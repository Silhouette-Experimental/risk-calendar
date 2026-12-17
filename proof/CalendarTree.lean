import Admission
import RiskCalendar.EventAggregation

open Aeneas Aeneas.Std Result

namespace CalendarTree

open Bridge maker_risk maker_risk.schedule

private theorem returns {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ x => P x ⦄) : ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact False.elim ((WP.spec_vis e k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

theorem bound_eq (a b : Bound Std.U64) : toBound a = toBound b ↔ a = b := by
  cases a <;> cases b <;> simp [toBound, UScalar.eq_equiv]

theorem overlay_eq (a b : Overlay) : toOverlay a = toOverlay b ↔ a = b := by
  cases a
  cases b
  simp [toOverlay, bound_eq]

/-- The distance field of an adjustment is an increase, not an absolute floor. -/
def adjustment (s : risk_calendar.AdjustmentStep) : Risk.Overlay :=
  ⟨toBound s.band, toBound s.gross, toBound s.clip, toBound s.validity, toBound s.excess_dist⟩

theorem adjustment_spec (s : risk_calendar.AdjustmentStep) :
    risk_calendar.AdjustmentStep.adjustment s ⦃ o => toOverlay o = adjustment s ⦄ := by
  unfold risk_calendar.AdjustmentStep.adjustment
  apply (WP.spec_ok _).mpr
  rfl

/-- Finite overflow saturates at the largest finite distance. Infinity is absorbing. -/
theorem add_excess_spec (a b : Bound CentiBp) :
    risk_calendar.add_excess a b ⦃ d =>
      toBound d = RiskCalendar.Events.add U64.max (toBound a) (toBound b) ⦄ := by
  cases a <;> cases b <;>
    simp only [risk_calendar.add_excess, WP.spec_ok, toBound, RiskCalendar.Events.add]
  rename_i x y
  have hmax : core.num.U64.MAX.val = U64.max := by
    rw [U64.max_eq]
    unfold core.num.U64.MAX U64.rMax UScalar.val UScalar.ofNat
    rfl
  step as ⟨room, hroom⟩
  split
  · have hfit : x.val + y.val ≤ U64.max := by scalar_tac
    step as ⟨sum, hsum⟩
    have hs : sum.val = x.val + y.val := by scalar_tac
    simp only [Nat.min_eq_right hfit, hs]
  · have hover : U64.max ≤ x.val + y.val := by scalar_tac
    simp only [WP.spec_ok, Nat.min_eq_left hover, hmax]

theorem add_excess_iff (a b d : Bound CentiBp) :
    risk_calendar.add_excess a b = ok d ↔
      toBound d = RiskCalendar.Events.add U64.max (toBound a) (toBound b) := by
  constructor
  · intro h
    have he := of_spec (add_excess_spec a b) h
    exact he
  · intro hd
    obtain ⟨x, hx, he⟩ := returns (add_excess_spec a b)
    rw [(bound_eq d x).mp (hd.trans he.symm)]
    exact hx

/-! ## One-based trees in a shared workspace -/

abbrev Cells := Nat → Risk.Overlay

def view (t : Slice Overlay) (k : Nat) : Risk.Overlay :=
  ((t.val[k]?).map toOverlay).getD Risk.free

def put (a : Cells) (k : Nat) (v : Risk.Overlay) : Cells := fun j =>
  if j = k then v else a j

/-- Only the tree at offset zero adds the increases of distinct catalysts. -/
def combine (off : Nat) (l r : Risk.Overlay) : Risk.Overlay :=
  if off = 0 then RiskCalendar.Events.stack U64.max l r else Risk.join l r

theorem combine_top (l r : Risk.Overlay) :
    combine 0 l r = RiskCalendar.Events.stack U64.max l r := rfl

theorem combine_cluster {off : Nat} (h : off ≠ 0) (l r : Risk.Overlay) :
    combine off l r = Risk.join l r := by simp [combine, h]

def children (off p : Nat) (a : Cells) : Risk.Overlay :=
  combine off (a (off + 2 * p)) (a (off + (2 * p + 1)))

def refresh (off p : Nat) (a : Cells) : Cells :=
  put a (off + p) (children off p a)

/-- Recompute the strict ancestors of an already written node, bottom up. -/
def rebuild (off i : Nat) (a : Cells) : Cells :=
  if _h : 1 < i then rebuild off (i / 2) (refresh off (i / 2) a) else a
termination_by i
decreasing_by omega

def replace (off i : Nat) (a : Cells) (v : Risk.Overlay) : Cells :=
  rebuild off i (put a (off + i) v)

inductive Above : Nat → Nat → Prop where
  | parent {i : Nat} (hi : 1 < i) : Above i (i / 2)
  | higher {i p : Nat} (hi : 1 < i) (h : Above (i / 2) p) : Above i p

theorem Above.bounds {i p : Nat} (h : Above i p) : 0 < p ∧ p < i := by
  induction h <;> omega

theorem Above.up {i p : Nat} (h : Above i p) (hp : 1 < p) : Above i (p / 2) := by
  induction h with
  | parent hi => exact .higher hi (.parent hp)
  | higher hi _ ih => exact .higher hi (ih hp)

theorem rebuild_other (off i : Nat) (a : Cells) (k : Nat)
    (h : ∀ p, Above i p → k ≠ off + p) : rebuild off i a k = a k := by
  rw [rebuild]
  split
  · next hi =>
    rw [rebuild_other off (i / 2) (refresh off (i / 2) a) k
      (fun p hp => h p (.higher hi hp))]
    simp only [refresh, put, ite_eq_right (h _ (.parent hi))]
  · rfl
termination_by i
decreasing_by omega

theorem rebuild_ge (off i : Nat) (a : Cells) (k : Nat) (hk : off + i ≤ k) :
    rebuild off i a k = a k := by
  apply rebuild_other
  intro p hp
  have := hp.bounds
  omega

theorem replace_at (off i : Nat) (a : Cells) (v : Risk.Overlay) :
    replace off i a v (off + i) = v := by
  unfold replace
  rw [rebuild_ge off i _ (off + i) (Nat.le_refl _)]
  simp [put]

theorem replace_other (off i : Nat) (a : Cells) (v : Risk.Overlay) (k : Nat)
    (hne : k ≠ off + i) (ha : ∀ p, Above i p → k ≠ off + p) :
    replace off i a v k = a k := by
  unfold replace
  rw [rebuild_other off i _ k ha]
  simp only [put, ite_eq_right hne]

/-- Every recomputed parent uses its two final children, even after saturation. -/
theorem rebuild_parent {i p : Nat} (h : Above i p) (off : Nat) (a : Cells) :
    rebuild off i a (off + p) = children off p (rebuild off i a) := by
  induction h generalizing a with
  | @parent i hi =>
    rw [rebuild, dite_eq_left hi]
    have hp : 0 < i / 2 := by omega
    generalize i / 2 = q at hp ⊢
    unfold children
    rw [rebuild_ge off q _ (off + q) (by omega),
      rebuild_ge off q _ (off + 2 * q) (by omega),
      rebuild_ge off q _ (off + (2 * q + 1)) (by omega)]
    simp only [refresh, put, children, ite_true,
      ite_eq_right (show off + 2 * q ≠ off + q by omega),
      ite_eq_right (show off + (2 * q + 1) ≠ off + q by omega)]
  | higher hi _ ih =>
    rw [rebuild, dite_eq_left hi]
    exact ih _

theorem replace_parent {i p : Nat} (h : Above i p) (off : Nat) (a : Cells)
    (v : Risk.Overlay) :
    replace off i a v (off + p) = children off p (replace off i a v) :=
  rebuild_parent h off (put a (off + i) v)

private theorem replace_index (off i j : Nat) (a : Cells) (v : Risk.Overlay)
    (hne : j ≠ i) (ha : ¬ Above i j) :
    replace off i a v (off + j) = a (off + j) := by
  refine replace_other off i a v _ (by omega) ?_
  intro p hp he
  have hj : j = p := by omega
  subst j
  exact ha hp

theorem replace_leaf {n i j : Nat} (hi : i < 2 * n) (hj : n ≤ j) (off : Nat)
    (a : Cells) (v : Risk.Overlay) :
    replace off i a v (off + j) = if j = i then v else a (off + j) := by
  split
  · next he => subst j; exact replace_at off i a v
  · next he =>
    apply replace_index off i j a v he
    intro h
    cases h with
    | parent => omega
    | higher _ hp =>
      have := hp.bounds
      omega

/-- Internal nodes are 1 through n-1. Leaves are n through 2*n-1. -/
def Consistent (off n : Nat) (a : Cells) : Prop :=
  ∀ p, 0 < p → p < n → a (off + p) = children off p a

theorem consistent_replace {off n i : Nat} {a : Cells} (ht : Consistent off n a)
    (hi : n ≤ i) (v : Risk.Overlay) : Consistent off n (replace off i a v) := by
  intro p hp hpn
  by_cases ha : Above i p
  · exact replace_parent ha off a v
  have keep (j : Nat) (hj : 1 < j) (he : j / 2 = p) :
      replace off i a v (off + j) = a (off + j) := by
    have hn : ¬ Above i (j / 2) := by rw [he]; exact ha
    apply replace_index
    · intro h
      subst i
      exact hn (.parent hj)
    · intro h
      exact hn (h.up hj)
  rw [replace_index off i p a v (by omega) ha, ht p hp hpn]
  unfold children
  rw [keep (2 * p) (by omega) (by omega), keep (2 * p + 1) (by omega) (by omega)]

/-- Evaluate a subtree from its leaves alone. This also covers non-power-of-two sizes. -/
def foldTree (off n : Nat) (leaf : Cells) (p : Nat) : Risk.Overlay :=
  if _h : 0 < p ∧ p < n then
    combine off (foldTree off n leaf (2 * p)) (foldTree off n leaf (2 * p + 1))
  else leaf p
termination_by n - p
decreasing_by all_goals omega

theorem node_fold {off n : Nat} {a leaf : Cells} (ht : Consistent off n a)
    (hl : ∀ j, n ≤ j → j < 2 * n → a (off + j) = leaf j)
    (p : Nat) (hp : 0 < p) (hb : p < 2 * n) :
    a (off + p) = foldTree off n leaf p := by
  rw [foldTree]
  split
  · next h =>
    rw [ht p hp h.2, children,
      node_fold ht hl (2 * p) (by omega) (by omega),
      node_fold ht hl (2 * p + 1) (by omega) (by omega)]
  · exact hl p (by omega) hb
termination_by n - p
decreasing_by all_goals omega

theorem root_after_replace {off n i : Nat} {a : Cells} (ht : Consistent off n a)
    (hi : n ≤ i) (hb : i < 2 * n) (v : Risk.Overlay) :
    replace off i a v (off + 1) =
      foldTree off n (fun j => if j = i then v else a (off + j)) 1 := by
  refine node_fold (consistent_replace ht hi v) ?_ 1 (by omega) (by omega)
  intro j hj _
  exact replace_leaf hb hj off a v

/-! ## Slice operations and the extracted update loop -/

theorem view_get (t : Slice Overlay) (k : Nat) (hk : k < t.val.length) :
    view t k = toOverlay t.val[k] := by
  simp [view, List.getElem?_eq_getElem hk]

private theorem read_spec (t : Slice Overlay) (i : Std.Usize) (hi : i.val < t.val.length) :
    Slice.index_usize t i ⦃ x => toOverlay x = view t i.val ⦄ := by
  rw [view_get t i.val hi]
  step
  simp_all

private theorem get_set (xs : List Overlay) (i : Nat) (v : Overlay)
    (hi : i < xs.length) (j : Nat) :
    (xs.set i v)[j]? = if j = i then some v else xs[j]? := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih => cases i <;> cases j <;> simp_all [List.set]

private theorem write_spec (t : Slice Overlay) (i : Std.Usize) (v : Overlay)
    (hi : i.val < t.val.length) :
    Slice.update t i v ⦃ u =>
      u.val.length = t.val.length ∧ view u = put (view t) i.val (toOverlay v) ⦄ := by
  have h : Slice.update t i v ⦃ u => u.val = t.val.set i.val v ⦄ := by
    step
    simp_all
  refine WP.spec_mono h ?_
  intro u hu
  constructor
  · rw [hu, List.length_set]
  · funext k
    unfold view put
    rw [hu, get_set t.val i.val v hi k]
    by_cases he : k = i.val <;> simp [he]

/-- The sibling pair containing the starting node bounds every access on the path. -/
theorem path_bound {off i n len : Nat} (hs : off + 2 * n ≤ len) (hi : i < 2 * n) :
    off + 2 * (i / 2) + 1 < len := by omega

private theorem update_body_spec (t : Slice Overlay) (off j : Std.Usize)
    (hb : off.val + 2 * (j.val / 2) + 1 < t.val.length) :
    risk_calendar.update_tree_loop.body off t j ⦃ flow => match flow with
      | .done u => u = t ∧ j.val ≤ 1
      | .cont (u, p) => 1 < j.val ∧ p.val = j.val / 2 ∧
          u.val.length = t.val.length ∧ view u = refresh off.val p.val (view t) ⦄ := by
  have hsize := (Slice.len t).hBounds
  unfold risk_calendar.update_tree_loop.body
  split
  · next hgt =>
    have hj : 1 < j.val := by scalar_tac
    step as ⟨p, hp⟩
    have hpv : p.val = j.val / 2 := by scalar_tac
    have hpair : off.val + 2 * p.val + 1 < t.val.length := by omega
    step as ⟨twice, htwice⟩
    have htv : twice.val = 2 * p.val := by scalar_tac
    step as ⟨il, hil⟩
    have hilv : il.val = off.val + 2 * p.val := by scalar_tac
    step with read_spec t il (by omega) as ⟨left, hl⟩
    step as ⟨ir0, hir0⟩
    step as ⟨ir, hir⟩
    have hirv : ir.val = off.val + (2 * p.val + 1) := by scalar_tac
    step with read_spec t ir (by omega) as ⟨right, hr⟩
    rw [hilv] at hl
    rw [hirv] at hr
    step with join_maps left right as ⟨joined, hjoin⟩
    have hzero : off = 0#usize ↔ off.val = 0 := by simp [UScalar.eq_equiv]
    split
    · next hz =>
      step with add_excess_spec left.distance right.distance as ⟨d, hd⟩
      have hc : toOverlay { joined with distance := d } = children off.val p.val (view t) := by
        change { toOverlay joined with dist := toBound d } = _
        rw [hjoin, hd]
        change RiskCalendar.Events.stack U64.max (toOverlay left) (toOverlay right) = _
        rw [hl, hr, children, combine, ite_eq_left (hzero.mp hz)]
      step as ⟨k, hk⟩
      have hkv : k.val = off.val + p.val := by scalar_tac
      step with write_spec t k { joined with distance := d } (by omega) as ⟨u, hu, hv⟩
      refine ⟨hj, hpv, hu, ?_⟩
      rw [hv, hkv, hc, refresh]
    · next hn =>
      have hc : toOverlay joined = children off.val p.val (view t) := by
        rw [hjoin, hl, hr, children, combine, ite_eq_right (mt hzero.mpr hn)]
      step as ⟨k, hk⟩
      have hkv : k.val = off.val + p.val := by scalar_tac
      step with write_spec t k joined (by omega) as ⟨u, hu, hv⟩
      refine ⟨hj, hpv, hu, ?_⟩
      rw [hv, hkv, hc, refresh]
  · apply (WP.spec_ok _).mpr
    exact ⟨rfl, by scalar_tac⟩

theorem update_tree_loop_spec (tree : Slice Overlay) (off node : Std.Usize)
    (hb : off.val + 2 * (node.val / 2) + 1 < tree.val.length) :
    risk_calendar.update_tree_loop tree off node ⦃ t =>
      t.val.length = tree.val.length ∧ view t = rebuild off.val node.val (view tree) ⦄ := by
  unfold risk_calendar.update_tree_loop
  apply loop.spec_decr_nat
    (fun (z : Slice Overlay × Std.Usize) => z.2.val)
    (fun (z : Slice Overlay × Std.Usize) =>
      z.1.val.length = tree.val.length ∧
      off.val + 2 * (z.2.val / 2) + 1 < z.1.val.length ∧
      rebuild off.val z.2.val (view z.1) = rebuild off.val node.val (view tree))
  · rintro ⟨t, j⟩ ⟨hlen, hbound, he⟩
    change t.val.length = tree.val.length at hlen
    change off.val + 2 * (j.val / 2) + 1 < t.val.length at hbound
    change rebuild off.val j.val (view t) = rebuild off.val node.val (view tree) at he
    refine WP.spec_mono (update_body_spec t off j hbound) ?_
    intro flow hflow
    cases flow with
    | done u =>
      obtain ⟨hu, hj⟩ := hflow
      subst u
      rw [rebuild, dite_eq_right (Nat.not_lt_of_ge hj)] at he
      exact ⟨hlen, he⟩
    | cont z =>
      obtain ⟨u, p⟩ := z
      obtain ⟨hj, hp, hu, hv⟩ := hflow
      have hd : p.val < j.val := by omega
      have hinv : u.val.length = tree.val.length ∧
          off.val + 2 * (p.val / 2) + 1 < u.val.length ∧
          rebuild off.val p.val (view u) = rebuild off.val node.val (view tree) := by
        refine ⟨hu.trans hlen, by omega, ?_⟩
        rw [hv, hp]
        rw [rebuild, dite_eq_left hj] at he
        exact he
      constructor <;> assumption
  · exact ⟨rfl, hb, rfl⟩

/-- Exact update for arbitrary initial contents. No consistency hypothesis is needed. -/
theorem update_tree_spec (tree : Slice Overlay) (off node : Std.Usize) (value : Overlay)
    (hb : off.val + 2 * (node.val / 2) + 1 < tree.val.length) :
    risk_calendar.update_tree tree off node value ⦃ r =>
      r.2.val.length = tree.val.length ∧
      view r.2 = replace off.val node.val (view tree) (toOverlay value) ∧
      toOverlay r.1 = view r.2 (off.val + 1) ⦄ := by
  have hsize := (Slice.len tree).hBounds
  have hnode : off.val + node.val < tree.val.length := by omega
  unfold risk_calendar.update_tree
  step as ⟨i, hi⟩
  have hiv : i.val = off.val + node.val := by scalar_tac
  step with write_spec tree i value (by omega) as ⟨s, hs, hv⟩
  step with update_tree_loop_spec s off node (by omega) as ⟨u, hu, hw⟩
  step as ⟨j, hj⟩
  have hjv : j.val = off.val + 1 := by scalar_tac
  step with read_spec u j (by omega) as ⟨root, hr⟩
  refine ⟨hu.trans hs, ?_, ?_⟩
  · rw [hw, hv, hiv, replace]
  · rw [hr, hjv]

theorem update_tree_total (tree : Slice Overlay) (off node : Std.Usize) (value : Overlay)
    (hb : off.val + 2 * (node.val / 2) + 1 < tree.val.length) :
    ∃ r, risk_calendar.update_tree tree off node value = ok r ∧
      ∀ s, risk_calendar.update_tree tree off node value = ok s → s = r := by
  obtain ⟨r, hr, _⟩ := returns (update_tree_spec tree off node value hb)
  refine ⟨r, hr, ?_⟩
  intro s hs
  refine of_spec (p := fun x => x = r) ?_ hs
  rw [hr, WP.spec_ok]

/-- Unchanged model cells give equality of the original extracted overlays. -/
theorem unchanged {t u : Slice Overlay} {off i : Nat} {v : Risk.Overlay}
    (hlen : u.val.length = t.val.length) (hv : view u = replace off i (view t) v)
    (k : Nat) (hk : k < t.val.length) (hne : k ≠ off + i)
    (ha : ∀ p, Above i p → k ≠ off + p) : u.val[k]? = t.val[k]? := by
  have hku : k < u.val.length := by omega
  have he : view u k = view t k := by
    rw [hv, replace_other off i (view t) v k hne ha]
  rw [view_get u k hku, view_get t k hk] at he
  rw [List.getElem?_eq_getElem hku, List.getElem?_eq_getElem hk, (overlay_eq _ _).mp he]

/-- Outside the allocated tree, including its unused slot zero, scratch is untouched. -/
theorem outside {t u : Slice Overlay} {off i n : Nat} {v : Risk.Overlay}
    (hlen : u.val.length = t.val.length) (hv : view u = replace off i (view t) v)
    (hi : 0 < i) (hb : i < 2 * n) (k : Nat) (hk : k < t.val.length)
    (hout : k ≤ off ∨ off + 2 * n ≤ k) : u.val[k]? = t.val[k]? := by
  refine unchanged hlen hv k hk (by omega) ?_
  intro p hp
  have := hp.bounds
  omega

/-- A leaf update preserves the tree equations and returns the fold of the new leaves. -/
theorem update_tree_root_spec (tree : Slice Overlay) (off node : Std.Usize) (value : Overlay)
    (n : Nat) (hs : off.val + 2 * n ≤ tree.val.length)
    (hi : n ≤ node.val) (hb : node.val < 2 * n) (ht : Consistent off.val n (view tree)) :
    risk_calendar.update_tree tree off node value ⦃ r =>
      Consistent off.val n (view r.2) ∧
      toOverlay r.1 = foldTree off.val n
        (fun j => if j = node.val then toOverlay value else view tree (off.val + j)) 1 ⦄ := by
  refine WP.spec_mono (update_tree_spec tree off node value (path_bound hs hb)) ?_
  rintro r ⟨_, hv, hr⟩
  rw [hr, hv]
  exact ⟨consistent_replace ht hi _, root_after_replace ht hi hb _⟩

end CalendarTree
