import CalendarHeap
import CalendarTree

open Aeneas Aeneas.Std Result

namespace CalendarInput

open maker_risk maker_risk.schedule maker_risk.risk_calendar maker_risk.risk_calendar.heap

abbrev Event := RiskCalendar.Events.Event Nat Nat Nat
abbrev Revision (base : Nat) := RiskCalendar.Events.Input Nat Nat Nat U64.max base

structure Data where
  occurrences : Slice Occurrence
  steps : Slice AdjustmentStep

def toPoint (s : AdjustmentStep) : Nat × Risk.Overlay :=
  (s.from.val, CalendarTree.adjustment s)

def point (s : Slice AdjustmentStep) (i : Nat) : Nat × Risk.Overlay :=
  (s.val[i]?.map toPoint).getD (0, Risk.free)

def cursor (xs : List Cursor) (i : Nat) : Cursor :=
  xs[i]?.getD ⟨0#u64, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize⟩

theorem cursor_eq {xs : List Cursor} {i : Nat} (hi : i < xs.length) :
    cursor xs i = xs[i] := by
  simp [cursor, List.getElem?_eq_getElem hi]

theorem point_eq (s : Slice AdjustmentStep) (i : Nat) (hi : i < s.val.length) :
    point s i = toPoint s.val[i] := by
  simp [point, List.getElem?_eq_getElem hi]

theorem point_bounded (s : Slice AdjustmentStep) (i : Nat) :
    RiskCalendar.Events.representable U64.max (point s i).2.dist := by
  unfold point
  cases s.val[i]? with
  | none => exact Nat.zero_le _
  | some a =>
    change RiskCalendar.Events.representable U64.max (Bridge.toBound a.excess_dist)
    cases a.excess_dist with
    | Unbounded => trivial
    | Finite x =>
      change x.val ≤ U64.max
      scalar_tac

theorem adjustment_maps (s : AdjustmentStep) :
    AdjustmentStep.adjustment s ⦃ o => Bridge.toOverlay o = (toPoint s).2 ⦄ :=
  CalendarTree.adjustment_spec s

/-- A window has exactly the declared length. Bounds are checked separately,
so a truncated final window cannot become a shorter valid occurrence. -/
def window (s : Slice AdjustmentStep) (start count : Nat) : RiskCalendar.Events.Schedule :=
  (List.range count).map (fun j => point s (start + j))

theorem window_length (s : Slice AdjustmentStep) (start count : Nat) :
    (window s start count).length = count := by simp [window]

theorem window_get (s : Slice AdjustmentStep) (start count j : Nat)
    (hj : j < (window s start count).length) :
    (window s start count)[j] = point s (start + j) := by
  simp [window]

def Ordered (s : Slice AdjustmentStep) (start stop : Nat) : Prop :=
  ∀ i j, start ≤ i → i < j → j < stop → (point s i).1 < (point s j).1

private theorem ordered_extend {s : Slice AdjustmentStep} {start j : Nat}
    (h : Ordered s start j)
    (hl : (point s (j - 1)).1 < (point s j).1) : Ordered s start (j + 1) := by
  intro a b ha hab hb
  by_cases he : b = j
  · subst b
    by_cases e : a = j - 1
    · rw [e]; exact hl
    · exact Nat.lt_trans (h a (j - 1) ha (by omega) (by omega)) hl
  · exact h a b ha hab (by omega)

namespace Data

abbrev size (d : Data) := d.occurrences.val.length

def record (d : Data) (i : Nat) : Occurrence :=
  d.occurrences.val[i]?.getD ⟨0#u64, 0#u64, 0#u64, 0#usize⟩

theorem record_eq (d : Data) (i : Nat) (hi : i < d.size) :
    d.record i = d.occurrences.val[i] := by
  simp [record, List.getElem?_eq_getElem hi]

def offset (d : Data) : Nat → Nat
  | 0 => 0
  | i + 1 => offset d i + (d.record i).step_count.val

def row (d : Data) (i : Nat) : Event :=
  let o := d.record i
  ⟨o.id.val, o.kind.val, o.catalyst.val, window d.steps (d.offset i) o.step_count.val⟩

def events (d : Data) : List Event := (List.range d.size).map d.row

def named (d : Data) (c : Cursor) : Event := d.row c.record.val

def entry (d : Data) (xs : List Cursor) (i : Nat) : Event := d.named (cursor xs i)

def Good (d : Data) (i : Nat) : Prop :=
  0 < (d.record i).step_count.val ∧ d.offset (i + 1) ≤ d.steps.val.length ∧
    (point d.steps (d.offset i)).1 = 0 ∧ Ordered d.steps (d.offset i) (d.offset (i + 1))

def Flat (d : Data) : Prop :=
  (∀ i, i < d.size → d.Good i) ∧ d.offset d.size = d.steps.val.length

def Decodes (d : Data) (es : List Event) : Prop := d.Flat ∧ es = d.events

def Agrees (d : Data) : Prop :=
  ∀ e ∈ d.events, ∀ f ∈ d.events, e.id = f.id → e = f

def Conflict (d : Data) : Prop :=
  ∃ e ∈ d.events, ∃ f ∈ d.events, e.id = f.id ∧ e ≠ f

theorem mem_events (d : Data) (e : Event) :
    e ∈ d.events ↔ ∃ i, i < d.size ∧ d.row i = e := by
  simp only [events, List.mem_map, List.mem_range]

theorem events_length (d : Data) : d.events.length = d.size := by simp [events]

theorem row_length (d : Data) (i : Nat) :
    (d.row i).steps.length = (d.record i).step_count.val := by
  exact window_length _ _ _

theorem offset_mono (d : Data) {i j : Nat} (h : i ≤ j) : d.offset i ≤ d.offset j := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases he : i = j + 1
    · rw [he]
    · rw [offset]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem ranges_disjoint (d : Data) {i j : Nat} (h : i < j) :
    d.offset i + (d.record i).step_count.val ≤ d.offset j :=
  d.offset_mono (show i + 1 ≤ j from h)

theorem good_steps (d : Data) {i : Nat} (h : d.Good i) :
    RiskCalendar.Events.ValidSteps U64.max (d.row i).steps := by
  obtain ⟨hp, _, hz, ho⟩ := h
  change RiskCalendar.Events.ValidSteps U64.max
    (window d.steps (d.offset i) (d.record i).step_count.val)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold RiskCalendar.Events.starts window
    apply List.mem_map.mpr
    refine ⟨point d.steps (d.offset i), ?_, hz⟩
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr hp, by simp⟩
  · apply List.pairwise_iff_getElem.mpr
    intro a b ha hb hab
    have hb' : b < (d.record i).step_count.val := by
      simpa [RiskCalendar.Events.starts, window] using hb
    simp only [RiskCalendar.Events.starts, window, List.getElem_map, List.getElem_range]
    apply ho _ _ (by omega) (by omega)
    rw [offset]
    omega
  · intro p hm
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
    exact point_bounded _ _

theorem conflict_iff (d : Data) : d.Conflict ↔ ¬ d.Agrees := by
  constructor
  · rintro ⟨e, he, f, hf, hid, hne⟩ ha
    exact hne (ha e he f hf hid)
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    intro e he f hf hid
    exact Classical.byContradiction fun hne => hn ⟨e, he, f, hf, hid, hne⟩

theorem wellFormed_iff (d : Data) (b : CentiBp) (hf : d.Flat) :
    RiskCalendar.Events.WellFormed U64.max b.val d.events ↔ d.Agrees := by
  refine ⟨fun h => h.2.2, fun ha => ⟨by scalar_tac, ?_, ha⟩⟩
  intro e he
  obtain ⟨i, hi, rfl⟩ := (d.mem_events e).mp he
  exact d.good_steps (hf.1 i hi)

theorem model_none_iff (d : Data) (b : CentiBp) (hf : d.Flat) :
    RiskCalendar.Events.validate U64.max b.val d.events = none ↔ d.Conflict := by
  rw [RiskCalendar.Events.validate_none_iff, d.wellFormed_iff b hf, d.conflict_iff]

theorem model_some (d : Data) (b : CentiBp) (hf : d.Flat) (ha : d.Agrees) :
    ∃ p : Revision b.val, RiskCalendar.Events.validate U64.max b.val d.events = some p := by
  cases h : RiskCalendar.Events.validate U64.max b.val d.events with
  | none => exact ((d.conflict_iff.mp ((d.model_none_iff b hf).mp h)) ha).elim
  | some p => exact ⟨p, rfl⟩

/-- The original record index remains the identity of a cursor through both sorts. -/
def Refers (d : Data) (c : Cursor) : Prop :=
  c.record.val < d.size ∧ c.next.val = d.offset c.record.val ∧
    c.end.val = d.offset (c.record.val + 1)

theorem Refers.bounds {d : Data} {c : Cursor} (h : d.Refers c) (hf : d.Flat) :
    c.next.val < c.end.val ∧ c.end.val ≤ d.steps.val.length ∧
    c.next.val + (d.record c.record.val).step_count.val = c.end.val ∧
    (point d.steps c.next.val).1 = 0 ∧ Ordered d.steps c.next.val c.end.val := by
  obtain ⟨hi, hn, he⟩ := h
  obtain ⟨hp, hb, hz, ho⟩ := hf.1 _ hi
  rw [hn, he]
  exact ⟨by rw [offset]; omega, hb, rfl, hz, ho⟩

theorem Refers.mem {d : Data} {c : Cursor} (h : d.Refers c) :
    d.named c ∈ d.events :=
  (d.mem_events _).mpr ⟨c.record.val, h.1, rfl⟩

theorem Refers.get {d : Data} {c : Cursor} (h : d.Refers c) (j : Nat)
    (hj : j < (d.named c).steps.length) :
    (d.named c).steps[j] = point d.steps (c.next.val + j) := by
  rw [h.2.1]
  exact window_get _ _ _ _ _

def Ready (d : Data) (i : Nat) (c : Cursor) : Prop :=
  c.record.val = i ∧ c.next.val = d.offset i ∧ c.end.val = d.offset (i + 1) ∧
    c.key.val = (d.record i).id.val ∧ c.catalyst_leaf.val = 0 ∧ c.event_leaf.val = 0

def Initial (d : Data) (xs : List Cursor) : Prop :=
  ∀ i, i < d.size → d.Ready i (cursor xs i)

theorem Ready.refers {d : Data} {i : Nat} {c : Cursor} (h : d.Ready i c)
    (hi : i < d.size) : d.Refers c := by
  unfold Refers
  rw [h.1]
  exact ⟨hi, h.2.1, h.2.2.1⟩

end Data

/-! ## Slice reads and writes -/

private theorem read_point (s : Slice AdjustmentStep) (i : Std.Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i ⦃ a => toPoint a = point s i.val ⦄ := by
  rw [point_eq s i.val hi]
  step
  simp_all

private theorem read_record (d : Data) (i : Std.Usize) (hi : i.val < d.size) :
    Slice.index_usize d.occurrences i ⦃ o => o = d.record i.val ⦄ := by
  rw [d.record_eq i.val hi]
  step
  simp_all

private theorem read_cursor (h : Slice Cursor) (i : Std.Usize)
    (hi : i.val < h.val.length) :
    Slice.index_usize h i ⦃ c => c = cursor h.val i.val ⦄ := by
  rw [cursor_eq hi]
  step
  simp_all

private theorem get_set (xs : List Cursor) (i : Nat) (v : Cursor) (hi : i < xs.length)
    (j : Nat) : (xs.set i v)[j]? = if j = i then some v else xs[j]? := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih => cases i <;> cases j <;> simp_all [List.set]

structure Write (xs ys : List Cursor) (i : Nat) (v : Cursor) : Prop where
  length_eq : ys.length = xs.length
  at_index : cursor ys i = v
  other : ∀ j, j ≠ i → cursor ys j = cursor xs j

theorem write_cursor (h : Slice Cursor) (i : Std.Usize) (v : Cursor)
    (hi : i.val < h.val.length) :
    Slice.update h i v ⦃ s => Write h.val s.val i.val v ⦄ := by
  have hw : Slice.update h i v ⦃ s => s.val = h.val.set i.val v ⦄ := by
    step
    simp_all
  refine WP.spec_mono hw ?_
  intro s hs
  rw [hs]
  refine ⟨by simp, ?_, ?_⟩
  · simp [cursor, get_set _ _ _ hi]
  · intro j hj
    simp only [cursor, get_set _ _ _ hi, ite_eq_right hj]

/-! ## Validation of the flat stream -/

theorem strictly_increasing_spec (s : Slice AdjustmentStep) (start stop : Std.Usize)
    (hs : start.val < stop.val) (hb : stop.val ≤ s.val.length) :
    strictly_increasing s start stop ⦃ b => b = true ↔ Ordered s start.val stop.val ⦄ := by
  unfold strictly_increasing
  step as ⟨j, hj⟩
  have ej : j.val = start.val + 1 := by scalar_tac
  unfold strictly_increasing_loop
  apply loop.spec_decr_nat (fun (k : Std.Usize) => stop.val - k.val)
    (fun (k : Std.Usize) => start.val < k.val ∧ k.val ≤ stop.val ∧
      Ordered s start.val k.val)
  · intro k hk
    obtain ⟨hlo, hup, ho⟩ := hk
    simp only [strictly_increasing_loop.body]
    split
    · next hlt =>
      have hks : k.val < stop.val := by scalar_tac
      step as ⟨p, hp⟩
      have ep : p.val = k.val - 1 := by scalar_tac
      step with read_point s p (by omega) as ⟨a, ha⟩
      step with read_point s k (by omega) as ⟨b, hb'⟩
      have ea : a.from.val = (point s (k.val - 1)).1 := by
        rw [← ep, ← ha]; rfl
      have eb : b.from.val = (point s k.val).1 := by rw [← hb']; rfl
      split
      · next hge =>
        simp only [WP.spec_ok]
        have hbad : b.from.val ≤ a.from.val := by scalar_tac
        refine ⟨(fun h => by cases h), fun h => ?_⟩
        have := h (k.val - 1) k.val (by omega) (by omega) hks
        omega
      · next hlt' =>
        have hgood : a.from.val < b.from.val := by scalar_tac
        rw [ea, eb] at hgood
        step as ⟨k', hk'⟩
        have ek : k'.val = k.val + 1 := by scalar_tac
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [ek]
        exact ordered_extend ho hgood
    · next hge =>
      simp only [WP.spec_ok]
      have he : k.val = stop.val := by scalar_tac
      rw [he] at ho
      exact ⟨fun _ => ho, fun _ => trivial⟩
  · refine ⟨by omega, by omega, ?_⟩
    intro a b ha hab hb'
    omega

abbrev Checked := core.result.Result Unit PublishError × Slice Cursor

def Validation (d : Data) (heap : Slice Cursor) (r : Checked) : Prop :=
  r.2.val.length = heap.val.length ∧
    match r.1 with
    | .Ok _ => d.size ≤ heap.val.length ∧ d.Flat ∧ d.Initial r.2.val
    | .Err .CursorCapacity => heap.val.length < d.size ∧ r.2 = heap
    | .Err .InvalidSteps => d.size ≤ heap.val.length ∧ ¬ d.Flat
    | .Err _ => False

private structure Checking (d : Data) (cap : Nat) (h : Slice Cursor)
    (start i : Std.Usize) : Prop where
  length_eq : h.val.length = cap
  index : i.val ≤ d.size
  bound : start.val ≤ d.steps.val.length
  consumed : start.val = d.offset i.val
  good : ∀ j, j < i.val → d.Good j
  ready : ∀ j, j < i.val → d.Ready j (cursor h.val j)

set_option maxHeartbeats 1000000 in
private theorem validate_loop_spec (d : Data) (heap : Slice Cursor)
    (hcap : d.size ≤ heap.val.length) :
    validate_loop d.occurrences d.steps heap 0#usize 0#usize ⦃ r => Validation d heap r ⦄ := by
  have hoc : (Slice.len d.occurrences).val = d.size := by simp [Data.size]
  have hst : (Slice.len d.steps).val = d.steps.val.length := by simp
  unfold validate_loop
  apply loop.spec_decr_nat
    (fun ((_, _, i) : Slice Cursor × Std.Usize × Std.Usize) => d.size - i.val)
    (fun ((h, start, i) : Slice Cursor × Std.Usize × Std.Usize) =>
      Checking d heap.val.length h start i)
  · rintro ⟨h, start, i⟩ inv
    change Checking d heap.val.length h start i at inv
    have hlen := inv.length_eq
    have hi := inv.index
    have hstart := inv.bound
    have hoff := inv.consumed
    simp only [validate_loop.body]
    split
    · next hlt =>
      have hil : i.val < d.size := by scalar_tac
      have reject (bad : ¬ d.Good i.val) :
          Validation d heap (.Err .InvalidSteps, h) :=
        ⟨hlen, hcap, fun hf => bad (hf.1 _ hil)⟩
      step with read_record d i hil as ⟨o, ho⟩
      subst o
      have he : d.offset (i.val + 1) = start.val + (d.record i.val).step_count.val := by
        rw [Data.offset, hoff]
      split
      · next hz =>
        simp only [WP.spec_ok]
        have hz' : (d.record i.val).step_count.val = 0 := by scalar_tac
        exact reject (fun hg => by have := hg.1; omega)
      · next hn =>
        have hp : 0 < (d.record i.val).step_count.val := by scalar_tac
        step as ⟨room, hroom⟩
        have er : room.val = d.steps.val.length - start.val := by scalar_tac
        split
        · next hover =>
          simp only [WP.spec_ok]
          have hlarge : room.val < (d.record i.val).step_count.val := by scalar_tac
          exact reject (fun hg => by have := hg.2.1; omega)
        · next hfit =>
          have hsmall : (d.record i.val).step_count.val ≤ room.val := by scalar_tac
          have hend : d.offset (i.val + 1) ≤ d.steps.val.length := by omega
          step as ⟨stop, hstop⟩
          have estop : stop.val = d.offset (i.val + 1) := by scalar_tac
          have hs : start.val < stop.val := by omega
          step with read_point d.steps start (by omega) as ⟨a, ha⟩
          have ea : a.from.val = (point d.steps (d.offset i.val)).1 := by
            rw [← hoff, ← ha]; rfl
          split
          · next hnz =>
            simp only [WP.spec_ok]
            have hnz' : a.from.val ≠ 0 := by simpa [UScalar.eq_equiv] using hnz
            exact reject (fun hg => hnz' (ea.trans hg.2.2.1))
          · next hz =>
            have hz' : a.from.val = 0 := by simpa [UScalar.eq_equiv] using hz
            step with strictly_increasing_spec d.steps start stop hs (by omega) as ⟨b, hb⟩
            rw [hoff, estop] at hb
            split
            · next htrue =>
              have hg : d.Good i.val := ⟨hp, hend, ea.symm.trans hz', hb.mp htrue⟩
              let c : Cursor := ⟨(d.record i.val).id, i, start, stop, 0#usize, 0#usize⟩
              step with write_cursor h i c (by omega) as ⟨s, hw⟩
              step as ⟨i', hi'⟩
              have ei : i'.val = i.val + 1 := by scalar_tac
              have next : Checking d heap.val.length s stop i' := by
                refine ⟨hw.length_eq.trans hlen, by omega, by omega, by rw [ei, estop], ?_, ?_⟩
                · intro j hj
                  by_cases e : j = i.val
                  · subst j; exact hg
                  · exact inv.good _ (by omega)
                · intro j hj
                  by_cases e : j = i.val
                  · subst j
                    rw [hw.at_index]
                    exact ⟨rfl, hoff, estop, rfl, by scalar_tac, by scalar_tac⟩
                  · rw [hw.other j e]
                    exact inv.ready _ (by omega)
              exact ⟨next, by omega⟩
            · next hfalse =>
              simp only [WP.spec_ok]
              exact reject (fun hg => hfalse (hb.mpr hg.2.2.2))
    · next hge =>
      have ei : i.val = d.size := by
        apply Nat.le_antisymm hi
        rw [← hoc]
        scalar_tac
      split
      · next hne =>
        simp only [WP.spec_ok]
        have hn : start.val ≠ (Slice.len d.steps).val := by
          simpa [UScalar.eq_equiv] using hne
        refine ⟨hlen, hcap, fun hf => hn ?_⟩
        rw [hoff, ei, hf.2, hst]
      · next he =>
        simp only [WP.spec_ok]
        have hs : start.val = (Slice.len d.steps).val := by
          simpa [UScalar.eq_equiv] using he
        refine ⟨hlen, hcap, ⟨?_, ?_⟩, ?_⟩
        · intro j hj; exact inv.good j (by omega)
        · rw [← ei, ← hoff, hs, hst]
        · intro j hj; exact inv.ready j (by omega)
  · have hz : (0#usize).val = 0 := by scalar_tac
    refine ⟨rfl, by omega, by omega, ?_, ?_, ?_⟩
    · rw [hz]; rfl
    · intro j hj; omega
    · intro j hj; omega

/-- Cursor capacity is checked before any input is read. All other validation
failures are exactly failures of the flat-stream predicate. -/
theorem validate_spec (d : Data) (heap : Slice Cursor) :
    risk_calendar.validate d.occurrences d.steps heap ⦃ r => Validation d heap r ⦄ := by
  have ho : (Slice.len d.occurrences).val = d.size := by simp [Data.size]
  have hh : (Slice.len heap).val = heap.val.length := by simp
  simp only [risk_calendar.validate]
  split
  · next h =>
    simp only [WP.spec_ok]
    have hlt : (Slice.len heap).val < (Slice.len d.occurrences).val := by scalar_tac
    rw [hh, ho] at hlt
    exact ⟨rfl, hlt, rfl⟩
  · next h =>
    apply validate_loop_spec d heap
    rw [← ho, ← hh]
    scalar_tac

private theorem returns {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ x => P x ⦄) : ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact False.elim ((WP.spec_vis e k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

theorem validate_success (d : Data) (heap : Slice Cursor) (hf : d.Flat)
    (hc : d.size ≤ heap.val.length) :
    ∃ h, risk_calendar.validate d.occurrences d.steps heap = ok (.Ok (), h) ∧
      h.val.length = heap.val.length ∧ d.Initial h.val := by
  obtain ⟨⟨r, h⟩, hr, hl, hv⟩ := returns (validate_spec d heap)
  cases r with
  | Ok u => cases u; exact ⟨h, hr, hl, hv.2.2⟩
  | Err e =>
    cases e with
    | CursorCapacity => exact (Nat.not_lt_of_ge hc hv.1).elim
    | InvalidSteps => exact (hv.2 hf).elim
    | ConflictingOccurrence | TreeCapacity | OutputCapacity => exact False.elim hv

/-! ## Exact equality of replays -/

def SamePoints (s : Slice AdjustmentStep) (a b n : Nat) : Prop :=
  ∀ i, i < n → point s (a + i) = point s (b + i)

theorem window_eq_iff (s : Slice AdjustmentStep) (a b m n : Nat) :
    window s a m = window s b n ↔ m = n ∧ SamePoints s a b m := by
  constructor
  · intro h
    have he := congrArg List.length h
    simp only [window_length] at he
    subst n
    refine ⟨rfl, ?_⟩
    intro i hi
    have ha : i < (window s a m).length := by rw [window_length]; exact hi
    have hb : i < (window s b m).length := by rw [window_length]; exact hi
    have hh := congrArg (fun xs : RiskCalendar.Events.Schedule => xs[i]?) h
    simp only [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
      window_get, Option.some.injEq] at hh
    exact hh
  · rintro ⟨rfl, h⟩
    unfold window
    apply List.map_congr_left
    intro i hi
    exact h i (List.mem_range.mp hi)

def SameRecord (a b : Occurrence) : Prop :=
  a.id.val = b.id.val ∧ a.kind.val = b.kind.val ∧ a.catalyst.val = b.catalyst.val ∧
    a.step_count.val = b.step_count.val

instance (a b : Occurrence) : Decidable (SameRecord a b) := by
  unfold SameRecord
  infer_instance

theorem named_eq_iff (d : Data) {a b : Cursor} (ha : d.Refers a) (hb : d.Refers b) :
    d.named a = d.named b ↔
      SameRecord (d.record a.record.val) (d.record b.record.val) ∧
      SamePoints d.steps a.next.val b.next.val (d.record a.record.val).step_count.val := by
  rw [ha.2.1, hb.2.1]
  simp only [Data.named, Data.row, RiskCalendar.Events.Event.mk.injEq, SameRecord,
    window_eq_iff, and_assoc]

private theorem test_and (p q : Prop) [Decidable p] [Decidable q] :
    (if decide p = true then ok (decide q) else ok false : Result Bool) =
      ok (decide (p ∧ q)) := by
  by_cases h : p <;> simp [h]

private theorem ne_of_eq {α : Type} (inst : core.cmp.PartialEq α α) (a b : α)
    (p : Prop) [Decidable p] (h : inst.eq a b = ok (decide p)) :
    core.cmp.PartialEq.ne.trait_default inst a b ⦃ r => r = true ↔ ¬ p ⦄ := by
  change (inst.eq a b >>= fun v => ok (!v)) ⦃ r => r = true ↔ ¬ p ⦄
  rw [h]
  by_cases hp : p <;> simp [hp, WP.spec_ok]

theorem record_ne_spec (a b : Occurrence) :
    core.cmp.PartialEq.ne.trait_default Occurrence.Insts.CoreCmpPartialEqOccurrence a b
      ⦃ r => r = true ↔ ¬ SameRecord a b ⦄ := by
  apply ne_of_eq
  change Occurrence.Insts.CoreCmpPartialEqOccurrence.eq a b = _
  simp only [Occurrence.Insts.CoreCmpPartialEqOccurrence.eq,
    OccurrenceId.Insts.CoreCmpPartialEqOccurrenceId.eq,
    KindId.Insts.CoreCmpPartialEqKindId.eq,
    CatalystId.Insts.CoreCmpPartialEqCatalystId.eq, bind_ok, test_and]
  simp [SameRecord, UScalar.eq_equiv]

private theorem bound_test (inst : core.cmp.PartialEq Std.U64 Std.U64)
    (h : ∀ x y, inst.eq x y = ok (decide (x = y))) (a b : Bound Std.U64) :
    Bound.Insts.CoreCmpPartialEqBound.eq inst a b =
      ok (decide (Bridge.toBound a = Bridge.toBound b)) := by
  cases a <;> cases b <;>
    simp [Bound.Insts.CoreCmpPartialEqBound.eq, Bound.read_discriminant,
      core.cmp.impls.PartialEqShared.eq, h, Bridge.toBound, UScalar.eq_equiv]

theorem point_ne_spec (a b : AdjustmentStep) :
    core.cmp.PartialEq.ne.trait_default AdjustmentStep.Insts.CoreCmpPartialEqAdjustmentStep a b
      ⦃ r => r = true ↔ toPoint a ≠ toPoint b ⦄ := by
  apply ne_of_eq
  change AdjustmentStep.Insts.CoreCmpPartialEqAdjustmentStep.eq a b = _
  have hl := bound_test Lots.Insts.CoreCmpPartialEqLots (fun _ _ => rfl)
  have hm := bound_test Millis.Insts.CoreCmpPartialEqMillis (fun _ _ => rfl)
  have hd := bound_test CentiBp.Insts.CoreCmpPartialEqCentiBp (fun _ _ => rfl)
  simp only [AdjustmentStep.Insts.CoreCmpPartialEqAdjustmentStep.eq,
    Millis.Insts.CoreCmpPartialEqMillis.eq, hl, hm, hd, bind_ok, test_and]
  simp [toPoint, CalendarTree.adjustment, UScalar.eq_equiv]

set_option maxHeartbeats 1000000 in
theorem identical_loop_spec (s : Slice AdjustmentStep) (a b : Std.Usize) (o : Occurrence)
    (ha : a.val + o.step_count.val ≤ s.val.length)
    (hb : b.val + o.step_count.val ≤ s.val.length) :
    identical_loop s a b o 0#usize ⦃ r =>
      r = true ↔ SamePoints s a.val b.val o.step_count.val ⦄ := by
  have hsize := (Slice.len s).hBounds
  unfold identical_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => o.step_count.val - i.val)
    (fun (i : Std.Usize) => i.val ≤ o.step_count.val ∧ SamePoints s a.val b.val i.val)
  · intro i hi
    obtain ⟨hle, same⟩ := hi
    simp only [identical_loop.body]
    split
    · next hlt =>
      have hil : i.val < o.step_count.val := by scalar_tac
      step as ⟨j, hj⟩
      have ej : j.val = a.val + i.val := by scalar_tac
      step with read_point s j (by omega) as ⟨x, hx⟩
      step as ⟨k, hk⟩
      have ek : k.val = b.val + i.val := by scalar_tac
      step with read_point s k (by omega) as ⟨y, hy⟩
      step with point_ne_spec x y as ⟨v, hv⟩
      rw [hx, hy, ej, ek] at hv
      split
      · next hne =>
        simp only [WP.spec_ok]
        exact ⟨(fun h => by cases h), fun h => (hv.mp hne (h _ hil)).elim⟩
      · next he =>
        have eq : point s (a.val + i.val) = point s (b.val + i.val) :=
          Classical.byContradiction (fun hn => he (hv.mpr hn))
        step as ⟨i', hi'⟩
        have ei : i'.val = i.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        intro u hu
        by_cases e : u = i.val
        · subst u; exact eq
        · exact same _ (by omega)
    · next hge =>
      simp only [WP.spec_ok]
      have e : i.val = o.step_count.val := by scalar_tac
      rw [e] at same
      exact ⟨fun _ => same, fun _ => trivial⟩
  · have hz : (0#usize).val = 0 := by scalar_tac
    refine ⟨by omega, ?_⟩
    intro i hi
    omega

/-- Metadata includes the kind, catalyst and count. Point equality includes
all four caps, the increase and its timestamp, not just the event trajectory. -/
theorem identical_spec (d : Data) (hf : d.Flat) (a b : Cursor)
    (ha : d.Refers a) (hb : d.Refers b) :
    identical d.occurrences d.steps a b ⦃ r => r = true ↔ d.named a = d.named b ⦄ := by
  have xa := ha.bounds hf
  have xb := hb.bounds hf
  have h₁ := xa.2.1
  have h₂ := xb.2.1
  have ea := xa.2.2.1
  have eb := xb.2.2.1
  unfold identical
  step with read_record d a.record ha.1 as ⟨x, hx⟩
  step with read_record d b.record hb.1 as ⟨y, hy⟩
  subst x
  subst y
  step with record_ne_spec _ _ as ⟨v, hv⟩
  split
  · next hne =>
    simp only [WP.spec_ok]
    exact ⟨(fun h => by cases h),
      fun h => (hv.mp hne ((named_eq_iff d ha hb).mp h).1).elim⟩
  · next he =>
    have hm : SameRecord (d.record a.record.val) (d.record b.record.val) :=
      Classical.byContradiction (fun hn => he (hv.mpr hn))
    have hc := hm.2.2.2
    refine WP.spec_mono (identical_loop_spec d.steps a.next b.next (d.record a.record.val)
      (by omega) (by omega)) ?_
    intro r hr
    rw [named_eq_iff d ha hb]
    exact ⟨fun h => ⟨hm, hr.mp h⟩, fun h => hr.mpr h.2⟩

theorem replays_match_spec (d : Data) (hf : d.Flat) (heap : Slice Cursor)
    (first : Cursor) (start stop : Std.Usize) (ha : d.Refers first)
    (hs : start.val ≤ stop.val) (hb : stop.val ≤ heap.val.length)
    (href : ∀ i, start.val ≤ i → i < stop.val → d.Refers (cursor heap.val i)) :
    replays_match d.occurrences d.steps heap first start stop ⦃ r =>
      r = true ↔ ∀ i, start.val ≤ i → i < stop.val → d.named first = d.entry heap.val i ⦄ := by
  unfold replays_match replays_match_loop
  apply loop.spec_decr_nat (fun (j : Std.Usize) => stop.val - j.val)
    (fun (j : Std.Usize) => start.val ≤ j.val ∧ j.val ≤ stop.val ∧
      ∀ i, start.val ≤ i → i < j.val → d.named first = d.entry heap.val i)
  · intro j hj
    obtain ⟨hlo, hup, same⟩ := hj
    simp only [replays_match_loop.body]
    split
    · next hlt =>
      have hjs : j.val < stop.val := by scalar_tac
      step with read_cursor heap j (by omega) as ⟨other, ho⟩
      subst other
      step with identical_spec d hf first _ ha (href _ hlo hjs) as ⟨v, hv⟩
      split
      · next he =>
        step as ⟨j', hj'⟩
        have ej : j'.val = j.val + 1 := by scalar_tac
        refine ⟨by omega, by omega, ?_, by omega⟩
        intro i hi hi'
        by_cases e : i = j.val
        · subst i; exact hv.mp he
        · exact same i hi (by omega)
      · next hne =>
        simp only [WP.spec_ok]
        exact ⟨(fun h => by cases h), fun h => (hne (hv.mpr (h j.val hlo hjs))).elim⟩
    · next hge =>
      simp only [WP.spec_ok]
      have e : j.val = stop.val := by scalar_tac
      rw [e] at same
      exact ⟨fun _ => same, fun _ => trivial⟩
  · refine ⟨Nat.le_refl _, hs, ?_⟩
    intro i hi hi'
    omega

/-! ## Whole-cursor permutations and key runs -/

def keyAt (xs : List Cursor) (i : Nat) := (cursor xs i).key.val

theorem keyAt_eq {xs : List Cursor} {i : Nat} (hi : i < xs.length) :
    CalendarHeap.key xs i = keyAt xs i := by
  rw [CalendarHeap.key_eq hi, keyAt, cursor_eq hi]

def Descending (xs : List Cursor) (n : Nat) : Prop :=
  ∀ i j, i < j → j < n → keyAt xs j ≤ keyAt xs i

theorem descending_of_pairwise {xs : List Cursor} {n : Nat} (hn : n ≤ xs.length)
    (h : (xs.take n).Pairwise CalendarHeap.KeyGE) : Descending xs n := by
  intro i j hij hj
  have hi' : i < (xs.take n).length := by rw [List.length_take]; omega
  have hj' : j < (xs.take n).length := by rw [List.length_take]; omega
  have hi : i < xs.length := by omega
  have hjb : j < xs.length := by omega
  simpa only [CalendarHeap.KeyGE, List.getElem_take, keyAt, cursor_eq hi, cursor_eq hjb]
    using List.pairwise_iff_getElem.mp h i j hi' hj' hij

theorem mem_take_iff {xs : List Cursor} {n : Nat} (hn : n ≤ xs.length) (c : Cursor) :
    c ∈ xs.take n ↔ ∃ i, i < n ∧ cursor xs i = c := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
    have hl := hi
    rw [List.length_take] at hl
    refine ⟨i, by omega, ?_⟩
    rw [List.getElem_take, cursor_eq (show i < xs.length by omega)]
  · rintro ⟨i, hi, rfl⟩
    have ht : i < (xs.take n).length := by rw [List.length_take]; omega
    exact List.mem_iff_getElem.mpr ⟨i, ht, by
      rw [List.getElem_take, cursor_eq (show i < xs.length by omega)]⟩

namespace Data

def listing (d : Data) (xs : List Cursor) (n : Nat) := (xs.take n).map d.named

theorem listing_length (d : Data) {xs : List Cursor} {n : Nat} (h : n ≤ xs.length) :
    (d.listing xs n).length = n := by simp [listing, Nat.min_eq_left h]

theorem mem_listing (d : Data) {xs : List Cursor} {n : Nat} (h : n ≤ xs.length) (e : Event) :
    e ∈ d.listing xs n ↔ ∃ i, i < n ∧ d.entry xs i = e := by
  constructor
  · intro he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    obtain ⟨i, hi, rfl⟩ := (mem_take_iff h c).mp hc
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact List.mem_map.mpr ⟨cursor xs i, (mem_take_iff h _).mpr ⟨i, hi, rfl⟩, rfl⟩

theorem initial_listing (d : Data) {xs : List Cursor} (hb : d.size ≤ xs.length)
    (hi : d.Initial xs) : d.listing xs d.size = d.events := by
  apply List.ext_getElem
  · rw [d.listing_length hb, d.events_length]
  · intro i h₁ h₂
    have hin : i < d.size := by simpa only [d.events_length] using h₂
    have hib : i < xs.length := by omega
    simp only [listing, events, List.getElem_map, List.getElem_take, List.getElem_range]
    rw [← cursor_eq hib, named, (hi i hin).1]

end Data

/-- Prefix length and the untouched suffix are part of the sort contract. -/
structure Sorted (xs ys : List Cursor) (n : Nat) : Prop where
  bound : n ≤ ys.length
  length_eq : ys.length = xs.length
  perm : (ys.take n).Perm (xs.take n)
  suffix : ys.drop n = xs.drop n
  order : Descending ys n

theorem sort_spec (heap : Slice Cursor) (n : Std.Usize) (h : n.val ≤ heap.val.length) :
    heap_sort heap n ⦃ out => Sorted heap.val out.val n.val ⦄ := by
  refine WP.spec_mono (CalendarHeap.heap_sort_spec heap n h) ?_
  rintro out ⟨hp, hs, ho, hw⟩
  have hl := hw.length_eq
  have hb : n.val ≤ out.val.length := by omega
  exact ⟨hb, hl, hp, hs, descending_of_pairwise hb ho⟩

theorem Sorted.transfer {xs ys : List Cursor} {n : Nat} (h : Sorted xs ys n)
    {P : Cursor → Prop} (hp : ∀ i, i < n → P (cursor xs i)) :
    ∀ i, i < n → P (cursor ys i) := by
  intro i hi
  have hb : n ≤ xs.length := by rw [← h.length_eq]; exact h.bound
  have hm := h.perm.mem_iff.mp ((mem_take_iff h.bound _).mpr ⟨i, hi, rfl⟩)
  obtain ⟨j, hj, he⟩ := (mem_take_iff hb _).mp hm
  rw [← he]
  exact hp j hj

structure ById (d : Data) (xs : List Cursor) : Prop where
  bound : d.size ≤ xs.length
  order : Descending xs d.size
  refers : ∀ i, i < d.size → d.Refers (cursor xs i)
  keyed : ∀ i, i < d.size → keyAt xs i = (d.entry xs i).id
  perm : (d.listing xs d.size).Perm d.events

theorem sorted_ids (d : Data) {xs ys : List Cursor} (hi : d.Initial xs)
    (hs : Sorted xs ys d.size) : ById d ys := by
  have hb : d.size ≤ xs.length := by rw [← hs.length_eq]; exact hs.bound
  have hr := hs.transfer (P := fun c => d.Refers c ∧ c.key.val = (d.named c).id)
    (by
      intro i h
      have hc := hi i h
      refine ⟨hc.refers h, ?_⟩
      unfold Data.named
      rw [hc.1]
      exact hc.2.2.2.1)
  refine ⟨hs.bound, hs.order, fun i h => (hr i h).1, fun i h => (hr i h).2, ?_⟩
  rw [← d.initial_listing hb hi]
  exact hs.perm.map d.named

theorem sort_ids_spec (d : Data) (heap : Slice Cursor) (hi : d.Initial heap.val)
    (hb : d.size ≤ heap.val.length) :
    heap_sort heap (Slice.len d.occurrences) ⦃ h =>
      h.val.length = heap.val.length ∧ ById d h.val ⦄ := by
  have he : (Slice.len d.occurrences).val = d.size := by simp [Data.size]
  refine WP.spec_mono (sort_spec heap (Slice.len d.occurrences) (by omega)) ?_
  intro h hs
  rw [he] at hs
  exact ⟨hs.length_eq, sorted_ids d hi hs⟩

/-- A boundary separates complete runs. The processed prefix may have been
rewritten; all comparisons use the original sorted rows. -/
def Boundary (xs : List Cursor) (n start : Nat) : Prop :=
  ∀ i j, i < start → start ≤ j → j < n → keyAt xs j < keyAt xs i

def Suffix (xs ys : List Cursor) (start : Nat) : Prop :=
  ∀ i, start ≤ i → cursor ys i = cursor xs i

structure Block (xs : List Cursor) (n start stop : Nat) : Prop where
  nonempty : start < stop
  bound : stop ≤ n
  members : ∀ i, i < n → (keyAt xs i = keyAt xs start ↔ start ≤ i ∧ i < stop)

theorem block_of_run {xs ys : List Cursor} {n start stop : Nat}
    (hb : n ≤ ys.length) (ho : Descending xs n) (hd : Boundary xs n start)
    (hs : Suffix xs ys start) (hr : CalendarHeap.KeyRun ys start n stop) :
    Block xs n start stop ∧ Boundary xs n stop := by
  obtain ⟨hlt, hle, same, diff⟩ := hr
  have key (i : Nat) (hi : start ≤ i) (hin : i < n) :
      CalendarHeap.key ys i = keyAt xs i := by
    rw [keyAt_eq (show i < ys.length by omega), keyAt, hs i hi]
    rfl
  have inside (i : Nat) (h₁ : start ≤ i) (h₂ : i < stop) :
      keyAt xs i = keyAt xs start := by
    have h := same i h₁ h₂
    rw [key i h₁ (by omega), key start (Nat.le_refl _) (by omega)] at h
    exact h
  have later (j : Nat) (hj : stop ≤ j) (hjn : j < n) :
      keyAt xs j < keyAt xs start := by
    have ht : stop < n := by omega
    have hne := diff ht
    rw [key stop (by omega) ht, key start (Nat.le_refl _) (by omega)] at hne
    have h₁ := ho start stop hlt ht
    by_cases he : j = stop
    · subst j; omega
    · have h₂ := ho stop j (by omega) hjn
      omega
  constructor
  · refine ⟨hlt, hle, ?_⟩
    intro i hi
    constructor
    · intro he
      have hlo : start ≤ i := by
        by_cases h : i < start
        · have := hd i start h (Nat.le_refl _) (by omega); omega
        · omega
      have hup : i < stop := by
        by_cases h : stop ≤ i
        · have := later i h hi; omega
        · omega
      exact ⟨hlo, hup⟩
    · rintro ⟨h₁, h₂⟩; exact inside i h₁ h₂
  · intro i j hi hj hjn
    by_cases h : i < start
    · exact hd i j h (by omega) hjn
    · rw [inside i (by omega) hi]
      exact later j hj hjn

theorem key_end_block_spec (heap : Slice Cursor) (start n : Std.Usize)
    (xs : List Cursor) (hstart : start.val < n.val) (hb : n.val ≤ heap.val.length)
    (ho : Descending xs n.val) (hd : Boundary xs n.val start.val)
    (hs : Suffix xs heap.val start.val) :
    key_end heap start n ⦃ stop => Block xs n.val start.val stop.val ∧
      Boundary xs n.val stop.val ⦄ := by
  refine WP.spec_mono (CalendarHeap.key_end_spec heap start n hstart hb) ?_
  intro stop hr
  exact block_of_run hb ho hd hs hr

/-- A failed comparison within an ID run witnesses a conflict in the original
revision. No assumption about the order of equal keys is needed. -/
theorem conflict_of_run {d : Data} {xs : List Cursor} {start stop : Nat}
    (hi : ById d xs) (hr : Block xs d.size start stop)
    (hne : ¬ ∀ i, start + 1 ≤ i → i < stop → d.entry xs start = d.entry xs i) :
    d.Conflict := by
  apply d.conflict_iff.mpr
  intro ha
  apply hne
  intro i hlo hup
  have hs : start < d.size := Nat.lt_of_lt_of_le hr.nonempty hr.bound
  have hin : i < d.size := Nat.lt_of_lt_of_le hup hr.bound
  apply ha (d.entry xs start) (hi.refers start hs).mem (d.entry xs i) (hi.refers i hin).mem
  rw [← hi.keyed start hs, ← hi.keyed i hin]
  exact ((hr.members i hin).mpr ⟨by omega, hup⟩).symm

theorem check_run_spec (d : Data) (hf : d.Flat) (heap : Slice Cursor)
    (xs : List Cursor) (start stop next : Std.Usize) (hi : ById d xs)
    (hr : Block xs d.size start.val stop.val) (hs : Suffix xs heap.val start.val)
    (hb : d.size ≤ heap.val.length) (hn : next.val = start.val + 1) :
    replays_match d.occurrences d.steps heap (cursor xs start.val) next stop ⦃ r =>
      (r = true ↔ ∀ i, start.val + 1 ≤ i → i < stop.val →
        d.entry xs start.val = d.entry xs i) ∧ (r = false → d.Conflict) ⦄ := by
  have h₁ := hr.nonempty
  have h₂ := hr.bound
  have href (i : Nat) (hl : next.val ≤ i) (hu : i < stop.val) :
      d.Refers (cursor heap.val i) := by
    rw [hs i (by omega)]
    exact hi.refers i (by omega)
  refine WP.spec_mono (replays_match_spec d hf heap _ next stop
    (hi.refers _ (by omega)) (by omega) (by omega) href) ?_
  intro r h
  have eq : r = true ↔ ∀ i, start.val + 1 ≤ i → i < stop.val →
      d.entry xs start.val = d.entry xs i := by
    constructor
    · intro ht i hlo hup
      have he := h.mp ht i (by omega) hup
      unfold Data.entry at he
      rw [hs i (by omega)] at he
      exact he
    · intro he
      apply h.mpr
      intro i hlo hup
      unfold Data.entry
      rw [hs i (by omega)]
      exact he i (by omega) hup
  refine ⟨eq, fun hfalse => conflict_of_run hi hr ?_⟩
  intro hsame
  have := eq.mpr hsame
  rw [hfalse] at this
  cases this

/-! ## Compaction and normalization -/

def CatalystKey (d : Data) (c : Cursor) : Prop :=
  d.Refers c ∧ c.key.val = (d.named c).catalyst

def Seen (d : Data) (xs : List Cursor) (n : Nat) (e : Event) : Prop :=
  ∃ i, i < n ∧ d.entry xs i = e

/-- The written prefix represents exactly the complete ID runs already read.
The gap before the unread suffix is scratch, not part of either prefix. -/
structure Compacted (d : Data) (orig out : List Cursor) (start unique : Nat) : Prop where
  count : unique ≤ start
  keyed : ∀ i, i < unique → CatalystKey d (cursor out i)
  distinct : ∀ i j, i < j → j < unique → (d.entry out i).id ≠ (d.entry out j).id
  cover : ∀ e, Seen d out unique e ↔ Seen d orig start e
  suffix : Suffix orig out start

theorem Compacted.initial (d : Data) (xs : List Cursor) : Compacted d xs xs 0 0 := by
  refine ⟨Nat.le_refl _, ?_, ?_, fun _ => Iff.rfl, fun _ _ => rfl⟩
  · intro i hi; omega
  · intro i j hij hj; omega

def rekey (d : Data) (c : Cursor) : Cursor :=
  { c with key := (d.record c.record.val).catalyst }

theorem Compacted.extend {d : Data} {orig out out' : List Cursor} {start stop u : Nat}
    (h : Compacted d orig out start u) (hi : ById d orig)
    (hd : Boundary orig d.size start) (hr : Block orig d.size start stop)
    (same : ∀ i, start + 1 ≤ i → i < stop → d.entry orig start = d.entry orig i)
    (hw : Write out out' u (rekey d (cursor orig start))) :
    Compacted d orig out' stop (u + 1) := by
  have hu := h.count
  have hst := hr.nonempty
  have hstop := hr.bound
  have hs : start < d.size := by omega
  have hold (i : Nat) (hil : i < u) : d.entry out' i = d.entry out i := by
    unfold Data.entry
    rw [hw.other i (by omega)]
  have hnew : d.entry out' u = d.entry orig start := by
    unfold Data.entry
    rw [hw.at_index]
    rfl
  have fresh (i : Nat) (hil : i < u) : (d.entry out i).id ≠ (d.entry orig start).id := by
    obtain ⟨j, hj, hj'⟩ := (h.cover _).mp ⟨i, hil, rfl⟩
    rw [← hj', ← hi.keyed j (by omega), ← hi.keyed start hs]
    exact Nat.ne_of_gt (hd j start hj (Nat.le_refl _) hs)
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro i hi'
    by_cases e : i = u
    · subst i
      rw [hw.at_index]
      exact ⟨hi.refers start hs, rfl⟩
    · rw [hw.other i e]
      exact h.keyed i (by omega)
  · intro i j hij hj
    rw [hold i (by omega)]
    by_cases e : j = u
    · subst j; rw [hnew]; exact fresh i (by omega)
    · rw [hold j (by omega)]
      exact h.distinct i j hij (by omega)
  · intro e
    constructor
    · rintro ⟨i, hi', he⟩
      by_cases eq : i = u
      · subst i; exact ⟨start, hst, hnew.symm.trans he⟩
      · have hil : i < u := by omega
        obtain ⟨j, hj, he'⟩ := (h.cover e).mp ⟨i, hil, (hold i hil).symm.trans he⟩
        exact ⟨j, by omega, he'⟩
    · rintro ⟨j, hj, he⟩
      by_cases hl : j < start
      · obtain ⟨i, hil, he'⟩ := (h.cover e).mpr ⟨j, hl, he⟩
        exact ⟨i, by omega, (hold i hil).trans he'⟩
      · have eq : d.entry orig start = d.entry orig j := by
          by_cases e' : j = start
          · subst j; rfl
          · exact same j (by omega) hj
        exact ⟨u, by omega, hnew.trans (eq.trans he)⟩
  · intro i hi'
    rw [hw.other i (by omega)]
    exact h.suffix i (by omega)

private theorem perm_front {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ rest, xs.Perm (x :: rest) := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨ys, .refl _⟩
    obtain ⟨rest, hr⟩ := ih h
    exact ⟨y :: rest, (List.Perm.cons y hr).trans (.swap _ _ _)⟩

private theorem perm_of_same {α : Type} {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons y ys => have h := (same y).mpr (by simp); cases h
  | cons x xs ih =>
    obtain ⟨rest, hp⟩ := perm_front ((same x).mp (by simp))
    obtain ⟨hn, hr⟩ := List.nodup_cons.mp (hp.nodup_iff.mp hy)
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hx
    refine (List.Perm.cons x (ih ht hr ?_)).trans hp.symm
    intro y
    by_cases he : y = x
    · subst y; exact iff_of_false hx hn
    · simpa only [List.mem_cons, he, false_or] using (same y).trans hp.mem_iff

structure Normalized (d : Data) {base : Nat} (p : Revision base)
    (xs : List Cursor) (n : Nat) : Prop where
  bound : n ≤ xs.length
  keyed : ∀ i, i < n → CatalystKey d (cursor xs i)
  perm : (d.listing xs n).Perm p.events

theorem Normalized.count {d : Data} {base n : Nat} {p : Revision base} {xs : List Cursor}
    (h : Normalized d p xs n) : n = p.events.length := by
  rw [← h.perm.length_eq, d.listing_length h.bound]

theorem Normalized.ids_unique {d : Data} {base n : Nat} {p : Revision base} {xs : List Cursor}
    (h : Normalized d p xs n) : ((d.listing xs n).map RiskCalendar.Events.Event.id).Nodup :=
  (h.perm.map RiskCalendar.Events.Event.id).nodup_iff.mpr p.ids_unique

theorem Compacted.finish {d : Data} {orig out : List Cursor} {n : Nat}
    (h : Compacted d orig out d.size n) (hi : ById d orig) (hb : n ≤ out.length)
    (hf : d.Flat) (b : CentiBp) :
    ∃ p : Revision b.val, RiskCalendar.Events.validate U64.max b.val d.events = some p ∧
      Normalized d p out n := by
  have cover (e : Event) : e ∈ d.listing out n ↔ e ∈ d.events := by
    exact (d.mem_listing hb e).trans ((h.cover e).trans
      ((d.mem_listing hi.bound e).symm.trans hi.perm.mem_iff))
  have ha : d.Agrees := by
    intro e he f hf' hid
    obtain ⟨i, hi', rfl⟩ := (d.mem_listing hb e).mp ((cover e).mpr he)
    obtain ⟨j, hj, rfl⟩ := (d.mem_listing hb f).mp ((cover f).mpr hf')
    by_cases eq : i = j
    · rw [eq]
    · have hlt : i < j ∨ j < i := by omega
      rcases hlt with hlt | hlt
      · exact (h.distinct i j hlt hj hid).elim
      · exact (h.distinct j i hlt hi' hid.symm).elim
  have hn : (d.listing out n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi' hj hij
    have hjn : j < n := by rw [d.listing_length hb] at hj; exact hj
    have hib : i < out.length := by omega
    have hjb : j < out.length := by omega
    simp only [Data.listing, List.getElem_map, List.getElem_take]
    intro he
    apply h.distinct i j hij hjn
    unfold Data.entry
    rw [cursor_eq hib, cursor_eq hjb, he]
  obtain ⟨p, hp⟩ := d.model_some b hf ha
  refine ⟨p, hp, hb, h.keyed, perm_of_same hn p.nodup ?_⟩
  intro e
  exact (cover e).trans (RiskCalendar.Events.validate_mem hp e).symm

theorem Normalized.sorted {d : Data} {base n : Nat} {p : Revision base}
    {xs ys : List Cursor} (h : Normalized d p xs n) (hs : Sorted xs ys n) :
    Normalized d p ys n :=
  ⟨hs.bound, hs.transfer h.keyed, (hs.perm.map d.named).trans h.perm⟩

/-! ## Extracted deduplication -/

def Deduplication (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (r : core.result.Result Std.Usize PublishError × Slice Cursor) : Prop :=
  r.2.val.length = heap.val.length ∧
    match r.1 with
    | .Ok n => n.val ≤ d.size ∧ ∃ p : Revision b.val,
        RiskCalendar.Events.validate U64.max b.val d.events = some p ∧ Normalized d p r.2.val n.val
    | .Err e => e = .ConflictingOccurrence ∧ d.Conflict ∧
        RiskCalendar.Events.validate U64.max b.val d.events = none

set_option maxHeartbeats 1000000 in
/-- The sorted rows remain the reference for run boundaries and replay checks.
Compaction writes only behind the next unread run. -/
theorem deduplicate_loop_spec (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (len : Std.Usize) (hlen : len.val = d.size) (hf : d.Flat) (hi : ById d heap.val) :
    risk_calendar.deduplicate_loop d.occurrences d.steps heap len 0#usize 0#usize
      ⦃ r => Deduplication d b heap r ⦄ := by
  unfold risk_calendar.deduplicate_loop
  apply loop.spec_decr_nat
    (fun ((_, start, _) : Slice Cursor × Std.Usize × Std.Usize) => d.size - start.val)
    (fun ((s, start, u) : Slice Cursor × Std.Usize × Std.Usize) =>
      s.val.length = heap.val.length ∧ start.val ≤ d.size ∧
      Boundary heap.val d.size start.val ∧ Compacted d heap.val s.val start.val u.val)
  · rintro ⟨s, start, u⟩ ⟨hl, hstart, hd, hc⟩
    change Compacted d heap.val s.val start.val u.val at hc
    have hb : d.size ≤ s.val.length := by rw [hl]; exact hi.bound
    have hu := hc.count
    simp only [deduplicate_loop.body]
    split
    · next hlt =>
      have hs : start.val < len.val := by scalar_tac
      have hs' : start.val < d.size := by omega
      have scan := key_end_block_spec s start len heap.val hs (by omega)
        (by rw [hlen]; exact hi.order) (by rw [hlen]; exact hd) hc.suffix
      rw [hlen] at scan
      refine WP.spec_bind scan ?_
      rintro stop ⟨hr, hd'⟩
      step with read_cursor s start (by omega) as ⟨first, he⟩
      rw [hc.suffix start.val (Nat.le_refl _)] at he
      subst first
      step as ⟨j, hj⟩
      have ej : j.val = start.val + 1 := by scalar_tac
      step with check_run_spec d hf s heap.val start stop j hi hr hc.suffix hb ej
        as ⟨v, hv, bad⟩
      split
      · next hyes =>
        have href := hi.refers start.val hs'
        step with read_record d (cursor heap.val start.val).record href.1 as ⟨o, ho⟩
        subst o
        step with write_cursor s u _ (by omega) as ⟨t, hw⟩
        step as ⟨u', hu'⟩
        have eu : u'.val = u.val + 1 := by scalar_tac
        have h₁ := hr.nonempty
        have h₂ := hr.bound
        refine ⟨hw.length_eq.trans hl, h₂, hd', ?_, by omega⟩
        rw [eu]
        exact hc.extend hi hd hr (hv.mp hyes) hw
      · next hno =>
        simp only [WP.spec_ok]
        have hv' : v = false := by
          cases v with
          | false => rfl
          | true => exact (hno rfl).elim
        have conflict := bad hv'
        exact ⟨hl, rfl, conflict, (d.model_none_iff b hf).mpr conflict⟩
    · next hge =>
      simp only [WP.spec_ok]
      have he : start.val = d.size := by
        apply Nat.le_antisymm hstart
        rw [← hlen]
        scalar_tac
      rw [he] at hc
      exact ⟨hl, hc.count, hc.finish hi (Nat.le_trans hc.count hb) hf b⟩
  · have hz : (0#usize).val = 0 := by scalar_tac
    refine ⟨rfl, by omega, ?_, ?_⟩
    · intro i j hi'; omega
    · rw [hz]; exact Compacted.initial _ _

/-- Sorting and compacting the validated prefix either detects a conflicting
occurrence or selects exactly the events accepted by model validation. -/
theorem deduplicate_spec (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (hf : d.Flat) (hi : d.Initial heap.val) (hb : d.size ≤ heap.val.length) :
    risk_calendar.deduplicate d.occurrences d.steps heap ⦃ r => Deduplication d b heap r ⦄ := by
  have hn : (Slice.len d.occurrences).val = d.size := by simp [Data.size]
  simp only [risk_calendar.deduplicate]
  step with sort_ids_spec d heap hi hb as ⟨s, hl, hs⟩
  refine WP.spec_mono (deduplicate_loop_spec d b s (Slice.len d.occurrences) hn hf hs) ?_
  rintro r ⟨hl', h⟩
  exact ⟨hl'.trans hl, h⟩

theorem deduplicate_success (d : Data) (b : CentiBp) (heap : Slice Cursor)
    (hf : d.Flat) (hi : d.Initial heap.val) (hb : d.size ≤ heap.val.length)
    {p : Revision b.val} (hp : RiskCalendar.Events.validate U64.max b.val d.events = some p) :
    ∃ (n : Std.Usize) (s : Slice Cursor),
      risk_calendar.deduplicate d.occurrences d.steps heap = ok (.Ok n, s) ∧
      s.val.length = heap.val.length ∧ n.val ≤ d.size ∧ Normalized d p s.val n.val := by
  obtain ⟨⟨r, s⟩, hr, hl, h⟩ := returns (deduplicate_spec d b heap hf hi hb)
  cases r with
  | Ok n =>
    obtain ⟨hc, q, hq, hn⟩ := h
    have he : q = p := Option.some.inj (hq.symm.trans hp)
    subst q
    exact ⟨n, s, hr, hl, hc, hn⟩
  | Err e =>
    have he := h.2.2
    rw [hp] at he
    cases he

/-! ## Catalyst leaf assignment -/

/-- The sort key is overwritten only after `key_end` has found the run. -/
structure Marked (n start stop i : Nat) (a c : Cursor) : Prop where
  record : c.record = a.record
  next : c.next = a.next
  stop_index : c.end = a.end
  zero : c.key.val = 0
  top : c.catalyst_leaf.val = n + start
  leaf : c.event_leaf.val = (stop - start) + (i - start)

def Placed (orig : List Cursor) (n i : Nat) (c : Cursor) : Prop :=
  ∃ start stop, Block orig n start stop ∧ start ≤ i ∧ i < stop ∧
    Marked n start stop i (cursor orig i) c

structure Assigning (orig out : List Cursor) (n i : Nat) : Prop where
  length_eq : out.length = orig.length
  bound : i ≤ n
  placed : ∀ j, j < i → Placed orig n j (cursor out j)
  suffix : Suffix orig out i

theorem Assigning.initial (xs : List Cursor) (n : Nat) : Assigning xs xs n 0 := by
  refine ⟨rfl, Nat.zero_le _, ?_, fun _ _ => rfl⟩
  intro j hj; omega

theorem Assigning.write {orig out out' : List Cursor} {n start stop i : Nat} {c : Cursor}
    (h : Assigning orig out n i) (hr : Block orig n start stop)
    (hlo : start ≤ i) (hup : i < stop) (hm : Marked n start stop i (cursor out i) c)
    (hw : Write out out' i c) : Assigning orig out' n (i + 1) := by
  have hb := hr.bound
  refine ⟨hw.length_eq.trans h.length_eq, by omega, ?_, ?_⟩
  · intro j hj
    by_cases he : j = i
    · subst j
      rw [hw.at_index]
      rw [h.suffix i (Nat.le_refl _)] at hm
      exact ⟨start, stop, hr, hlo, hup, hm⟩
    · rw [hw.other j he]
      exact h.placed j (by omega)
  · intro j hj
    rw [hw.other j (by omega)]
    exact h.suffix j (by omega)

/-- The upper bound is on the whole workspace, not just on the active
prefix of the heap. It also bounds both additions in the translated loop. -/
theorem leaf_arithmetic {n start stop i len : Nat} (hs : 4 * n ≤ len)
    (h₁ : start ≤ i) (h₂ : i < stop) (h₃ : stop ≤ n) :
    n ≤ n + start ∧ n + start < 2 * n ∧
    stop - start ≤ (stop - start) + (i - start) ∧
    (stop - start) + (i - start) < 2 * (stop - start) ∧
    2 * n ≤ 2 * (n + start) ∧
    2 * (n + start) + 2 * (stop - start) ≤ 4 * n ∧
    2 * (n + start) + (stop - start) + (i - start) < len := by
  omega

set_option maxHeartbeats 1000000 in
theorem assign_block_spec (heap : Slice Cursor) (tree : Slice Overlay)
    (n start stop : Std.Usize) (orig : List Cursor) (hb : n.val ≤ orig.length)
    (ht : 4 * n.val ≤ tree.val.length) (hr : Block orig n.val start.val stop.val)
    (ha : Assigning orig heap.val n.val start.val) :
    assign_leaves_loop0_loop0 heap n start stop start ⦃ out =>
      Assigning orig out.val n.val stop.val ⦄ := by
  have hsize := (Slice.len tree).hBounds
  have hstop := hr.bound
  have hnonempty := hr.nonempty
  unfold assign_leaves_loop0_loop0
  apply loop.spec_decr_nat
    (fun ((_, j) : Slice Cursor × Std.Usize) => stop.val - j.val)
    (fun ((s, j) : Slice Cursor × Std.Usize) => start.val ≤ j.val ∧
      j.val ≤ stop.val ∧ Assigning orig s.val n.val j.val)
  · rintro ⟨s, j⟩ ⟨hlo, hup, inv⟩
    change Assigning orig s.val n.val j.val at inv
    have hl := inv.length_eq
    simp only [assign_leaves_loop0_loop0.body]
    split
    · next hlt =>
      have hj : j.val < stop.val := by scalar_tac
      have harith := leaf_arithmetic ht hlo hj hstop
      have htop : n.val + start.val < tree.val.length := by omega
      have hleaf : (stop.val - start.val) + (j.val - start.val) < tree.val.length := by omega
      step with read_cursor s j (by omega) as ⟨a, ea⟩
      subst a
      step as ⟨top, htop'⟩
      have etop : top.val = n.val + start.val := by scalar_tac
      step as ⟨width, hw⟩
      have ew : width.val = stop.val - start.val := by scalar_tac
      step as ⟨pos, hp⟩
      have ep : pos.val = j.val - start.val := by scalar_tac
      step as ⟨leaf, hleaf'⟩
      have el : leaf.val = (stop.val - start.val) + (j.val - start.val) := by scalar_tac
      let c : Cursor :=
        { cursor s.val j.val with key := 0#u64, catalyst_leaf := top, event_leaf := leaf }
      have hm : Marked n.val start.val stop.val j.val (cursor s.val j.val) c :=
        ⟨rfl, rfl, rfl, by scalar_tac, etop, el⟩
      step with write_cursor s j c (by omega) as ⟨s', hs'⟩
      step as ⟨j', hj'⟩
      have ej : j'.val = j.val + 1 := by scalar_tac
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [ej]
      exact inv.write hr hlo hj hm hs'
    · next hge =>
      simp only [WP.spec_ok]
      have he : j.val = stop.val := by scalar_tac
      rw [he] at inv
      exact inv
  · exact ⟨Nat.le_refl _, Nat.le_of_lt hnonempty, ha⟩

set_option maxHeartbeats 1000000 in
theorem assign_loop_spec (heap : Slice Cursor) (tree : Slice Overlay) (n : Std.Usize)
    (hb : n.val ≤ heap.val.length) (ht : 4 * n.val ≤ tree.val.length)
    (ho : Descending heap.val n.val) :
    assign_leaves_loop0 heap n 0#usize ⦃ out => Assigning heap.val out.val n.val n.val ⦄ := by
  unfold assign_leaves_loop0
  apply loop.spec_decr_nat
    (fun ((_, start) : Slice Cursor × Std.Usize) => n.val - start.val)
    (fun ((s, start) : Slice Cursor × Std.Usize) =>
      Assigning heap.val s.val n.val start.val ∧ Boundary heap.val n.val start.val)
  · rintro ⟨s, start⟩ ⟨inv, hd⟩
    change Assigning heap.val s.val n.val start.val at inv
    have hl := inv.length_eq
    have hs := inv.bound
    simp only [assign_leaves_loop0.body]
    split
    · next hlt =>
      have hstart : start.val < n.val := by scalar_tac
      step with key_end_block_spec s start n heap.val hstart (by omega) ho hd inv.suffix
        as ⟨stop, hr, hd'⟩
      step with assign_block_spec s tree n start stop heap.val hb ht hr inv as ⟨out, hout⟩
      have h₁ := hr.nonempty
      have h₂ := hr.bound
      exact ⟨hout, hd', by omega⟩
    · next hge =>
      simp only [WP.spec_ok]
      have he : start.val = n.val := by scalar_tac
      rw [he] at inv
      exact inv
  · have hz : (0#usize).val = 0 := by scalar_tac
    change Assigning heap.val heap.val n.val (0#usize).val ∧
      Boundary heap.val n.val (0#usize).val
    rw [hz]
    refine ⟨Assigning.initial _ _, ?_⟩
    intro i j hi; omega

/-- The interval is characterized by catalyst equality in the decoded
revision. It is not supplied by the caller or inferred from kind or time. -/
structure Location (d : Data) (xs : List Cursor) (n i start stop : Nat) : Prop where
  lower : start ≤ i
  upper : i < stop
  bound : stop ≤ n
  members : ∀ j, j < n → ((d.entry xs j).catalyst = (d.entry xs i).catalyst ↔
    start ≤ j ∧ j < stop)
  top : (cursor xs i).catalyst_leaf.val = n + start
  leaf : (cursor xs i).event_leaf.val = (stop - start) + (i - start)

structure Layout (d : Data) {base : Nat} (p : Revision base) (xs : List Cursor) (n : Nat) : Prop where
  bound : n ≤ xs.length
  perm : (d.listing xs n).Perm p.events
  refers : ∀ i, i < n → d.Refers (cursor xs i)
  zero : ∀ i, i < n → keyAt xs i = 0
  locations : ∀ i, i < n → ∃ start stop, Location d xs n i start stop

theorem layout_of_assigning {d : Data} {base n : Nat} {p : Revision base}
    {orig out : List Cursor} (h : Normalized d p orig n) (ha : Assigning orig out n n) :
    Layout d p out n := by
  have hb : n ≤ out.length := by rw [ha.length_eq]; exact h.bound
  have same (i : Nat) (hi : i < n) : d.entry out i = d.entry orig i := by
    obtain ⟨_, _, _, _, _, hm⟩ := ha.placed i hi
    unfold Data.entry Data.named
    rw [hm.record]
  have key (i : Nat) (hi : i < n) : keyAt orig i = (d.entry out i).catalyst := by
    rw [same i hi]
    exact (h.keyed i hi).2
  refine ⟨hb, ?_, ?_, ?_, ?_⟩
  · have he : d.listing out n = d.listing orig n := by
      apply List.ext_getElem
      · rw [d.listing_length hb, d.listing_length h.bound]
      · intro i hi hj
        have hin : i < n := by rw [d.listing_length hb] at hi; exact hi
        have hio : i < out.length := by omega
        have hir : i < orig.length := Nat.lt_of_lt_of_le hin h.bound
        simpa only [Data.entry, Data.listing, List.getElem_map, List.getElem_take,
          cursor_eq hio, cursor_eq hir] using same i hin
    rw [he]
    exact h.perm
  · intro i hi
    obtain ⟨_, _, _, _, _, hm⟩ := ha.placed i hi
    unfold Data.Refers
    rw [hm.record, hm.next, hm.stop_index]
    exact (h.keyed i hi).1
  · intro i hi
    obtain ⟨_, _, _, _, _, hm⟩ := ha.placed i hi
    exact hm.zero
  · intro i hi
    obtain ⟨start, stop, hr, hlo, hup, hm⟩ := ha.placed i hi
    refine ⟨start, stop, hlo, hup, hr.bound, ?_, hm.top, hm.leaf⟩
    intro j hj
    rw [← key j hj, ← key i hi, (hr.members i hi).mpr ⟨hlo, hup⟩]
    exact hr.members j hj

/-- The translated second sort and both assignment loops preserve every
selected occurrence and produce a ready time heap. -/
theorem assign_leaves_spec (d : Data) {base : Nat} (p : Revision base)
    (heap : Slice Cursor) (tree : Slice Overlay) (n : Std.Usize)
    (h : Normalized d p heap.val n.val) (ht : 4 * n.val ≤ tree.val.length) :
    assign_leaves heap n ⦃ out => out.val.length = heap.val.length ∧ Layout d p out.val n.val ⦄ := by
  unfold assign_leaves
  step with sort_spec heap n h.bound as ⟨s, hs⟩
  refine WP.spec_mono (assign_loop_spec s tree n hs.bound ht hs.order) ?_
  intro out ha
  exact ⟨ha.length_eq.trans hs.length_eq, layout_of_assigning (h.sorted hs) ha⟩

/-- Preparation uses one cursor per input row and four tree cells per distinct
occurrence. The resulting layout is ready for the time sweep. -/
theorem prepare_success (d : Data) (b : CentiBp) (heap : Slice Cursor) (tree : Slice Overlay)
    {p : Revision b.val} (hf : d.Flat)
    (hp : RiskCalendar.Events.validate U64.max b.val d.events = some p)
    (hc : d.size ≤ heap.val.length) (ht : 4 * p.events.length ≤ tree.val.length) :
    ∃ (h₁ : Slice Cursor) (n : Std.Usize) (h₂ out : Slice Cursor),
      risk_calendar.validate d.occurrences d.steps heap = ok (.Ok (), h₁) ∧
      risk_calendar.deduplicate d.occurrences d.steps h₁ = ok (.Ok n, h₂) ∧
      risk_calendar.assign_leaves h₂ n = ok out ∧
      n.val = p.events.length ∧ n.val ≤ d.size ∧ 4 * n.val ≤ tree.val.length ∧
      out.val.length = heap.val.length ∧ Layout d p out.val n.val := by
  obtain ⟨h₁, hv, hl₁, hi⟩ := validate_success d heap hf hc
  have hb : d.size ≤ h₁.val.length := by rw [hl₁]; exact hc
  obtain ⟨n, h₂, hd, hl₂, hcount, hn⟩ := deduplicate_success d b h₁ hf hi hb hp
  have ht' : 4 * n.val ≤ tree.val.length := by rw [hn.count]; exact ht
  obtain ⟨out, ha, hl₃, layout⟩ := returns (assign_leaves_spec d p h₂ tree n hn ht')
  exact ⟨h₁, n, h₂, out, hv, hd, ha, hn.count, hcount, ht',
    hl₃.trans (hl₂.trans hl₁), layout⟩

namespace Layout

variable {d : Data} {base n : Nat} {p : Revision base} {xs : List Cursor}

variable (h : Layout d p xs n)
include h

theorem count : n = p.events.length := by
  rw [← h.perm.length_eq, d.listing_length h.bound]

theorem ids_unique : ((d.listing xs n).map RiskCalendar.Events.Event.id).Nodup :=
  (h.perm.map RiskCalendar.Events.Event.id).nodup_iff.mpr p.ids_unique

theorem events (e : Event) : e ∈ p.events ↔ ∃ i, i < n ∧ d.entry xs i = e :=
  h.perm.mem_iff.symm.trans (d.mem_listing h.bound e)

theorem keys (k : Nat) : k ∈ p.keys ↔ ∃ i, i < n ∧ (d.entry xs i).catalyst = k := by
  rw [p.mem_keys]
  constructor
  · rintro ⟨e, he, hk⟩
    obtain ⟨i, hi, rfl⟩ := (h.events e).mp he
    exact ⟨i, hi, hk⟩
  · rintro ⟨i, hi, hk⟩
    exact ⟨_, (h.events _).mpr ⟨i, hi, rfl⟩, hk⟩

theorem groups (g : List Risk.Traj) :
    g ∈ p.groups ↔ ∃ i, i < n ∧ p.cluster (d.entry xs i).catalyst = g := by
  rw [p.mem_groups]
  constructor
  · rintro ⟨k, hk, hg⟩
    obtain ⟨i, hi, rfl⟩ := (h.keys k).mp hk
    exact ⟨i, hi, hg⟩
  · rintro ⟨i, hi, hg⟩
    exact ⟨_, (h.keys _).mpr ⟨i, hi, rfl⟩, hg⟩

theorem bucket {i start stop : Nat} (loc : Location d xs n i start stop) (e : Event) :
    e ∈ p.bucket (d.entry xs i).catalyst ↔
      ∃ j, start ≤ j ∧ j < stop ∧ d.entry xs j = e := by
  rw [p.mem_bucket]
  constructor
  · rintro ⟨he, hk⟩
    obtain ⟨j, hj, rfl⟩ := (h.events e).mp he
    obtain ⟨hl, hu⟩ := (loc.members j hj).mp hk
    exact ⟨j, hl, hu, rfl⟩
  · rintro ⟨j, hl, hu, rfl⟩
    have hj := Nat.lt_of_lt_of_le hu loc.bound
    exact ⟨(h.events _).mpr ⟨j, hj, rfl⟩, (loc.members j hj).mpr ⟨hl, hu⟩⟩

theorem cluster {i start stop : Nat} (loc : Location d xs n i start stop) (f : Risk.Traj) :
    f ∈ p.cluster (d.entry xs i).catalyst ↔
      ∃ j, start ≤ j ∧ j < stop ∧ (d.entry xs j).traj = f := by
  unfold RiskCalendar.Events.Input.cluster
  rw [List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨j, hl, hu, rfl⟩ := (h.bucket loc e).mp he
    exact ⟨j, hl, hu, rfl⟩
  · rintro ⟨j, hl, hu, he⟩
    exact ⟨_, (h.bucket loc _).mpr ⟨j, hl, hu, rfl⟩, he⟩

theorem time_heap : CalendarHeap.MinHeap xs n := by
  intro i j _ edge hj
  have hi : i < n := by unfold CalendarHeap.Child at edge; omega
  have hib := Nat.lt_of_lt_of_le hi h.bound
  have hjb := Nat.lt_of_lt_of_le hj h.bound
  rw [keyAt_eq hib, keyAt_eq hjb, h.zero i hi, h.zero j hj]

theorem first_time (hf : d.Flat) {i : Nat} (hi : i < n) :
    keyAt xs i = (point d.steps (cursor xs i).next.val).1 := by
  rw [h.zero i hi]
  exact ((h.refers i hi).bounds hf).2.2.2.1.symm

theorem change_times (hf : d.Flat) {i : Nat} (hi : i < n) :
    Ordered d.steps (cursor xs i).next.val (cursor xs i).end.val :=
  ((h.refers i hi).bounds hf).2.2.2.2

theorem leaf_bounds {i : Nat} (hi : i < n) {len : Nat} (ht : 4 * n ≤ len) :
    ∃ m, 0 < m ∧ n ≤ (cursor xs i).catalyst_leaf.val ∧
      (cursor xs i).catalyst_leaf.val < 2 * n ∧
      m ≤ (cursor xs i).event_leaf.val ∧ (cursor xs i).event_leaf.val < 2 * m ∧
      2 * n ≤ 2 * (cursor xs i).catalyst_leaf.val ∧
      2 * (cursor xs i).catalyst_leaf.val + 2 * m ≤ 4 * n ∧
      2 * (cursor xs i).catalyst_leaf.val + (cursor xs i).event_leaf.val < len := by
  obtain ⟨start, stop, loc⟩ := h.locations i hi
  have hlo := loc.lower
  have hup := loc.upper
  have hb := loc.bound
  rw [loc.top, loc.leaf]
  exact ⟨stop - start, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩

end Layout

namespace Location

variable {d : Data} {xs : List Cursor} {n i j a b c e : Nat}

theorem same_interval (x : Location d xs n i a b) (y : Location d xs n j c e)
    (hk : (d.entry xs i).catalyst = (d.entry xs j).catalyst) : a = c ∧ b = e := by
  have ha := x.lower
  have hb := x.upper
  have hc := y.lower
  have he := y.upper
  have hbn := x.bound
  have hen := y.bound
  have eq (k : Nat) (hk' : k < n) : (a ≤ k ∧ k < b) ↔ (c ≤ k ∧ k < e) := by
    rw [← x.members k hk', ← y.members k hk', hk]
  have h₁ := eq a (by omega)
  have h₂ := eq c (by omega)
  have h₃ := eq (b - 1) (by omega)
  have h₄ := eq (e - 1) (by omega)
  omega

theorem different_intervals (x : Location d xs n i a b) (y : Location d xs n j c e)
    (hk : (d.entry xs i).catalyst ≠ (d.entry xs j).catalyst) : b ≤ c ∨ e ≤ a := by
  have ha := x.lower
  have hb := x.upper
  have hc := y.lower
  have he := y.upper
  have hbn := x.bound
  have hen := y.bound
  by_cases h : b ≤ c ∨ e ≤ a
  · exact h
  · have hl : max a c < n := by omega
    have h₁ := (x.members (max a c) hl).mpr ⟨by omega, by omega⟩
    have h₂ := (y.members (max a c) hl).mpr ⟨by omega, by omega⟩
    exact (hk (h₁.symm.trans h₂)).elim

theorem top_iff (x : Location d xs n i a b) (y : Location d xs n j c e) :
    (cursor xs i).catalyst_leaf.val = (cursor xs j).catalyst_leaf.val ↔
      (d.entry xs i).catalyst = (d.entry xs j).catalyst := by
  rw [x.top, y.top]
  constructor
  · intro ht
    apply Classical.byContradiction
    intro hn
    have := x.different_intervals y hn
    have ha := x.lower
    have hb := x.upper
    have hc := y.lower
    have he := y.upper
    omega
  · intro hk
    rw [(x.same_interval y hk).1]

theorem distinct_leaves (x : Location d xs n i a b) (y : Location d xs n j c e)
    (hne : i ≠ j) :
    2 * (cursor xs i).catalyst_leaf.val + (cursor xs i).event_leaf.val ≠
      2 * (cursor xs j).catalyst_leaf.val + (cursor xs j).event_leaf.val := by
  rw [x.top, y.top, x.leaf, y.leaf]
  have ha := x.lower
  have hb := x.upper
  have hc := y.lower
  have he := y.upper
  by_cases hk : (d.entry xs i).catalyst = (d.entry xs j).catalyst
  · obtain ⟨h₁, h₂⟩ := x.same_interval y hk
    omega
  · have := x.different_intervals y hk
    omega

theorem disjoint_trees (x : Location d xs n i a b) (y : Location d xs n j c e)
    (hk : (d.entry xs i).catalyst ≠ (d.entry xs j).catalyst) :
    2 * (cursor xs i).catalyst_leaf.val + 2 * (b - a) ≤
      2 * (cursor xs j).catalyst_leaf.val ∨
    2 * (cursor xs j).catalyst_leaf.val + 2 * (e - c) ≤
      2 * (cursor xs i).catalyst_leaf.val := by
  rw [x.top, y.top]
  have ha := x.lower
  have hb := x.upper
  have hc := y.lower
  have he := y.upper
  have := x.different_intervals y hk
  omega

end Location

end CalendarInput
