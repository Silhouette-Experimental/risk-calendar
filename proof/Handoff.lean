import Book
import Schedule

open Aeneas Aeneas.Std Result
open maker_risk maker_risk.schedule maker_risk.book maker_risk.risk_calendar maker_risk.risk_calendar.handoff Bridge BookProof
open Risk.Operations

namespace HandoffProof

variable {N : Std.Usize} {x z : Maker N} {m u : Image} {now : Millis}
  {act : Action} {c : Commitment} {id : book.Id}

private theorem returns {α : Type} {r : Result α} {P : α → Prop}
    (h : r ⦃ v => P v ⦄) : ∃ v, r = ok v ∧ P v := by
  cases r
  case ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  case vis e k => exact False.elim ((WP.spec_vis e k).mp h)
  case div => exact False.elim (WP.spec_div.mp h)

/-! ## Projection of the installed control and the current book -/

def toMode : Mode → Handoff.Mode
  | .Normal => .normal
  | .Restricted => .restricted
  | .Suspended => .suspended

def report (revision : Std.U64) (s : Source) : Risk.Operations.Report :=
  ⟨revision.val, Schedule.toSource s⟩

def control (x : Maker N) : Handoff.Control :=
  ⟨x.installed.map (fun p => report p.1 p.2), toMode x.mode, x.watch_expiry⟩

def scan (x : Maker N) (m : Image) (now : Millis) : Handoff.Scan :=
  ⟨now.val, fun _ => toOverlay x.local, x.windows.ahead.val, x.windows.buf.val, m.book,
    fun i => ((m.live.find? (fun e => encode e.id == i)).map
      (fun e => e.deadline.val)).getD 0⟩

noncomputable def afterWatch (x : Maker N) (m : Image) (now : Millis) : Handoff.Control :=
  Handoff.prepare (control x) (scan x m now)

/-- Installation validates the schedule. No compatibility or admission fact is
required of an installed report here. -/
def ValidSchedule (x : Maker N) : Prop :=
  ∀ revision s, x.installed = some (revision, s) → Schedule.ValidSegs s.trajectory.val

private theorem active_test (md : Mode) :
    core.cmp.PartialEq.ne.trait_default Mode.Insts.CoreCmpPartialEqMode md .Suspended =
      ok (decide (toMode md ≠ .suspended)) := by
  change (do let v ← Mode.Insts.CoreCmpPartialEqMode.eq md .Suspended; ok (!v)) = _
  cases md <;> simp [Mode.Insts.CoreCmpPartialEqMode.eq, Mode.read_discriminant, toMode]

private theorem restricted_test (md : Mode) :
    Mode.Insts.CoreCmpPartialEqMode.eq md .Restricted =
      ok (decide (toMode md = .restricted)) := by
  cases md <;> simp [Mode.Insts.CoreCmpPartialEqMode.eq, Mode.read_discriminant, toMode]

/-! ## Observing expiry at the handoff time -/

theorem lease_live_spec (s : Source) (now : Millis) :
    handoff.lease_live s now =
      ok (decide (now.val ≤ s.published_at.val + s.lease.val)) := by
  have h : handoff.lease_live s now ⦃ b =>
      b = true ↔ now.val ≤ s.published_at.val + s.lease.val ⦄ := by
    unfold handoff.lease_live
    simp only [lift, bind_ok]
    step as ⟨last, hlast⟩
    simp only [decide_eq_true_eq]
    constructor <;> intro hle <;> scalar_tac
  obtain ⟨b, hb, he⟩ := returns h
  rw [hb]
  cases b <;> simp_all

/-- The watch reads the aggregate ledger, not the slot array. -/
noncomputable def observe (x : Maker N) (s : Source) (now : Millis) :
    Result (Mode × Bool) := do
  if x.watch_expiry then
    let live ← handoff.lease_live s now
    if live then ok (x.mode, x.watch_expiry)
    else
      let l ← book.Book.impl.ledger x.book
      let upper ← Ledger.hi l
      let lower ← Ledger.lo l
      let md ←
        if upper != lower then ok Mode.Restricted
        else do
          let inside ← Ledger.within l s.stale
          if inside then ok x.mode else ok Mode.Restricted
      ok (md, false)
  else ok (x.mode, x.watch_expiry)

private theorem observe_spec (h : Represents x.windows.buf.val x.book m)
    {revision : Std.U64} {s : Source} (hi : x.installed = some (revision, s))
    (hs : toMode x.mode ≠ .suspended) (now : Millis) :
    ∃ md watch, observe x s now = ok (md, watch) ∧
      control { x with mode := md, watch_expiry := watch } = afterWatch x m now ∧
      toMode md ≠ .suspended := by
  by_cases hw : x.watch_expiry = true
  · by_cases hl : now.val ≤ s.published_at.val + s.lease.val
    · refine ⟨x.mode, x.watch_expiry, ?_, ?_, hs⟩
      · simp [observe, hw, lease_live_spec, hl]
      · simp [afterWatch, Handoff.prepare, control, scan, hi, hs, report,
          Schedule.toSource, Nat.not_lt_of_ge hl]
    · have ht := Nat.lt_of_not_ge hl
      have dead : handoff.lease_live s now = ok false := by simp [lease_live_spec, hl]
      obtain ⟨upper, eu, hu⟩ := returns (hi_spec x.book.ledger)
      obtain ⟨lower, el, hlow⟩ := returns (lo_spec x.book.ledger)
      have gap : (upper != lower) = true ↔ m.book.state.hi ≠ m.book.state.lo := by
        rw [← h.ledger]
        simp [IScalar.eq_equiv, hu, hlow, toState, Risk.State.hi, Risk.State.lo]
      have hfalse : ¬ false = true := by decide
      by_cases hn : (upper != lower) = true
      · refine ⟨.Restricted, false, ?_, ?_, by decide⟩
        · simp only [observe, ite_eq_left hw, dead, bind_ok, ite_eq_right hfalse,
            book.Book.impl.ledger, eu, el, ite_eq_left hn]
        · simpa [afterWatch, Handoff.prepare, control, scan, hi, hw, report,
            Schedule.toSource, ht, gap.mp hn, toMode] using hs
      · have same : m.book.state.hi = m.book.state.lo :=
          Classical.byContradiction (mt gap.mpr hn)
        obtain ⟨inside, ei, hin⟩ := returns (within_spec x.book.ledger s.stale)
        rw [h.ledger] at hin
        by_cases hok : inside = true
        · refine ⟨x.mode, false, ?_, ?_, hs⟩
          · simp only [observe, ite_eq_left hw, dead, bind_ok, ite_eq_right hfalse,
              book.Book.impl.ledger, eu, el, ite_eq_right hn, ei, ite_eq_left hok]
          · simp [afterWatch, Handoff.prepare, control, scan, hi, hs, hw, report,
              Schedule.toSource, ht, same, hin.mp hok]
        · have hout := mt hin.mpr hok
          refine ⟨.Restricted, false, ?_, ?_, by decide⟩
          · simp only [observe, ite_eq_left hw, dead, bind_ok, ite_eq_right hfalse,
              book.Book.impl.ledger, eu, el, ite_eq_right hn, ei, ite_eq_right hok]
          · simpa [afterWatch, Handoff.prepare, control, scan, hi, hw, report,
              Schedule.toSource, ht, same, hout, toMode] using hs
  · refine ⟨x.mode, x.watch_expiry, ?_, ?_, hs⟩
    · simp only [observe, ite_eq_right hw]
    · simp [afterWatch, Handoff.prepare, control, scan, hi, hs, hw]

/-! ## The two windows, local limits and the reducing-close guard -/

private theorem hat_local (f : Risk.Traj) (o : Risk.Overlay) (ahead span t : Nat) :
    Risk.join o (Risk.hat f ahead span t) =
      Risk.hat (fun τ => Risk.join (f τ) o) ahead span t := by
  have hats (g : Risk.Traj) : Risk.hat g ahead span t =
      { (Schedule.windowJoin g t span) with band := (Schedule.windowJoin g t ahead).band } := by
    simp only [Schedule.windowJoin_fields, Risk.hat]
  rw [Risk.join_comm o, hats f, hats (fun τ => Risk.join (f τ) o)]
  simp only [Schedule.windowJoin_join_const]
  rfl

private theorem effective_iff {s : Source} (hv : Schedule.ValidSegs s.trajectory.val)
    (revision : Std.U64) (state : Risk.State) {w : Windows} {loc folded base : Overlay}
    (hc : commitment_of act = ok (some c))
    (ho : Source.overlay_for s now w act = ok folded)
    (hj : Overlay.join loc folded = ok base) :
    Risk.ValidAdm (toOverlay base) state (toCommit c) ↔
      0 < (toCommit c).size ∧
      Risk.AdmAt ((report revision s).effective (fun _ => toOverlay loc) now.val)
        now.val w.ahead.val w.buf.val state (toCommit c) := by
  have hf := of_spec (Schedule.overlay_for_spec s hv now w act) ho
  rw [Schedule.actionTtl_eq hc] at hf
  rw [Risk.ValidAdm, of_spec (join_maps loc folded) hj, hf, hat_local,
    Risk.admAt_iff_hat rfl]
  rfl

noncomputable def reducingLimits : Overlay :=
  { Overlay.FREE with band := .Finite 0#u64, gross := .Finite 0#u64 }

/-- A zero gross cap rules out every positive quote. For a close the zero
band is the reducing condition on the worst case, including pending closes. -/
private theorem reducing_iff (s : Risk.State) (c : Risk.Commit) (hp : 0 < c.size) :
    Risk.ValidAdm (toOverlay reducingLimits) s c ↔
      c.kind = .close ∧ Risk.Reducing s c := by
  obtain ⟨side, size, kind⟩ := c
  cases side <;> cases kind <;>
    simp [reducingLimits, Overlay.FREE, toOverlay, toBound, Risk.ValidAdm, Risk.Adm,
      Risk.exposureOk, Risk.commitOk, Risk.grossOk, Risk.distOk, Risk.Reducing,
      Risk.Bound.under, Risk.Bound.over] at hp ⊢ <;> omega

private theorem guarded_spec (md : Mode) (base : Overlay) (s : Risk.State) (c : Risk.Commit) :
    ∃ limits, (if toMode md = .restricted then Overlay.join base reducingLimits
        else ok base) = ok limits ∧
      (Risk.ValidAdm (toOverlay limits) s c ↔ Risk.ValidAdm (toOverlay base) s c ∧
        (toMode md = .restricted → c.kind = .close ∧ Risk.Reducing s c)) := by
  by_cases hr : toMode md = .restricted
  · obtain ⟨limits, he, hj⟩ := returns (join_maps base reducingLimits)
    refine ⟨limits, by rw [ite_eq_left hr]; exact he, ?_⟩
    rw [hj, Risk.validAdm_join]
    constructor
    · rintro ⟨ha, hg⟩
      exact ⟨ha, fun _ => (reducing_iff s c ha.1).mp hg⟩
    · rintro ⟨ha, hg⟩
      exact ⟨ha, (reducing_iff s c ha.1).mpr (hg hr)⟩
  · exact ⟨base, by rw [ite_eq_right hr], by simp [hr]⟩

private theorem top_denies (s : Risk.State) (c : Risk.Commit) :
    ¬ Risk.ValidAdm Risk.top s c := by
  intro ha
  have hp := ha.1
  have hc : Risk.top.clip.under c.size := ha.2.2.2.1
  simp [Risk.top, Risk.Bound.under] at hc
  omega

/-- The semantic checks that do not depend on allocation of a particular ID. -/
def Policy (g : Handoff.Control) (s : Handoff.Scan) (c : Risk.Commit) : Prop :=
  g.mode ≠ .suspended ∧ ∃ r, g.installed = some r ∧
    0 < c.size ∧ Risk.AdmAt (r.effective s.other s.now) s.now s.ahead s.buf s.book.state c ∧
    (g.mode = .restricted → c.kind = .close ∧ Risk.Reducing s.book.state c)

theorem permitted_iff (g : Handoff.Control) (s : Handoff.Scan) (cap i : Nat)
    (c : Risk.Commit) :
    Handoff.Permitted g s cap i c ↔
      Policy g s c ∧ ¬ s.book.seen i ∧ s.book.pending.length < cap := by
  constructor
  · rintro ⟨hs, r, hi, hc⟩
    exact ⟨⟨hs, r, hi, hc.positive, hc.fits, fun hr => hc.guard (by simp [hr])⟩,
      hc.fresh, hc.room⟩
  · rintro ⟨⟨hs, r, hi, hp, ha, hg⟩, hf, hroom⟩
    exact ⟨hs, r, hi, hf, hroom, hp, ha, fun hr => hg (of_decide_eq_true hr)⟩

def Eligible (x : Maker N) (m : Image) (now : Millis) (c : Commitment) : Prop :=
  Policy (afterWatch x m now) (scan x m now) (toCommit c) ∧
    Fits64 (m.book.state.add (toCommit c))

/-- Retired slots cannot be used even when the logical pending list is short. -/
def CanHandoff (x : Maker N) (m : Image) (now : Millis) (c : Commitment) : Prop :=
  Eligible x m now c ∧ m.live.length + m.retired.length < N.val

/-- For a fresh ID the two additional machine constraints are representability
and the reduction of available capacity by retired slots. -/
theorem canHandoff_model_iff (x : Maker N) (m : Image) (now : Millis) (c : Commitment)
    (i : Nat) (hf : ¬ m.past i) :
    CanHandoff x m now c ↔
      (Handoff.handoff (control x) (scan x m now) (N.val - m.retired.length) i
        (some (toCommit c))).2.1 = true ∧ Fits64 (m.book.state.add (toCommit c)) := by
  have hp : (Handoff.handoff (control x) (scan x m now) (N.val - m.retired.length) i
      (some (toCommit c))).2.1 = true ↔
      Handoff.Permitted (afterWatch x m now) (scan x m now) (N.val - m.retired.length)
        i (toCommit c) := by
    unfold afterWatch
    simp only [Handoff.handoff]
    split <;> rename_i h <;> simp [h]
  rw [hp, permitted_iff]
  constructor
  · rintro ⟨⟨ha, hfit⟩, hr⟩
    refine ⟨⟨ha, hf, ?_⟩, hfit⟩
    simp only [scan, Image.book, List.length_map]
    omega
  · rintro ⟨⟨ha, _, hr⟩, hfit⟩
    simp only [scan, Image.book, List.length_map] at hr
    exact ⟨⟨ha, hfit⟩, by omega⟩

private theorem permitted_of_can (hc : CanHandoff x m now c) (hf : ¬ m.past (encode id)) :
    Handoff.Permitted (afterWatch x m now) (scan x m now) N.val (encode id) (toCommit c) := by
  refine (permitted_iff _ _ _ _ _).mpr ⟨hc.1.1, hf, ?_⟩
  have hr := hc.2
  simp only [scan, Image.book, List.length_map]
  omega

/-! ## The extracted non-cancellation branch -/

/-- Factor the common prefix of the extracted quote and close branches.
The stamp uses the installed revision only on the active-source branch. -/
noncomputable def plan (x : Maker N) (now : Millis) (act : Action) :
    Result (Mode × Bool × Std.U64 × Overlay) := do
  match x.installed with
  | none => ok (x.mode, x.watch_expiry, 0#u64, Overlay.TOP)
  | some p =>
    let (revision, s) := p
    let active ← core.cmp.PartialEq.ne.trait_default Mode.Insts.CoreCmpPartialEqMode
      x.mode Mode.Suspended
    if active then
      let folded ← Source.overlay_for s now x.windows act
      let base ← Overlay.join x.local folded
      let (md, watch) ← observe x s now
      let restricted ← Mode.Insts.CoreCmpPartialEqMode.eq md Mode.Restricted
      let limits ← if restricted then Overlay.join base reducingLimits else ok base
      ok (md, watch, revision, limits)
    else ok (x.mode, x.watch_expiry, 0#u64, Overlay.TOP)

def applied (x : Maker N) : Std.U64 :=
  if toMode x.mode = .suspended then 0#u64 else
  match x.installed with
  | none => 0#u64
  | some p => p.1

theorem plan_spec (h : Represents x.windows.buf.val x.book m) (hv : ValidSchedule x)
    (now : Millis) (hc : commitment_of act = ok (some c)) :
    ∃ md watch limits, plan x now act = ok (md, watch, applied x, limits) ∧
      control { x with mode := md, watch_expiry := watch } = afterWatch x m now ∧
      (Allowed limits x.book c ↔ Eligible x m now c) := by
  cases hi : x.installed with
  | none =>
    rw [← hi]
    have hp : afterWatch x m now = control x := by
      simp [afterWatch, Handoff.prepare, control, hi]
    refine ⟨x.mode, x.watch_expiry, .TOP, ?_, hp.symm, ?_⟩
    · simp [plan, applied, hi]
    · simp [Allowed, top_maps, top_denies, Eligible, Policy, hp, control, hi]
  | some p =>
    rw [← hi]
    obtain ⟨revision, s⟩ := p
    by_cases hs : toMode x.mode = .suspended
    · have hp : afterWatch x m now = control x := by
        simp [afterWatch, Handoff.prepare, control, hs]
      refine ⟨x.mode, x.watch_expiry, .TOP, ?_, hp.symm, ?_⟩
      · simp [plan, applied, hi, active_test, hs]
      · simp [Allowed, top_maps, top_denies, Eligible, Policy, hp, control, hs]
    · have valid := hv revision s hi
      obtain ⟨folded, ho, _⟩ := returns (Schedule.overlay_for_spec s valid now x.windows act)
      obtain ⟨base, hj, _⟩ := returns (join_maps x.local folded)
      have hb := effective_iff valid revision m.book.state hc ho hj
      obtain ⟨md, watch, hw, hp, hm⟩ := observe_spec h hi hs now
      obtain ⟨limits, el, hl⟩ := guarded_spec md base m.book.state (toCommit c)
      refine ⟨md, watch, limits, ?_, hp, ?_⟩
      · simp [plan, applied, hi, active_test, hs, ho, hj, hw, restricted_test, el]
      · rw [Allowed, h.ledger, Eligible, ← hp, hl, hb]
        simp [Policy, control, hi, hm, scan, and_assoc]

abbrev Reply := core.result.Result (Option book.Id) book.AdmitError

def stamped (act : Action) (st : Stamp) : Reply →
    core.result.Result (Admitted × Option book.Id) book.AdmitError
  | .Ok id => .Ok (⟨act, st⟩, id)
  | .Err e => .Err e

open core.result.Result.Insts in
private theorem handoff_body (x : Maker N) (now : Millis)
    (hc : commitment_of act = ok (some c)) :
    Maker.handoff x now act = (do
      let (md, watch, revision, limits) ← plan x now act
      let (r, b) ← book.Book.reserve x.book limits act ⟨revision, now⟩ now x.windows.buf
      let cf ← CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let (_, id) := val
        ok (.Ok id, { x with book := b, mode := md, watch_expiry := watch })
      | .Break residual =>
        let r' ← CoreOpsTry_traitFromResidualResult.from_residual
          (Option book.Id) (core.convert.FromSame book.AdmitError) residual
        ok (r', { x with book := b, mode := md, watch_expiry := watch })) := by
  cases act with
  | Quote | Close => rfl
  | CancelQuote | CancelOrders => simp [commitment_of] at hc

open core.result.Result.Insts in
private theorem dispatch {md : Mode} {watch : Bool} {revision : Std.U64} {limits : Overlay}
    {r : Reply} {b : book.Book N} (hc : commitment_of act = ok (some c))
    (hp : plan x now act = ok (md, watch, revision, limits))
    (hr : book.Book.reserve x.book limits act ⟨revision, now⟩ now x.windows.buf =
      ok (stamped act ⟨revision, now⟩ r, b)) :
    Maker.handoff x now act =
      ok (r, { x with book := b, mode := md, watch_expiry := watch }) := by
  rw [handoff_body x now hc, hp, bind_ok]
  cases r <;> simp only [stamped] at hr <;>
    simp [hr, CoreOpsTry.branch, CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

/-- Cancels neither consume the watch nor consult or release a reservation. -/
theorem handoff_cancel (x : Maker N) (now : Millis) (hc : commitment_of act = ok none) :
    Maker.handoff x now act = ok (.Ok none, x) := by
  cases act with
  | Quote | Close => simp [commitment_of] at hc
  | CancelQuote | CancelOrders => rfl

/-- Without a report, or while suspended, even a reducing close is refused.
This branch does not read a schedule or a slot. -/
theorem handoff_blocked (x : Maker N) (now : Millis) (hc : commitment_of act = ok (some c))
    (hb : x.installed = none ∨ x.mode = .Suspended) :
    ∃ reason, Maker.handoff x now act = ok (.Err (.Refused reason), x) := by
  have hp : plan x now act = ok (x.mode, x.watch_expiry, 0#u64, Overlay.TOP) := by
    rcases hb with hi | hs
    · simp [plan, hi]
    · cases hi : x.installed with
      | none => simp [plan, hi]
      | some p => obtain ⟨rev, s⟩ := p; simp [plan, hi, hs, active_test, toMode]
  obtain ⟨⟨r, l⟩, ha, _⟩ := returns (admit_spec Overlay.TOP x.book.ledger act ⟨0#u64, now⟩)
  cases r with
  | Err reason =>
    refine ⟨reason, ?_⟩
    exact dispatch (r := .Err (.Refused reason)) (b := x.book) hc hp
      (reserve_refused now x.windows.buf ha)
  | Ok adm =>
    have hg := (admit_is_issue ha hc).1
    rw [top_maps] at hg
    exact (top_denies _ _ hg).elim

/-! ## Exact reservation and refusal outcomes -/

def Outcome (x : Maker N) (m : Image) (now : Millis) (c : Commitment)
    (r : Reply) (b : book.Book N) : Prop :=
  match r with
  | .Err e => b = x.book ∧ ¬ CanHandoff x m now c ∧ (e = .Full ↔ Eligible x m now c)
  | .Ok none => False
  | .Ok (some id) =>
    CanHandoff x m now c ∧ ¬ m.past (encode id) ∧
    ∃ (d : Std.U128) (tail : List Node),
      m.spare = (id.slot, id.generation) :: tail ∧
      d.val = now.val + (toCommit c).ttl + x.windows.buf.val ∧
      Represents x.windows.buf.val b (m.push (issued id c now d) tail) ∧
      book.Book.get b id = ok (some (issued id c now d))

/-- The mode and watch are committed even when reservation fails. The report,
local overlay and windows are never changed by a handoff. -/
structure Attempt (x : Maker N) (m : Image) (now : Millis) (act : Action)
    (c : Commitment) (r : Reply) (z : Maker N) : Prop where
  windows : z.windows = x.windows
  local_eq : z.local = x.local
  installed : z.installed = x.installed
  control_eq : control z = afterWatch x m now
  reserve : ∃ limits, plan x now act = ok (z.mode, z.watch_expiry, applied x, limits) ∧
    (Allowed limits x.book c ↔ Eligible x m now c) ∧
    book.Book.reserve x.book limits act ⟨applied x, now⟩ now x.windows.buf =
      ok (stamped act ⟨applied x, now⟩ r, z.book)
  outcome : Outcome x m now c r z.book

theorem handoff_spec (h : Represents x.windows.buf.val x.book m) (hv : ValidSchedule x)
    (now : Millis) (hc : commitment_of act = ok (some c)) :
    Maker.handoff x now act ⦃ p => Attempt x m now act c p.1 p.2 ⦄ := by
  obtain ⟨md, watch, limits, hp, hcontrol, he⟩ := plan_spec h hv now hc
  let st : Stamp := ⟨applied x, now⟩
  have finish (r : Reply) (b : book.Book N)
      (hr : book.Book.reserve x.book limits act st now x.windows.buf =
        ok (stamped act st r, b)) (hout : Outcome x m now c r b) :
      Maker.handoff x now act ⦃ p => Attempt x m now act c p.1 p.2 ⦄ := by
    rw [dispatch hc hp hr]
    apply (WP.spec_ok _).mpr
    exact ⟨rfl, rfl, rfl, hcontrol, ⟨limits, hp, he, hr⟩, hout⟩
  rcases BookProof.reserve_spec (beta := x.windows.buf) h limits act st now hc with
    ⟨hn, reason, _, hr⟩ | ⟨hok, hr⟩
  · have bad := mt he.mpr hn
    exact finish (.Err (.Refused reason)) x.book hr
      ⟨rfl, fun ha => bad ha.1, by simp [bad]⟩
  · have good := he.mp hok
    have hcap := h.capacity
    cases hf : m.spare with
    | nil =>
      rw [hf] at hr hcap
      have full : m.live.length + m.retired.length = N.val := by simpa using hcap
      exact finish (.Err .Full) x.book hr
        ⟨rfl, fun ha => (Nat.not_lt_of_ge (Nat.le_of_eq full.symm)) ha.2,
          iff_of_true rfl good⟩
    | cons node tail =>
      obtain ⟨i, g⟩ := node
      rw [hf] at hr hcap
      obtain ⟨fresh, _, d, b, hd, hb, rep, get⟩ := hr
      have room : m.live.length + m.retired.length < N.val := by
        rw [List.length_cons] at hcap
        omega
      exact finish (.Ok (some ⟨i, g⟩)) b hb
        ⟨⟨good, room⟩, fresh, d, tail, hf, hd, rep, get⟩

theorem handoff_result (h : Represents x.windows.buf.val x.book m) (hv : ValidSchedule x)
    (hc : commitment_of act = ok (some c)) {r : Reply}
    (he : Maker.handoff x now act = ok (r, z)) : Attempt x m now act c r z := by
  have ha := of_spec (handoff_spec h hv now hc) he
  exact ha

theorem handoff_iff (h : Represents x.windows.buf.val x.book m) (hv : ValidSchedule x)
    (now : Millis) (hc : commitment_of act = ok (some c)) :
    (∃ id z, Maker.handoff x now act = ok (.Ok (some id), z)) ↔ CanHandoff x m now c := by
  constructor
  · rintro ⟨id, z, he⟩
    exact (handoff_result h hv hc he).outcome.1
  · intro good
    obtain ⟨⟨r, z⟩, he, ha⟩ := returns (handoff_spec h hv now hc)
    have ho : Outcome x m now c r z.book := ha.outcome
    cases r with
    | Err e => exact (ho.2.1 good).elim
    | Ok oid =>
      cases oid with
      | none => exact False.elim ho
      | some id => exact ⟨id, z, he⟩

theorem handoff_refused (h : Represents x.windows.buf.val x.book m) (hv : ValidSchedule x)
    (hc : commitment_of act = ok (some c)) {e : book.AdmitError}
    (he : Maker.handoff x now act = ok (.Err e, z)) :
    z.book = x.book ∧ control z = afterWatch x m now ∧ ¬ CanHandoff x m now c ∧
      (e = .Full ↔ Eligible x m now c) := by
  have ha := handoff_result h hv hc he
  exact ⟨ha.outcome.1, ha.control_eq, ha.outcome.2⟩

/-- Positivity of the actual remainders suffices for the pending test. In
particular, it does not depend on a scan having just established A2. -/
private theorem pending_iff {buf : Nat} {b : book.Book N} (h : Represents buf b m) :
    m.book.state.hi ≠ m.book.state.lo ↔ m.live ≠ [] := by
  change (aggregate m.pos (m.live.map toPending)).hi ≠
    (aggregate m.pos (m.live.map toPending)).lo ↔ m.live ≠ []
  cases hl : m.live with
  | nil => exact iff_of_false (fun hn => hn rfl) (fun hn => hn rfl)
  | cons e es =>
    have he : e ∈ m.live := by rw [hl]; exact List.mem_cons_self
    have hp : 0 < (toPending e).left := (h.entry he).1.1.1
    refine iff_of_true ?_ (by simp)
    cases hs : (toPending e).quote.side <;> cases hk : (toPending e).quote.kind <;>
      simp only [List.map_cons, aggregate, Risk.State.add, hs, hk, Risk.State.hi,
        Risk.State.lo] <;> omega

open scoped Classical in
theorem Attempt.expired {r : Reply} (ha : Attempt x m now act c r z)
    (h : Represents x.windows.buf.val x.book m) {revision : Std.U64} {s : Source}
    (hi : x.installed = some (revision, s)) (hs : toMode x.mode ≠ .suspended)
    (hw : x.watch_expiry = true) (ht : s.published_at.val + s.lease.val < now.val) :
    control z =
      if m.live ≠ [] ∨ ¬ Risk.Within (toOverlay s.stale) (toState x.book.ledger) then
        { control x with mode := .restricted, watchExpiry := false }
      else { control x with watchExpiry := false } := by
  rw [ha.control_eq, h.ledger]
  simp [afterWatch, Handoff.prepare, control, scan, hi, hs, hw, report,
    Schedule.toSource, ht, pending_iff h]

theorem handoff_only_reducing (h : Represents x.windows.buf.val x.book m)
    (hv : ValidSchedule x) (hc : commitment_of act = ok (some c))
    (he : Maker.handoff x now act = ok (.Ok (some id), z))
    (hb : x.mode = .Restricted ∨ z.mode = .Restricted) :
    (toCommit c).kind = .close ∧ Risk.Reducing (toState x.book.ledger) (toCommit c) := by
  have ha := handoff_result h hv hc he
  have hp := permitted_of_can ha.outcome.1 ha.outcome.2.1
  have blocked : (afterWatch x m now).mode ≠ .normal := by
    rcases hb with hx | hz
    · exact Handoff.blocked_until_recheck
        (.tail (.refl (control x)) (.attempt (control x) (scan x m now)))
        (by simp [control, hx, toMode])
    · rw [← ha.control_eq]
      simp [control, hz, toMode]
  rw [h.ledger]
  exact Handoff.only_reducing blocked hp

/-! ## Per-ID and timed projections of successful operations -/

/-- The timed state is the projection of the concrete ledger at both ends.
The quote list and the close windows come from the same represented book. -/
def Projects (g : Gate) (other : Risk.Traj) (ahead buf t : Nat) (op : Op)
    (b b' : book.Book N) (m u : Image) : Prop :=
  Success g other N.val ahead buf op (t, m.book) (t, u.book) ∧
    let f := g.report.effective other t
    Risk.TStep f ahead buf (t, toState b.ledger) (t, toState b'.ledger) ∧
      Risk.BStep f ahead buf (t, quotes m.book.pending) (t, quotes u.book.pending) ∧
      (Closes f buf t m.book.pending → Closes f buf t u.book.pending)

private theorem projects {g : Gate} {other : Risk.Traj} {ahead buf t : Nat} {op : Op}
    {b b' : book.Book N} (h : Represents buf b m) (hu : Represents buf b' u)
    (hs : Success g other N.val ahead buf op (t, m.book) (t, u.book)) :
    Projects g other ahead buf t op b b' m u := by
  refine ⟨hs, ?_⟩
  rw [h.ledger, hu.ledger]
  exact hs.project (u := t) (Nat.le_refl _)

/-- Success installs the full original commitment at the actual handoff time.
No delivery acknowledgement is needed for the reservation to be present. -/
theorem handoff_success (h : Represents x.windows.buf.val x.book m) (hv : ValidSchedule x)
    (hc : commitment_of act = ok (some c))
    (he : Maker.handoff x now act = ok (.Ok (some id), z)) :
    ∃ (d : Std.U128) (u : Image),
      d.val = now.val + (toCommit c).ttl + x.windows.buf.val ∧
      book.Book.get z.book id = ok (some (issued id c now d)) ∧
      Represents x.windows.buf.val z.book u ∧
      u.book = m.book.reserve now.val (encode id) (toCommit c) ∧
      toState z.book.ledger = (toState x.book.ledger).add (toCommit c) ∧
      Handoff.handoff (control x) (scan x m now) N.val (encode id) (some (toCommit c)) =
        (control z, true, u.book) ∧
      ∃ r, (control z).installed = some r ∧
        Projects ⟨r, decide ((control z).mode = .restricted)⟩ (fun _ => toOverlay x.local)
          x.windows.ahead.val x.windows.buf.val now.val (.issue (encode id) (toCommit c))
          x.book z.book m u := by
  have ha := handoff_result h hv hc he
  obtain ⟨good, fresh, d, tail, _, hd, rep, get⟩ := ha.outcome
  let u := m.push (issued id c now d) tail
  have hu : u.book = m.book.reserve now.val (encode id) (toCommit c) :=
    push_book m id c now d tail
  have hp := permitted_of_can good fresh
  refine ⟨d, u, hd, get, rep, hu, ?_, ?_, ?_⟩
  · rw [h.ledger]
    exact rep.ledger
  · rw [ha.control_eq, hu]
    unfold afterWatch at hp ⊢
    simp only [Handoff.handoff, ite_eq_left hp]
    rfl
  · obtain ⟨_, r, hi, issue⟩ := hp
    refine ⟨r, ?_, projects h rep ?_⟩
    · rw [ha.control_eq]; exact hi
    · rw [ha.control_eq, hu]
      exact .issue now.val m.book (encode id) (toCommit c) issue

/-- In particular an uncertain handoff followed by a cancellation retains
that ID, its entire original size and its original inclusive deadline. -/
theorem retained_after_cancel (h : Represents x.windows.buf.val x.book m)
    (hv : ValidSchedule x) (hc : commitment_of act = ok (some c))
    (he : Maker.handoff x now act = ok (.Ok (some id), z))
    (later : Millis) {cancel : Action} (hn : commitment_of cancel = ok none) :
    Maker.handoff z later cancel = ok (.Ok none, z) ∧
      ∃ d : Std.U128, d.val = now.val + (toCommit c).ttl + x.windows.buf.val ∧
        book.Book.get z.book id = ok (some (issued id c now d)) := by
  obtain ⟨d, _, hd, hg, _⟩ := handoff_success h hv hc he
  exact ⟨handoff_cancel z later hn, d, hd, hg⟩

/-! ## Confirmations do not consult or update the control -/

/-- A confirmed fill or final drop uses the entry's own ID and remainder.
The result is independent of the installed schedule, mode and expiry watch. -/
theorem confirm_spec {buf : Nat} (h : Represents buf x.book m) (id : book.Id)
    (s : maker_risk.Step) :
    (¬ CanRelease m id s ∧ Maker.confirm x id s = ok (.Err (), x)) ∨
    ∃ e ∈ m.live, e.id = id ∧ Matches e s ∧
      ∃ (b : book.Book N) (u : Image),
        book.Book.apply x.book id s = ok (.Ok (), b) ∧
        Maker.confirm x id s = ok (.Ok (), { x with book := b }) ∧
        Released buf m e (fills s) (amount s) b u ∧
        Risk.Env (toState x.book.ledger) (toState b.ledger) ∧
        ∀ (g : Gate) (other : Risk.Traj) (ahead t : Nat),
          Projects g other ahead buf t (.release (fills s) (encode id) (amount s).val)
            x.book b m u := by
  rcases BookProof.apply_spec h id s with
    ⟨hn, he⟩ | ⟨e, hm, hid, matchStep, b, u, he, hr⟩
  · exact .inl ⟨hn, by simp only [Maker.confirm, he, bind_ok]; rfl⟩
  · refine .inr ⟨e, hm, hid, matchStep, b, u, he, ?_, hr, ?_, ?_⟩
    · simp only [Maker.confirm, he, bind_ok]
      rfl
    · rw [h.ledger, hr.rep.ledger]
      change Risk.Env (aggregate m.pos m.book.pending) (aggregate u.pos u.book.pending)
      rw [hr.position]
      exact hr.debit.env m.pos (fills s)
    · intro g other ahead t
      apply projects h hr.rep
      rw [← hid]
      exact hr.operation g other ahead t

theorem confirm_iff {buf : Nat} (h : Represents buf x.book m) (id : book.Id)
    (s : maker_risk.Step) :
    (∃ z, Maker.confirm x id s = ok (.Ok (), z)) ↔ CanRelease m id s := by
  rcases confirm_spec h id s with
    ⟨hn, he⟩ | ⟨e, hm, hid, matchStep, b, _, _, he, _⟩
  · constructor
    · rintro ⟨z, hz⟩
      simp [he] at hz
    · exact fun hc => (hn hc).elim
  · exact ⟨fun _ => ⟨e, hm, hid, matchStep⟩, fun _ => ⟨{ x with book := b }, he⟩⟩

theorem confirm_error_iff {buf : Nat} (h : Represents buf x.book m) (id : book.Id)
    (s : maker_risk.Step) (z : Maker N) :
    Maker.confirm x id s = ok (.Err (), z) ↔ ¬ CanRelease m id s ∧ z = x := by
  rcases confirm_spec h id s with
    ⟨hn, he⟩ | ⟨e, hm, hid, matchStep, _, _, _, he, _⟩
  · simp [he, hn, eq_comm]
  · have hc : CanRelease m id s := ⟨e, hm, hid, matchStep⟩
    simp [he, hc]

end HandoffProof
