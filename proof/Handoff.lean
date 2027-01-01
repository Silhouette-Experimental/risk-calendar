import Book
import Schedule
import Support
import RiskCalendar.Handoff

open Aeneas Aeneas.Std Result Support
open risk_kernel risk_kernel.schedule risk_kernel.book risk_kernel.risk_calendar risk_kernel.risk_calendar.handoff Bridge BookProof
open Risk.Operations RiskCalendar

namespace HandoffProof

variable {N : Std.Usize} {x z : Maker N} {m u : Image} {now : Millis}
  {act : Action} {c : Commitment} {id : book.Id}

/-! ## Projection of the installed control and the current book -/

def toMode : Mode → Handoff.Mode
  | .Normal => .normal
  | .Restricted => .restricted
  | .Suspended => .suspended

def report (revision : Std.U64) (s : Source) : Handoff.Report :=
  ⟨revision.val, Schedule.toSource s⟩

def control (x : Maker N) : Handoff.Control :=
  ⟨x.installed.map (fun p => report p.1 p.2), toMode x.mode, x.watch_expiry⟩

def scan (x : Maker N) (m : Image) (now : Millis) : Handoff.Scan :=
  ⟨now.val, fun _ => toOverlay x.local, x.book.windows.ahead.val, x.book.windows.buf.val, m.book⟩

noncomputable def afterWatch (x : Maker N) (m : Image) (now : Millis) : Handoff.Control :=
  Handoff.prepare (control x) (scan x m now)

/-- Installation validates the schedule. No compatibility or admission fact is
required of an installed report here. -/
def ValidSchedule (x : Maker N) : Prop :=
  ∀ revision s, x.installed = some (revision, s) → Schedule.ValidSegs s.trajectory.val

theorem active_test (md : Mode) :
    core.cmp.PartialEq.ne.trait_default Mode.Insts.CoreCmpPartialEqMode md .Suspended =
      ok (decide (toMode md ≠ .suspended)) := by
  change (do let v ← Mode.Insts.CoreCmpPartialEqMode.eq md .Suspended; ok (!v)) = _
  cases md <;> simp [Mode.Insts.CoreCmpPartialEqMode.eq, Mode.read_discriminant, toMode]

private theorem restricted_test (md : Mode) :
    Mode.Insts.CoreCmpPartialEqMode.eq md .Restricted =
      ok (decide (toMode md = .restricted)) := by
  cases md <;> simp [Mode.Insts.CoreCmpPartialEqMode.eq, Mode.read_discriminant, toMode]

/-! ## Observing expiry at the handoff time -/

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

private theorem observe_spec (h : Represents x.book m)
    {revision : Std.U64} {s : Source} (hi : x.installed = some (revision, s))
    (hs : toMode x.mode ≠ .suspended) (now : Millis) :
    ∃ md watch, observe x s now = ok (md, watch) ∧
      control { x with mode := md, watch_expiry := watch } = afterWatch x m now ∧
      toMode md ≠ .suspended := by
  by_cases hw : x.watch_expiry = true
  · by_cases hl : now.val ≤ s.published_at.val + s.lease.val
    · refine ⟨x.mode, x.watch_expiry, ?_, ?_, hs⟩
      · simp [observe, hw, lease_live_eq, hl]
      · simp [afterWatch, Handoff.prepare, control, scan, hi, hs, report,
          Schedule.toSource, Nat.not_lt_of_ge hl]
    · have ht := Nat.lt_of_not_ge hl
      have dead : handoff.lease_live s now = ok false := by simp [lease_live_eq, hl]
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

/-! ## Local limits and the reducing-close guard -/

/-- Local limits are constant over an interval, so the two windows do not matter. -/
private theorem admAt_const (o : Risk.Overlay) (t ahead buf : Nat) (s : Risk.State)
    (c : Risk.Commit) : Risk.AdmAt (fun _ => o) t ahead buf s c ↔ Risk.Adm o s c :=
  ⟨fun h => ⟨h.1 t (Nat.le_refl _) (by omega), h.2 t (Nat.le_refl _) (by omega)⟩,
    fun h => ⟨fun _ _ _ => h.1, fun _ _ _ => h.2⟩⟩

def reducingLimits : Overlay :=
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

def Eligible (x : Maker N) (m : Image) (now : Millis) (c : Commitment) : Prop :=
  Handoff.Permitted (afterWatch x m now) (scan x m now) (toCommit c) ∧
    Fits64 (m.book.state.add (toCommit c))

/-- Retired slots cannot be used even when the logical pending list is short. -/
def CanHandoff (x : Maker N) (m : Image) (now : Millis) (c : Commitment) : Prop :=
  Eligible x m now c ∧ m.live.length + m.retired.length < N.val

/-! ## Dispatch to the kernel's reservation -/

/-- Without a report, or while suspended, even a reducing close is refused.
This branch does not read a schedule or a slot. -/
theorem handoff_blocked (x : Maker N) (now : Millis) (act : Action)
    (hb : x.installed = none ∨ x.mode = .Suspended) :
    Maker.handoff x now act = ok (.Err (.Refused .Clip), x) := by
  rcases hb with hi | hs
  · simp [Maker.handoff, hi]
  · cases hi : x.installed with
    | none => simp [Maker.handoff, hi]
    | some p => obtain ⟨_, _⟩ := p; simp [Maker.handoff, hi, active_test, hs, toMode]

abbrev Reply := core.result.Result (Admitted × book.Id) book.AdmitError

/-- The kernel call an active handoff makes once the expiry check has set the mode to `md`. -/
def activeReserve (x : Maker N) (s : Source) (md : Mode) (act : Action) (now : Millis) :
    Result (Reply × book.Book N 1#usize) := do
  let loc ← (if toMode md = .restricted then Overlay.join x.local reducingLimits else ok x.local)
  book.Book.reserve x.book (Array.make 1#usize [s]) loc act now

/-- An active handoff passes the kernel limits that admit exactly the eligible commitments. -/
private theorem active_spec (h : Represents x.book m) (hv : ValidSchedule x) (now : Millis)
    (hc : commitment_of act = ok c) {revision : Std.U64} {s : Source}
    (hi : x.installed = some (revision, s)) (hs : toMode x.mode ≠ .suspended) :
    ∃ md watch limits,
      control { x with mode := md, watch_expiry := watch } = afterWatch x m now ∧
      (Allowed limits x.book c ↔ Eligible x m now c) ∧
      activeReserve x s md act now = book.Book.reserve_under x.book limits act now ∧
      Maker.handoff x now act = (do
        let (r, b) ← book.Book.reserve_under x.book limits act now
        ok (r, { x with book := b, mode := md, watch_expiry := watch })) := by
  obtain ⟨md, watch, hw, hp, hm⟩ := observe_spec h hi hs now
  obtain ⟨loc, el, hl⟩ := guarded_spec md x.local m.book.state (toCommit c)
  obtain ⟨limits, er, ha⟩ := BookProof.reserve_spec x.book (Array.make 1#usize [s])
    (by simpa using hv revision s hi) loc act now
  refine ⟨md, watch, limits, hp, ?_, ?_, ?_⟩
  · have hview := ha c hc m.book.state
    simp only [Array.make_val, List.mem_singleton, forall_eq] at hview
    rw [Allowed, h.ledger, Eligible, ← hp]
    refine and_congr_left' ⟨?_, ?_⟩
    · rintro ⟨hz, hadm⟩
      obtain ⟨hloc, hsrc⟩ := hview.mp hadm
      obtain ⟨⟨_, hloc⟩, guard⟩ := hl.mp ⟨hz, hloc⟩
      exact ⟨hm, report revision s, by simp [control, hi], hz,
        (Risk.admAt_join ..).mpr ⟨hsrc, (admAt_const ..).mpr hloc⟩, guard⟩
    · rintro ⟨_, r, hr, hz, fits, guard⟩
      obtain rfl : report revision s = r := by simpa [control, hi] using hr
      obtain ⟨hsrc, hloc⟩ := (Risk.admAt_join ..).mp fits
      exact ⟨hz, hview.mpr ⟨(hl.mpr ⟨⟨hz, (admAt_const ..).mp hloc⟩, guard⟩).2, hsrc⟩⟩
  · simp only [activeReserve, el, bind_ok, er]
  · simp only [Maker.handoff, hi, active_test, bind_ok, decide_eq_true_eq, ite_eq_left hs,
      restricted_test]
    change Aeneas.Std.bind (observe x s now) _ = _
    rw [hw, bind_ok]
    change Aeneas.Std.bind (if toMode md = .restricted then
      Overlay.join x.local reducingLimits else ok x.local) _ = _
    rw [el, bind_ok, er]

/-! ## Exact reservation and refusal outcomes -/

/-- The returned token names the admitted action, and the ID its reservation. -/
def Outcome (x : Maker N) (m : Image) (now : Millis) (act : Action) (c : Commitment)
    (r : Reply) (b : book.Book N 1#usize) : Prop :=
  match r with
  | .Err e => b = x.book ∧ ¬ CanHandoff x m now c ∧ (e = .Full ↔ Eligible x m now c)
  | .Ok (adm, id) =>
    adm = ⟨act⟩ ∧ CanHandoff x m now c ∧ ¬ m.past (encode id) ∧
    ∃ (d : Std.U128) (tail : List Node),
      m.spare = (id.slot, id.generation) :: tail ∧
      d.val = now.val + (toCommit c).ttl + x.book.windows.buf.val ∧
      Represents b (m.push (issued id c now d) tail) ∧
      book.Book.get b id = ok (some (issued id c now d))

/-- The mode and watch are committed even when reservation fails. The report,
local overlay and windows are never changed by a handoff. While the maker is active, the
reply and book are exactly those of `activeReserve`; `handoff_blocked` covers the rest. -/
structure Attempt (x : Maker N) (m : Image) (now : Millis) (act : Action)
    (c : Commitment) (r : Reply) (z : Maker N) : Prop where
  windows : z.book.windows = x.book.windows
  local_eq : z.local = x.local
  installed : z.installed = x.installed
  control_eq : control z = afterWatch x m now
  reserve : ∀ rev s, x.installed = some (rev, s) → x.mode ≠ .Suspended →
    activeReserve x s z.mode act now = ok (r, z.book)
  outcome : Outcome x m now act c r z.book

theorem handoff_spec (h : Represents x.book m) (hv : ValidSchedule x)
    (now : Millis) (hc : commitment_of act = ok c) :
    Maker.handoff x now act ⦃ p => Attempt x m now act c p.1 p.2 ⦄ := by
  by_cases hb : x.installed = none ∨ x.mode = .Suspended
  · have hp : afterWatch x m now = control x := by
      rcases hb with hi | hs
      · simp [afterWatch, Handoff.prepare, control, hi]
      · simp [afterWatch, Handoff.prepare, control, hs, toMode]
    have bad : ¬ Eligible x m now c := by
      rw [Eligible, hp]
      rintro ⟨⟨hs, r, hi, _⟩, _⟩
      rcases hb with hn | hn <;> simp [control, hn, toMode] at hs hi
    rw [handoff_blocked x now act hb]
    exact (WP.spec_ok _).mpr
      ⟨rfl, rfl, rfl, hp.symm, fun _ _ hi hs => (hb.elim (by simp [hi]) hs).elim,
        rfl, fun hc => bad hc.1, by simp [bad]⟩
  obtain ⟨hi, hs⟩ := not_or.mp hb
  obtain ⟨⟨revision, s⟩, hi⟩ := Option.ne_none_iff_exists'.mp hi
  have hs : toMode x.mode ≠ .suspended := by cases hm : x.mode <;> simp [hm, toMode] at hs ⊢
  obtain ⟨md, watch, limits, hp, he, call, hr⟩ := active_spec h hv now hc hi hs
  have finish {r : Reply} {b : book.Book N 1#usize}
      (hk : book.Book.reserve_under x.book limits act now = ok (r, b))
      (hw : b.windows = x.book.windows) (ho : Outcome x m now act c r b) :
      Maker.handoff x now act ⦃ p => Attempt x m now act c p.1 p.2 ⦄ := by
    rw [hr, hk, bind_ok]
    refine (WP.spec_ok _).mpr ?_
    refine ⟨hw, rfl, rfl, hp, ?_, ho⟩
    intro rev' s' hi' _
    cases Option.some.inj (hi.symm.trans hi')
    exact call.trans hk
  rcases BookProof.reserve_under_spec h limits act now hc with
    ⟨hn, reason, _, hk⟩ | ⟨hok, hk⟩
  · have bad := mt he.mpr hn
    refine finish hk rfl ?_
    exact ⟨rfl, fun ha => bad ha.1, by simp [bad]⟩
  have good := he.mp hok
  have hcap := h.capacity
  cases hf : m.spare with
  | nil =>
    rw [hf] at hk hcap
    have full : m.live.length + m.retired.length = N.val := by simpa using hcap
    refine finish hk rfl ?_
    exact ⟨rfl, fun ha => (Nat.not_lt_of_ge (Nat.le_of_eq full.symm)) ha.2,
      iff_of_true rfl good⟩
  | cons node tail =>
    obtain ⟨i, g⟩ := node
    rw [hf] at hk hcap
    obtain ⟨fresh, _, d, b, hd, hw, hb, rep, get⟩ := hk
    have room : m.live.length + m.retired.length < N.val := by
      rw [List.length_cons] at hcap
      omega
    refine finish hb hw ?_
    exact ⟨rfl, ⟨good, room⟩, fresh, d, tail, hf, hd, rep, get⟩

theorem handoff_result (h : Represents x.book m) (hv : ValidSchedule x)
    (hc : commitment_of act = ok c) {r : Reply}
    (he : Maker.handoff x now act = ok (r, z)) : Attempt x m now act c r z := by
  have ha := of_spec (handoff_spec h hv now hc) he
  exact ha

theorem handoff_iff (h : Represents x.book m) (hv : ValidSchedule x)
    (now : Millis) (hc : commitment_of act = ok c) :
    (∃ id z, Maker.handoff x now act = ok (.Ok (⟨act⟩, id), z)) ↔ CanHandoff x m now c := by
  constructor
  · rintro ⟨id, z, he⟩
    exact (handoff_result h hv hc he).outcome.2.1
  · intro good
    obtain ⟨⟨r, z⟩, he, ha⟩ := returns (handoff_spec h hv now hc)
    have ho : Outcome x m now act c r z.book := ha.outcome
    cases r with
    | Err e => exact (ho.2.1 good).elim
    | Ok p =>
      obtain ⟨adm, id⟩ := p
      obtain rfl : adm = ⟨act⟩ := ho.1
      exact ⟨id, z, he⟩

theorem handoff_refused (h : Represents x.book m) (hv : ValidSchedule x)
    (hc : commitment_of act = ok c) {e : book.AdmitError}
    (he : Maker.handoff x now act = ok (.Err e, z)) :
    z.book = x.book ∧ control z = afterWatch x m now ∧ ¬ CanHandoff x m now c ∧
      (e = .Full ↔ Eligible x m now c) := by
  have ha := handoff_result h hv hc he
  exact ⟨ha.outcome.1, ha.control_eq, ha.outcome.2⟩

/-- Success returns the token for the action itself and reserves its full terms at the
handoff time. No delivery acknowledgement is needed for the reservation to be present. -/
theorem handoff_success (h : Represents x.book m) (hv : ValidSchedule x)
    (hc : commitment_of act = ok c) {adm : Admitted}
    (he : Maker.handoff x now act = ok (.Ok (adm, id), z)) :
    adm = ⟨act⟩ ∧ ∃ (d : Std.U128) (u : Image),
      d.val = now.val + (toCommit c).ttl + x.book.windows.buf.val ∧
      book.Book.get z.book id = ok (some (issued id c now d)) ∧
      Represents z.book u ∧
      u.book = m.book.reserve now.val (encode id) (toCommit c) ∧
      toState z.book.ledger = (toState x.book.ledger).add (toCommit c) ∧
      Handoff.Step (control z) (fun _ => toOverlay x.local) N.val x.book.windows.ahead.val
        x.book.windows.buf.val (now.val, m.book) (now.val, u.book) := by
  have ha := handoff_result h hv hc he
  obtain ⟨token, good, fresh, d, tail, _, hd, rep, get⟩ := ha.outcome
  have hu := push_book m id c now d tail
  refine ⟨token, d, m.push (issued id c now d) tail, hd, get, rep, hu, ?_, ?_⟩
  · rw [h.ledger]
    exact rep.ledger
  · rw [hu, ha.control_eq]
    refine .issue now.val m.book (encode id) (toCommit c) good.1.1 fresh ?_
    have room := good.2
    simp only [Image.book, List.length_map]
    omega

/-- Positivity of the actual remainders suffices for the pending test. In
particular, it does not depend on a scan having just established A2. -/
private theorem pending_iff (h : Represents x.book m) :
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
    (h : Represents x.book m) {revision : Std.U64} {s : Source}
    (hi : x.installed = some (revision, s)) (hs : toMode x.mode ≠ .suspended)
    (hw : x.watch_expiry = true) (ht : s.published_at.val + s.lease.val < now.val) :
    control z =
      if m.live ≠ [] ∨ ¬ Risk.Within (toOverlay s.stale) (toState x.book.ledger) then
        { control x with mode := .restricted, watchExpiry := false }
      else { control x with watchExpiry := false } := by
  rw [ha.control_eq, h.ledger]
  simp [afterWatch, Handoff.prepare, control, scan, hi, hs, hw, report,
    Schedule.toSource, ht, pending_iff h]

theorem handoff_only_reducing (h : Represents x.book m)
    (hv : ValidSchedule x) (hc : commitment_of act = ok c) {adm : Admitted}
    (he : Maker.handoff x now act = ok (.Ok (adm, id), z))
    (hb : x.mode = .Restricted ∨ z.mode = .Restricted) :
    (toCommit c).kind = .close ∧ Risk.Reducing (toState x.book.ledger) (toCommit c) := by
  have ha := handoff_result h hv hc he
  have hp := ha.outcome.2.1.1.1
  rw [h.ledger]
  rcases hb with hx | hz
  · obtain ⟨_, _, _, _, _, guard⟩ :=
      hp.start (.tail (.refl (control x)) (.attempt (control x) (scan x m now)))
    exact guard (by simp [control, hx, toMode])
  · obtain ⟨_, _, _, _, _, guard⟩ := hp
    exact guard (by rw [← ha.control_eq]; simp [control, hz, toMode])

/-! ## Confirmations do not consult or update the control -/

/-- A confirmed fill or final drop uses the entry's own ID and remainder.
The result is independent of the installed schedule, mode and expiry watch. -/
theorem confirm_spec (h : Represents x.book m) (id : book.Id) (s : risk_kernel.Step) :
    (¬ CanRelease m id s ∧ Maker.confirm x id s = ok (.Err (), x)) ∨
    ∃ e ∈ m.live, e.id = id ∧ Matches e s ∧
      ∃ (b : book.Book N 1#usize) (u : Image),
        book.Book.apply x.book id s = ok (.Ok (), b) ∧
        Maker.confirm x id s = ok (.Ok (), { x with book := b }) ∧
        Released x.book m e (fills s) (amount s) b u ∧
        Risk.Env (toState x.book.ledger) (toState b.ledger) ∧
        ∀ (g : Handoff.Control) (other : Risk.Traj) (cap ahead buf t : Nat),
          Handoff.Step g other cap ahead buf (t, m.book) (t, u.book) := by
  rcases BookProof.apply_spec h id s with
    ⟨hn, he⟩ | ⟨e, hm, hid, matchStep, b, u, he, hr⟩
  · exact .inl ⟨hn, by simp only [Maker.confirm, he, bind_ok]; rfl⟩
  · refine .inr ⟨e, hm, hid, matchStep, b, u, he, ?_, hr, ?_, fun g other cap ahead buf t => ?_⟩
    · simp only [Maker.confirm, he, bind_ok]
      rfl
    · rw [h.ledger, hr.rep.ledger]
      change Risk.Env (aggregate m.pos m.book.pending) (aggregate u.pos u.book.pending)
      rw [hr.position]
      exact hr.debit.env m.pos (fills s)
    · have hu : u.book = { m.book with
          pos := move (fills s) (toPending e).quote.side (amount s).val m.pos
          pending := u.book.pending } := by
        simp only [Image.book, hr.position, hr.history]
        rfl
      rw [hu]
      exact .release t m.book (fills s) (toPending e) _ _ hr.debit

theorem confirm_iff (h : Represents x.book m) (id : book.Id) (s : risk_kernel.Step) :
    (∃ z, Maker.confirm x id s = ok (.Ok (), z)) ↔ CanRelease m id s := by
  rcases confirm_spec h id s with
    ⟨hn, he⟩ | ⟨e, hm, hid, matchStep, b, _, _, he, _⟩
  · constructor
    · rintro ⟨z, hz⟩
      simp [he] at hz
    · exact fun hc => (hn hc).elim
  · exact ⟨fun _ => ⟨e, hm, hid, matchStep⟩, fun _ => ⟨{ x with book := b }, he⟩⟩

theorem confirm_error_iff (h : Represents x.book m) (id : book.Id)
    (s : risk_kernel.Step) (z : Maker N) :
    Maker.confirm x id s = ok (.Err (), z) ↔ ¬ CanRelease m id s ∧ z = x := by
  rcases confirm_spec h id s with
    ⟨hn, he⟩ | ⟨e, hm, hid, matchStep, _, _, _, he, _⟩
  · simp [he, hn, eq_comm]
  · have hc : CanRelease m id s := ⟨e, hm, hid, matchStep⟩
    simp [he, hc]

end HandoffProof
