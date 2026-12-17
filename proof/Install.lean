import Handoff
import Compatibility
import Report

open Aeneas Aeneas.Std Result
open maker_risk maker_risk.schedule maker_risk.book maker_risk.risk_calendar maker_risk.risk_calendar.handoff BookProof HandoffProof
open Risk.Operations

namespace InstallProof

variable {N : Std.Usize} {x z : Maker N} {m : Image} {original : Nat}
  {now : Millis} {r : handoff.Report}

private theorem returns {α : Type} {a : Result α} {P : α → Prop}
    (h : a ⦃ v => P v ⦄) : ∃ v, a = ok v ∧ P v := by
  cases a
  case ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  case vis e k => exact False.elim ((WP.spec_vis e k).mp h)
  case div => exact False.elim (WP.spec_div.mp h)

/-! ## Stored deadlines and the scan -/

private theorem find_live {α : Type} {es : List α} {e : α} (he : e ∈ es)
    (k : α → Nat) (hu : ∀ a ∈ es, k a = k e → a = e) :
    es.find? (fun a => k a == k e) = some e := by
  induction es with
  | nil => cases he
  | cons a es ih =>
    simp only [List.find?]
    split
    · next h => exact congrArg some (hu a List.mem_cons_self (beq_iff_eq.mp h))
    · next hn =>
      have hne : e ≠ a := by intro h; subst a; simp at hn
      exact ih ((List.mem_cons.mp he).resolve_left hne)
        (fun b hb => hu b (List.mem_cons_of_mem _ hb))

theorem scan_deadline (h : Represents original x.book m) (now : Millis)
    {e : book.Entry} (he : e ∈ m.live) :
    (scan x m now).deadline (encode e.id) = e.deadline.val := by
  have hf : m.live.find? (fun a => encode a.id == encode e.id) = some e := by
    refine find_live he (fun a => encode a.id) ?_
    intro a ha hid
    have heq : a.id = e.id := encode_injective hid
    have hg := (h.get_iff e.id e).mpr ⟨he, rfl⟩
    rw [(h.get_iff e.id a).mpr ⟨ha, heq⟩] at hg
    simpa using hg
  simp [scan, hf]

theorem scan_dated_iff (h : Represents original x.book m) (now : Millis) :
    (scan x m now).Dated ↔ Compatibility.Dated m now.val x.windows.buf.val := by
  constructor
  · intro hd e he
    obtain ⟨ha, hend⟩ := hd (toPending e) (List.mem_map.mpr ⟨e, he, rfl⟩)
    have heq : Deadline x.windows.buf.val e := (scan_deadline h now he).symm.trans hend
    refine ⟨ha.1, ?_, heq⟩
    rw [heq]
    exact ha.2
  · intro hd p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hl, hu, heq⟩ := hd e he
    rw [heq] at hu
    exact ⟨⟨hl, hu⟩, (scan_deadline h now he).trans heq⟩

/-- A successful date check establishes the requested buffer without changing
any entry. The inherited representation may have used a different buffer. -/
theorem dated_valid (h : Represents original x.book m) (now : Millis)
    (hd : Compatibility.Dated m now.val x.windows.buf.val) :
    Represents x.windows.buf.val x.book m ∧ Valid N.val x.windows.buf.val now.val m.book := by
  have rep : Represents x.windows.buf.val x.book m := by
    refine ⟨⟨h.layout.unique, h.layout.count, h.layout.cover, ?_⟩, h.head, h.ledger, h.fits⟩
    rintro ⟨i, s⟩ hx
    obtain ⟨hl, hi, hr, hg⟩ := h.layout.cell (i, s) hx
    refine ⟨hl, hi, hr, ?_⟩
    cases s with
    | Free | Retired => exact hg
    | Pending e =>
      have he : book.Book.entry_at x.book i = ok (some e) :=
        entry_at_read (b := x.book) (s := .Pending e) hi hr
      exact ⟨⟨hg.1.1, (hd e ((h.entry_at_iff i e).mp he).1).2.2⟩, hg.2⟩
  exact ⟨rep, rep.valid now.val (fun e he => ⟨(hd e he).1, (hd e he).2.1⟩)⟩

/-! ## Control operations -/

theorem control_installed {revision : Std.U64} {s : Source}
    (hi : x.installed = some (revision, s)) :
    (HandoffProof.control x).installed = some (report revision s) := by
  simp [HandoffProof.control, hi]

private theorem control_none (hi : x.installed = none) :
    (HandoffProof.control x).installed = none := by
  simp [HandoffProof.control, hi]

structure Preserved (original : Nat) (x : Maker N) (m : Image) (z : Maker N) : Prop where
  book : z.book = x.book
  windows : z.windows = x.windows
  local_eq : z.local = x.local
  rep : Represents original z.book m
  schedule : ValidSchedule z

structure Rechecked (original : Nat) (x : Maker N) (m : Image) (now : Millis)
    (z : Maker N) : Prop where
  preserved : Preserved original x m z
  installed : z.installed = x.installed
  control_eq : control z = Handoff.recheck (control x) (scan x m now)
  ready : z.installed ≠ none → toMode z.mode ≠ .suspended →
    Represents z.windows.buf.val z.book m ∧ Valid N.val z.windows.buf.val now.val m.book

theorem new_spec {b : book.Book N} (h : Represents original b m) (w : Windows) (loc : Overlay) :
    Maker.new b w loc ⦃ z => z.book = b ∧ z.windows = w ∧ z.local = loc ∧
      z.installed = none ∧ control z = Handoff.initial ∧
      Represents original z.book m ∧ ValidSchedule z ⦄ := by
  unfold Maker.new
  apply (WP.spec_ok _).mpr
  exact ⟨rfl, rfl, rfl, rfl, rfl, h, by simp [ValidSchedule]⟩

theorem suspend_spec (h : Represents original x.book m) (hv : ValidSchedule x) :
    Maker.suspend x ⦃ z => Preserved original x m z ∧ z.installed = x.installed ∧
      control z = Handoff.suspend (control x) ⦄ := by
  unfold Maker.suspend
  apply (WP.spec_ok _).mpr
  exact ⟨⟨rfl, rfl, rfl, h, hv⟩, rfl, rfl⟩

private theorem active_test (md : Mode) :
    core.cmp.PartialEq.ne.trait_default Mode.Insts.CoreCmpPartialEqMode md .Suspended =
      ok (decide (toMode md ≠ .suspended)) := by
  change (do let v ← Mode.Insts.CoreCmpPartialEqMode.eq md .Suspended; ok (!v)) = _
  cases md <;> simp [Mode.Insts.CoreCmpPartialEqMode.eq, Mode.read_discriminant, toMode]

private def watch (md : Mode) (s : Source) (now : Millis) : Bool :=
  if toMode md = .normal then decide (now.val ≤ s.published_at.val + s.lease.val) else false

private theorem recheck_present {revision : Std.U64} {s : Source} {md : Mode}
    (hs : toMode x.mode ≠ .suspended) (hi : x.installed = some (revision, s))
    (he : handoff.compatibility x.book x.local s now x.windows = ok md) :
    Maker.recheck x now =
      ok (md, { x with mode := md, watch_expiry := watch md s now }) := by
  simp only [Maker.recheck, active_test, bind_ok, decide_eq_true_eq, ite_eq_left hs]
  cases md <;>
    simp [hi, he, Mode.Insts.CoreCmpPartialEqMode.eq, Mode.read_discriminant,
      HandoffProof.lease_live_spec, watch, toMode]

/-- With an installed report, a mismatched deadline suspends the maker and
retains every slot. An already suspended maker also retains its watch. -/
theorem recheck_mismatch {revision : Std.U64} {s : Source}
    (hi : x.installed = some (revision, s)) {slot : Std.Usize} {e : book.Entry}
    (he : book.Book.entry_at x.book slot = ok (some e))
    (hm : ¬ Deadline x.windows.buf.val e) (now : Millis) :
    Maker.recheck x now = ok (.Suspended, { x with
      mode := .Suspended
      watch_expiry := if toMode x.mode = .suspended then x.watch_expiry else false }) := by
  by_cases hs : toMode x.mode = .suspended
  · have hmode : x.mode = .Suspended := by
      cases h : x.mode <;> simp [h, toMode] at hs ⊢
    rw [ite_eq_left hs, ← hmode]
    change Maker.recheck x now = ok (x.mode, x)
    simp [Maker.recheck, active_test, hs]
  · rw [ite_eq_right hs]
    exact recheck_present hs hi
      (Compatibility.compatibility_mismatch he x.local s now x.windows hm)

private theorem recheck_dated {g : Handoff.Control} {s : Handoff.Scan}
    {p : Risk.Operations.Report} (hi : g.installed = some p)
    (hs : g.mode ≠ .suspended) (hd : s.Dated) :
    (Compatible (p.effective s.other s.now) s.ahead s.buf s.now s.book →
      Handoff.recheck g s = ⟨some p, .normal, decide (s.now ≤ p.source.p + p.source.lease)⟩) ∧
    (¬ Compatible (p.effective s.other s.now) s.ahead s.buf s.now s.book →
      Handoff.recheck g s = ⟨some p, .restricted, false⟩) := by
  constructor <;> intro hc <;> simp [Handoff.recheck, hs, hi, hd, hc]

/-- Suspension bypasses the scan. With a report, an active recheck distinguishes
bad dates, incompatibility and compatibility, and updates the lease watch. -/
theorem recheck_spec (h : Represents original x.book m) (hv : ValidSchedule x) (now : Millis) :
    Maker.recheck x now ⦃ p => p.1 = p.2.mode ∧ Rechecked original x m now p.2 ⦄ := by
  by_cases hs : toMode x.mode = .suspended
  · have he : Maker.recheck x now = ok (x.mode, x) := by
      simp [Maker.recheck, active_test, hs]
    rw [he]
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, ⟨rfl, rfl, rfl, h, hv⟩, rfl, ?_, fun _ hn => (hn hs).elim⟩
    exact (Handoff.recheck_suspended (m := HandoffProof.control x) (s := scan x m now) hs).symm
  cases hi : x.installed with
  | none =>
    have he : Maker.recheck x now = ok (.Restricted, { x with mode := .Restricted }) := by
      simp [Maker.recheck, active_test, hs, hi]
    rw [he]
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, ⟨rfl, rfl, rfl, h, hv⟩, rfl, ?_, fun hn _ => (hn hi).elim⟩
    have hs' : (HandoffProof.control x).mode ≠ .suspended := hs
    change { HandoffProof.control x with mode := .restricted } =
      Handoff.recheck (HandoffProof.control x) (scan x m now)
    simp only [Handoff.recheck, ite_eq_right hs', control_none hi]
  | some p =>
    obtain ⟨revision, s⟩ := p
    obtain ⟨md, he, hc⟩ := returns
      (Compatibility.compatibility_spec h x.local s (hv revision s hi) now x.windows)
    rw [recheck_present hs hi he]
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, ⟨rfl, rfl, rfl, h, hv⟩, rfl, ?_, ?_⟩
    · have hs' : (HandoffProof.control x).mode ≠ .suspended := hs
      have hi' := control_installed hi
      have hd := scan_dated_iff h now
      change Handoff.Control.mk (HandoffProof.control x).installed (toMode md) (watch md s now) =
        Handoff.recheck (HandoffProof.control x) (scan x m now)
      rw [hi']
      cases md with
      | Normal => exact ((recheck_dated hi' hs' (hd.mpr hc.1)).1 hc.2).symm
      | Restricted => exact ((recheck_dated hi' hs' (hd.mpr hc.1)).2 hc.2).symm
      | Suspended => exact (Handoff.recheck_bad_dates hi' hs' (mt hd.mp hc)).symm
    · intro _ hn
      cases md with
      | Suspended => exact (hn rfl).elim
      | Normal | Restricted => exact dated_valid h now hc.1

theorem set_local_spec (h : Represents original x.book m) (hv : ValidSchedule x)
    (now : Millis) (loc : Overlay) :
    Maker.set_local x now loc ⦃ p => p.1 = p.2.mode ∧
      Rechecked original { x with «local» := loc } m now p.2 ⦄ :=
  recheck_spec (x := { x with «local» := loc }) h hv now

theorem resume_after_reconciliation_spec (h : Represents original x.book m)
    (hv : ValidSchedule x) (now : Millis) :
    Maker.resume_after_reconciliation x now ⦃ p => p.1 = p.2.mode ∧
      Rechecked original { x with mode := .Restricted } m now p.2 ∧
      control p.2 = Handoff.resume (control x) (scan x m now) ⦄ := by
  unfold Maker.resume_after_reconciliation
  refine WP.spec_mono (recheck_spec (x := { x with mode := .Restricted }) h hv now) ?_
  intro p hp
  exact ⟨hp.1, hp.2, hp.2.control_eq⟩

/-! ## Report installation -/

def source (r : handoff.Report) : Source :=
  ⟨r.segments, r.published_at, r.lease, r.horizon, r.stale⟩

def decision : handoff.Decision → Option Risk.Operations.Decision
  | .Installed => some .installed
  | .Replay => some .replay
  | .Stale => some .stale
  | .Conflict => some .conflict
  | .Invalid => none

theorem report_eq_iff (revision : Std.U64) (s t : Source) :
    report revision s = report revision t ↔ Schedule.toSource s = Schedule.toSource t := by
  simp [report]

/-- The abstract installer accepts validated schedules. Malformed schedules are
rejected before revision ordering. Only Installed can change the maker. -/
structure Installation (original : Nat) (x : Maker N) (m : Image) (now : Millis)
    (r : handoff.Report) (d : handoff.Decision) (z : Maker N) : Prop where
  preserved : Preserved original x m z
  invalid : d = .Invalid ↔ now.val < r.published_at.val ∨ ¬ Schedule.ValidSegs r.segments.val
  unchanged : d ≠ .Installed → z = x
  checked : d = .Installed →
    Rechecked original { x with installed := some (r.revision, source r) } m now z
  projects : Schedule.ValidSegs r.segments.val →
    Handoff.install (control x) (scan x m now) (report r.revision (source r)) =
      (decision d, control z)

private theorem published_gt (published now : Millis) :
    core.cmp.PartialOrd.gt.trait_default Millis.Insts.CoreCmpPartialOrdMillis published now =
      ok (decide (now.val < published.val)) := by
  simp [core.cmp.PartialOrd.gt.trait_default, core.cmp.PartialOrd.gt.default,
    core.cmp.PartialOrd.gt_body, Millis.Insts.CoreCmpPartialOrdMillis.partial_cmp,
    Millis.Insts.CoreCmpOrd.cmp, Nat.compare_eq_gt]

/-- A first or strictly newer valid report is installed even when an inherited
slot used a different buffer. The maker suspends without retiming the book. -/
theorem install_mismatch {slot : Std.Usize} {e : book.Entry}
    (he : book.Book.entry_at x.book slot = ok (some e))
    (hm : ¬ Deadline x.windows.buf.val e)
    (ht : r.published_at.val ≤ now.val) (hv : Schedule.ValidSegs r.segments.val)
    (hf : ∀ revision s, x.installed = some (revision, s) → revision.val < r.revision.val) :
    Maker.install x now r = ok (.Installed, { x with
      installed := some (r.revision, source r)
      mode := .Suspended
      watch_expiry := if toMode x.mode = .suspended then x.watch_expiry else false }) := by
  let y := { x with installed := some (r.revision, source r) }
  have hi : y.installed = some (r.revision, source r) := rfl
  have hc := recheck_mismatch hi he hm now
  let finish : Result (handoff.Decision × Maker N) := do
    let (_, out) ← Maker.recheck y now
    ok (.Installed, out)
  have run : Maker.install x now r = finish := by
    obtain ⟨t, et, hvalid⟩ := returns (Schedule.trajectory_new_spec r.segments)
    simp only [Maker.install, published_gt, bind_ok, decide_eq_true_eq,
      ite_eq_right (Nat.not_lt_of_ge ht), et]
    cases t with
    | none => exact (hvalid hv).elim
    | some t =>
      obtain ⟨hts, _⟩ := hvalid
      subst t
      cases hx : x.installed with
      | none => rfl
      | some p =>
        obtain ⟨revision, s⟩ := p
        have hlt := hf revision s hx
        have hn : ¬ r.revision < revision := by scalar_tac
        have hne : r.revision ≠ revision := by scalar_tac
        change (if r.revision < revision then ok (handoff.Decision.Stale, x)
          else if r.revision = revision then
            (do
              let same ← handoff.same_report s (source r)
              if same then ok (handoff.Decision.Replay, x)
              else ok (handoff.Decision.Conflict, x))
          else finish) = finish
        rw [ite_eq_right hn, ite_eq_right hne]
  rw [run]
  unfold finish
  rewrite [hc, bind_ok]
  change ok (handoff.Decision.Installed, { y with
    mode := .Suspended
    watch_expiry := if HandoffProof.toMode y.mode = Risk.Operations.Handoff.Mode.suspended then y.watch_expiry else false }) = _
  rfl

theorem install_spec (h : Represents original x.book m) (hv : ValidSchedule x)
    (now : Millis) (r : handoff.Report) :
    Maker.install x now r ⦃ p => Installation original x m now r p.1 p.2 ⦄ := by
  have stay (d : handoff.Decision) (hn : d ≠ .Installed)
      (hd : d = .Invalid ↔ now.val < r.published_at.val ∨ ¬ Schedule.ValidSegs r.segments.val)
      (hp : Schedule.ValidSegs r.segments.val →
        Handoff.install (control x) (scan x m now) (report r.revision (source r)) =
          (decision d, control x)) : Installation original x m now r d x :=
    ⟨⟨rfl, rfl, rfl, h, hv⟩, hd, fun _ => rfl, fun he => (hn he).elim, hp⟩
  by_cases hf : now.val < r.published_at.val
  · simp only [Maker.install, published_gt, bind_ok, decide_eq_true_eq, ite_eq_left hf,
      WP.spec_ok]
    exact stay .Invalid (by simp) (by simp [hf]) (fun _ => Handoff.install_future hf)
  have ht := Nat.le_of_not_gt hf
  obtain ⟨t, et, hvalid⟩ := returns (Schedule.trajectory_new_spec r.segments)
  simp only [Maker.install, published_gt, bind_ok, decide_eq_true_eq, ite_eq_right hf, et]
  cases t with
  | none =>
    apply (WP.spec_ok _).mpr
    exact stay .Invalid (by simp) (by simp [hvalid]) (fun hs => (hvalid hs).elim)
  | some t =>
    obtain ⟨hts, hs⟩ := hvalid
    subst t
    let y := { x with installed := some (r.revision, source r) }
    have hy : ValidSchedule y := by
      intro revision s hi
      change some (r.revision, source r) = some (revision, s) at hi
      have he : source r = s := congrArg Prod.snd (Option.some.inj hi)
      subst s
      exact hs
    obtain ⟨⟨md, z⟩, ez, _, hz⟩ := returns (recheck_spec (x := y) h hy now)
    let finish : Result (handoff.Decision × Maker N) := do
      let (_, out) ← Maker.recheck y now
      ok (.Installed, out)
    have hfinish : finish = ok (.Installed, z) := by
      unfold finish
      rw [ez, bind_ok]
      rfl
    have newer (hn : ∀ old, (HandoffProof.control x).installed = some old →
        old.revision < r.revision.val) :
        finish ⦃ p => Installation original x m now r p.1 p.2 ⦄ := by
      simp only [hfinish, WP.spec_ok]
      refine ⟨⟨hz.preserved.book, hz.preserved.windows, hz.preserved.local_eq,
        hz.preserved.rep, hz.preserved.schedule⟩, by simp [hf, hs],
        fun hno => (hno rfl).elim, fun _ => hz, ?_⟩
      intro _
      exact (Handoff.install_newer (m := control x) (s := scan x m now)
        (r := report r.revision (source r)) ht hn).trans
          (congrArg (fun g => (some Risk.Operations.Decision.installed, g)) hz.control_eq.symm)
    cases hi : x.installed with
    | none => exact newer (by simp [control_none hi])
    | some p =>
      obtain ⟨revision, s⟩ := p
      change (if r.revision < revision then ok (handoff.Decision.Stale, x)
        else if r.revision = revision then
          (do
            let same ← handoff.same_report s (source r)
            if same then ok (handoff.Decision.Replay, x)
            else ok (handoff.Decision.Conflict, x))
        else finish) ⦃ p => Installation original x m now r p.1 p.2 ⦄
      have old := control_installed hi
      by_cases hlt : r.revision < revision
      · simp only [ite_eq_left hlt, WP.spec_ok]
        exact stay .Stale (by simp) (by simp [hf, hs])
          (fun _ => Handoff.install_stale (r := report r.revision (source r)) old ht hlt)
      rw [ite_eq_right hlt]
      by_cases heq : r.revision = revision
      · rw [ite_eq_left heq]
        subst revision
        obtain ⟨same, es, hsame⟩ := returns
          (ReportProof.same_report_spec s (source r) (hv _ _ hi) hs)
        have cmp : same = true ↔ report r.revision (source r) = report r.revision s := by
          rw [hsame, report_eq_iff]
          exact eq_comm
        rw [es, bind_ok]
        by_cases he : same = true
        · simp only [ite_eq_left he, WP.spec_ok]
          have hi' := old.trans (congrArg some (cmp.mp he).symm)
          exact stay .Replay (by simp) (by simp [hf, hs])
            (fun _ => Handoff.install_replay hi' ht)
        · simp only [ite_eq_right he, WP.spec_ok]
          exact stay .Conflict (by simp) (by simp [hf, hs])
            (fun _ => Handoff.install_conflict (r := report r.revision (source r))
              old ht rfl (mt cmp.mpr he))
      · rw [ite_eq_right heq]
        apply newer
        intro prev hp
        rw [old] at hp
        have he := Option.some.inj hp
        subst prev
        change revision.val < r.revision.val
        scalar_tac

/-- The source is installed before rechecking the same book, even when the
result is restricted or the incoming maker was already suspended. -/
theorem Installation.installed (a : Installation original x m now r .Installed z) :
    z.installed = some (r.revision, source r) ∧
      (control z).installed = some (report r.revision (source r)) ∧
      control z = Handoff.recheck
        { control x with installed := some (report r.revision (source r)) } (scan x m now) := by
  have hc := a.checked rfl
  have hi : z.installed = some (r.revision, source r) := hc.installed
  exact ⟨hi, control_installed hi, hc.control_eq⟩

/-- At equal revision, replay compares the entire semantic source. Redundant
segment starts need not match. The original source, mode and watch are retained. -/
theorem Installation.replay_iff {d : handoff.Decision}
    (a : Installation original x m now r d z) {s : Source}
    (hi : x.installed = some (r.revision, s)) :
    (d = .Replay ∧ z = x) ↔ r.published_at.val ≤ now.val ∧
      Schedule.ValidSegs r.segments.val ∧ Schedule.toSource s = Schedule.toSource (source r) := by
  have old := control_installed hi
  constructor
  · rintro ⟨hd, _⟩
    have hb := mt a.invalid.mpr (show d ≠ .Invalid by simp [hd])
    have ht : r.published_at.val ≤ now.val := Nat.le_of_not_gt (fun hf => hb (.inl hf))
    have hs : Schedule.ValidSegs r.segments.val :=
      Classical.byContradiction (fun hn => hb (.inr hn))
    refine ⟨ht, hs, ?_⟩
    by_contra hne
    have hn : report r.revision (source r) ≠ report r.revision s :=
      fun he => hne ((report_eq_iff _ _ _).mp he).symm
    have hp := a.projects hs
    rw [Handoff.install_conflict (s := scan x m now) (r := report r.revision (source r))
      old ht rfl hn, hd] at hp
    simp [decision] at hp
  · rintro ⟨ht, hs, he⟩
    have hi' := old.trans (congrArg some ((report_eq_iff r.revision s (source r)).mpr he))
    have hp := a.projects hs
    rw [Handoff.install_replay (s := scan x m now) hi' ht] at hp
    have hd : d = .Replay := by cases d <;> simp [decision] at hp ⊢
    exact ⟨hd, a.unchanged (by simp [hd])⟩

end InstallProof
