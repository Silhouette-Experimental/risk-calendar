import Handoff
import Compatibility
import Report
import Support

open Aeneas Aeneas.Std Result Support
open risk_kernel risk_kernel.schedule risk_kernel.book risk_kernel.risk_calendar risk_kernel.risk_calendar.handoff
open Bridge BookProof HandoffProof
open Risk.Operations RiskCalendar

namespace InstallProof

variable {N : Std.Usize} {x z : Maker N} {m : Image}
  {now : Millis} {r : handoff.Report}

/-! ## Stored deadlines and the scan -/

theorem scan_dated_iff (h : Represents x.book m) (now : Millis) :
    (scan x m now).Dated ↔ Compatibility.Dated m now.val := by
  simp only [Handoff.Scan.Dated, scan, Image.book, List.forall_mem_map]
  refine forall₂_congr fun e he => ?_
  have hd : e.deadline.val = _ := (h.entry he).1.2
  rw [Compatibility.InTime, hd]
  exact Iff.rfl

/-! ## Control operations -/

theorem control_installed {revision : Std.U64} {s : Source}
    (hi : x.installed = some (revision, s)) :
    (HandoffProof.control x).installed = some (report revision s) := by
  simp [HandoffProof.control, hi]

private theorem control_none (hi : x.installed = none) :
    (HandoffProof.control x).installed = none := by
  simp [HandoffProof.control, hi]

structure Preserved (x : Maker N) (m : Image) (z : Maker N) : Prop where
  book : z.book = x.book
  local_eq : z.local = x.local
  rep : Represents z.book m
  schedule : ValidSchedule z

structure Rechecked (x : Maker N) (m : Image) (now : Millis)
    (z : Maker N) : Prop where
  preserved : Preserved x m z
  installed : z.installed = x.installed
  control_eq : control z = Handoff.recheck (control x) (scan x m now)
  ready : z.installed ≠ none → toMode z.mode ≠ .suspended →
    Valid N.val z.book.windows.buf.val now.val m.book

theorem new_spec {b : book.Book N 1#usize} (h : Represents b m) (loc : Overlay) :
    Maker.new b loc ⦃ z => z.book = b ∧ z.local = loc ∧
      z.installed = none ∧ control z = Handoff.initial ∧
      Represents z.book m ∧ ValidSchedule z ⦄ := by
  unfold Maker.new
  apply (WP.spec_ok _).mpr
  exact ⟨rfl, rfl, rfl, rfl, h, by simp [ValidSchedule]⟩

theorem suspend_spec (h : Represents x.book m) (hv : ValidSchedule x) :
    Maker.suspend x ⦃ z => Preserved x m z ∧ z.installed = x.installed ∧
      control z = Handoff.suspend (control x) ⦄ := by
  unfold Maker.suspend
  apply (WP.spec_ok _).mpr
  exact ⟨⟨rfl, rfl, h, hv⟩, rfl, rfl⟩

private def watch (md : Mode) (s : Source) (now : Millis) : Bool :=
  if toMode md = .normal then decide (now.val ≤ s.published_at.val + s.lease.val) else false

private theorem recheck_present {revision : Std.U64} {s : Source} {md : Mode}
    (hs : toMode x.mode ≠ .suspended) (hi : x.installed = some (revision, s))
    (he : handoff.compatibility x.book x.local s now = ok md) :
    Maker.recheck x now =
      ok (md, { x with mode := md, watch_expiry := watch md s now }) := by
  simp only [Maker.recheck, active_test, bind_ok, decide_eq_true_eq, ite_eq_left hs]
  cases md <;>
    simp [hi, he, Mode.Insts.CoreCmpPartialEqMode.eq, Mode.read_discriminant,
      lease_live_eq, watch, toMode]

private theorem recheck_dated {g : Handoff.Control} {s : Handoff.Scan}
    {p : Handoff.Report} (hi : g.installed = some p)
    (hs : g.mode ≠ .suspended) (hd : s.Dated) :
    (Compatible (p.effective s.other s.now) s.ahead s.buf s.now s.book →
      Handoff.recheck g s = ⟨some p, .normal, decide (s.now ≤ p.source.p + p.source.lease)⟩) ∧
    (¬ Compatible (p.effective s.other s.now) s.ahead s.buf s.now s.book →
      Handoff.recheck g s = ⟨some p, .restricted, false⟩) := by
  constructor <;> intro hc <;> simp [Handoff.recheck, hs, hi, hd, hc]

/-- Suspension bypasses the scan. With a report, an active recheck distinguishes
bad dates, incompatibility and compatibility, and updates the lease watch. -/
theorem recheck_spec (h : Represents x.book m) (hv : ValidSchedule x) (now : Millis) :
    Maker.recheck x now ⦃ p => p.1 = p.2.mode ∧ Rechecked x m now p.2 ⦄ := by
  by_cases hs : toMode x.mode = .suspended
  · have he : Maker.recheck x now = ok (x.mode, x) := by
      simp [Maker.recheck, active_test, hs]
    rw [he]
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, ⟨rfl, rfl, h, hv⟩, rfl, ?_, fun _ hn => (hn hs).elim⟩
    have hs' : (HandoffProof.control x).mode = .suspended := hs
    simp [Handoff.recheck, hs']
  cases hi : x.installed with
  | none =>
    have he : Maker.recheck x now = ok (.Restricted, { x with mode := .Restricted }) := by
      simp [Maker.recheck, active_test, hs, hi]
    rw [he]
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, ⟨rfl, rfl, h, hv⟩, rfl, ?_, fun hn _ => (hn hi).elim⟩
    have hs' : (HandoffProof.control x).mode ≠ .suspended := hs
    change { HandoffProof.control x with mode := .restricted } =
      Handoff.recheck (HandoffProof.control x) (scan x m now)
    simp only [Handoff.recheck, ite_eq_right hs', control_none hi]
  | some p =>
    obtain ⟨revision, s⟩ := p
    obtain ⟨md, he, hc⟩ := returns
      (Compatibility.compatibility_spec h x.local s (hv revision s hi) now)
    rw [recheck_present hs hi he]
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, ⟨rfl, rfl, h, hv⟩, rfl, ?_, ?_⟩
    · have hs' : (HandoffProof.control x).mode ≠ .suspended := hs
      have hi' := control_installed hi
      have hd := scan_dated_iff h now
      change Handoff.Control.mk (HandoffProof.control x).installed (toMode md) (watch md s now) =
        Handoff.recheck (HandoffProof.control x) (scan x m now)
      rw [hi']
      cases md with
      | Normal => exact ((recheck_dated hi' hs' (hd.mpr hc.1)).1 hc.2).symm
      | Restricted => exact ((recheck_dated hi' hs' (hd.mpr hc.1)).2 hc.2).symm
      | Suspended => simp [Handoff.recheck, hi', hs', mt hd.mp hc, toMode, watch]
    · intro _ hn
      cases md with
      | Suspended => exact (hn rfl).elim
      | Normal | Restricted => exact h.valid now.val hc.1

theorem set_local_spec (h : Represents x.book m) (hv : ValidSchedule x)
    (now : Millis) (loc : Overlay) :
    Maker.set_local x now loc ⦃ p => p.1 = p.2.mode ∧
      Rechecked { x with «local» := loc } m now p.2 ⦄ :=
  recheck_spec (x := { x with «local» := loc }) h hv now

theorem resume_after_reconciliation_spec (h : Represents x.book m)
    (hv : ValidSchedule x) (now : Millis) :
    Maker.resume_after_reconciliation x now ⦃ p => p.1 = p.2.mode ∧
      Rechecked { x with mode := .Restricted } m now p.2 ∧
      control p.2 = Handoff.resume (control x) (scan x m now) ⦄ := by
  unfold Maker.resume_after_reconciliation
  refine WP.spec_mono (recheck_spec (x := { x with mode := .Restricted }) h hv now) ?_
  intro p hp
  exact ⟨hp.1, hp.2, hp.2.control_eq⟩

/-! ## Report installation -/

def source (r : handoff.Report) : Source :=
  ⟨r.segments, r.published_at, r.lease, r.horizon, r.stale⟩

def decision : handoff.Decision → Option Handoff.Decision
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
structure Installation (x : Maker N) (m : Image) (now : Millis)
    (r : handoff.Report) (d : handoff.Decision) (z : Maker N) : Prop where
  preserved : Preserved x m z
  invalid : d = .Invalid ↔ now.val < r.published_at.val ∨ ¬ Schedule.ValidSegs r.segments.val
  unchanged : d ≠ .Installed → z = x
  checked : d = .Installed →
    Rechecked { x with installed := some (r.revision, source r) } m now z
  projects : Schedule.ValidSegs r.segments.val →
    Handoff.install (control x) (scan x m now) (report r.revision (source r)) =
      (decision d, control z)

private theorem published_gt (published now : Millis) :
    core.cmp.PartialOrd.gt.trait_default Millis.Insts.CoreCmpPartialOrdMillis published now =
      ok (decide (now.val < published.val)) := by
  simp [core.cmp.PartialOrd.gt.trait_default, core.cmp.PartialOrd.gt.default,
    core.cmp.PartialOrd.gt_body, Millis.Insts.CoreCmpPartialOrdMillis.partial_cmp,
    Millis.Insts.CoreCmpOrd.cmp, Nat.compare_eq_gt]

theorem install_spec (h : Represents x.book m) (hv : ValidSchedule x)
    (now : Millis) (r : handoff.Report) :
    Maker.install x now r ⦃ p => Installation x m now r p.1 p.2 ⦄ := by
  have stay (d : handoff.Decision) (hn : d ≠ .Installed)
      (hd : d = .Invalid ↔ now.val < r.published_at.val ∨ ¬ Schedule.ValidSegs r.segments.val)
      (hp : Schedule.ValidSegs r.segments.val →
        Handoff.install (control x) (scan x m now) (report r.revision (source r)) =
          (decision d, control x)) : Installation x m now r d x :=
    ⟨⟨rfl, rfl, h, hv⟩, hd, fun _ => rfl, fun he => (hn he).elim, hp⟩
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
        finish ⦃ p => Installation x m now r p.1 p.2 ⦄ := by
      simp only [hfinish, WP.spec_ok]
      refine ⟨⟨hz.preserved.book, hz.preserved.local_eq, hz.preserved.rep,
        hz.preserved.schedule⟩, by simp [hf, hs],
        fun hno => (hno rfl).elim, fun _ => hz, ?_⟩
      intro _
      exact (Handoff.install_newer (m := control x) (s := scan x m now)
        (r := report r.revision (source r)) ht hn).trans
          (congrArg (fun g => (some Handoff.Decision.installed, g)) hz.control_eq.symm)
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
        else finish) ⦃ p => Installation x m now r p.1 p.2 ⦄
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
theorem Installation.installed (a : Installation x m now r .Installed z) :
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
    (a : Installation x m now r d z) {s : Source}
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
