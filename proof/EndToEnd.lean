import Calendar
import Install
import Lifecycle

open Aeneas Aeneas.Std Result
open risk_kernel risk_kernel.schedule risk_kernel.book risk_kernel.risk_calendar risk_kernel.risk_calendar.handoff
open Bridge BookProof HandoffProof InstallProof
open Risk.Operations RiskCalendar

namespace EndToEnd

/-! The caller serializes calls on the returned maker, supplies truthful times and
confirms actual fills or drops against current IDs. `Lifecycle.Trace` requires A2
at each tick. An interval ends before another installation, recheck, suspension
or change of local limits. -/

variable {N : Std.Usize} {x y : Maker N} {m : Image}
  {now : Millis} {r : handoff.Report}

/-- A first or strictly newer valid report is installed. The scan determines
its mode; incompatibility does not turn installation into a refusal. -/
theorem install_fresh (h : Represents x.book m) (hv : ValidSchedule x)
    (hs : Schedule.ValidSegs r.segments.val) (ht : r.published_at.val ≤ now.val)
    (newer : ∀ rev s, x.installed = some (rev, s) → rev.val < r.revision.val) :
    ∃ z, Maker.install x now r = ok (.Installed, z) ∧
      z.installed = some (r.revision, source r) := by
  obtain ⟨⟨d, z⟩, he, a⟩ := returns (InstallProof.install_spec h hv now r)
  change Installation x m now r d z at a
  have fresh (old : Handoff.Report) (hi : (control x).installed = some old) :
      old.revision < r.revision.val := by
    cases hx : x.installed with
    | none => simp [HandoffProof.control, hx] at hi
    | some pair =>
      obtain ⟨rev, s⟩ := pair
      have eq := Option.some.inj ((control_installed hx).symm.trans hi)
      rw [← eq]
      exact newer rev s hx
  have hm := Handoff.install_newer (m := control x) (s := scan x m now)
    (r := report r.revision (source r)) ht fresh
  have hd : some Handoff.Decision.installed = decision d :=
    congrArg Prod.fst (hm.symm.trans (a.projects hs))
  cases d with
  | Installed => exact ⟨z, he, a.installed.1⟩
  | Replay | Stale | Conflict | Invalid => simp [decision] at hd

/-- A maker built on a new book satisfies the hypotheses of the theorems below,
for any position, windows and local limits. -/
theorem fresh_maker (N : Std.Usize) (position : Std.I64) (w : Windows) (loc : Overlay) :
    ∃ (b : Book N 1#usize) (z : Maker N) (m : Image), Book.new N 1#usize position w = ok b ∧
      Maker.new b loc = ok z ∧ z.book.windows = w ∧ Represents z.book m ∧ ValidSchedule z := by
  obtain ⟨b, _, hb, hw, rep, _⟩ := BookProof.new_spec (S := 1#usize) N position w
  obtain ⟨z, hz, eq, _, _, _, hr, hv⟩ := returns (InstallProof.new_spec rep loc)
  exact ⟨b, z, _, hb, hz, eq ▸ hw, hr, hv⟩

variable (d : CalendarInput.Data) (b : CentiBp) (heap : Slice Cursor)
  (tree : Slice Overlay) (out : Slice Segment)

/-- Exact storage requirements suffice for both actual calls. Only the counted
prefix is passed to the installer, irrespective of the initial scratch contents. -/
theorem publish_install_exists {p : CalendarInput.Revision b.val} (hf : d.Flat)
    (hp : RiskCalendar.Events.validate U64.max b.val d.events = some p)
    (hc : d.size ≤ heap.val.length) (ht : 4 * p.events.length ≤ tree.val.length)
    (ho : p.publish.length ≤ out.val.length)
    (h : Represents x.book m) (hv : ValidSchedule x)
    (htime : r.published_at.val ≤ now.val)
    (newer : ∀ rev s, x.installed = some (rev, s) → rev.val < r.revision.val) :
    ∃ (k : Std.Usize) (heap' : Slice Cursor) (tree' : Slice Overlay)
        (dest : Slice Segment) (t : Trajectory) (z : Maker N),
      risk_calendar.publish b d.occurrences d.steps heap tree out = ok (.Ok k, heap', tree', dest) ∧
      t.val = dest.val.take k.val ∧ Schedule.toTraj t = p.aggregate ∧
      Maker.install x now { r with segments := t } = ok (.Installed, z) := by
  obtain ⟨k, heap', tree', dest, pub, _, _, correct⟩ :=
    Calendar.publish_success d b heap tree out hf hp hc ht ho
  obtain ⟨t, eq, _, traj⟩ := correct.trajectory
  obtain ⟨z, ins, _⟩ := install_fresh (r := { r with segments := t }) (now := now)
    h hv (correct.installed (t := t) eq).1 htime newer
  exact ⟨k, heap', tree', dest, t, z, pub, eq, traj, ins⟩

/-- Recover the revision from publication itself. T4.4 holds throughout the
interval. E3 applies to each original occurrence, including identical replays,
using the ledger just before the successful handoff. -/
theorem publish_install_handoff {k : Std.Usize} {heap' : Slice Cursor}
    {tree' : Slice Overlay} {dest : Slice Segment}
    (pub : risk_calendar.publish b d.occurrences d.steps heap tree out =
      ok (.Ok k, heap', tree', dest))
    (hslice : r.segments.val = dest.val.take k.val)
    (h : Represents x.book m) (hv : ValidSchedule x)
    (ins : Maker.install x now r = ok (.Installed, y)) :
    d.Flat ∧ ∃ p : CalendarInput.Revision b.val,
      RiskCalendar.Events.validate U64.max b.val d.events = some p ∧
      r.segments.val.map Calendar.decode = p.publish ∧
      y.installed = some (r.revision, source r) ∧
      (Schedule.toSource (source r)).f = p.aggregate ∧
      (∀ z : Nat × Maker N, Lifecycle.Trace (now.val, y) z →
        ∀ τ, z.1 ≤ τ → τ ≤ now.val + y.book.windows.ahead.val →
          let o := Lifecycle.startView (now.val, y) r.revision (source r) τ
          Risk.Banded o.band (toState y.book.ledger) →
            Risk.Banded o.band (toState z.2.book.ledger)) ∧
      ∀ (t : Millis) (z w : Maker N) (act : Action) (c : Commitment)
          (adm : Admitted) (id : book.Id),
        Lifecycle.Trace (now.val, y) (t.val, z) → commitment_of act = ok c →
        Maker.handoff z t act = ok (.Ok (adm, id), w) →
        adm = ⟨act⟩ ∧
        Risk.AdmAt p.aggregate t.val z.book.windows.ahead.val z.book.windows.buf.val
          (toState z.book.ledger) (toCommit c) ∧
        ∀ e ∈ d.events, Risk.AdmAt (RiskCalendar.Events.solo U64.max b.val e.traj) t.val
          z.book.windows.ahead.val z.book.windows.buf.val (toState z.book.ledger) (toCommit c) := by
  obtain ⟨hf, p, hp, correct⟩ := Calendar.publish_refines d b heap tree out pub
  obtain ⟨hs, he⟩ := correct.source (s := source r) hslice
  have a := of_spec (InstallProof.install_spec h hv now r) ins
  change Installation x m now r .Installed y at a
  have hi := a.installed.1
  have rep := a.preserved.rep
  refine ⟨hf, p, hp, ?_, hi, he, fun _ tr => Lifecycle.rust_banded_ahead tr rep hi hs, ?_⟩
  · rw [hslice]; exact correct.points
  intro t z w act c adm id tr hc hand
  obtain ⟨u, proj⟩ := Lifecycle.trace_projects tr rep hi hs
  have hz : Represents z.book u := proj.rep
  have valid : ValidSchedule z := by
    intro rev s inst
    have eq : source r = s := congrArg Prod.snd (Option.some.inj (proj.installed.symm.trans inst))
    rw [← eq]
    exact hs
  have attempt := handoff_result hz valid hc hand
  obtain ⟨token, ⟨⟨⟨_, g, hg, _, fits, _⟩, _⟩, _⟩, _⟩ := attempt.outcome
  rw [← attempt.control_eq, control_installed (attempt.installed.trans proj.installed)] at hg
  have eq := Option.some.inj hg
  subst g
  have cal : Risk.AdmAt p.aggregate t.val z.book.windows.ahead.val z.book.windows.buf.val
      (toState z.book.ledger) (toCommit c) := by
    rw [← he, hz.ledger]
    apply Risk.admAt_view (src := Schedule.toSource (source r))
    exact ((Risk.admAt_join ((Schedule.toSource (source r)).view t.val)
      (fun _ => toOverlay z.local) _ _ _ _ _).mp fits).1
  refine ⟨token, cal, ?_⟩
  intro e hm
  apply p.published_admitted_solo ((RiskCalendar.Events.validate_mem hp e).mpr hm)
  rw [p.publish_correct]
  exact cal

/-- A normal scan establishes compatibility of the inherited book, including
outstanding quotes and closes. Commitment bounds persist along the trace;
the band conclusion uses only the original shared look-ahead. -/
theorem normal_trace_bounds {z : Nat × Maker N}
    (h : Represents x.book m) (hv : ValidSchedule x)
    (start : (∃ r : handoff.Report, Maker.install x now r = ok (.Installed, y) ∧
        y.mode = .Normal) ∨ Maker.recheck x now = ok (.Normal, y))
    (run : Lifecycle.Trace (now.val, y) z) :
    y.book = x.book ∧ ∃ (rev : Std.U64) (s : Source), y.installed = some (rev, s) ∧
      let f := Lifecycle.startView (now.val, y) rev s
      Risk.Operations.Valid N.val y.book.windows.buf.val now.val m.book ∧
      Compatible f y.book.windows.ahead.val y.book.windows.buf.val now.val m.book ∧
      ∃ u : Image, Represents z.2.book u ∧
        Risk.Operations.Valid N.val z.2.book.windows.buf.val z.1 u.book ∧
        Remaining f z.2.book.windows.buf.val z.1 u.book ∧
        (f z.1).gross.under (toState z.2.book.ledger).live ∧
        (∀ (id : book.Id) (e : book.Entry), book.Book.get z.2.book id = ok (some e) →
          TermsAt (f z.1) e) ∧
        ∀ τ, z.1 ≤ τ → τ ≤ now.val + y.book.windows.ahead.val →
          Risk.Banded (f τ).band (toState z.2.book.ledger) := by
  obtain ⟨w, a, hn, hb⟩ : ∃ w : Maker N, Rechecked w m now y ∧
      y.mode = .Normal ∧ y.book = x.book := by
    rcases start with ⟨r, ins, hn⟩ | re
    · have ia := of_spec (InstallProof.install_spec h hv now r) ins
      exact ⟨_, ia.checked rfl, hn, ia.preserved.book⟩
    · have ra := of_spec (InstallProof.recheck_spec h hv now) re
      exact ⟨x, ra.2, ra.1.symm, ra.2.preserved.book⟩
  have norm : (Handoff.recheck (control w) (scan w m now)).mode = .normal := by
    rw [← a.control_eq]
    simp [HandoffProof.control, hn, toMode]
  obtain ⟨_, g, hw, _, compat⟩ := Handoff.recheck_normal_iff.mp norm
  obtain ⟨rev, s, hi⟩ : ∃ rev s, y.installed = some (rev, s) := by
    cases hy : y.installed with
    | none => simp [HandoffProof.control, ← a.installed, hy] at hw
    | some pair => exact ⟨pair.1, pair.2, rfl⟩
  obtain rfl := Option.some.inj ((control_installed (a.installed.symm.trans hi)).symm.trans hw)
  have hc : Compatible (Lifecycle.startView (now.val, y) rev s) y.book.windows.ahead.val
      y.book.windows.buf.val now.val m.book := by
    change Compatible ((report rev s).effective (fun _ => toOverlay y.local) now.val)
      y.book.windows.ahead.val y.book.windows.buf.val now.val m.book
    rw [a.preserved.local_eq, a.preserved.book]
    exact compat
  have valid := a.ready (by simp [hi]) (by simp [hn, toMode])
  obtain ⟨u, proj, vu, rem, gross, terms, band⟩ := Lifecycle.rust_bounds_over_time_of_compatible
    run a.preserved.rep hi (a.preserved.schedule rev s hi) hc
  exact ⟨hb, rev, s, hi, valid, hc, u, proj.rep, vu, rem, gross, terms, band⟩

end EndToEnd
