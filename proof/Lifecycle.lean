import Handoff

open Aeneas Aeneas.Std Result
open risk_kernel risk_kernel.schedule risk_kernel.book risk_kernel.risk_calendar risk_kernel.risk_calendar.handoff Bridge BookProof HandoffProof
open Risk.Operations RiskCalendar

namespace Lifecycle

variable {N : Std.Usize}

/-! ## One interval between changes of report or local limits -/

/-- Both Rust calls include every returned result. A tick requires external A2
for each reservation still present in the concrete book. -/
inductive Event : Nat × Maker N → Nat × Maker N → Prop
  | handoff (x y : Maker N) (now : Millis) (act : Action) (r : Reply) :
      Maker.handoff x now act = ok (r, y) → Event (now.val, x) (now.val, y)
  | confirm (t : Nat) (x y : Maker N) (id : book.Id) (s : risk_kernel.Step)
      (r : core.result.Result Unit Mismatch) :
      Maker.confirm x id s = ok (r, y) → Event (t, x) (t, y)
  | tick (t : Nat) (x : Maker N) :
      (∀ (id : book.Id) (e : book.Entry), book.Book.get x.book id = ok (some e) →
        t + 1 ≤ e.deadline.val) → Event (t, x) (t + 1, x)

abbrev Trace : Nat × Maker N → Nat × Maker N → Prop := Risk.Star Event

def startView (a : Nat × Maker N) (rev : Std.U64) (src : Source) : Risk.Traj :=
  (report rev src).effective (fun _ => toOverlay a.2.local) a.1

/-- The report and windows stay fixed. The control may consume the expiry watch,
including on a refused handoff. Every issue of the model run is permitted by the
control at the start of the interval. -/
structure Projection (a z : Nat × Maker N) (rev : Std.U64) (src : Source)
    (m u : Image) : Prop where
  windows : z.2.book.windows = a.2.book.windows
  local_eq : z.2.local = a.2.local
  installed : z.2.installed = some (rev, src)
  controls : Risk.Star Handoff.NoRecheck (control a.2) (control z.2)
  rep : Represents z.2.book u
  run : Risk.Star (Handoff.Step (control a.2) (fun _ => toOverlay a.2.local) N.val
    a.2.book.windows.ahead.val a.2.book.windows.buf.val) (a.1, m.book) (z.1, u.book)

variable {rev : Std.U64} {src : Source}

private theorem same_maker {α : Type} {r s : α} {x y : Maker N}
    (h : (ok (r, x) : Result (α × Maker N)) = ok (s, y)) : x = y := by
  have he : (r, x) = (s, y) := by simpa using h
  exact congrArg Prod.snd he

/-- Preparation cannot lift an existing restriction, so whatever the later control
permits at the issue-time view, the initial control permits too. -/
private theorem start_step {g h : Handoff.Control} {other : Risk.Traj} {cap ahead buf : Nat}
    {b b' : Nat × Risk.Operations.Book} (path : Risk.Star Handoff.NoRecheck g h)
    (hs : Handoff.Step h other cap ahead buf b b') : Handoff.Step g other cap ahead buf b b' := by
  cases hs with
  | issue t b i c hp fresh room => exact .issue t b i c (hp.start path) fresh room
  | release t b fill p q ps hd => exact .release t b fill p q ps hd
  | tick t b hA2 => exact .tick t b hA2

variable {a z : Nat × Maker N} {m : Image}

private theorem advance {b : Nat × Maker N} {u : Image}
    (p : Projection a b rev src m u) (hv : Schedule.ValidSegs src.trajectory.val)
    (step : Event b z) : ∃ v, Projection a z rev src m v := by
  cases step with
  | handoff x y now act reply he =>
    have valid : ValidSchedule x := by
      intro revision s hi
      have eq : src = s := congrArg Prod.snd (Option.some.inj (p.installed.symm.trans hi))
      rw [← eq]
      exact hv
    have hc := commitment_of_spec act
    have ha := handoff_result p.rep valid hc he
    have inst : y.installed = some (rev, src) := ha.installed.trans p.installed
    have path : Risk.Star Handoff.NoRecheck (control a.2) (control y) := by
      rw [ha.control_eq]
      exact .tail p.controls (.attempt (control x) (scan x u now))
    cases reply with
    | Err _ =>
      -- Machine capacity and arithmetic refusals need not be abstract errors.
      -- The book stutters even if preparation changed the control.
      refine ⟨u, ha.windows.trans p.windows, ha.local_eq.trans p.local_eq, inst, path, ?_, p.run⟩
      change Represents y.book u
      rw [ha.outcome.1]
      exact p.rep
    | Ok reply =>
      obtain ⟨_, id⟩ := reply
      obtain ⟨_, _, v, _, _, rep, _, _, hs⟩ := handoff_success p.rep valid hc he
      rw [p.windows, p.local_eq] at hs
      exact ⟨v, ha.windows.trans p.windows, ha.local_eq.trans p.local_eq, inst, path, rep,
        .tail p.run (start_step path hs)⟩
  | confirm t x y id s _ he =>
    rcases confirm_spec p.rep id s with
      ⟨_, herr⟩ | ⟨_, _, _, _, _, v, _, hok, rel, _, step⟩
    · have hy := same_maker (herr.symm.trans he)
      subst y
      exact ⟨u, p⟩
    · have hy := same_maker (hok.symm.trans he)
      subst y
      exact ⟨v, rel.windows_eq.trans p.windows, p.local_eq, p.installed, p.controls, rel.rep,
        .tail p.run (step _ _ _ _ _ t)⟩
  | tick t x hA2 =>
    refine ⟨u, p.windows, p.local_eq, p.installed, p.controls, p.rep,
      .tail p.run (.tick t u.book ?_)⟩
    intro q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    have ht := hA2 e.id e ((p.rep.get_iff _ _).mpr ⟨he, rfl⟩)
    have hd := (p.rep.entry he).1.2
    unfold Deadline at hd
    rw [hd, p.windows] at ht
    exact ht

/-- Only the initial representation and installed schedule are premises.
The final image is constructed from the extracted reservation and debit results. -/
theorem trace_projects (run : Trace a z)
    (h : Represents a.2.book m)
    (hi : a.2.installed = some (rev, src)) (hv : Schedule.ValidSegs src.trajectory.val) :
    ∃ u, Projection a z rev src m u := by
  induction run with
  | refl => exact ⟨m, rfl, rfl, hi, .refl _, h, .refl _⟩
  | tail _ step ih =>
    obtain ⟨u, p⟩ := ih
    exact advance p hv step

/-! ## Bounds at a reached state -/

private theorem Projection.timed {u : Image} (p : Projection a z rev src m u)
    (hi : a.2.installed = some (rev, src)) :
    Risk.Timed (startView a rev src) a.2.book.windows.ahead.val a.2.book.windows.buf.val
      (a.1, m.book.state) (z.1, u.book.state) :=
  (Handoff.run_projects p.run (by simp [HandoffProof.control, hi])).1

/-- T4.4 needs only the starting band at the instant in question. The model's
`run_projects` uses `Report.effective_mono` at each later handoff, so a lapsed
lease does not require equality of the later view with the starting view. -/
theorem rust_banded_ahead (run : Trace a z)
    (h : Represents a.2.book m)
    (hi : a.2.installed = some (rev, src)) (hv : Schedule.ValidSegs src.trajectory.val) :
    ∀ τ, z.1 ≤ τ → τ ≤ a.1 + a.2.book.windows.ahead.val →
      Risk.Banded (startView a rev src τ).band (toState a.2.book.ledger) →
      Risk.Banded (startView a rev src τ).band (toState z.2.book.ledger) := by
  obtain ⟨_, p⟩ := trace_projects run h hi hv
  intro τ ht he hband
  rw [h.ledger] at hband
  rw [p.rep.ledger]
  exact Risk.banded_ahead (p.timed hi) τ ht he hband

/-- T4.5 from remaining-window compatibility for the starting view of a fixed-report trace. The initial
book may be nonempty and outside the band. -/
theorem rust_bounds_over_time_of_remaining (run : Trace a z)
    (h : Represents a.2.book m)
    (hi : a.2.installed = some (rev, src)) (hv : Schedule.ValidSegs src.trajectory.val)
    (hr : Remaining (startView a rev src) a.2.book.windows.buf.val a.1 m.book) :
    let f := startView a rev src
    ∃ u, Projection a z rev src m u ∧
      Risk.Operations.Valid N.val z.2.book.windows.buf.val z.1 u.book ∧
      Remaining f z.2.book.windows.buf.val z.1 u.book ∧
      (f z.1).gross.under (toState z.2.book.ledger).live ∧
      ∀ (id : book.Id) (e : book.Entry), book.Book.get z.2.book id = ok (some e) →
        TermsAt (f z.1) e := by
  obtain ⟨u, p⟩ := trace_projects run h hi hv
  obtain ⟨hrem, hg, ht⟩ := Handoff.remaining_run p.run (r := report rev src)
    (by simp [HandoffProof.control, hi]) hr
  have rem : Remaining (startView a rev src) z.2.book.windows.buf.val z.1 u.book := by
    rw [p.windows]
    exact hrem
  refine ⟨u, p, ?_, rem, ?_, ?_⟩
  · have hw := ((p.rep.remaining_iff _ _).mp rem).2
    exact p.rep.valid z.1 (fun e he => (hw e he).1)
  · rw [p.rep.ledger]
    exact hg
  · intro id e he
    have hm := ((p.rep.get_iff id e).mp he).1
    exact ht (toPending e) (List.mem_map.mpr ⟨e, hm, rfl⟩)

/-- Full compatibility adds T4.4 through the original shared look-ahead. -/
theorem rust_bounds_over_time_of_compatible (run : Trace a z)
    (h : Represents a.2.book m)
    (hi : a.2.installed = some (rev, src)) (hv : Schedule.ValidSegs src.trajectory.val)
    (hc : Compatible (startView a rev src) a.2.book.windows.ahead.val a.2.book.windows.buf.val
      a.1 m.book) :
    let f := startView a rev src
    ∃ u, Projection a z rev src m u ∧
      Risk.Operations.Valid N.val z.2.book.windows.buf.val z.1 u.book ∧
      Remaining f z.2.book.windows.buf.val z.1 u.book ∧
      (f z.1).gross.under (toState z.2.book.ledger).live ∧
      (∀ (id : book.Id) (e : book.Entry), book.Book.get z.2.book id = ok (some e) →
        TermsAt (f z.1) e) ∧
      ∀ τ, z.1 ≤ τ → τ ≤ a.1 + a.2.book.windows.ahead.val →
        Risk.Banded (f τ).band (toState z.2.book.ledger) := by
  obtain ⟨u, p, valid, rem, hg, ht⟩ := rust_bounds_over_time_of_remaining run h hi hv hc.1
  refine ⟨u, p, valid, rem, hg, ht, fun τ hl hu => ?_⟩
  refine rust_banded_ahead run h hi hv τ hl hu ?_
  rw [h.ledger]
  exact hc.2 τ ((Risk.timed_time (p.timed hi)).trans hl) hu

end Lifecycle
