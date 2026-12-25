import Handoff

open Aeneas Aeneas.Std Result
open maker_risk maker_risk.schedule maker_risk.book maker_risk.risk_calendar maker_risk.risk_calendar.handoff Bridge BookProof HandoffProof
open Risk.Operations

namespace Lifecycle

variable {N : Std.Usize}

/-! ## One interval between changes of report or local limits -/

/-- Both Rust calls include every returned result. A tick requires external A2
for each reservation still present in the concrete book. -/
inductive Event : Nat × Maker N → Nat × Maker N → Prop
  | handoff (x y : Maker N) (now : Millis) (act : Action) (r : Reply) :
      Maker.handoff x now act = ok (r, y) → Event (now.val, x) (now.val, y)
  | confirm (t : Nat) (x y : Maker N) (id : book.Id) (s : maker_risk.Step)
      (r : core.result.Result Unit Mismatch) :
      Maker.confirm x id s = ok (r, y) → Event (t, x) (t, y)
  | tick (t : Nat) (x : Maker N) :
      (∀ (id : book.Id) (e : book.Entry), book.Book.get x.book id = ok (some e) →
        t + 1 ≤ e.deadline.val) → Event (t, x) (t + 1, x)

abbrev Trace : Nat × Maker N → Nat × Maker N → Prop := Risk.Star Event

def gate (x : Maker N) (rev : Std.U64) (src : Source) : Gate :=
  ⟨report rev src, decide ((control x).mode = .restricted)⟩

def startView (a : Nat × Maker N) (rev : Std.U64) (src : Source) : Risk.Traj :=
  (report rev src).effective (fun _ => toOverlay a.2.local) a.1

/-- The report and windows stay fixed. The control may consume the expiry
watch, including on a refused handoff. The model run uses the initial gate. -/
structure Projection (a z : Nat × Maker N) (rev : Std.U64) (src : Source)
    (m u : Image) : Prop where
  windows : z.2.windows = a.2.windows
  local_eq : z.2.local = a.2.local
  installed : z.2.installed = some (rev, src)
  controls : Risk.Star Handoff.NoRecheck (control a.2) (control z.2)
  rep : Represents z.2.windows.buf.val z.2.book u
  run : Risk.Operations.Run (gate a.2 rev src) (fun _ => toOverlay a.2.local)
    N.val a.2.windows.ahead.val a.2.windows.buf.val (a.1, m.book) (z.1, u.book)

variable {rev : Std.U64} {src : Source}

private theorem same_maker {α : Type} {r s : α} {x y : Maker N}
    (h : (ok (r, x) : Result (α × Maker N)) = ok (s, y)) : x = y := by
  have he : (r, x) = (s, y) := by simpa using h
  exact congrArg Prod.snd he

/-- Preparation cannot lift an existing restriction. Keep the actual issue-time
view and weaken only the reducing-close guard to the initial gate. -/
private theorem start_gate {x y : Maker N} {other : Risk.Traj} {cap ahead buf : Nat}
    {op : Op} {b b' : Nat × Risk.Operations.Book}
    (path : Risk.Star Handoff.NoRecheck (control x) (control y))
    (active : (control y).mode ≠ .suspended)
    (hs : Success (gate y rev src) other cap ahead buf op b b') :
    Success (gate x rev src) other cap ahead buf op b b' := by
  cases hs with
  | issue t b i c hc =>
    refine .issue t b i c ⟨hc.fresh, hc.room, hc.positive, hc.fits, ?_⟩
    intro hx
    have h0 : (control x).mode = .restricted := by simpa [gate] using hx
    have hb := Handoff.blocked_until_recheck path (by simp [h0])
    have hy : (control y).mode = .restricted := by
      cases hm : (control y).mode with
      | normal => exact (hb hm).elim
      | restricted => rfl
      | suspended => exact (active hm).elim
    exact hc.guard (by simp [gate, hy])
  | release t b fill p n ps hd => exact .release t b fill p n ps hd
  | tick t b hA2 => exact .tick t b hA2

variable {a z : Nat × Maker N} {m : Image}

private theorem advance {b : Nat × Maker N} {u : Image}
    (p : Projection a b rev src m u) (hv : Schedule.ValidSegs src.trajectory.val)
    (step : Event b z) : ∃ v, Projection a z rev src m v := by
  cases step with
  | handoff x y now act reply he =>
    obtain ⟨co, hc⟩ : ∃ co, commitment_of act = ok co := ⟨_, commitment_of_spec act⟩
    cases co with
    | none =>
      have hy := same_maker ((handoff_cancel x now hc).symm.trans he)
      subst y
      exact ⟨u, p⟩
    | some c =>
      have valid : ValidSchedule x := by
        intro revision s hi
        have eq : src = s := congrArg Prod.snd (Option.some.inj (p.installed.symm.trans hi))
        rw [← eq]
        exact hv
      have ha := handoff_result p.rep valid hc he
      have inst : y.installed = some (rev, src) := ha.installed.trans p.installed
      have path : Risk.Star Handoff.NoRecheck (control a.2) (control y) := by
        rw [ha.control_eq]
        exact .tail p.controls (.attempt (control x) (scan x u now))
      cases reply with
      | Err _ =>
        -- Machine capacity and arithmetic refusals need not be abstract errors.
        -- The book stutters even if preparation changed the control.
        refine ⟨u, ha.windows.trans p.windows, ha.local_eq.trans p.local_eq,
          inst, path, ?_, p.run⟩
        change Represents y.windows.buf.val y.book u
        rw [ha.windows, ha.outcome.1]
        exact p.rep
      | Ok oid =>
        cases oid with
        | none => exact False.elim ha.outcome
        | some id =>
          obtain ⟨_, v, _, _, rep, _, _, _, r, hr, hp⟩ :=
            handoff_success p.rep valid hc he
          have active : (control y).mode ≠ .suspended := by
            rw [ha.control_eq]
            exact ha.outcome.1.1.1.1
          have hi : (control y).installed = some (report rev src) := by
            simp [HandoffProof.control, inst]
          have er := Option.some.inj (hr.symm.trans hi)
          subst r
          have hs := hp.1
          rw [p.windows, p.local_eq] at hs
          have hs' := start_gate (rev := rev) (src := src) path active hs
          refine ⟨v, ha.windows.trans p.windows, ha.local_eq.trans p.local_eq,
            inst, path, ?_, .tail p.run ⟨_, true, .ok hs'⟩⟩
          change Represents y.windows.buf.val y.book v
          rw [ha.windows]
          exact rep
  | confirm t x y id s _ he =>
    rcases confirm_spec p.rep id s with
      ⟨_, herr⟩ | ⟨_, _, _, _, _, v, _, hok, rel, _, proj⟩
    · have hy := same_maker (herr.symm.trans he)
      subst y
      exact ⟨u, p⟩
    · have hy := same_maker (hok.symm.trans he)
      subst y
      have hs := (proj (gate a.2 rev src) (fun _ => toOverlay a.2.local)
        a.2.windows.ahead.val t).1
      rw [p.windows] at hs
      exact ⟨v, p.windows, p.local_eq, p.installed, p.controls, rel.rep,
        .tail p.run ⟨_, true, .ok hs⟩⟩
  | tick t x hA2 =>
    refine ⟨u, p.windows, p.local_eq, p.installed, p.controls, p.rep,
      .tail p.run ⟨.tick, true, .ok (.tick t u.book ?_)⟩⟩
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
    (h : Represents a.2.windows.buf.val a.2.book m)
    (hi : a.2.installed = some (rev, src)) (hv : Schedule.ValidSegs src.trajectory.val) :
    ∃ u, Projection a z rev src m u := by
  induction run with
  | refl => exact ⟨m, rfl, rfl, hi, .refl _, h, .refl _⟩
  | tail _ step ih =>
    obtain ⟨u, p⟩ := ih
    exact advance p hv step

/-! ## Bounds at a reached state -/

/-- T4.4 needs only the starting band at the instant in question. The model's
`run_projects` uses `Report.effective_mono` at each later handoff, so a lapsed
lease does not require equality of the later view with the starting view. -/
theorem rust_banded_ahead (run : Trace a z)
    (h : Represents a.2.windows.buf.val a.2.book m)
    (hi : a.2.installed = some (rev, src)) (hv : Schedule.ValidSegs src.trajectory.val) :
    ∀ τ, z.1 ≤ τ → τ ≤ a.1 + a.2.windows.ahead.val →
      Risk.Banded (startView a rev src τ).band (toState a.2.book.ledger) →
      Risk.Banded (startView a rev src τ).band (toState z.2.book.ledger) := by
  obtain ⟨_, p⟩ := trace_projects run h hi hv
  intro τ ht he hband
  rw [h.ledger] at hband
  rw [p.rep.ledger]
  exact Risk.banded_ahead (Risk.Operations.run_projects p.run).1 τ ht he hband

/-- T4.5 from remaining-window compatibility for the starting view of a fixed-report trace. The initial
book may be nonempty and outside the band. -/
theorem rust_bounds_over_time_of_remaining (run : Trace a z)
    (h : Represents a.2.windows.buf.val a.2.book m)
    (hi : a.2.installed = some (rev, src)) (hv : Schedule.ValidSegs src.trajectory.val)
    (hr : Remaining (startView a rev src) a.2.windows.buf.val a.1 m.book) :
    let f := startView a rev src
    ∃ u, Projection a z rev src m u ∧
      Risk.Operations.Valid N.val z.2.windows.buf.val z.1 u.book ∧
      Remaining f z.2.windows.buf.val z.1 u.book ∧
      (f z.1).gross.under (toState z.2.book.ledger).live ∧
      ∀ (id : book.Id) (e : book.Entry), book.Book.get z.2.book id = ok (some e) →
        TermsAt (f z.1) e := by
  obtain ⟨u, p⟩ := trace_projects run h hi hv
  obtain ⟨hrem, hg, ht⟩ := Risk.Operations.remaining_run p.run hr
  have rem : Remaining (startView a rev src) z.2.windows.buf.val z.1 u.book := by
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
    (h : Represents a.2.windows.buf.val a.2.book m)
    (hi : a.2.installed = some (rev, src)) (hv : Schedule.ValidSegs src.trajectory.val)
    (hc : Compatible (startView a rev src) a.2.windows.ahead.val a.2.windows.buf.val
      a.1 m.book) :
    let f := startView a rev src
    ∃ u, Projection a z rev src m u ∧
      Risk.Operations.Valid N.val z.2.windows.buf.val z.1 u.book ∧
      Remaining f z.2.windows.buf.val z.1 u.book ∧
      (f z.1).gross.under (toState z.2.book.ledger).live ∧
      (∀ (id : book.Id) (e : book.Entry), book.Book.get z.2.book id = ok (some e) →
        TermsAt (f z.1) e) ∧
      ∀ τ, z.1 ≤ τ → τ ≤ a.1 + a.2.windows.ahead.val →
        Risk.Banded (f τ).band (toState z.2.book.ledger) := by
  obtain ⟨u, p, valid, rem, hg, ht⟩ := rust_bounds_over_time_of_remaining run h hi hv hc.1
  obtain ⟨_, _, _, hb⟩ := Risk.Operations.compatible_run p.run hc
  refine ⟨u, p, valid, rem, hg, ht, ?_⟩
  intro τ hl hu
  rw [p.rep.ledger]
  exact hb τ hl hu

end Lifecycle
