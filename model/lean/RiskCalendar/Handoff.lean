import Risk.Operations
import Risk.Sources

/-! # Report installation and handoff

The kernel checks one reservation at a time. Selecting reports, scanning the book against a new
one, and restricting quotes are left to its caller. This file specifies that caller. Reports here
already have valid schedules, and a scan reads the book without changing it. -/

namespace RiskCalendar.Handoff

open Risk Risk.Operations
open scoped Classical

/-- One source and asset. The input is a complete, validated report. -/
structure Report where
  revision : Nat
  source : Source

/-- `other` is the joined trajectory of the other limits for this interval. -/
def Report.effective (r : Report) (other : Traj) (t : Nat) : Traj :=
  (r.source.view t).join other

/-- With the report fixed, a later lease test can add fallback but cannot remove it. -/
theorem Report.effective_mono (r : Report) (other : Traj) {u t : Nat} (hut : u ≤ t) (τ : Nat) :
    le (r.effective other u τ) (r.effective other t τ) := by
  change le (join (r.source.view u τ) (other τ)) (join (r.source.view t τ) (other τ))
  apply join_mono
  by_cases h : u ≤ r.source.p + r.source.lease ∧ τ ≤ r.source.p + r.source.horizon
  · rw [Source.view, ite_eq_left h]
    exact le_view ..
  · have hn : ¬ (t ≤ r.source.p + r.source.lease ∧ τ ≤ r.source.p + r.source.horizon) :=
      fun ht => h ⟨Nat.le_trans hut ht.1, ht.2⟩
    simp only [Source.view, ite_eq_right h, ite_eq_right hn]
    exact le_refl _

/-! ## Control and scan -/

inductive Decision where
  | installed
  | replay
  | stale
  | conflict

inductive Mode where
  | normal
  | restricted
  | suspended
  deriving DecidableEq

structure Control where
  installed : Option Report
  mode : Mode
  watchExpiry : Bool

def initial : Control := ⟨none, .restricted, false⟩

structure Scan where
  now : Nat
  other : Traj
  ahead : Nat
  buf : Nat
  book : Book

/-- Every entry has been issued and is still within its original deadline. -/
def Scan.Dated (s : Scan) : Prop :=
  ∀ p ∈ s.book.pending, p.toEntry.alive s.buf s.now

def suspend (m : Control) : Control := { m with mode := .suspended }

noncomputable def recheck (m : Control) (s : Scan) : Control :=
  if m.mode = .suspended then m else
  match m.installed with
  | none => { m with mode := .restricted }
  | some r =>
    if s.Dated then
      if Compatible (r.effective s.other s.now) s.ahead s.buf s.now s.book then
        ⟨some r, .normal, decide (s.now ≤ r.source.p + r.source.lease)⟩
      else ⟨some r, .restricted, false⟩
    else ⟨some r, .suspended, false⟩

/-- The caller has reconciled the book and restored A2–A4. Still run the full scan. -/
noncomputable def resume (m : Control) (s : Scan) : Control :=
  recheck { m with mode := .restricted } s

variable {m n : Control} {s : Scan} {r old : Report} {c : Commit}

theorem recheck_normal_iff :
    (recheck m s).mode = .normal ↔ m.mode ≠ .suspended ∧ ∃ r, m.installed = some r ∧
      s.Dated ∧ Compatible (r.effective s.other s.now) s.ahead s.buf s.now s.book := by
  by_cases hs : m.mode = .suspended
  · simp [recheck, hs]
  cases hi : m.installed with
  | none => simp [recheck, hs, hi]
  | some r =>
    by_cases hd : s.Dated
    · by_cases hc : Compatible (r.effective s.other s.now) s.ahead s.buf s.now s.book <;>
        simp [recheck, hs, hi, hd, hc]
    · simp [recheck, hs, hi, hd]

/-! ## Installation -/

/-- `none` denotes Invalid. Publication time is checked before revision ordering. -/
noncomputable def verdict (m : Control) (t : Nat) (r : Report) : Option Decision :=
  if t < r.source.p then none else
  match m.installed with
  | none => some .installed
  | some old =>
    if r.revision < old.revision then some .stale
    else if old.revision < r.revision then some .installed
    else if r = old then some .replay else some .conflict

noncomputable def install (m : Control) (s : Scan) (r : Report) : Option Decision × Control :=
  match verdict m s.now r with
  | some .installed => (some .installed, recheck { m with installed := some r } s)
  | d => (d, m)

theorem install_future (ht : s.now < r.source.p) : install m s r = (none, m) := by
  simp [install, verdict, ht]

theorem install_stale (hi : m.installed = some old) (ht : r.source.p ≤ s.now)
    (hr : r.revision < old.revision) : install m s r = (some .stale, m) := by
  simp [install, verdict, Nat.not_lt_of_ge ht, hi, hr]

theorem install_replay (hi : m.installed = some r) (ht : r.source.p ≤ s.now) :
    install m s r = (some .replay, m) := by
  simp [install, verdict, Nat.not_lt_of_ge ht, hi]

theorem install_conflict (hi : m.installed = some old) (ht : r.source.p ≤ s.now)
    (hr : r.revision = old.revision) (hne : r ≠ old) :
    install m s r = (some .conflict, m) := by
  simp [install, verdict, Nat.not_lt_of_ge ht, hi, hr, hne]

theorem install_newer (ht : r.source.p ≤ s.now)
    (hr : ∀ old, m.installed = some old → old.revision < r.revision) :
    install m s r = (some .installed, recheck { m with installed := some r } s) := by
  cases hi : m.installed with
  | none => simp [install, verdict, Nat.not_lt_of_ge ht, hi]
  | some old =>
    have hn := hr old hi
    simp [install, verdict, Nat.not_lt_of_ge ht, hi, Nat.not_lt_of_ge (Nat.le_of_lt hn), hn]

/-! ## Handoff -/

/-- Only a handoff consumes the watch. An empty book within fallback limits needs no scan;
all other lapsed watches restrict before admission. -/
noncomputable def prepare (m : Control) (s : Scan) : Control :=
  if m.mode = .suspended then m else
  match m.installed with
  | none => m
  | some r =>
    if m.watchExpiry = true ∧ r.source.p + r.source.lease < s.now then
      if s.book.state.hi ≠ s.book.state.lo ∨ ¬ Within r.source.stale s.book.state then
        { m with mode := .restricted, watchExpiry := false }
      else { m with watchExpiry := false }
    else m

/-- Admission uses the mode after the expiry check and the current effective view.
Restriction bars every quote. A reducing close still needs all the ordinary checks. -/
def Permitted (m : Control) (s : Scan) (c : Commit) : Prop :=
  m.mode ≠ .suspended ∧ ∃ r, m.installed = some r ∧
    0 < c.size ∧ AdmAt (r.effective s.other s.now) s.now s.ahead s.buf s.book.state c ∧
    (m.mode = .restricted → c.kind = .close ∧ Reducing s.book.state c)

/-- Between scans, only preparation and explicit suspension can change control.
Confirmations and non-installing report decisions are stutters. The book and
handoff time may vary freely between attempts. -/
inductive NoRecheck : Control → Control → Prop
  | attempt (m : Control) (s : Scan) : NoRecheck m (prepare m s)
  | stop (m : Control) : NoRecheck m (suspend m)

/-- Until the next scan, control only tightens. In particular a restriction stays in force. -/
theorem Permitted.start (run : Star NoRecheck m n) (h : Permitted n s c) : Permitted m s c := by
  induction run with
  | refl => exact h
  | tail _ step ih =>
    refine ih ?_
    cases step with
    | stop => exact (h.1 rfl).elim
    | attempt =>
      unfold prepare at h
      split at h
      · exact h
      next hs =>
      split at h
      · exact h
      split at h
      · split at h
        · obtain ⟨_, r, hi, hp, hf, hg⟩ := h
          exact ⟨hs, r, hi, hp, hf, fun _ => hg rfl⟩
        · exact h
      · exact h

/-! ## Runs between scans -/

/-- The final check and reservation are one step. `release` requires a confirmed
fill or drop; a cancellation request is not a release. The tick premise is external A2.
The control is fixed: `issue` leaves out `prepare`, so once a lease has lapsed it may allow
what a handoff refuses. By `Permitted.start` it still covers every issue a handoff makes. -/
inductive Step (m : Control) (other : Traj) (cap ahead buf : Nat) :
    Nat × Book → Nat × Book → Prop
  | issue (t : Nat) (b : Book) (i : Nat) (c : Commit) :
      Permitted m ⟨t, other, ahead, buf, b⟩ c → ¬ b.seen i → b.pending.length < cap →
      Step m other cap ahead buf (t, b) (t, b.reserve t i c)
  | release (t : Nat) (b : Book) (fill : Bool) (p : Pending) (q : Nat) (ps : List Pending) :
      Debit p q b.pending ps →
      Step m other cap ahead buf (t, b)
        (t, { b with pos := move fill p.quote.side q b.pos, pending := ps })
  | tick (t : Nat) (b : Book) :
      (∀ p ∈ b.pending, t + 1 ≤ p.issued + p.quote.ttl + buf) →
      Step m other cap ahead buf (t, b) (t + 1, b)

variable {other : Traj} {cap ahead buf : Nat} {a z : Nat × Book}

/-- Projection to the timed model. Use the effective trajectory at the start of the interval.
Later issues check the view at handoff, which may have acquired a fallback since then. -/
theorem run_projects (h : Star (Step m other cap ahead buf) a z) (hi : m.installed = some r) :
    let f := r.effective other a.1
    Timed f ahead buf (a.1, a.2.state) (z.1, z.2.state) ∧
      Star (BStep f ahead buf) (a.1, quotes a.2.pending) (z.1, quotes z.2.pending) ∧
      (Closes f buf a.1 a.2.pending → Closes f buf z.1 z.2.pending) := by
  induction h with
  | refl => exact ⟨.refl _, .refl _, id⟩
  | tail _ step ih =>
    obtain ⟨ht, hb, hc⟩ := ih
    cases step with
    | issue t b i c ok =>
      obtain ⟨_, r', hr, _, fits, _⟩ := ok
      cases hi.symm.trans hr
      have hf := admAt_antitone (r.effective_mono other (timed_time ht)) fits
      refine ⟨.tail ht (.issue t _ c hf), ?_, ?_⟩
      · obtain ⟨side, q, kind⟩ := c
        cases kind with
        | quote v d => exact .tail hb (.issue t _ b.state side q v d (aggregate_live ..) hf)
        | close => exact hb
      · intro hw p hp hk
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨⟨Nat.le_refl _, show t ≤ t + c.ttl + buf by omega⟩,
            fun τ hl hu => (hf.2 τ hl hu.2).2.1⟩
        · exact hc hw p hp hk
    | release t b fill p _ _ hd =>
      refine ⟨.tail ht (.env t (hd.env b.pos fill)), .tail hb (.shrink t hd.shrink), ?_⟩
      intro hw e he hk
      rcases hd.survivor he with hm | ⟨rfl, _⟩
      · exact hc hw e hm hk
      · exact hc hw p hd.target.1 hk
    | tick t b hA2 =>
      refine ⟨.tail ht (.tick t _), .tail hb (.tick t _ ?_), ?_⟩
      · intro e he
        obtain ⟨p, hp, rfl, _⟩ := (mem_quotes e b.pending).mp he
        exact hA2 p hp
      · intro hw p hp hk
        obtain ⟨ha, hw⟩ := hc hw p hp hk
        exact ⟨⟨Nat.le_succ_of_le ha.1, hA2 p hp⟩,
          fun τ hl => hw τ (Nat.le_trans (Nat.le_succ t) hl)⟩

/-- Remaining-window preservation for a possibly nonempty book. The remaining windows alone
suffice for T4 part 5 and the original clip bounds on pending closes. -/
theorem remaining_run (h : Star (Step m other cap ahead buf) a z) (hi : m.installed = some r)
    (h0 : Remaining (r.effective other a.1) buf a.1 a.2) :
    let f := r.effective other a.1
    Remaining f buf z.1 z.2 ∧ (f z.1).gross.under z.2.state.live ∧
      ∀ p ∈ z.2.pending, (f z.1).clip.under p.quote.size ∧
        (f z.1).ttl.under p.quote.ttl ∧ distOk (f z.1).dist p.quote := by
  obtain ⟨_, hb, hc⟩ := run_projects h hi
  have hclose := hc h0.2
  obtain ⟨hg, hterms⟩ := bounds_over_time_of_compatible hb h0.1
  refine ⟨⟨run_quote_compatible hb h0.1, hclose⟩, ?_, ?_⟩
  · rw [Book.state, aggregate_live]
    exact hg
  · intro p hp
    by_cases hk : p.quote.kind = .close
    · obtain ⟨ha, hw⟩ := hclose p hp hk
      refine ⟨hw _ (Nat.le_refl _) ha, ?_, ?_⟩
      · simp [Commit.ttl, hk, Bound.under_zero]
      · simp [distOk, hk]
    · exact hterms p.toEntry ((mem_quotes ..).mpr ⟨p, hp, rfl, hk⟩)

end RiskCalendar.Handoff
