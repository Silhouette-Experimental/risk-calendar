import Book
import Schedule

open Aeneas Aeneas.Std Result ControlFlow
open maker_risk maker_risk.schedule maker_risk.book maker_risk.risk_calendar.handoff
open Bridge BookProof Schedule

namespace Compatibility

/-! The two slot scans visit the physical array in order. The image lists
reservations in issue order. A prefix below means a prefix of slot numbers,
not a prefix of the image list. -/

variable {N : Std.Usize} {b : Book N} {m : Image} {original : Nat}

private theorem returns {α : Type} {r : Result α} {P : α → Prop}
    (h : r ⦃ x => P x ⦄) : ∃ x, r = ok x ∧ P x := by
  cases r <;> simp [WP.spec_ok, WP.spec_div, WP.spec_vis] at h
  exact ⟨_, rfl, h⟩

private theorem successor {i n : Std.Usize} (hi : i < n) :
    ∃ j, (i + 1#usize : Result Std.Usize) = ok j ∧ j.val = i.val + 1 := by
  have h : (i + 1#usize : Result Std.Usize) ⦃ j => j.val = i.val + 1 ⦄ := by
    step*
  exact returns h

private theorem wide_val (x : Std.U64) :
    (core.convert.num.FromU128U64.from x).val = x.val := by scalar_tac

private theorem slot_lt (h : Represents original b m) {e : Entry} (he : e ∈ m.live) :
    e.id.slot.val < N.val := by
  by_contra hn
  have hr := (h.entry_at_iff e.id.slot e).mpr ⟨he, rfl⟩
  simp [entry_at_outside b e.id.slot (Nat.le_of_not_gt hn)] at hr

private theorem slot_iff (h : Represents original b m) {i : Std.Usize} {o : Option Entry}
    (hr : Book.entry_at b i = ok o) (e : Entry) :
    o = some e ↔ e ∈ m.live ∧ e.id.slot.val = i.val := by
  have he := h.entry_at_iff i e
  rw [hr] at he
  simpa [UScalar.eq_equiv] using he

private def Before (m : Image) (i : Nat) (P : Entry → Prop) : Prop :=
  ∀ e ∈ m.live, e.id.slot.val < i → P e

private def Here (o : Option Entry) (P : Entry → Prop) : Prop :=
  ∀ e, o = some e → P e

private theorem before_zero (m : Image) (P : Entry → Prop) : Before m (0#usize).val P := by
  intro e _ he
  scalar_tac

private theorem before_next (h : Represents original b m) {i : Std.Usize} {o : Option Entry}
    (hr : Book.entry_at b i = ok o) (P : Entry → Prop) :
    Before m (i.val + 1) P ↔ Before m i.val P ∧ Here o P := by
  constructor
  · intro hp
    refine ⟨fun e he hi => hp e he (by omega), ?_⟩
    intro e he
    obtain ⟨hm, hs⟩ := (slot_iff h hr e).mp he
    exact hp e hm (by omega)
  · rintro ⟨hp, hc⟩ e he hi
    by_cases hl : e.id.slot.val < i.val
    · exact hp e he hl
    · exact hc e ((slot_iff h hr e).mpr ⟨he, by omega⟩)

private theorem before_end (h : Represents original b m) {i : Std.Usize} (hi : ¬ i < N)
    (P : Entry → Prop) : Before m i.val P ↔ ∀ e ∈ m.live, P e := by
  have hn : N.val ≤ i.val := by scalar_tac
  exact ⟨fun hp e he => hp e he (Nat.lt_of_lt_of_le (slot_lt h he) hn),
    fun hp e he _ => hp e he⟩

/-! ## Original deadlines -/

/-- The requested buffer need not be the one used to establish `Represents`.
Check the stored deadline rather than assigning a new lifetime. -/
def InTime (start buf : Nat) (e : Entry) : Prop :=
  e.issued_at.val ≤ start ∧ start ≤ e.deadline.val ∧ Deadline buf e

def Dated (m : Image) (start buf : Nat) : Prop :=
  ∀ e ∈ m.live, InTime start buf e

/-- The greatest of the start and all stored deadlines, including closes. -/
def Latest (m : Image) (start last : Nat) : Prop :=
  ∀ x, last ≤ x ↔ start ≤ x ∧ ∀ e ∈ m.live, e.deadline.val ≤ x

private theorem expected_deadline (e : Entry) (beta : Millis) :
    ∃ x d : Std.U128,
      (core.convert.num.FromU128U64.from e.issued_at +
        core.convert.num.FromU128U64.from (validity e.commitment.terms) :
          Result Std.U128) = ok x ∧
      (x + core.convert.num.FromU128U64.from beta : Result Std.U128) = ok d ∧
      d.val = e.issued_at.val + (toCommit e.commitment).ttl + beta.val := by
  have h1 : (core.convert.num.FromU128U64.from e.issued_at +
      core.convert.num.FromU128U64.from (validity e.commitment.terms) : Result Std.U128)
      ⦃ x => x.val = e.issued_at.val + (validity e.commitment.terms).val ⦄ := by step*
  obtain ⟨x, hx, hv⟩ := returns h1
  have h2 : (x + core.convert.num.FromU128U64.from beta : Result Std.U128)
      ⦃ d => d.val = x.val + beta.val ⦄ := by step*
  obtain ⟨d, hd, he⟩ := returns h2
  have ht : (validity e.commitment.terms).val = (toCommit e.commitment).ttl := by
    cases hk : e.commitment.terms <;>
      simp [validity, toCommit, toKind, Risk.Commit.ttl, hk]
  exact ⟨x, d, hx, hd, by rw [he, hv, ht]⟩

private theorem deadline_step {i j : Std.Usize} {o : Option Entry}
    (hi : i < N) (hr : Book.entry_at b i = ok o)
    (hj : (i + 1#usize : Result Std.Usize) = ok j)
    (start last : Std.U128) (beta : Millis) :
    (¬ Here o (InTime start.val beta.val) ∧
      latest_deadline_loop.body b start beta last i = ok (done none)) ∨
    ∃ z : Std.U128, latest_deadline_loop.body b start beta last i =
        ok (cont (beta, z, j)) ∧ Here o (InTime start.val beta.val) ∧
      ∀ x, z.val ≤ x ↔ last.val ≤ x ∧ Here o (fun e => e.deadline.val ≤ x) := by
  cases o with
  | none =>
    refine .inr ⟨last, ?_, by simp [Here], by simp [Here]⟩
    simp only [latest_deadline_loop.body, ite_eq_left hi, hr, bind_ok, hj]
  | some e =>
    obtain ⟨x, d, hx, hd, hv⟩ := expected_deadline e beta
    let issuedAt := core.convert.num.FromU128U64.from e.issued_at
    have hbody : latest_deadline_loop.body b start beta last i =
        if issuedAt > start then ok (done none)
        else if e.deadline < start then ok (done none)
        else if e.deadline != d then ok (done none)
        else ok (cont (beta, if e.deadline > last then e.deadline else last, j)) := by
      by_cases hm : e.deadline > last <;> cases hk : e.commitment.terms <;>
        simp only [hk, validity] at hx <;>
        simp only [latest_deadline_loop.body, ite_eq_left hi, hr, bind_ok,
          Entry.impl.issued_at, Entry.impl.deadline, Entry.impl.commitment, lift,
          issuedAt, hk, hx, hd, hm, ite_true, ite_false, hj]
    have hlate : issuedAt > start ↔ start.val < e.issued_at.val := by
      dsimp only [issuedAt]
      constructor <;> intro ha <;> scalar_tac
    have hexp : e.deadline < start ↔ e.deadline.val < start.val := Iff.rfl
    have hne : (e.deadline != d) = true ↔ e.deadline.val ≠ d.val := by
      simp [UScalar.eq_equiv]
    have htest : Here (some e) (InTime start.val beta.val) ↔
        ¬ issuedAt > start ∧ ¬ e.deadline < start ∧ ¬ (e.deadline != d) = true := by
      simp only [hlate, hexp, hne]
      simp [Here, InTime, Deadline, hv]
    rw [hbody, htest]
    by_cases ha : issuedAt > start
    · exact .inl ⟨fun h => h.1 ha, ite_eq_left ha⟩
    rw [ite_eq_right ha]
    by_cases hb : e.deadline < start
    · exact .inl ⟨fun h => h.2.1 hb, ite_eq_left hb⟩
    rw [ite_eq_right hb]
    by_cases hc : (e.deadline != d) = true
    · exact .inl ⟨fun h => h.2.2 hc, ite_eq_left hc⟩
    rw [ite_eq_right hc]
    refine .inr ⟨_, rfl, ⟨ha, hb, hc⟩, ?_⟩
    intro y
    by_cases hm : e.deadline > last
    · have hlt : last.val < e.deadline.val := hm
      simp [Here, hm]
      omega
    · have hle : e.deadline.val ≤ last.val := by scalar_tac
      simp [Here, hm]
      omega

/-- `none` observes a bad date, including an A2 failure. On success the
returned endpoint is exact, also when there are no pending entries. -/
theorem latest_deadline_spec (h : Represents original b m) (start : Std.U128) (beta : Millis) :
    latest_deadline b start beta ⦃ r => match r with
      | none => ¬ Dated m start.val beta.val
      | some last => Dated m start.val beta.val ∧ Latest m start.val last.val ⦄ := by
  unfold latest_deadline latest_deadline_loop
  apply loop.spec_decr_nat (fun x => N.val - x.2.2.val)
    (fun ((beta', last, i) : Millis × Std.U128 × Std.Usize) =>
      beta' = beta ∧ Before m i.val (InTime start.val beta.val) ∧
      ∀ x, last.val ≤ x ↔ start.val ≤ x ∧ Before m i.val (fun e => e.deadline.val ≤ x))
  · rintro ⟨beta', last, i⟩ ⟨he, ha, hm⟩
    subst beta'
    by_cases hi : i < N
    · obtain ⟨o, hr⟩ := entry_at_total b i
      obtain ⟨j, hj, hjv⟩ := successor hi
      rcases deadline_step hi hr hj start last beta with ⟨hn, he⟩ | ⟨z, he, hz, hmax⟩
      · simp only [he, WP.spec_ok]
        intro hd
        exact hn ((before_next h hr _).mp (fun e he _ => hd e he)).2
      · simp only [he]
        apply (WP.spec_ok _).mpr
        refine ⟨⟨rfl, ?_, ?_⟩, by scalar_tac⟩
        · rw [hjv, before_next h hr]
          exact ⟨ha, hz⟩
        · intro x
          rw [hmax, hm, hjv, before_next h hr, and_assoc]
    · simp only [latest_deadline_loop.body, ite_eq_right hi, WP.spec_ok]
      refine ⟨(before_end h hi _).mp ha, ?_⟩
      intro x
      rw [hm, before_end h hi]
  · refine ⟨rfl, before_zero _ _, ?_⟩
    intro x
    exact ⟨fun hx => ⟨hx, before_zero _ _⟩, And.left⟩

/-- A mismatched slot prevents the scan from advancing past it. Earlier slots
may also fail. No common issue buffer or ledger invariant is required. -/
theorem latest_deadline_mismatch {slot : Std.Usize} {e : Entry}
    (he : Book.entry_at b slot = ok (some e)) (start : Std.U128) (beta : Millis)
    (hm : ¬ Deadline beta.val e) : latest_deadline b start beta = ok none := by
  have hb : slot.val < N.val := by
    by_contra hn
    simp [entry_at_outside b slot (Nat.le_of_not_gt hn)] at he
  have hs : latest_deadline b start beta ⦃ r => r = none ⦄ := by
    unfold latest_deadline latest_deadline_loop
    apply loop.spec_decr_nat (fun x => N.val - x.2.2.val)
      (fun ((beta', _, i) : Millis × Std.U128 × Std.Usize) =>
        beta' = beta ∧ i.val ≤ slot.val)
    · rintro ⟨beta', last, i⟩ ⟨heq, hle⟩
      subst beta'
      have hi : i < N := Nat.lt_of_le_of_lt hle hb
      obtain ⟨o, ho⟩ := entry_at_total b i
      obtain ⟨j, hj, hjv⟩ := successor hi
      rcases deadline_step hi ho hj start last beta with ⟨_, hd⟩ | ⟨z, hc, hz, _⟩
      · simp only [hd]
        exact (WP.spec_ok _).mpr rfl
      · have hne : i.val ≠ slot.val := by
          intro hval
          have hi' : i = slot := by simpa [UScalar.eq_equiv] using hval
          subst i
          have hx : o = some e := by simpa using ho.symm.trans he
          exact hm (hz e hx).2.2
        simp only [hc]
        apply (WP.spec_ok _).mpr
        exact ⟨⟨rfl, by change j.val ≤ slot.val; omega⟩, by scalar_tac⟩
    · exact ⟨rfl, by scalar_tac⟩
  obtain ⟨_, hr, rfl⟩ := returns hs
  exact hr

/-- A bad stored deadline suspends before the schedule or ledger is read. -/
theorem compatibility_mismatch {slot : Std.Usize} {e : Entry}
    (he : Book.entry_at b slot = ok (some e)) (loc : Overlay) (s : Source)
    (now : Millis) (w : Windows) (hm : ¬ Deadline w.buf.val e) :
    compatibility b loc s now w = ok .Suspended := by
  simp only [compatibility, lift, bind_ok,
    latest_deadline_mismatch he (core.convert.num.FromU128U64.from now) w.buf hm]

/-- A successful scan makes the book representation valid for the requested
buffer. A different buffer is harmless only if there are no affected entries. -/
private theorem rebuffer (h : Represents original b m) {start buf : Nat}
    (hd : Dated m start buf) : Represents buf b m := by
  refine ⟨⟨h.layout.unique, h.layout.count, h.layout.cover, ?_⟩, h.head, h.ledger, h.fits⟩
  rintro ⟨i, s⟩ hx
  obtain ⟨hl, hi, hr, hg⟩ := h.layout.cell (i, s) hx
  refine ⟨hl, hi, hr, ?_⟩
  cases s with
  | Free | Retired => exact hg
  | Pending e =>
    have he : Book.entry_at b i = ok (some e) :=
      entry_at_read (b := b) (s := .Pending e) hi hr
    exact ⟨⟨hg.1.1, (hd e ((h.entry_at_iff i e).mp he).1).2.2⟩, hg.2⟩

/-! ## Gross and original terms at one instant -/

private def weight (t : Nat) (e : Entry) : Nat :=
  match e.commitment.terms with
  | .Close => 0
  | .Quote _ _ => if t ≤ e.deadline.val then e.remaining.val else 0

private def contribution (t : Nat) : Option Entry → Nat
  | none => 0
  | some e => weight t e

private def scanned (t i : Nat) : List Entry → Nat
  | [] => 0
  | e :: es => (if e.id.slot.val < i then weight t e else 0) + scanned t i es

private theorem scanned_zero (t : Nat) (es : List Entry) : scanned t 0 es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [scanned, ih]

private theorem scanned_end (t i : Nat) (es : List Entry)
    (h : ∀ e ∈ es, e.id.slot.val < i) : scanned t i es = grossAt t es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := h e List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hk : e.commitment.terms <;>
      simp only [scanned, ite_eq_left he, weight, hk, grossAt, ht, Nat.zero_add]
    split <;> simp

/-- Slot uniqueness is needed here: membership alone would count duplicate
entries in the image more than once. -/
private theorem scanned_next (t i : Nat) (es : List Entry) (rest : List Cell)
    {o : Option Entry} (hu : ((es.map occupied ++ rest).map key).Nodup)
    (ho : ∀ e, o = some e ↔ e ∈ es ∧ e.id.slot.val = i) :
    scanned t (i + 1) es = scanned t i es + contribution t o := by
  induction es generalizing o with
  | nil =>
    cases o with
    | none => rfl
    | some e => have he := (ho e).mp rfl; simp at he
  | cons e es ih =>
    simp only [List.map_cons, List.cons_append, List.nodup_cons] at hu
    by_cases he : e.id.slot.val = i
    · have hoe := (ho e).mpr ⟨List.mem_cons_self, he⟩
      have hn : ∀ x, (none : Option Entry) = some x ↔ x ∈ es ∧ x.id.slot.val = i := by
        intro x
        constructor
        · intro h; cases h
        · rintro ⟨hx, hs⟩
          exfalso
          apply hu.1
          refine List.mem_map.mpr ⟨occupied x,
            List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x, hx, rfl⟩)), ?_⟩
          exact hs.trans he.symm
      have ht := ih hu.2 hn
      simp [scanned, he, hoe, ht, contribution, Nat.add_comm]
    · have ht := ih (o := o) hu.2 (by
        intro x
        rw [ho, List.mem_cons]
        constructor
        · rintro ⟨hx | hx, hs⟩
          · subst x; exact (he hs).elim
          · exact ⟨hx, hs⟩
        · exact fun hx => ⟨.inr hx.1, hx.2⟩)
      have hlt : e.id.slot.val < i + 1 ↔ e.id.slot.val < i := by omega
      simp only [scanned, hlt, ht, Nat.add_assoc]

private theorem scanned_le_total (t i : Nat) (es : List Entry) :
    scanned t i es ≤ Risk.total (Risk.Operations.quotes (es.map toPending)) := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases hk : e.commitment.terms <;>
      simp only [scanned, weight, List.map_cons, Risk.Operations.quotes, toPending,
        toCommit, toKind, hk, Risk.total] <;>
      (repeat' split) <;> omega

private theorem scanned_bound (h : Represents original b m) (t i : Nat) :
    scanned t i m.live ≤ U64.max := by
  have hs : toState b.ledger = Risk.Operations.aggregate m.pos (m.live.map toPending) := h.ledger
  have ht := Risk.Operations.aggregate_live m.pos (m.live.map toPending)
  rw [← hs, Risk.State.live] at ht
  have hf := h.fits.2.2.1
  have hp := scanned_le_total t i m.live
  omega

/-- The accumulator is signed, but every prefix is bounded by the live quote
size of the represented ledger, even when the gross cap is unbounded. -/
private theorem add_remaining (g : Std.I128) (q : Std.U64)
    (hb : g.val + q.val ≤ (U64.max : Int)) :
    ∃ x z : Std.I128, I128.Insts.CoreConvertFromU64.from q = ok x ∧
      (g + x : Result Std.I128) = ok z ∧ z.val = g.val + q.val := by
  obtain ⟨x, hx, hv⟩ := returns (from_u64_spec q)
  have ha : (g + x : Result Std.I128) ⦃ z => z.val = g.val + x.val ⦄ := by
    have hbound : g.val + x.val ≤ (U64.max : Int) := by omega
    step*
  obtain ⟨z, hz, he⟩ := returns ha
  exact ⟨x, z, hx, hz, by rw [he, hv]⟩

def Survivors (t : Nat) (limits : Risk.Overlay) (es : List Entry) : Prop :=
  limits.gross.under (grossAt t es) ∧
    ∀ e ∈ es, t ≤ e.deadline.val → TermsAt limits e

private theorem survivor_step {i j : Std.Usize} {o : Option Entry}
    (hi : i < N) (hr : Book.entry_at b i = ok o)
    (hj : (i + 1#usize : Result Std.Usize) = ok j)
    (time : Std.U128) (limits : Overlay) (g : Std.I128)
    (hb : g.val + (contribution time.val o : Int) ≤ (U64.max : Int)) :
    (¬ Here o (fun e => time.val ≤ e.deadline.val → TermsAt (toOverlay limits) e) ∧
      survivors_fit_loop.body b time limits g i = ok (done false)) ∨
    (Here o (fun e => time.val ≤ e.deadline.val → TermsAt (toOverlay limits) e) ∧
      ∃ z : Std.I128, survivors_fit_loop.body b time limits g i = ok (cont (z, j)) ∧
        z.val = g.val + (contribution time.val o : Int)) := by
  cases o with
  | none =>
    refine .inr ⟨by simp [Here], g, ?_, by simp [contribution]⟩
    simp only [survivors_fit_loop.body, ite_eq_left hi, hr, bind_ok, hj]
  | some e =>
    by_cases ht : time ≤ e.deadline
    · have htv : time.val ≤ e.deadline.val := ht
      obtain ⟨clip, ec, hc⟩ := returns (clip_spec limits.clip e.commitment.size)
      cases hk : e.commitment.terms with
      | Close =>
        have test : Here (some e) (fun x => time.val ≤ x.deadline.val →
            TermsAt (toOverlay limits) x) ↔ clip = true := by
          simp [Here, htv, TermsAt, hc, toOverlay, toCommit, toKind, hk,
            Risk.Commit.ttl, Risk.distOk, Risk.Bound.under_zero]
        rw [test]
        simp only [survivors_fit_loop.body, ite_eq_left hi, hr, bind_ok,
          Entry.impl.deadline, ite_eq_left ht, Entry.impl.commitment, ec, hk, hj]
        by_cases hclip : clip = true
        · exact .inr ⟨hclip, g, ite_eq_left hclip, by simp [contribution, weight, hk]⟩
        · exact .inl ⟨hclip, ite_eq_right hclip⟩
      | Quote v d =>
        obtain ⟨valid, ev, hv⟩ := returns (validity_spec limits.validity v)
        obtain ⟨dist, ed, hd⟩ := returns (distance_spec limits.distance d)
        have test : Here (some e) (fun x => time.val ≤ x.deadline.val →
            TermsAt (toOverlay limits) x) ↔ clip = true ∧ valid = true ∧ dist = true := by
          simp [Here, htv, TermsAt, hc, hv, hd, toOverlay, toCommit, toKind, hk,
            Risk.Commit.ttl, Risk.distOk]
        have hw : contribution time.val (some e) = e.remaining.val := by
          simp [contribution, weight, hk, htv]
        rw [hw] at hb
        obtain ⟨x, z, hx, hz, hzv⟩ := add_remaining g e.remaining hb
        rw [test, hw]
        simp only [survivors_fit_loop.body, ite_eq_left hi, hr, bind_ok,
          Entry.impl.deadline, ite_eq_left ht, Entry.impl.commitment, ec, hk, ev,
          ed, Entry.impl.remaining, hx, hz, hj]
        by_cases hpass : clip = true ∧ valid = true ∧ dist = true
        · refine .inr ⟨hpass, z, ?_, hzv⟩
          rw [ite_eq_left hpass.1, ite_eq_left hpass.2.1, ite_eq_left hpass.2.2]
        · refine .inl ⟨hpass, ?_⟩
          cases clip <;> cases valid <;> cases dist <;> simp at hpass ⊢
    · have htv : ¬ time.val ≤ e.deadline.val := ht
      refine .inr ⟨by simp [Here, htv], g, ?_, ?_⟩
      · simp only [survivors_fit_loop.body, ite_eq_left hi, hr, bind_ok,
          Entry.impl.deadline, ite_eq_right ht, hj]
      · cases hk : e.commitment.terms <;> simp [contribution, weight, hk, htv]

/-- The scan sums all surviving quote remainders. It checks the original
clip on either kind, and validity and distance only on quotes. -/
theorem survivors_fit_spec (h : Represents original b m) (time : Std.U128) (limits : Overlay) :
    survivors_fit b time limits ⦃ r => r = true ↔ Survivors time.val (toOverlay limits) m.live ⦄ := by
  unfold survivors_fit survivors_fit_loop
  apply loop.spec_decr_nat (fun x => N.val - x.2.val)
    (fun ((g, i) : Std.I128 × Std.Usize) =>
      g.val = (scanned time.val i.val m.live : Int) ∧
      Before m i.val (fun e => time.val ≤ e.deadline.val → TermsAt (toOverlay limits) e))
  · rintro ⟨g, i⟩ ⟨hg, hp⟩
    by_cases hi : i < N
    · obtain ⟨o, hr⟩ := entry_at_total b i
      obtain ⟨j, hj, hjv⟩ := successor hi
      have hs := scanned_next time.val i.val m.live _ h.layout.unique (slot_iff h hr)
      have hb := scanned_bound h time.val (i.val + 1)
      rw [hs] at hb
      have hbound : g.val + (contribution time.val o : Int) ≤ (U64.max : Int) := by omega
      rcases survivor_step hi hr hj time limits g hbound with ⟨hn, he⟩ | ⟨hc, z, he, hz⟩
      · simp only [he, WP.spec_ok]
        constructor
        · intro hf; cases hf
        · intro hs
          exact (hn ((before_next h hr _).mp (fun e he _ => hs.2 e he)).2).elim
      · simp only [he]
        apply (WP.spec_ok _).mpr
        refine ⟨⟨?_, ?_⟩, by scalar_tac⟩
        · rw [hjv, hs, hz]
          omega
        · rw [hjv, before_next h hr]
          exact ⟨hp, hc⟩
    · have hterms := (before_end h hi _).mp hp
      have hn : N.val ≤ i.val := by scalar_tac
      have hs := scanned_end time.val i.val m.live
        (fun e he => Nat.lt_of_lt_of_le (slot_lt h he) hn)
      obtain ⟨r, he, hv⟩ := returns (caps_total_spec limits.gross g)
      simp only [survivors_fit_loop.body, ite_eq_right hi, he, bind_ok, WP.spec_ok]
      rw [hv, hg, hs]
      exact ⟨fun hcap => ⟨hcap, hterms⟩, And.left⟩
  · refine ⟨?_, before_zero _ _⟩
    rw [show (0#usize).val = 0 by scalar_tac, scanned_zero]
    rfl

/-! ## The instants that must be checked -/

/-- The order agrees with `Report.effective` for a constant local trajectory. -/
def effective (s : Source) (loc : Overlay) (now : Nat) : Risk.Traj :=
  fun τ => Risk.join ((toSource s).view now τ) (toOverlay loc)

private def Point (m : Image) (f : Risk.Traj) (bandEnd last t : Nat) : Prop :=
  (t ≤ bandEnd → Risk.Banded (f t).band m.book.state) ∧
    (t ≤ last → Survivors t (f t) m.live)

private theorem gross_decreases (es : List Entry) {t u : Nat} (htu : t ≤ u) :
    grossAt u es ≤ grossAt t es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases hk : e.commitment.terms with
    | Close => simpa only [grossAt, hk] using ih
    | Quote => simp only [grossAt, hk]; split <;> split <;> omega

private theorem gross_after (es : List Entry) {t : Nat}
    (h : ∀ e ∈ es, e.deadline.val < t) : grossAt t es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hn := Nat.not_le_of_gt (h e List.mem_cons_self)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hk : e.commitment.terms <;> simp [grossAt, hk, hn, ht]

private theorem point_later {f : Risk.Traj} {bandEnd last t u : Nat}
    (htu : t ≤ u) (he : f t = f u) (hp : Point m f bandEnd last t) :
    Point m f bandEnd last u := by
  unfold Point at hp ⊢
  rw [← he]
  refine ⟨fun hb => hp.1 (Nat.le_trans htu hb), ?_⟩
  intro hl
  obtain ⟨hg, hw⟩ := hp.2 (Nat.le_trans htu hl)
  exact ⟨Risk.Bound.under_mono (Int.ofNat_le.mpr (gross_decreases m.live htu)) hg,
    fun e he hd => hw e he (Nat.le_trans htu hd)⟩

private theorem points_iff (h : Represents original b m) {start buf last : Nat}
    (hd : Dated m start buf) (hl : Latest m start last) (f : Risk.Traj) (ahead : Nat) :
    (∀ τ, start ≤ τ → Point m f (start + ahead) last τ) ↔
      Risk.Operations.Compatible f ahead buf start m.book := by
  have hr := rebuffer h hd
  have hall := ((hl last).mp (Nat.le_refl _)).2
  rw [hr.compatible_iff, h.ledger]
  constructor
  · intro hp
    refine ⟨⟨?_, ?_⟩, fun τ ht hb => (hp τ ht).1 hb⟩
    · intro τ ht
      by_cases hτ : τ ≤ last
      · exact ((hp τ ht).2 hτ).1
      · rw [gross_after m.live (fun e he => Nat.lt_of_le_of_lt (hall e he)
          (Nat.lt_of_not_le hτ))]
        exact Risk.Bound.under_zero _
    · intro e he
      have ha := hd e he
      refine ⟨⟨ha.1, ha.2.1⟩, ?_⟩
      intro τ ht hu
      exact ((hp τ ht).2 (Nat.le_trans hu (hall e he))).2 e he hu
  · rintro ⟨⟨hg, hw⟩, hb⟩ τ ht
    exact ⟨hb τ ht, fun _ => ⟨hg τ ht, fun e he hu => (hw e he).2 τ ht hu⟩⟩

theorem lease_live_spec (s : Source) (now : Millis) :
    lease_live s now ⦃ r => r = true ↔ now.val ≤ s.published_at.val + s.lease.val ⦄ := by
  unfold lease_live
  simp only [lift, bind_ok]
  step as ⟨endpoint, he⟩
  simp only [decide_eq_true_eq]
  constructor <;> intro h <;> scalar_tac

/-- With a live lease the horizon endpoint still belongs to the forecast.
With a dead lease the fallback applies from the start. -/
private def fallbackAt (s : Source) (now : Millis) : Nat :=
  if now.val ≤ s.published_at.val + s.lease.val then
    s.published_at.val + s.horizon.val + 1
  else now.val

private theorem stable {s : Source} (hv : ValidSegs s.trajectory.val) (loc : Overlay)
    (now : Millis) {t u k : Nat} (ht : InSegment s.trajectory t k)
    (hu : InSegment s.trajectory u k) (hle : t ≤ u)
    (hcut : t < fallbackAt s now → u < fallbackAt s now) :
    effective s loc now.val t = effective s loc now.val u := by
  have et := toTraj_seg hv ht.bound ht.lower ht.upper
  have eu := toTraj_seg hv hu.bound hu.lower hu.upper
  have hc : (now.val ≤ s.published_at.val + s.lease.val ∧
      t ≤ s.published_at.val + s.horizon.val) ↔
      (now.val ≤ s.published_at.val + s.lease.val ∧
      u ≤ s.published_at.val + s.horizon.val) := by
    unfold fallbackAt at hcut
    split at hcut <;> omega
  simp only [effective, Risk.Source.view, toSource, et, eu, hc]

private theorem read_segment {s : Trajectory} {i : Std.Usize} (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]'hi) := by
  have h : Slice.index_usize s i ⦃ e => e = (s.val[i.val]'hi) ⦄ := by step*
  obtain ⟨_, he, rfl⟩ := returns h
  exact he

private def nextStart (s : Trajectory) (j : Std.Usize) (stop : Std.U128) : Result Std.U128 := do
  if j < Slice.len s then
    let seg ← Slice.index_usize s j
    ok (core.convert.num.FromU128U64.from seg.from)
  else ok stop

private def advance (s : Trajectory) (stop cut : Std.U128) (i : Std.Usize) (t : Std.U128) :
    Result (ControlFlow (Std.Usize × Std.U128 × Mode) Mode) := do
  let j ← i + 1#usize
  let d ← nextStart s j stop
  if t < cut then
    if cut < d then ok (cont (i, cut, Mode.Normal))
    else ok (cont (j, d, Mode.Normal))
  else ok (cont (j, d, Mode.Normal))

/-- `advance` is the successful tail of the extracted loop body. Either the
next segment or the fallback cut ends the current constant interval. The
cursor may reach the length only when the loop will stop. -/
private theorem advance_spec {s : Trajectory} (hv : ValidSegs s.val)
    {stop t : Std.U128} (cut : Std.U128) {i : Std.Usize}
    (ht : t < stop) (hi : InSegment s t.val i.val) :
    ∃ j : Std.Usize, ∃ v : Std.U128,
      advance s stop cut i t = ok (cont (j, v, Mode.Normal)) ∧ t.val < v.val ∧
      (v.val < stop.val → InSegment s v.val j.val) ∧
      ∀ τ, t.val ≤ τ → τ < v.val → InSegment s τ i.val ∧
        (t.val < cut.val → τ < cut.val) := by
  have hin : i < Slice.len s := by have := hi.bound; scalar_tac
  obtain ⟨j, hj, hjv⟩ := successor hin
  have next : ∃ d : Std.U128, nextStart s j stop = ok d ∧ t.val < d.val ∧
      (d.val < stop.val → InSegment s d.val j.val) ∧
      ∀ τ, t.val ≤ τ → τ < d.val → InSegment s τ i.val := by
    by_cases hjb : j < Slice.len s
    · have hjb' : j.val < s.val.length := by scalar_tac
      let seg := s.val[j.val]'hjb'
      let d := core.convert.num.FromU128U64.from seg.from
      have hd : d.val = (s.val[j.val]'hjb').from.val := wide_val _
      refine ⟨d, ?_, ?_, ?_, ?_⟩
      · simp only [nextStart, ite_eq_left hjb, read_segment (s := s) hjb', bind_ok, d, seg]
      · rw [hd]
        simp only [hjv]
        exact hi.upper (by omega)
      · intro _
        rw [hd]
        exact ⟨hjb', Nat.le_refl _, hv.2.2 j.val⟩
      · intro τ hlo hhi
        refine ⟨hi.bound, Nat.le_trans hi.lower hlo, ?_⟩
        intro hn
        simp only [← hjv]
        rw [hd] at hhi
        exact hhi
    · refine ⟨stop, by simp only [nextStart, ite_eq_right hjb], ht,
        fun h => (Nat.lt_irrefl _ h).elim, ?_⟩
      intro τ hlo _
      exact ⟨hi.bound, Nat.le_trans hi.lower hlo, fun hn => by scalar_tac⟩
  obtain ⟨d, hd, htd, hnext, hstay⟩ := next
  simp only [advance, hj, bind_ok, hd]
  by_cases hc : t < cut
  · by_cases hb : cut < d
    · refine ⟨i, cut, ?_, hc, fun _ => hstay _ (Nat.le_of_lt hc) hb, ?_⟩
      · rw [ite_eq_left hc, ite_eq_left hb]
      · intro τ hlo hhi
        exact ⟨hstay _ hlo (Nat.lt_trans hhi hb), fun _ => hhi⟩
    · have hdc : d.val ≤ cut.val := by scalar_tac
      refine ⟨j, d, ?_, htd, hnext, ?_⟩
      · rw [ite_eq_left hc, ite_eq_right hb]
      · intro τ hlo hhi
        exact ⟨hstay _ hlo hhi, fun _ => Nat.lt_of_lt_of_le hhi hdc⟩
  · refine ⟨j, d, ite_eq_right hc, htd, hnext, ?_⟩
    intro τ hlo hhi
    exact ⟨hstay _ hlo hhi, fun h => (hc h).elim⟩

/-! ## The two tests in the extracted compatibility loop -/

private def bandTest (limits : Overlay) (hi lo : Std.I128) (t bandEnd : Std.U128) :
    Result (Overlay × Bool) := do
  if t ≤ bandEnd then
    let upper ← BoundLots.caps_total limits.band hi
    let neg ← -. lo
    let lower ← BoundLots.caps_total limits.band neg
    let both ← if upper then ok lower else ok false
    ok (limits, both)
  else ok (limits, true)

private theorem bandTest_spec (limits : Overlay) (hi lo : Std.I128) (t bandEnd : Std.U128)
    {state : Risk.State} (hs : Fits64 state) (hhi : hi.val = state.hi)
    (hlo : lo.val = state.lo) :
    ∃ pass, bandTest limits hi lo t bandEnd = ok (limits, pass) ∧
      (pass = true ↔ (t.val ≤ bandEnd.val → Risk.Banded (toOverlay limits).band state)) := by
  by_cases ht : t ≤ bandEnd
  · have htv : t.val ≤ bandEnd.val := ht
    have hb : I64.min ≤ lo.val := by rw [hlo]; exact hs.2.2.2.2
    have hn : (-. lo : Result Std.I128) ⦃ z => z.val = -lo.val ⦄ := by step*
    obtain ⟨neg, en, hn⟩ := returns hn
    obtain ⟨upper, eu, hu⟩ := returns (caps_total_spec limits.band hi)
    obtain ⟨lower, el, hl⟩ := returns (caps_total_spec limits.band neg)
    refine ⟨upper && lower, ?_, ?_⟩
    · cases upper <;> simp [bandTest, ht, eu, en, el]
    · simp [htv, Risk.Banded, toOverlay, hu, hl, hhi, hn, hlo]
  · have htv : ¬ t.val ≤ bandEnd.val := ht
    exact ⟨true, by simp only [bandTest, ite_eq_right ht], by simp [htv]⟩

private def termsTest (b : Book N) (limits : Overlay) (t last : Std.U128) (pass : Bool) :
    Result Bool := do
  if pass then
    if t ≤ last then survivors_fit b t limits else ok pass
  else ok pass

private theorem termsTest_spec (h : Represents original b m) (limits : Overlay)
    (t last : Std.U128) (pass : Bool) :
    ∃ r, termsTest b limits t last pass = ok r ∧
      (r = true ↔ pass = true ∧ (t.val ≤ last.val → Survivors t.val (toOverlay limits) m.live)) := by
  cases pass with
  | false => exact ⟨false, rfl, by simp⟩
  | true =>
    by_cases ht : t ≤ last
    · have htv : t.val ≤ last.val := ht
      obtain ⟨r, hr, hs⟩ := returns (survivors_fit_spec h t limits)
      exact ⟨r, by simp [termsTest, ht, hr], by simp [htv, hs]⟩
    · have htv : ¬ t.val ≤ last.val := ht
      exact ⟨true, by simp [termsTest, ht], by simp [htv]⟩

private theorem scan_body (h : Represents original b m) (loc : Overlay)
    (s : Source) (hv : ValidSegs s.trajectory.val) (now : Millis)
    (last bandEnd stop cut : Std.U128) (hi lo : Std.I128)
    (hhi : hi.val = m.book.state.hi) (hlo : lo.val = m.book.state.lo)
    (i : Std.Usize) (t : Std.U128) (ht : t < stop)
    (hs : InSegment s.trajectory t.val i.val) :
    ∃ good : Bool,
      (good = true ↔ Point m (effective s loc now.val) bandEnd.val last.val t.val) ∧
      compatibility_loop.body b loc s.trajectory s.published_at s.lease s.horizon
        s.stale now last bandEnd stop hi lo cut s.trajectory i t Mode.Normal =
        if good then advance s.trajectory stop cut i t
        else ok (cont (i, stop, Mode.Restricted)) := by
  let seg := s.trajectory.val[i.val]'hs.bound
  have er : Slice.index_usize s.trajectory i = ok seg := read_segment hs.bound
  obtain ⟨view, ev, hvw⟩ := returns (view_spec s now t seg.overlay)
  obtain ⟨limits, ej, hj⟩ := returns (join_maps loc view)
  have heff : toOverlay limits = effective s loc now.val t.val := by
    have hseg := toTraj_seg hv hs.bound hs.lower hs.upper
    rw [hj, Risk.join_comm, hvw]
    simp only [effective, Risk.Source.view, toSource, hseg, seg]
  have hf : Fits64 m.book.state := by rw [← h.ledger]; exact h.fits
  obtain ⟨first, e1, h1⟩ := bandTest_spec limits hi lo t bandEnd hf hhi hlo
  obtain ⟨good, e2, h2⟩ := termsTest_spec h limits t last first
  have body : compatibility_loop.body b loc s.trajectory s.published_at s.lease s.horizon
      s.stale now last bandEnd stop hi lo cut s.trajectory i t Mode.Normal =
      (do
        let (limits1, fits1) ← bandTest limits hi lo t bandEnd
        let fits2 ← termsTest b limits1 t last fits1
        if fits2 then advance s.trajectory stop cut i t
        else ok (cont (i, stop, Mode.Restricted))) := by
    simp only [compatibility_loop.body, ite_eq_left ht, er, bind_ok, ev, ej]
    rfl
  refine ⟨good, ?_, ?_⟩
  · simp only [h2, h1, heff, Point]
  · rw [body, e1, bind_ok]
    change Aeneas.Std.bind (termsTest b limits t last first) _ = _
    rw [e2, bind_ok]

private theorem scan_loop_spec (h : Represents original b m) (loc : Overlay)
    (s : Source) (hv : ValidSegs s.trajectory.val) (now : Millis)
    (last bandEnd stop cut : Std.U128) (hi lo : Std.I128) (i : Std.Usize) (start : Std.U128)
    (hstart : start.val = now.val) (hband : bandEnd.val < stop.val)
    (hlast : last.val < stop.val) (hcut : cut.val = fallbackAt s now)
    (hhi : hi.val = m.book.state.hi) (hlo : lo.val = m.book.state.lo)
    (hi0 : InSegment s.trajectory now.val i.val) :
    compatibility_loop b loc s.trajectory s.published_at s.lease s.horizon s.stale
      now last bandEnd stop hi lo cut s.trajectory i start Mode.Normal ⦃ mode =>
      (mode = .Normal ∧ ∀ τ, now.val ≤ τ →
        Point m (effective s loc now.val) bandEnd.val last.val τ) ∨
      (mode = .Restricted ∧ ¬ ∀ τ, now.val ≤ τ →
        Point m (effective s loc now.val) bandEnd.val last.val τ) ⦄ := by
  let P := Point m (effective s loc now.val) bandEnd.val last.val
  unfold compatibility_loop
  apply loop.spec_decr_nat (fun x => stop.val - x.2.1.val)
    (fun ((j, t, mode) : Std.Usize × Std.U128 × Mode) =>
      (mode = .Normal ∧ now.val ≤ t.val ∧
        (t.val < stop.val → InSegment s.trajectory t.val j.val) ∧
        ∀ τ, now.val ≤ τ → τ < t.val → P τ) ∨
      (mode = .Restricted ∧ stop.val ≤ t.val ∧ ¬ ∀ τ, now.val ≤ τ → P τ))
  · rintro ⟨j, t, mode⟩ hinv
    by_cases ht : t < stop
    · have htv : t.val < stop.val := ht
      rcases hinv with ⟨rfl, hnow, hseg, hprev⟩ | ⟨_, hend, _⟩
      · have here := hseg htv
        obtain ⟨good, hg, he⟩ := scan_body h loc s hv now last bandEnd stop cut hi lo
          hhi hlo j t ht here
        by_cases hg' : good = true
        · obtain ⟨k, v, ea, htv', hnext, hgap⟩ := advance_spec hv cut ht here
          simp only [he, ite_eq_left hg', ea]
          apply (WP.spec_ok _).mpr
          refine ⟨Or.inl ⟨rfl, Nat.le_trans hnow (Nat.le_of_lt htv'), hnext, ?_⟩,
            show stop.val - v.val < stop.val - t.val by omega⟩
          intro τ hτ hu
          by_cases hbefore : τ < t.val
          · exact hprev τ hτ hbefore
          · have hle := Nat.le_of_not_gt hbefore
            obtain ⟨hs, hc⟩ := hgap τ hle hu
            rw [hcut] at hc
            exact point_later hle (stable hv loc now here hs hle hc) (hg.mp hg')
        · simp only [he, ite_eq_right hg']
          apply (WP.spec_ok _).mpr
          refine ⟨Or.inr ⟨rfl, Nat.le_refl _, ?_⟩,
            show stop.val - stop.val < stop.val - t.val by omega⟩
          exact fun hall => hg' (hg.mpr (hall t.val hnow))
      · omega
    · have hend : stop.val ≤ t.val := by scalar_tac
      simp only [compatibility_loop.body, ite_eq_right ht, WP.spec_ok]
      rcases hinv with ⟨hm, _, _, hprev⟩ | ⟨hm, _, hn⟩
      · refine .inl ⟨hm, ?_⟩
        intro τ hτ
        by_cases hbefore : τ < t.val
        · exact hprev τ hτ hbefore
        · exact ⟨fun hb => by omega, fun hl => by omega⟩
      · exact .inr ⟨hm, hn⟩
  · refine .inl ⟨rfl, by omega, ?_, ?_⟩
    · intro _; rw [hstart]; exact hi0
    · intro τ hτ hu; omega

/-! ## Initialization and result of the translated compatibility scan -/

private theorem last_bound {now beta : Millis} {last : Std.U128}
    (hd : Dated m now.val beta.val) (hl : Latest m now.val last.val) :
    last.val ≤ 3 * U64.max := by
  apply (hl _).mpr
  refine ⟨by scalar_tac, ?_⟩
  intro e he
  have hdead := (hd e he).2.2
  unfold Deadline at hdead
  rw [hdead]
  cases hk : e.commitment.terms <;>
    simp only [toCommit, toKind, Risk.Commit.ttl, hk] <;> scalar_tac

private theorem stop_value (last bandEnd : Std.U128)
    (hl : last.val ≤ 3 * U64.max) (hb : bandEnd.val ≤ 3 * U64.max) :
    ∃ stop : Std.U128,
      (core.cmp.impls.OrdU128.max last bandEnd + 1#u128 : Result Std.U128) = ok stop ∧
      last.val < stop.val ∧ bandEnd.val < stop.val := by
  let greatest := core.cmp.impls.OrdU128.max last bandEnd
  have hm : greatest.val = max last.val bandEnd.val := by
    simp [greatest, core.cmp.impls.OrdU128.max, max_def]
    (repeat' split) <;> scalar_tac
  have hbound : greatest.val ≤ 3 * U64.max := by omega
  have ha : (greatest + 1#u128 : Result Std.U128) ⦃ z => z.val = greatest.val + 1 ⦄ := by
    step*
  obtain ⟨stop, he, hv⟩ := returns ha
  exact ⟨stop, he, by omega, by omega⟩

private theorem cut_value (s : Source) (now : Millis) (live : Bool)
    (hl : live = true ↔ now.val ≤ s.published_at.val + s.lease.val) :
    ∃ cut : Std.U128,
      (if live then
        (do
          let endTime ← core.convert.num.FromU128U64.from s.published_at +
            core.convert.num.FromU128U64.from s.horizon
          let cut ← endTime + 1#u128
          ok (s.horizon, cut))
       else ok (s.horizon, core.convert.num.FromU128U64.from now)) = ok (s.horizon, cut) ∧
      cut.val = fallbackAt s now := by
  cases live with
  | false =>
    have hn : ¬ now.val ≤ s.published_at.val + s.lease.val := fun h => by
      have := hl.mpr h; cases this
    exact ⟨_, rfl, by simp [fallbackAt, hn]⟩
  | true =>
    have h1 : (core.convert.num.FromU128U64.from s.published_at +
        core.convert.num.FromU128U64.from s.horizon : Result Std.U128)
        ⦃ x => x.val = s.published_at.val + s.horizon.val ⦄ := by step*
    obtain ⟨x, hx, hv⟩ := returns h1
    have h2 : (x + 1#u128 : Result Std.U128) ⦃ z => z.val = x.val + 1 ⦄ := by step*
    obtain ⟨z, hz, he⟩ := returns h2
    exact ⟨z, by simp [hx, hz], by simp [fallbackAt, hl.mp rfl, he, hv]⟩

/-- The actual extracted scan is total. Bad dates suspend before risk checks.
For sound dates, normal and restricted distinguish precisely the two sides
of `Compatible`, evaluated at the current lease and local limits. -/
theorem compatibility_spec (h : Represents original b m) (loc : Overlay)
    (s : Source) (hv : ValidSegs s.trajectory.val) (now : Millis) (w : Windows) :
    compatibility b loc s now w ⦃ mode => match mode with
      | .Suspended => ¬ Dated m now.val w.buf.val
      | .Normal => Dated m now.val w.buf.val ∧
          Risk.Operations.Compatible (effective s loc now.val) w.ahead.val w.buf.val now.val m.book
      | .Restricted => Dated m now.val w.buf.val ∧
          ¬ Risk.Operations.Compatible (effective s loc now.val) w.ahead.val w.buf.val now.val m.book ⦄ := by
  obtain ⟨r, er, hr⟩ := returns
    (latest_deadline_spec h (core.convert.num.FromU128U64.from now) w.buf)
  rw [wide_val] at hr
  simp only [compatibility, lift, bind_ok, er]
  cases r with
  | none => exact (WP.spec_ok _).mpr hr
  | some last =>
    obtain ⟨hd, hl⟩ := hr
    have hb : (core.convert.num.FromU128U64.from now +
        core.convert.num.FromU128U64.from w.ahead : Result Std.U128)
        ⦃ z => z.val = now.val + w.ahead.val ⦄ := by step*
    obtain ⟨bandEnd, eb, hb⟩ := returns hb
    obtain ⟨stop, es, hlast, hband⟩ := stop_value last bandEnd
      (last_bound (now := now) (beta := w.buf) hd hl) (by scalar_tac)
    obtain ⟨hi, ehi, hhi⟩ := returns (hi_spec b.ledger)
    obtain ⟨lo, elo, hlo⟩ := returns (lo_spec b.ledger)
    have hhi' : hi.val = m.book.state.hi := by
      rw [← h.ledger]
      simp only [toState, Risk.State.hi]
      omega
    have hlo' : lo.val = m.book.state.lo := by
      rw [← h.ledger]
      simp only [toState, Risk.State.lo]
      omega
    obtain ⟨live, elive, hlive⟩ := returns (lease_live_spec s now)
    obtain ⟨cut, ec, hc⟩ := cut_value s now live hlive
    obtain ⟨i, ei, hi0⟩ := returns (predecessor_spec s.trajectory hv now)
    simp only [eb, es, Book.impl.ledger, ehi, elo, elive, ec, schedule.Trajectory.segments, ei, bind_ok]
    refine WP.spec_mono (scan_loop_spec h loc s hv now last bandEnd stop cut hi lo i
      (core.convert.num.FromU128U64.from now) (wide_val now) hband hlast hc hhi' hlo' hi0) ?_
    intro mode hm
    have he : (∀ τ, now.val ≤ τ → Point m (effective s loc now.val) bandEnd.val last.val τ) ↔
        Risk.Operations.Compatible (effective s loc now.val) w.ahead.val w.buf.val now.val m.book := by
      rw [hb]
      exact points_iff h hd hl _ _
    rcases hm with ⟨rfl, hp⟩ | ⟨rfl, hn⟩
    · exact ⟨hd, he.mp hp⟩
    · exact ⟨hd, mt he.mpr hn⟩

/-- An overdue inherited reservation cannot be made compatible by changing
the buffer, removing it from the gross sum, or relaxing the limits. -/
theorem compatibility_overdue (h : Represents original b m) (loc : Overlay)
    (s : Source) (hv : ValidSegs s.trajectory.val) (now : Millis) (w : Windows)
    {e : Entry} (he : e ∈ m.live) (late : e.deadline.val < now.val) :
    compatibility b loc s now w = ok .Suspended := by
  have hn : ¬ Dated m now.val w.buf.val := fun hd =>
    Nat.not_le_of_gt late (hd e he).2.1
  obtain ⟨mode, hm, hs⟩ := returns (compatibility_spec h loc s hv now w)
  cases mode with
  | Suspended => exact hm
  | Normal | Restricted => exact (hn hs.1).elim

end Compatibility
