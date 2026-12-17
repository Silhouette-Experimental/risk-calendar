// From the repository root:
// typst compile docs/event-risk-trajectories.typ output/pdf/event-risk-trajectories.pdf
#set document(title: "Event Risk Trajectories", description: "Combining scheduled events into a risk overlay for one asset.")
#let ink = rgb("#1d3647")
#let muted = rgb("#526573")
#let teal = rgb("#246578")
#set page(paper: "us-letter", margin: (x: 64pt, top: 54pt, bottom: 52pt), numbering: "1",
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8.8pt, fill: rgb("#6b7c88"))
      Event Risk Trajectories #h(1fr) Design note · draft
      #v(-4pt)
      #line(length: 100%, stroke: 0.4pt + rgb("#dce3e7"))
    ]
  })
#set text(font: "Libertinus Serif", size: 11pt, fill: rgb("#182229"), lang: "en")
#set par(leading: 0.76em, spacing: 1.12em, justify: false)
#set heading(numbering: "1.1")
#show heading.where(level: 1): it => block(above: 1.9em, below: 0.85em, breakable: false)[
  #text(size: 15.5pt, weight: "bold", fill: rgb("#162b3a"))[#it]
  #v(-5pt)
  #line(length: 100%, stroke: 0.6pt + rgb("#c5d2d9"))
]
#show heading.where(level: 2): set text(size: 12.6pt, fill: ink)
#show heading.where(level: 2): set block(above: 1.55em, below: 0.65em)
#show math.equation.where(block: true): set block(above: 1.05em, below: 1.05em)
#set table(stroke: none, align: left + top, inset: (x: 6pt, y: 4pt))
#show table: set text(size: 10pt)
#show raw: set text(size: 9.4pt)
#show figure.caption: set text(size: 9.6pt, fill: muted)
#let rule = table.hline(stroke: 0.55pt + rgb("#9aaab2"))
#let hdr(..cells) = table.header(..cells.pos().map(x => text(weight: "bold", fill: ink, x)))
#let callout(title, body, accent: teal, bg: rgb("#f4f7f8"), edge: teal) = block(
  width: 100%, fill: bg, stroke: (left: 2.6pt + edge), radius: (right: 3pt),
  inset: (x: 11pt, y: 8pt), above: 1em, below: 1em,
)[#text(weight: "bold", fill: accent)[#title.] #h(3pt) #body]
#let example(of, body) = callout("Example (" + of + ")", body, accent: rgb("#8a5416"),
  bg: rgb("#faf6f0"), edge: rgb("#c48a3f"))
#let proof(of, body) = block(above: 0.85em, below: 1.15em)[
  _Proof of #of._ #body #h(1fr) $square$
]
#let calendar = math.op("cal")
#let solo = math.op("solo")
#let hi = math.op("hi")
#let lo = math.op("lo")
#let Adm = math.op("Adm")
#let view = math.op("view")
#let slice = math.op("slice")
#let D = $cal(D)$

#text(size: 23pt, weight: "bold", fill: rgb("#142736"))[Event Risk Trajectories] \
#v(2pt)
#text(size: 11pt, fill: muted)[Combining scheduled events for one asset · Design note · draft]

= Overlapping events

A market maker normally quotes at least 5 basis points (bp) from the reference price. The US Consumer Price Index (CPI) release and an OPEC production decision each raise this *floor* by 5 bp. Either event alone requires 10 bp.

During the overlap, section 4.9 of the Event Risk Calendar PRD takes the larger spread multiplier. Both events double the base, so the floor stays at 10 bp. _Risk Overlay Algebra_ combines absolute distance floors by maximum; the calendar rule in this note (Definition E2) adds the increases from distinct catalysts to the base once, giving 15 bp.

#example("Overlapping CPI and OPEC windows")[
  The volatility guard requires 12 bp. The maker takes the higher of the calendar and guard floors. A quote 13 bp from the reference price passes all other checks.
  #table(columns: (1.65fr, 1fr, 1fr, auto),
    hdr[Calendar rule][Floor (bp)][With guard (bp)][At 13 bp], rule,
    [Larger increase], [$5 + 5 = 10$], [$max(10, 12) = 12$], [Admit],
    [Sum of increases], [$5 + 5 + 5 = 15$], [$max(15, 12) = 15$], [Refuse],
  )
]

== Events and catalyst clusters

For one asset and calendar revision, upstream supplies three distinct ID types: event kind (a rate decision), occurrence (one dated decision) and catalyst (the meeting shared with its press conference). Let $E$ be the finite set of occurrences. The function $kappa: E arrow.r K$ assigns each occurrence to its *catalyst cluster*. Neither matching kinds nor overlapping times determine the assignment.

Count an identical repeat of an occurrence once. A different kind, catalyst or step list under the same occurrence ID invalidates the revision.

#table(columns: (1.5fr, 1fr, 1.45fr),
  hdr[Calendar entries][Cluster][Treatment], rule,
  [Headline and core CPI], [One CPI release], [Both figures arrive together. Count the release once.],
  [Federal Reserve rate decision and press conference], [One FOMC meeting], [The windows start at different times. Use the larger increase while both apply.],
  [OPEC production decision], [One OPEC meeting], [Add its increase to the FOMC increase.],
)

Each FOMC meeting has its own cluster. Price moves from distinct clusters can still be correlated.

== Scope of verification

The maker joins the published schedule with local limits (Definition 1 of _Risk Overlay Algebra_). In `RiskCalendar.EventAggregation`, `validate` checks occurrence records and returns a normalized `Input`. The model groups occurrences by catalyst, constructs the common breakpoints and proves correctness of the compressed schedule (E1), insertion and individual dominance (E2), and timed admission under each event (E3). `Risk.Operations` models the pending book, installation and recovery. These model results are independent of Rust extraction.

In the Aeneas bridge, `Calendar.publish_success` states that valid flat input with sufficient storage succeeds. `Calendar.publish_refines` recovers a validated revision from any success and identifies `output[..count]` with its compressed schedule. The `EndToEnd` theorems assume a represented book and a valid prior schedule if present. See `docs/verification-matrix.md` for individual assumptions. To rerun verification, follow the extraction and build steps under Local checks in `README.md`.

#pagebreak()
= Composition within and across clusters <composition>

#callout("Definition E1, event adjustment")[
  The trajectory $f_e : NN arrow.r D$ gives the adjustment for event $e$ at each millisecond $tau$. It changes value finitely often. An adjustment $a = (L, G, M, V, x)$ contains four caps and an increase $x = Delta d$ above the base floor $d_0$. Outside its risk window, the event contributes $z = (oo, oo, oo, oo, 0)$.
]

The caps limit position, total resting quote size, individual order size and quote validity. Each takes values in $NN_oo = NN union {oo}$. We measure distances in hundredths of a basis point and display examples in bp. For a fixed finite ceiling $U in NN$, the base $d_0 in [0,U]$ is finite and each increase $x$ lies in $D_U = {0, ..., U} union {oo}$, with $oo$ strictly greater than $U$; write $D = NN_oo^4 times D_U$. Write $a subset.eq.sq b$ when $b$ is at least as restrictive as $a$ in every field.

== Intra-cluster join

Let $E_k = {e in E : kappa(e) = k}$ be the entries for cluster $k in K = kappa(E)$. At each instant, take the minimum of each cap and the maximum increase in distance:

$ f_k(tau) = union.sq.big_(e in E_k) f_e(tau). $

The join obeys T1. Since $a union.sq a = a$, repeating an entry leaves the cluster's limits unchanged.

== Inter-cluster composition

#callout("Definition E2, calendar rule")[
  At each instant $tau$, take the minimum of each cap over $E$, with empty minimum $oo$. Write $x_e(tau)$ for the increase of occurrence $e$. Take the largest increase per catalyst and add the base once:
  $ m_k(tau) = max_(e in E_k) x_e(tau), quad d(tau) = min(U, d_0 + sum_(k in K) m_k(tau)). $
  The distance formula applies to finite inputs. If any $m_k(tau) = oo$, set $d(tau) = oo$ instead. Write $f_calendar = f_E$ for the resulting trajectory. With no occurrences, $f_E(tau) = (oo, oo, oo, oo, d_0)$.
]

The table compares operations on two cluster increases. Only capped addition is the calendar rule. The other operations and the multiplier example below are illustrations, not verified production policies. In the illustrations, round fractional floors up once to whole hundredths of a basis point.

#table(columns: (1.35fr, 1.35fr, 1.6fr),
  hdr[Rule][Excess $x diamond y$][Interpretation], rule,
  [Maximum], [$max(x,y)$], [The larger increase suffices.],
  [Addition], [$x+y$], [Both increases apply in full.],
  [Root-sum-of-squares (RSS)], [$sqrt(x^2+y^2)$], [Models uncorrelated shocks if increases scale with volatility.],
  [General $p$-norm], [$(x^p+y^p)^(1/p)$, $p >= 1$], [Addition at 1, RSS at 2, maximum in the limit.],
  [Capped addition], [$min(U,x+y)$], [Finite inputs lie in $[0,U]$. An infinite input gives $oo$.],
)

For comparison, multiplying finite factors $r_k >= 1$ would give $ceil(d_0 product_(k in K) r_k)$. An inactive cluster contributes a factor of 1.

#pagebreak()
= Slicing the schedule <slicing>

Store each occurrence as a non-empty finite list of pairs $(t_i,a_i)$ with $t_0 = 0$ and $t_i < t_(i+1)$ for successive entries. Adjustment $a_i$ applies from $t_i$ up to, but excluding, $t_(i+1)$. The final entry stays in force. An event that ends at 40 s therefore needs an entry at 40 s that restores $z$. Each step of a recovery ramp also counts as a change.

#callout("Definition E3, common slices")[
  Let $B_e$ be the set of step starts for occurrence $e$. Sort and deduplicate time zero and all step starts:
  $ B = {0} union union.big_(e in E) B_e. $
  At each breakpoint $b_i$ apply all simultaneous changes before computing $f_calendar(b_i)$. Use that overlay on $[b_i,b_(i+1))$ and the last overlay on $[b_n, oo)$. Keep time zero. Omit a later entry if all five output bounds equal the preceding ones. Denote the resulting schedule by $slice(E)$.
]

#callout("E1, correctness of slicing")[For every $tau in NN$, $slice(E)(tau) = f_calendar(tau)$, including after compression.]
#proof("E1")[Let $b_i$ be the last breakpoint at or before $tau$. No input changes on $(b_i,tau]$, so $f_e(tau) = f_e(b_i)$ for every event. Definition E2 gives the same overlay at both times. If two consecutive overlays agree in all five fields, omitting the second entry leaves the schedule unchanged.]

== FOMC and OPEC <worked>

The decision and press conference belong to one FOMC meeting. Add the larger of their two increases to the OPEC increase and the 5 bp base. All four caps stay fixed. The times below are in seconds.

// Each row gives (start time, excess in bp). The figure and the published list
// below use the same breakpoints, including simultaneous changes at 40 s.
#let decision = ((0, 0), (10, 10), (30, 5), (40, 0))
#let presser = ((0, 0), (20, 7), (40, 0))
#let opec = ((0, 0), (25, 5), (45, 0))
#let base = 5
#let cuts = (decision + presser + opec).map(p => p.first()).dedup().sorted()
#let value(s, t) = s.filter(p => p.first() <= t).last().last()
#let fomc = cuts.map(t => (t, calc.max(value(decision, t), value(presser, t))))
#let floors = cuts.map(t => (t, base + value(fomc, t) + value(opec, t)))
#let published = floors.enumerate().filter(((i, p)) => i == 0 or p.last() != floors.at(i - 1).last()).map(x => x.last())
#assert.eq(published, ((0, 5), (10, 15), (25, 20), (30, 17), (40, 10), (45, 5)))
#let timeline = {
  let rows = (("Decision", decision), ("Press conference", presser), ("FOMC (max)", fomc), ("OPEC", opec), ("Calendar floor", floors))
  let stop = 50
  let x(t) = t / stop * 100%
  let ticks = cuts + (stop,)
  let chart = block(width: 100%, height: 130pt, {
    for (i, row) in rows.enumerate() {
      let y = (i * 22 + 2) * 1pt
      for (a, b) in ticks.windows(2) {
        let n = value(row.last(), a)
        let (bg, fg) = if i == 4 { (teal, white) } else if n == 0 {
          (rgb("#e9eef1"), muted)
        } else if i == 2 { (rgb("#cfe4e9"), rgb("#17485a")) } else {
          (rgb("#f6e8d0"), rgb("#6b4514"))
        }
        place(top + left, dx: x(a), dy: y, rect(width: x(b - a), height: 20pt, fill: bg, stroke: 0.6pt + white))
        place(top + left, dx: x(a), dy: y, box(width: x(b - a), height: 20pt,
          align(center + horizon, text(size: 9pt, fill: fg, weight: "bold")[#n])))
      }
    }
    for t in ticks {
      place(top + left, dx: x(t) - 10pt, dy: 114pt, box(width: 20pt, align(center, text(size: 8pt, fill: muted)[#t])))
    }
  })
  block(width: 100%, fill: rgb("#f4f7f8"), radius: 3pt, inset: (x: 13pt, y: 8pt),
    grid(columns: (80pt, 1fr), column-gutter: 6pt,
      block(width: 100%, height: 130pt, { for (i, row) in rows.enumerate() {
        place(top + left, dy: (i * 22 + 8) * 1pt, text(size: 8.5pt, fill: ink, row.first()))
      } }), chart))
}
#figure(timeline, caption: [Increases above base (first four rows) and the resulting floor (bottom row), in bp. Both FOMC windows end at 40 s. The floor returns to 5 bp at 45 s and stays there.])

At 20 s the press conference adds no further restriction: its 7 bp increase is below the decision's 10 bp increase. At 25 s OPEC adds 5 bp, raising the floor to 20 bp. At 30 s the decision's increase falls to 5 bp. The press conference now sets the FOMC increase, so the floor falls to $5 + max(5,7) + 5 = 17$ bp.

The service can omit 20 s and publish these pairs of start times (s) and floors (bp):
#align(center, raw(published.map(p => "(" + str(p.first()) + ", " + str(p.last()) + ")").join(", ")))

#pagebreak()
= Laws of inter-cluster composition

For $a,b in NN$, $min(U, min(U,a) + b) = min(U, a+b)$ because adding a non-negative term cannot lower a sum that has reached $U$. On $D_U$, capped addition $x (plus.o)_U y = min(U, x+y)$ (with $oo$ absorbing) is associative, commutative and monotone, with identity $0$: $x (plus.o)_U 0 = x$ whenever $x in D_U$, so inactive clusters and empty tree leaves leave the sum unchanged. After grouping occurrences by catalyst, the service can add finite contributions in any order and saturate as it goes. An infinite contribution still gives $oo$, even after finite saturation.

#callout("E2, insertion and individual dominance")[
  Fix the asset, base $d_0$ and ceiling $U$.
  + _Insertion._ If $E subset.eq E'$ and every existing occurrence keeps its kind, catalyst and steps, then $f_E(tau) subset.eq.sq f_(E')(tau)$ at every instant $tau$.
  + _Individual dominance._ Let $solo_e = f_({e})$ be the trajectory for occurrence $e$ alone. For every $e in E$ and every $tau$, $solo_e(tau) subset.eq.sq f_E(tau)$.
]
#proof("E2")[Insertion can only lower cap minima or raise existing catalyst maxima. New catalysts contribute non-negative increases. Finite saturation preserves order, and an infinite maximum stays infinite. This proves insertion. Apply it to ${e} subset.eq E$ to obtain individual dominance.]

One active cluster with finite increase $x$ gives a floor of $min(U,d_0+x)$. Two distinct clusters each contributing $x$ give $min(U, d_0 + 2x)$, strictly exceeding the join floor $min(U, d_0 + max(x,x)) = min(U, d_0 + x)$ whenever $x > 0$ and $d_0 + x < U$. A quote at distance $U$ meets a floor of $U$; no finite quote distance meets $oo$.

#example("Grouping at 25 s")[
  In @worked the two FOMC entries contribute $max(10,7)$ bp. Adding OPEC gives $max(10,7)+5=15$ bp above base. Adding OPEC to the press conference before comparing it with the decision would give only $max(10,7+5)=12$ bp. The service needs to retain cluster identifiers until it has grouped all entries.
]

#example("Rounding RSS")[
  Suppose the increases are 1, 1 and 2 hundredths of a basis point. The exact sum of squares is 6. Rounding up once gives $ceil(sqrt(6)) = 3$. If we round each pair with $x diamond y = ceil(sqrt(x^2+y^2))$, the answer depends on which pair we take first:
  $ (1 diamond 1) diamond 2 = 2 diamond 2 = 3, quad 1 diamond (1 diamond 2) = 1 diamond 3 = 4. $
  To combine partial results, keep the sum of squares and take the square root once at publication.
]

== Comparison of distance rules

At 25 s FOMC alone requires 15 bp and OPEC alone requires 10 bp. These correspond to multipliers of 3 and 2 on the 5 bp base. Assume the quote meets all four caps.

#table(columns: (1fr, 1.4fr, auto, auto),
  hdr[Rule][Calculation][Floor][Quote at 17 bp], rule,
  [Maximum], [$5 + max(10,5)$], [15 bp], [Admit],
  [RSS], [$5 + sqrt(10^2+5^2)$], [16.19 bp], [Admit],
  [Capped addition], [$5 + 10 + 5$], [20 bp], [Refuse],
  [Product of factors], [$5 times 3 times 2$], [30 bp], [Refuse],
)

The library publisher `maker_risk_calendar::publish` in `risk-calendar/src/lib.rs` caps finite sums at `u64::MAX` hundredths of a basis point. This prevents an overflow from turning a large increase into a small one.

#pagebreak()
= Admission under the combined schedule <connection>

The maker receives a 20 bp floor at 25 s in @worked. It can enforce the limits of all three events without knowing their names or which ones share a cluster.

== Published limits

E1 lets the maker use the published segments in place of the full calculation at every millisecond. By E2, the resulting schedule is at least as restrictive as the schedule for any one event on the same base:

$ forall e in E, quad forall tau in NN, quad solo_e(tau) subset.eq.sq f_calendar(tau). $

For example, if one event limits orders to 10 lots and a second requires a minimum distance of 15 bp, the calendar must enforce both limits. It may require a smaller order or a wider quote.

== Timed admission

#callout("E3, admission under individual events")[
  For a commitment $c$ at handoff time $t$ in live state $s$, admission under the calendar implies admission under each event, provided the checks use the same look-ahead and settlement buffer:
  $ Adm_t(f_calendar,s,c) ==> forall e in E, quad Adm_t(solo_e,s,c). $
]
#proof("E3")[Fix an event $e$. E2 holds at every instant in the position window and in the commitment window. By Proposition 3 of _Risk Overlay Algebra_, a commitment that satisfies the tighter limits throughout both windows also satisfies the looser ones. In Lean, `admitted_solo` applies `admAt_antitone` to the grouped trajectories. `Input.published_admitted_solo` gives the result for the compressed schedule.]

#example("Three quotes at 25 s")[
  The individual floors are 15 bp for the decision, 12 bp for the press conference and 10 bp for OPEC. Addition gives a calendar floor of 20 bp. Assume the quote and settlement window ends before 30 s and all caps pass.

  #table(columns: (1fr, auto, auto, auto, auto),
    hdr[Distance][Decision][Conference][OPEC][Calendar], rule,
    [20 bp], [Pass], [Pass], [Pass], [Pass],
    [17 bp], [Pass], [Pass], [Pass], [Refuse],
    [13 bp], [Refuse], [Pass], [Pass], [Refuse],
  )
  The 17 bp quote passes every event separately but fails the calendar check. E3 therefore holds in only one direction for this policy.
]

If the service published 15 bp by mistake, it would still meet every individual floor. The kernel would admit the 17 bp quote. Only a check against the service's aggregation rule would catch the missing 5 bp.

#pagebreak()
= Applying the schedule in the kernel
#set par(spacing: 0.82em)

The example (`cargo run --locked --example event_risk`) calls `calendar::publish` with one cursor per input record, four tree slots per distinct occurrence and space for the compressed schedule. Insufficient capacity returns an error without changing the output. The published distance is the finished calendar floor. The maker takes the maximum of that floor and its local floors, without adding the base or catalyst increases again. If the calendar and volatility guard both require 15 bp, `Overlay::join` gives 15 bp. This is idempotence (T1.3).

In `src/lib.rs`, `Trajectory` holds the published segments. `Source` pairs them with the publication time, lease, forecast horizon and fallback. At issue time $t$, `Source::overlay_for` finds the tightest position band over $[t,t+Phi]$. For a quote valid for $v$ with settlement buffer $beta$, it checks the other limits over $[t,t+v+beta]$. With a constant volatility guard and base floor, the effective distance is

$ d_"eff" = max(d_0, d_"guard", max_(tau in [t,t+v+beta]) view(tau).d). $

Let $C$ be the calendar overlay for this quote and $o$ the combined local limits. Rust `fits` checks positive size and $Adm$ (`ValidAdm` in Lean) against `o.join(C)`. For a positive-size commitment, T2 requires both sets of limits:

$ Adm(o union.sq C,s,c) <=> Adm(o,s,c) and Adm(C,s,c). $

`local_join_overlay_for_fits` in `proof/Schedule.lean` uses Proposition 4 to relate the check against $C$ to the maker's view of the schedule. The fallback cannot relax the published limits (T5), so E3 in @connection applies. `EndToEnd.publish_install_handoff` states this implication after installing exactly the counted prefix, using the ledger just before each successful commitment handoff:

$ Adm(o union.sq C,s,c) ==> Adm_t(view,s,c) ==> Adm_t(f_calendar,s,c) ==> forall e in E, quad Adm_t(solo_e,s,c). $

== Quote expiry at a change in limits

#example("FOMC and OPEC at 23 s")[
  In @worked the calendar floor rises from 15 to 20 bp at 25 s. At 23 s the maker proposes a quote 18 bp from the reference price. The guard requires 17 bp and settlement can take a second.

  #table(columns: (auto, auto, 1fr, 1fr, auto),
    hdr[Validity][Window (s)][Calendar floor][With guard][Result], rule,
    [999 ms], [$[23,24.999]$], [15 bp], [17 bp], [Admit],
    [1 s], [$[23,25]$], [20 bp], [20 bp], [Refuse],
  )
  The one-second quote must satisfy the 20 bp floor because its settlement window includes 25 s. Both quotes use the same position look-ahead $Phi$. If handoff of the 999 ms quote slips by 1 ms, its window also reaches 25 s and the final check refuses it.
]

If the CPI window ends exactly when the OPEC window starts and each adds 5 bp to a 5 bp base, the floor stays at 10 bp. Taking each event's maximum over the window before adding would give 15 bp even though the events never overlap.

== Lease expiry and schedule revisions

For each source and asset, install a complete valid report atomically only at a strictly newer revision. Reject older reports and conflicting contents at the same revision. An identical replay leaves the publication time and lease unchanged. Renewal requires a newer revision.

Suppose the forecast horizon covers the instants checked. `Maker::install` rejects a report stamped 20 s at 19.999 s as a future publication. Installed at 20 s with a 30 s lease, it remains current through 50 s, even if replayed at 45 s. At 50.001 s the maker also applies the fallback. If the report allows 40 lots, a fallback of 60 leaves the band at 40. A fallback of 20 cuts it to 20.

Limits loosen only at a scheduled step or through a newer, looser report. A delayed recovery requires a revised schedule. An open-ended event stays tight until its source publishes recovery. E3 covers the installed revision. Coverage of a missed tightening requires T5′ in section 6.2 of _Risk Overlay Algebra_.

#pagebreak()
= Admission across revisions

== Handoff and lifetime

Serialize `Maker::handoff` and the actual send with other issues, fills, drops and report installations, including the compatibility check below. Use the live book, current source views and actual handoff time $t_c$. A successful `fits` reserves nothing. For a commitment, `admit` also checks the updated ledger for overflow and `Book::reserve` requires a free slot. A refusal leaves existing reservations unchanged. For example, if a close is pending when a quote attempt first detects the lease lapse at 50.001 s, `Maker::handoff` refuses the quote and enters `Mode::Restricted` even if the close fits the fallback. A confirmed drop alone does not reopen quoting; both compatibility checks below must pass again.

Issue, fill and drop sizes are positive. Zero caps are valid: $G = 0$ stops quotes and $M = 0$ also stops closes. Under a fresh ID per issue, keep the original risk terms, issue time, remaining size $r_c$ and absolute deadline $D_c = t_c + v_c + beta$, with $v_c = 0$ for a close. A2 includes transport and settlement from actual handoff. An entry may still be pending at $D_c$, never later. The caller must ensure this; the proofs do not cover network delivery.

General ledger projection and handoff use `BookProof.Represents` with a common buffer for all live entries. The separate deadline mismatch results cover suspension, not general mixed-buffer recovery.

#example("Transport delay")[
  A quote handed off at 10 s with 1 s validity and a 1 s buffer has deadline 12 s. If it arrives at 10.2 s and the venue starts validity on receipt, expiry is 11.2 s. Only 800 ms remain for settlement. Restarting the buffer at expiry would allow the quote to remain pending until 12.2 s, violating A2.
]

== Initial compatibility

T4 part 5 starts with no pending quotes. At installation or recheck time $u$, check the effective trajectory as viewed at $u$, including fallbacks, against the current book $P$. Each entry must satisfy $t_c <= u <= D_c$ with its original deadline. Use current remainders without replaying old fills or assuming future fills or drops. For each $tau >= u$, let $P_tau = {c in P : tau <= D_c}$ and let $Q_tau$ be its quotes. Normal operation requires both checks:

+ _Remaining commitment windows._ At every such $tau$ require
  $ sum_(c in Q_tau) r_c <= G(tau), quad forall c in P_tau, quad q_c <= M(tau), $
  $ forall c in Q_tau, quad v_c <= V(tau) and delta_c >= d(tau). $
  Gross uses current remainders. Clip, validity and distance use original terms. A pending close still checks clip through its deadline.
+ _Band._ For every $tau in [u,u+Phi]$ require $hi <= L(tau)$ and $-lo <= L(tau)$ using the whole book at $u$. A fill can leave inventory after its entry clears.

#example("Gross cap one millisecond ahead")[
  Two live, unfilled quotes of 4 lots each meet $G(u) = 8$. Both deadlines reach the next millisecond, one exactly at $u+1$. Both quotes could still be pending then, so $4+4 = 8 > G(u+1) = 5$. The revision is incompatible even though each quote fits alone.
]

Under A2 the first check alone extends T4 part 5 to this book. Old survivors' remainders can only decrease. With the report, other limits and mode fixed, new issues check current views at least as restrictive as the trajectory viewed at $u$. The latest surviving new quote counted every other surviving quote at issue, as in T4 part 5(b).

`EndToEnd.normal_trace_bounds` starts when installation or recheck yields `Normal`, even with a nonempty book. Each `Lifecycle.Trace` fixes the report, local limits and windows, though expiry can restrict the maker. Bounds use the view at $u$; the band guarantee ends at $u + Phi$.

== Restriction and recovery

If either check fails with A2 to A4 intact, install the limits and enter `Mode::Restricted` atomically. Retain all reservations and continue booking fills and confirmed drops. Permit cancellation requests. Issue only reducing closes (sell $q <= lo$ or buy $q <= -hi$) that pass timed admission against the latest effective limits and live state at handoff. Resume normal operation only after both checks pass again. A revision cannot make earlier issues compliant retroactively.

Apply each confirmed fill or drop once to its own ID, within the remaining size. An uncertain send, cancellation request or local timeout does not establish a drop. Retain the reservation until fills are accounted for and the released remainder cannot fill. If the lifetime, state or clock guarantee fails (A2, A3 or A4), call `Maker::suspend`. `Mode::Suspended` blocks all issues, including reducing closes. Reconcile the book and restore the guarantees before calling `resume_after_reconciliation`, which rechecks compatibility.
