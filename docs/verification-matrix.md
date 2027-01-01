# Verification Matrix

Traceability from `docs/event-risk-trajectories.typ` to the Lean specification (`model/lean`), extracted Rust (`RiskKernel.{Types,Funs}` via `scripts/extract.sh`), Aeneas refinement proofs (`proof/`), and CI gates (`.github/workflows/ci.yml`).

All 15 public acceptance anchors in `proof/Axioms.lean` depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 1. Calendar Model and Publisher Refinement

| Property | Rust (`src/`) | Lean Model (`RiskCalendar.Events`) | Refinement (`proof/`) | Scope & Representation Conditions |
| --- | --- | --- | --- | --- |
| Adjustment excess algebra on $D_U$ (assoc, comm, mono, zero identity, $\infty$ absorption) | `add_excess` | `add_assoc`, `add_comm`, `add_zero`, `add_mono`, `stack_assoc`, `stack_comm`, `stack_free`, `stack_closed` | `CalendarTree.add_excess_spec` | Finite ceiling $U = 2^{64} - 1$; zero identity requires `representable U a`. |
| Intra-cluster join & inter-cluster sum | `update_tree` | `Input.aggregate_eq` (Definition E2), `finite_total`, `Input.publish_infinite` | `CalendarTree.update_tree_spec`, `CalendarSweep.apply_at_spec` | Distinct catalysts sum with saturation at `u64::MAX`; same catalyst takes `Overlay::join`. |
| Input validation, conflict rejection, replay deduplication & permutation invariance | `validate`, `deduplicate`, `assign_leaves` | `validate`, `validate_conflict`, `Input.publish_congr` | `CalendarInput.validate_spec`, `CalendarInput.deduplicate_spec`, `CalendarInput.assign_leaves_spec` | Nonempty step list starting at `Millis(0)` with strictly increasing `from`; `steps.len()` equals sum of `step_count`. |
| Common breakpoint slicing & adjacent compression (E1) | `publish_pass`, `publish`, `publish_schedule` | `slicing`, `eval_compress`, `compress_irredundant`, `Input.publish_correct`, `Input.publish_irredundant` | `Calendar.publish_success`, `Calendar.publish_refines`, `Calendar.publish_schedule_spec` | Output prefix `output[..count]` satisfies `Schedule.ValidSegs` (`Trajectory::new` succeeds) and leaves `output[count..]` untouched. `publish_schedule` returns exactly that prefix. |
| Exact error conditions & atomic output preservation | `publish` | — | `Calendar.publish_error` | On `InvalidSteps`, `ConflictingOccurrence`, `CursorCapacity`, `TreeCapacity`, or `OutputCapacity`, `output` equals its initial slice. |
| Insertion monotonicity & individual event dominance (E2) | `publish` | `Input.aggregate_mono`, `Input.publish_mono`, `Input.publish_insert`, `Input.publish_dominates` | `Calendar.publish_refines` + `Input.publish_dominates` | Existing occurrence IDs retain their kind, catalyst, and step list. |
| One-way timed admission under each event (E3) & converse counterexample | `publish` + `risk_kernel::fits` | `Input.published_admitted_solo`, `converse_fails` | `EndToEnd.publish_install_handoff` | Shared band look-ahead $\Phi$ and settlement buffer $\beta$. |

## 2. Report Installation, Handoff, and Lifecycle (`handoff` feature)

| Property | Rust (`src/handoff.rs`) | Lean Model (`RiskCalendar.Handoff`) | Refinement (`proof/`) | External Operational Assumptions |
| --- | --- | --- | --- | --- |
| Semantic report comparison across redundant segments | `same_report`, `next_change` | `Report` (kernel `Source` extensionality) | `ReportProof.same_report_spec`, `ReportProof.same_report_iff` | Valid segment grids (`Schedule.ValidSegs`). |
| Pending-book compatibility over remaining deadlines and band look-ahead | `survivors_fit`, `latest_deadline`, `compatibility` | `Compatible` (kernel `Risk.Operations`) | `Compatibility.compatibility_spec`, `Compatibility.compatibility_overdue` | `BookProof.Represents`; the book fixes one buffer $\beta$ for all entries; overdue reservation forces `Mode::Suspended`. |
| Atomic revision installation, replay, stale & conflict handling | `Maker::install`, `Maker::recheck`, `Maker::set_local` | `install`, `recheck`, `recheck_normal_iff` | `InstallProof.install_spec`, `InstallProof.recheck_spec`, `InstallProof.set_local_spec`, `EndToEnd.install_fresh`, `EndToEnd.publish_install_exists` | Revision numbers do not wrap `u64`; caller supplies truthful `now`. |
| Serialized handoff, lease-lapse restriction & reducing-close admission | `Maker::handoff`, `Maker::confirm` | `prepare`, `Permitted`, `Step` | `HandoffProof.handoff_spec`, `HandoffProof.handoff_only_reducing`, `HandoffProof.Attempt.expired`, `HandoffProof.handoff_blocked`, `HandoffProof.handoff_success`, `HandoffProof.confirm_iff`, `EndToEnd.fresh_maker`, `EndToEnd.publish_install_handoff` | Caller serializes `handoff`/send/confirm/install and enforces A2–A5 (network delivery and venue expiry are external). |
| Interval trace guarantees from `Mode::Normal` | `Maker` operations | `Permitted.start`, `run_projects`, `remaining_run` | `Lifecycle.trace_projects`, `EndToEnd.normal_trace_bounds` | Fixed report, local limits, and windows across the trace interval; band guarantee holds through $u + \Phi$. |

## 3. CI Gates

| Gate | Command |
| --- | --- |
| Kernel & toolchain pin consistency | `scripts/check-pins.sh` |
| Rust format, lints, unit/integration suites & canonical example | `cargo fmt --check`, `cargo clippy --locked --all-targets --all-features -- -D warnings`, `cargo test --locked --all-targets --all-features`, `cargo run --locked --features handoff --example event_risk` |
| Lean model (calendar and handoff) | `cd model/lean && lake build --wfail` |
| Clean Aeneas translation & full refinement + axiom audit | `scripts/extract.sh && cd proof && lake build --wfail` |
