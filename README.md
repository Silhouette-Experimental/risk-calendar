# risk-calendar

`risk-calendar` compiles one asset's scheduled event occurrences into a compressed [`maker-risk`](https://github.com/Silhouette-Experimental/risk-kernel) trajectory.

At each instant, the publisher takes the minimum of the four caps across active occurrences, the largest distance increase within each catalyst cluster, and the capped sum (`add_excess`, saturating at `u64::MAX` centi-bp with `Unbounded` absorbing) across distinct clusters above the common base floor. Caller-supplied scratch slices bound memory in `O(m)` without heap allocation, and `output` is untouched on error.

The optional `handoff` feature exposes `risk_calendar::handoff`—a generic report-installation, compatibility-scan, and serialized-handoff adapter over `maker_risk::Book` (isolated behind a feature flag pending upstream migration to `risk-kernel`).

## Layout

| Path | Contents |
| --- | --- |
| `src/lib.rs`, `src/heap.rs` | Verified calendar publisher (`publish`, `add_excess`) and indexed min-heap |
| `src/handoff.rs` | Optional `handoff` feature: `Maker`, `Report`, compatibility scan, and settlement |
| `examples/event_risk.rs` | Canonical end-to-end example through `publish`, `Maker::install`, and `Maker::handoff` |
| `tests/` | Publisher oracle/boundary suite (`event_calendar`, `excess`) and handoff suites |
| `docs/event-risk-trajectories.typ` | Normative mathematical specification (Definitions E1–E3) |
| `docs/verification-matrix.md` | Theorem-to-Rust-to-CI traceability and external assumptions |
| `model/lean/` | Standalone Lean 4 specification (`RiskCalendar.Events`) |
| `proof/` | Aeneas Rust-to-Lean refinement proofs and `Axioms.lean` transitive gate |
| `scripts/` | `extract.sh` (Charon + Aeneas translation) and `check-pins.sh` |

## Local checks

| Check | Command |
| --- | --- |
| Kernel & toolchain pins | `scripts/check-pins.sh` |
| Format | `cargo fmt --check` |
| Clippy | `cargo clippy --locked --all-targets --all-features -- -D warnings` |
| Rust tests | `cargo test --locked --all-targets --all-features` |
| Example | `cargo run --locked --features handoff --example event_risk` |
| Typst note | `typst compile docs/event-risk-trajectories.typ output/event-risk-trajectories.pdf` |
| Lean model | `cd model/lean && lake build --wfail` |
| Aeneas refinement & axiom audit | `AENEAS_DIR=/path/to/aeneas scripts/extract.sh && cd proof && lake exe cache get && lake build --wfail` |
