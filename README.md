# risk-calendar

Event risk calendar publisher for the maker risk kernel.

This repository holds the occurrence calendar service: it publishes overlays
from event announcements (FOMC, earnings, etc.) and produces the compressed
schedule the kernel consumes. It depends on the [`maker-risk`](https://github.com/Silhouette-Experimental/risk-kernel) kernel for the
overlay algebra, but is otherwise self-contained: its own model, Aeneas proofs,
Rust implementation, tests, documentation and example.

## Layout

| Folder | Contents |
| --- | --- |
| `core/` | The `risk-calendar-core` Rust crate: publisher, heap, and `BoundCombine` |
| `core/model/lean/` | Standalone Lean model (`RiskCalendar`) |
| `core/proof/` | Aeneas proofs that the Rust matches the model |
| `core/scripts/` | `extract.sh`, which translates the Rust to Lean |
| `core/examples/event_risk/` | End-to-end example through publisher and kernel checks |
| `core/tests/` | Rust integration and property tests |
| `docs/` | `event-risk-trajectories.typ` and related notes |

## Local checks

| Check | Command |
| --- | --- |
| Rust suite | `cargo test --locked` |
| Clippy | `cargo clippy --locked --all-targets -- -D warnings` |
| Format | `cargo fmt --check` |
| Event risk example | `cargo run --locked --example event_risk` |
| Calendar model | `cd core/model/lean && lake build --wfail` |
| Calendar proofs | `cd core/proof && lake exe cache get && lake build --wfail` |

To regenerate the Lean translation, set `AENEAS_DIR` to an unpacked Aeneas
release and run `core/scripts/extract.sh`.
