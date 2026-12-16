# risk-calendar

Event risk calendar publisher for the maker risk kernel.

This repository holds the event risk calendar service: it publishes overlays
from event announcements (FOMC, earnings, etc.), installs published reports
through serialized handoff, and settles quotes against them. It depends on the
[`maker-risk`](https://github.com/Silhouette-Experimental/risk-kernel) kernel for
the overlay algebra and reservation book, but is otherwise self-contained: its
own models, Aeneas proofs, Rust implementation, tests, documentation and
example.

## Layout

| Folder | Contents |
| --- | --- |
| `core/` | The `risk-calendar-core` Rust crate: publisher, heap, and `BoundCombine` |
| `core/model/lean/` | Standalone Lean model (`RiskCalendar`) |
| `core/proof/` | Aeneas proofs that the core Rust matches the model |
| `core/scripts/` | `extract.sh`, which translates the core Rust to Lean |
| `core/tests/` | Rust integration and property tests for the publisher |
| `service/` | The `risk-calendar-service` Rust crate: report installation, handoff and lifecycle |
| `service/proof/` | Aeneas proofs that the service Rust matches `Risk.Operations` |
| `service/scripts/` | `extract.sh`, which translates the service Rust to Lean |
| `service/examples/event_risk/` | End-to-end example through publisher, handoff and kernel checks |
| `service/tests/` | Rust tests for handoff, lifecycle and transport |
| `docs/` | `event-risk-trajectories.typ` and related notes |

## Local checks

| Check | Command |
| --- | --- |
| Rust suite | `cargo test --locked` |
| Clippy | `cargo clippy --locked --all-targets -- -D warnings` |
| Format | `cargo fmt --check` |
| Event risk example | `cargo run -p risk-calendar-service --locked --example event_risk` |
| Calendar model | `cd core/model/lean && lake build --wfail` |
| Calendar proofs | `cd core/proof && lake exe cache get && lake build --wfail` |
| Service proofs | `cd service/proof && lake exe cache get && lake build --wfail` |

To regenerate the Lean translation, set `AENEAS_DIR` to an unpacked Aeneas
release and run `core/scripts/extract.sh` and `service/scripts/extract.sh`.
