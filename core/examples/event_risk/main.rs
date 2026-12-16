//! Run `cargo run --example event_risk` from the repository root.
//!
//! One market maker checks quotes for a single asset. We compress the event
//! windows into seconds and measure all times from the start of the example.
//!
//! `event_service.rs` builds the schedule that `wire.rs` passes to the maker.
//! To see why a quote passes or fails, start with `MakerEnvelope::propose` in
//! `maker.rs`. It calls the risk kernel (`maker_risk`) in `src/lib.rs`.

mod event_service;
mod maker;
mod wire;

use event_service::{EventAdjustment, EventKind, ScheduledEvent, publish};
use maker::{EnvelopeConfig, MakerEnvelope};
use maker_risk::{
    Action, Bound, CentiBp, Kind, Ledger, Lots, MakerSide, Millis, Overlay, Pending, Refusal, Step,
    Windows,
};

fn main() {
    // 1. The maker normally quotes at least 5 basis points (bp) from the reference
    // price. `CentiBp` counts hundredths of a bp, so 5 bp is `CentiBp(500)`.
    // Even if every pending buy fills, we can be at most 100 lots long. The same
    // limit applies on the short side. Each order is capped at 20 lots, with no
    // separate cap on the combined size of resting quotes.
    let base_floor = CentiBp(500);
    let max_validity = Millis(2_000);
    let base = Overlay {
        band: Bound::Finite(Lots(100)),
        gross: Bound::Unbounded,
        clip: Bound::Finite(Lots(20)),
        validity: Bound::Finite(max_validity),
        distance: Bound::Finite(base_floor),
    };

    // A counterparty can accept a quote just before it expires. We allow one
    // second for that trade to settle and assume we can close the resulting
    // position in another second. That gives us a four-second look-ahead for
    // the band, even on a one-second quote. The other limits only need to cover
    // the quote's own lifetime plus settlement.
    let settlement = Millis(1_000);
    let flatten = Millis(1_000);
    let cfg = EnvelopeConfig {
        windows: Windows {
            ahead: Millis(max_validity.0 + settlement.0 + flatten.0),
            buf: settlement,
        },
        lease: Millis(30_000),
        horizon: Millis(300_000),
        stale: Overlay::TOP,
    };

    // We start long 10 lots with no outstanding orders. The two `Pending` values
    // track quotes and closes separately. Both affect the position if filled,
    // but only quotes count towards the gross cap.
    let initial_ledger =
        Ledger::new(10, Pending::default(), Pending::default()).expect("valid initial ledger");
    let mut maker = MakerEnvelope::new(cfg, base, initial_ledger);

    // 2. Each profile specifies a position band, gross cap, clip cap and maximum
    // quote lifetime. The last argument is the extra distance from the reference
    // price. `caution` adds 5 bp. `reduce` adds 10 bp and cuts the band to 25 lots.
    // A 25-lot band still allows some buys from our starting position of 10.
    let caution = EventAdjustment::new(
        Bound::Finite(Lots(50)),
        Bound::Unbounded,
        Bound::Finite(Lots(10)),
        Bound::Finite(Millis(1_500)),
        Bound::Finite(CentiBp(500)),
    );
    let reduce = EventAdjustment::new(
        Bound::Finite(Lots(25)),
        Bound::Unbounded,
        Bound::Finite(Lots(10)),
        Bound::Finite(Millis(1_000)),
        Bound::Finite(CentiBp(1_000)),
    );
    // During the halt, a zero gross cap rules out quotes. A zero band still lets us
    // sell down to flat. Setting the clip cap to zero would block those sales too.
    let halt_reduce_only = EventAdjustment::new(
        Bound::Finite(Lots(0)),
        Bound::Finite(Lots(0)),
        Bound::Finite(Lots(10)),
        Bound::Finite(Millis(0)),
        Bound::Unbounded,
    );

    let events = vec![
        ScheduledEvent {
            kind: EventKind::UsFomcDecision,
            start: Millis(2_000),
            end: Millis(8_000),
            adjustment: reduce,
        },
        ScheduledEvent {
            kind: EventKind::UsFomcPresser,
            start: Millis(4_000),
            end: Millis(8_000),
            adjustment: caution,
        },
        // NVIDIA publishes its earnings at 8.5 s and discusses them on a call
        // at 9 s. The two windows overlap for half a second. Both refer to the
        // same set of results, so the extra 5 bp applies only once.
        ScheduledEvent {
            kind: EventKind::EquityEarningsRelease("NVDA"),
            start: Millis(8_500),
            end: Millis(9_500),
            adjustment: caution,
        },
        ScheduledEvent {
            kind: EventKind::EquityEarningsCall("NVDA"),
            start: Millis(9_000),
            end: Millis(9_500),
            adjustment: caution,
        },
        ScheduledEvent {
            kind: EventKind::UsCpi,
            start: Millis(10_000),
            end: Millis(30_000),
            adjustment: caution,
        },
        ScheduledEvent {
            kind: EventKind::OpecPlusDecision,
            start: Millis(20_000),
            end: Millis(35_000),
            adjustment: caution,
        },
        ScheduledEvent {
            kind: EventKind::OpecPlusDecision,
            start: Millis(40_000),
            end: Millis(45_000),
            adjustment: halt_reduce_only,
        },
    ];

    // 3. `publish` resolves all overlaps before the maker sees the schedule.
    // The packet goes straight to `on_event_packet` in this example.
    assert!(maker.on_event_packet(publish(Millis(0), base_floor, &events)));

    // 4. At 5 s the FOMC decision and press conference share a group, so the
    // floor is 5 + max(10, 5) = 15 bp. The quote and settlement window ends at
    // 7 s. The band check reaches 9 s and also sees NVIDIA's 50-lot band. The
    // tighter FOMC band of 25 allows the buy: a full fill takes us from 10 to 15.
    let fomc_quote = Action::Quote {
        side: MakerSide::Buy,
        size: Lots(5),
        validity: Millis(1_000),
        distance: CentiBp(1_500),
    };
    let adm = maker
        .propose(Millis(5_000), fomc_quote, Millis(5_200))
        .expect("linked FOMC phases fold by max to 15 bp");
    // `Admitted` carries the original action. The five lots are now reserved,
    // but the position is still 10. Suppose the quote expires unfilled. The venue's
    // `Drop` releases the reservation so the next check won't count it again.
    assert_eq!(adm.action(), &fomc_quote);
    maker
        .apply_step(Step::Drop {
            side: MakerSide::Buy,
            kind: Kind::Quote,
            size: Lots(5),
        })
        .expect("drop pending quote");

    // 5. At 20 s the service republishes the same schedule. The new publication
    // time renews the 30-second lease through 50 s, inclusive.
    assert!(maker.on_event_packet(publish(Millis(20_000), base_floor, &events)));

    // At 22 s CPI and OPEC each add 5 bp to the 5 bp base. The volatility guard
    // asks for a minimum distance of 12 bp. A quote at 13 bp satisfies the guard
    // but falls short of the calendar's 15 bp. A refusal reserves no lots.
    maker.set_vol_guard(Overlay {
        distance: Bound::Finite(CentiBp(1_200)),
        ..Overlay::FREE
    });
    let quote_13bp = Action::Quote {
        side: MakerSide::Buy,
        size: Lots(5),
        validity: Millis(1_000),
        distance: CentiBp(1_300),
    };
    assert_eq!(
        maker
            .propose(Millis(22_000), quote_13bp, Millis(22_200))
            .unwrap_err(),
        Refusal::Distance
    );

    // Raise the guard's floor to 25 bp and leave the calendar at 15 bp.
    // A distance of 15 bp now fails. Any distance of at least 25 bp passes
    // the price check.
    maker.set_vol_guard(Overlay {
        distance: Bound::Finite(CentiBp(2_500)),
        ..Overlay::FREE
    });
    let quote_15bp = Action::Quote {
        side: MakerSide::Buy,
        size: Lots(5),
        validity: Millis(1_000),
        distance: CentiBp(1_500),
    };
    assert_eq!(
        maker
            .propose(Millis(22_000), quote_15bp, Millis(22_200))
            .unwrap_err(),
        Refusal::Distance
    );
    let quote_25bp = Action::Quote {
        side: MakerSide::Buy,
        size: Lots(5),
        validity: Millis(1_000),
        distance: CentiBp(2_500),
    };
    assert!(
        maker
            .propose(Millis(22_000), quote_25bp, Millis(22_200))
            .is_ok()
    );
    maker
        .apply_step(Step::Drop {
            side: MakerSide::Buy,
            kind: Kind::Quote,
            size: Lots(5),
        })
        .expect("drop pending quote");

    // An operator limits each order to three lots. Retry the same five-lot quote:
    // its price still passes, but the maker now refuses it on size.
    maker.set_override(Overlay {
        clip: Bound::Finite(Lots(3)),
        ..Overlay::FREE
    });
    assert_eq!(
        maker
            .propose(Millis(22_000), quote_25bp, Millis(22_200))
            .unwrap_err(),
        Refusal::Clip
    );
    // FREE contributes no restrictions. Clearing these two sources leaves the
    // base limits and the calendar in force.
    maker.set_override(Overlay::FREE);
    maker.set_vol_guard(Overlay::FREE);

    // 6. At 37 s the quote's settlement window ends at 39 s. If the buy fills,
    // we could still hold 11 lots when the halt starts at 40 s. The shared band
    // window reaches 41 s, so the zero band already rules out the buy.
    let short_lived_buy = Action::Quote {
        side: MakerSide::Buy,
        size: Lots(1),
        validity: Millis(1_000),
        distance: CentiBp(2_000),
    };
    assert_eq!(
        maker
            .propose(Millis(37_000), short_lived_buy, Millis(37_200))
            .unwrap_err(),
        Refusal::Band
    );
    // We still hold the original 10 lots. Selling all 10 can take us to zero
    // without going short. `admit` reserves the sale, and `Fill` records the
    // change in position once the venue confirms it.
    let reducing_close = Action::Close {
        side: MakerSide::Sell,
        size: Lots(10),
    };
    assert!(
        maker
            .propose(Millis(37_000), reducing_close, Millis(37_200))
            .is_ok()
    );
    maker
        .apply_step(Step::Fill {
            side: MakerSide::Sell,
            kind: Kind::Close,
            size: Lots(10),
        })
        .expect("fill reducing close to flat");
    assert_eq!(maker.ledger().position(), 0);

    // 7. The halt ended at 45 s. This quote would pass the published schedule,
    // but at 50,001 ms the lease is one millisecond past expiry. The maker uses
    // its fallback, TOP, which blocks even a one-lot quote.
    let post_lease_quote = Action::Quote {
        side: MakerSide::Buy,
        size: Lots(1),
        validity: Millis(1_000),
        distance: CentiBp(1_000),
    };
    assert!(
        maker
            .propose(Millis(50_001), post_lease_quote, Millis(50_200))
            .is_err()
    );

    println!("Event risk checks passed");
}
