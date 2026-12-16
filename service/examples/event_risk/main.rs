//! Run `cargo run --example event_risk` from the repository root.
//! Times are milliseconds from the start of the example. `CentiBp(500)` is 5 bp.

use maker_risk::Bound::{Finite, Unbounded};
use maker_risk::MakerSide::{Buy, Sell};
use maker_risk::book::{AdmitError, Book};
use maker_risk::{Action, CentiBp, Kind, Lots, Millis, Overlay, Refusal, Segment, Step, Windows};
use risk_calendar_core::{
    self, AdjustmentStep, CatalystId, Cursor, KindId, Occurrence, OccurrenceId,
};
use risk_calendar_service::handoff::{Decision, Maker, Report};
use std::num::NonZeroUsize;

const BASE: CentiBp = CentiBp(500);
const EMPTY: Segment = Segment {
    from: Millis(0),
    overlay: Overlay::FREE,
};

const fn occurrence(id: u64, kind: u64, catalyst: u64, step_count: usize) -> Occurrence {
    Occurrence {
        id: OccurrenceId(id),
        kind: KindId(kind),
        catalyst: CatalystId(catalyst),
        step_count: NonZeroUsize::new(step_count).unwrap(),
    }
}

const fn clear(ms: u64) -> AdjustmentStep {
    AdjustmentStep {
        from: Millis(ms),
        band: Unbounded,
        gross: Unbounded,
        clip: Unbounded,
        validity: Unbounded,
        excess_dist: Finite(CentiBp(0)),
    }
}

const fn caution(ms: u64) -> AdjustmentStep {
    AdjustmentStep {
        band: Finite(Lots(50)),
        clip: Finite(Lots(10)),
        validity: Finite(Millis(1_500)),
        excess_dist: Finite(CentiBp(500)),
        ..clear(ms)
    }
}

// Each occurrence consumes its own steps, starting at time zero. The decision
// and press conference share catalyst 10; both NVIDIA events share catalyst 20.
const OCCURRENCES: &[Occurrence] = &[
    occurrence(101, 1, 10, 3), // FOMC decision
    occurrence(102, 2, 10, 3), // FOMC press conference
    occurrence(103, 3, 20, 3), // NVIDIA earnings release
    occurrence(104, 4, 20, 3), // NVIDIA earnings call
    occurrence(105, 5, 30, 3), // CPI
    occurrence(106, 6, 40, 5), // OPEC+ decision and later halt
];
const STEPS: &[AdjustmentStep] = &[
    clear(0),
    AdjustmentStep {
        band: Finite(Lots(25)),
        validity: Finite(Millis(1_000)),
        excess_dist: Finite(CentiBp(1_000)),
        ..caution(2_000)
    },
    clear(8_000),
    clear(0),
    caution(4_000),
    clear(8_000),
    clear(0),
    caution(8_500),
    clear(9_500),
    clear(0),
    caution(9_000),
    clear(9_500),
    clear(0),
    caution(10_000),
    clear(30_000),
    clear(0),
    caution(20_000),
    clear(35_000),
    AdjustmentStep {
        band: Finite(Lots(0)),
        gross: Finite(Lots(0)),
        validity: Finite(Millis(0)),
        excess_dist: Unbounded,
        ..caution(40_000)
    },
    clear(45_000),
];

fn quote(distance: u64) -> Action {
    Action::Quote {
        side: Buy,
        size: Lots(5),
        validity: Millis(1_000),
        distance: CentiBp(distance),
    }
}

fn main() {
    let mut segments = [EMPTY; STEPS.len()];
    let count = risk_calendar_core::publish(
        BASE,
        OCCURRENCES,
        STEPS,
        &mut [Cursor::default(); OCCURRENCES.len()],
        &mut [Overlay::FREE; 4 * OCCURRENCES.len()],
        &mut segments,
    )
    .expect("valid calendar");
    let first = Report {
        revision: 1,
        segments: &segments[..count],
        published_at: Millis(0),
        lease: Millis(30_000),
        horizon: Millis(300_000),
        stale: Overlay::TOP,
    };

    // The local volatility guard requires 12 bp. The band window covers two
    // seconds of quote validity, one for settlement and one to flatten.
    let local = Overlay {
        band: Finite(Lots(100)),
        clip: Finite(Lots(20)),
        validity: Finite(Millis(2_000)),
        distance: Finite(CentiBp(1_200)),
        ..Overlay::FREE
    };
    let windows = Windows {
        ahead: Millis(4_000),
        buf: Millis(1_000),
    };
    let mut maker = Maker::new(Book::<1>::new(10), windows, local);
    assert_eq!(maker.install(Millis(0), first), Decision::Installed);

    // At 5 s the FOMC floor is 5 + max(10, 5) = 15 bp. Handoff reserves
    // five lots until the venue confirms the quote was dropped unfilled.
    let drop_quote = Step::Drop {
        side: Buy,
        kind: Kind::Quote,
        size: Lots(5),
    };
    let id = maker.handoff(Millis(5_000), quote(1_500)).unwrap().unwrap();
    assert_eq!(maker.book().ledger().live(), 5);
    maker.confirm(id, drop_quote).unwrap();

    // A newer revision of the same schedule renews the lease through 50 s.
    let renewal = Report {
        revision: 2,
        published_at: Millis(20_000),
        ..first
    };
    assert_eq!(maker.install(Millis(20_000), renewal), Decision::Installed);

    // CPI and OPEC have distinct catalysts. A 13 bp quote passes the local
    // guard but falls short of the calendar's 5 + 5 + 5 = 15 bp.
    let now = Millis(22_000);
    assert_eq!(
        maker.handoff(now, quote(1_300)),
        Err(AdmitError::Refused(Refusal::Distance))
    );
    assert_eq!(maker.book().ledger().live(), 0);
    let id = maker.handoff(now, quote(1_500)).unwrap().unwrap();
    maker.confirm(id, drop_quote).unwrap();

    // At 37 s settlement ends at 39 s, but the band window reaches the halt
    // at 40 s. The zero band prevents a buy and permits selling down to flat.
    let now = Millis(37_000);
    assert_eq!(
        maker.handoff(now, quote(1_500)),
        Err(AdmitError::Refused(Refusal::Band))
    );
    let close = Action::Close {
        side: Sell,
        size: Lots(10),
    };
    let id = maker.handoff(now, close).unwrap().unwrap();
    maker
        .confirm(
            id,
            Step::Fill {
                side: Sell,
                kind: Kind::Close,
                size: Lots(10),
            },
        )
        .unwrap();
    assert_eq!(maker.book().ledger().position(), 0);

    // The renewed lease includes 50 s. One millisecond later TOP applies.
    let id = maker
        .handoff(Millis(50_000), quote(1_500))
        .unwrap()
        .unwrap();
    maker.confirm(id, drop_quote).unwrap();
    assert_eq!(
        maker.handoff(Millis(50_001), quote(1_500)),
        Err(AdmitError::Refused(Refusal::Band))
    );

    println!("Event risk checks passed");
}

#[test]
fn example_runs() {
    main();
}

#[test]
fn excess_laws() {
    use maker_risk::Bound;

    // With a zero base, two distinct catalysts expose the publisher's sum.
    fn published_sum(a: Bound<CentiBp>, b: Bound<CentiBp>) -> Bound<CentiBp> {
        let steps = [a, b].map(|excess_dist| AdjustmentStep {
            excess_dist,
            ..clear(0)
        });
        let mut output = [EMPTY];
        let count = risk_calendar_core::publish(
            CentiBp(0),
            &[occurrence(1, 1, 1, 1), occurrence(2, 2, 2, 1)],
            &steps,
            &mut [Cursor::default(); 2],
            &mut [Overlay::FREE; 8],
            &mut output,
        )
        .unwrap();
        assert_eq!(count, 1);
        output[0].overlay.distance
    }

    let zero = Finite(CentiBp(0));
    let values = [
        zero,
        Finite(CentiBp(1)),
        Finite(CentiBp(500)),
        Finite(CentiBp(u64::MAX - 1)),
        Finite(CentiBp(u64::MAX)),
        Unbounded,
    ];
    for a in values {
        assert_eq!(published_sum(a, zero), a);
        assert_eq!(published_sum(a, Unbounded), Unbounded);
        for b in values {
            let sum = published_sum(a, b);
            assert_eq!(sum, published_sum(b, a));
            assert!(sum >= a.max(b));
            if zero < a && zero < b && a.max(b) < Finite(CentiBp(u64::MAX)) {
                assert!(sum > a.max(b));
            }
            for c in values {
                assert_eq!(published_sum(sum, c), published_sum(a, published_sum(b, c)));
                if b <= c {
                    assert!(sum <= published_sum(a, c));
                }
            }
        }
    }
}
