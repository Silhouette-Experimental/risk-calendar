//! Algebraic laws for `add_excess` and two-catalyst `publish` on `D_U = {0..=u64::MAX} ∪ {∞}`.

use std::num::NonZeroUsize;

use maker_risk::{Bound, CentiBp, Millis, Overlay, Segment};
use risk_calendar_core::{
    AdjustmentStep, CatalystId, Cursor, KindId, Occurrence, OccurrenceId, add_excess, publish,
};

const ZERO: Bound<CentiBp> = Bound::Finite(CentiBp(0));
const VALUES: [Bound<CentiBp>; 7] = [
    ZERO,
    Bound::Finite(CentiBp(1)),
    Bound::Finite(CentiBp(2)),
    Bound::Finite(CentiBp(500)),
    Bound::Finite(CentiBp(u64::MAX - 1)),
    Bound::Finite(CentiBp(u64::MAX)),
    Bound::Unbounded,
];

fn published_sum(a: Bound<CentiBp>, b: Bound<CentiBp>) -> Bound<CentiBp> {
    let steps = [a, b].map(|excess_dist| AdjustmentStep {
        from: Millis(0),
        band: Bound::Unbounded,
        gross: Bound::Unbounded,
        clip: Bound::Unbounded,
        validity: Bound::Unbounded,
        excess_dist,
    });
    let one = NonZeroUsize::new(1).unwrap();
    let occurrences = [
        Occurrence {
            id: OccurrenceId(1),
            kind: KindId(1),
            catalyst: CatalystId(1),
            step_count: one,
        },
        Occurrence {
            id: OccurrenceId(2),
            kind: KindId(2),
            catalyst: CatalystId(2),
            step_count: one,
        },
    ];
    let mut output = [Segment {
        from: Millis(0),
        overlay: Overlay::FREE,
    }];
    let count = publish(
        CentiBp(0),
        &occurrences,
        &steps,
        &mut [Cursor::default(); 2],
        &mut [Overlay::FREE; 8],
        &mut output,
    )
    .unwrap();
    assert_eq!(count, 1);
    output[0].overlay.distance
}

#[test]
fn excess_algebra_laws() {
    for a in VALUES {
        assert_eq!(add_excess(a, ZERO), a);
        assert_eq!(add_excess(ZERO, a), a);
        assert_eq!(add_excess(a, Bound::Unbounded), Bound::Unbounded);
        assert_eq!(add_excess(Bound::Unbounded, a), Bound::Unbounded);
        for b in VALUES {
            let ab = add_excess(a, b);
            assert_eq!(published_sum(a, b), ab);
            assert_eq!(ab, add_excess(b, a));
            assert!(ab >= a.max(b));
            if ZERO < a && ZERO < b && a.max(b) < Bound::Finite(CentiBp(u64::MAX)) {
                assert!(ab > a.max(b));
            }
            for c in VALUES {
                assert_eq!(add_excess(ab, c), add_excess(a, add_excess(b, c)));
                if b <= c {
                    assert!(ab <= add_excess(a, c));
                }
            }
        }
    }
}
