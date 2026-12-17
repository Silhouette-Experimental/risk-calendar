//! Algebraic laws for `add_excess` on `D_U = {0..=u64::MAX} ∪ {∞}`.

use maker_risk::{Bound, CentiBp};
use risk_calendar_core::add_excess;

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

#[test]
fn add_excess_laws() {
    for a in VALUES {
        assert_eq!(
            add_excess(a, ZERO),
            a,
            "right zero identity failed for {a:?}"
        );
        assert_eq!(
            add_excess(ZERO, a),
            a,
            "left zero identity failed for {a:?}"
        );
        assert_eq!(add_excess(a, Bound::Unbounded), Bound::Unbounded);
        assert_eq!(add_excess(Bound::Unbounded, a), Bound::Unbounded);
        for b in VALUES {
            let ab = add_excess(a, b);
            assert_eq!(ab, add_excess(b, a), "comm failed for {a:?}, {b:?}");
            assert!(ab >= a && ab >= b, "dominance failed for {a:?}, {b:?}");
            for c in VALUES {
                assert_eq!(
                    add_excess(ab, c),
                    add_excess(a, add_excess(b, c)),
                    "assoc failed for {a:?}, {b:?}, {c:?}"
                );
                if a <= b {
                    assert!(
                        add_excess(a, c) <= add_excess(b, c),
                        "monotone failed for {a:?}, {b:?}, {c:?}"
                    );
                }
            }
        }
    }
}
