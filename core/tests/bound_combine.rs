//! Laws for `BoundCombine` using the `Bound<CentiBp>` implementation.

use maker_risk::{Bound, CentiBp};
use risk_calendar_core::BoundCombine;

fn finite(x: u64) -> Bound<CentiBp> {
    Bound::Finite(CentiBp(x))
}

const SMALL: [u64; 6] = [0, 1, 2, 5, 100, u64::MAX];

#[test]
fn combine_is_associative() {
    for a in SMALL {
        for b in SMALL {
            for c in SMALL {
                let left = finite(a).combine(finite(b)).combine(finite(c));
                let right = finite(a).combine(finite(b).combine(finite(c)));
                assert_eq!(left, right, "assoc failed for {a}, {b}, {c}");
            }
        }
    }
}

#[test]
fn combine_is_commutative() {
    for a in SMALL {
        for b in SMALL {
            let ab = finite(a).combine(finite(b));
            let ba = finite(b).combine(finite(a));
            assert_eq!(ab, ba, "comm failed for {a}, {b}");
        }
    }
}

#[test]
fn unbounded_is_absorbing() {
    for a in SMALL {
        assert_eq!(
            Bound::<CentiBp>::Unbounded.combine(finite(a)),
            Bound::Unbounded
        );
        assert_eq!(finite(a).combine(Bound::Unbounded), Bound::Unbounded);
    }
}

#[test]
fn combine_is_monotone() {
    for a in SMALL {
        for b in SMALL {
            for c in SMALL {
                if a <= b {
                    let a_b = finite(a).combine(finite(c));
                    let b_b = finite(b).combine(finite(c));
                    assert!(a_b <= b_b, "monotone failed for {a}, {b}, {c}");
                }
            }
        }
    }
}

#[test]
fn combine_dominates_each_argument() {
    for a in SMALL {
        for b in SMALL {
            let combined = finite(a).combine(finite(b));
            assert!(combined >= finite(a), "dominance failed for {a}, {b}");
            assert!(combined >= finite(b), "dominance failed for {a}, {b}");
        }
    }
}
