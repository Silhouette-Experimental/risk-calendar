use super::*;
use maker_risk::Bound::{Finite, Unbounded};
use maker_risk::Trajectory;

#[test]
fn excess_laws() {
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
        assert_eq!(add_excess(a, zero), a);
        assert_eq!(add_excess(a, Unbounded), Unbounded);
        for b in values {
            let sum = add_excess(a, b);
            assert_eq!(sum, add_excess(b, a));
            assert!(sum >= a.max(b));
            if zero < a && zero < b && a.max(b) < Finite(CentiBp(u64::MAX)) {
                assert!(sum > a.max(b));
            }
            for c in values {
                assert_eq!(add_excess(sum, c), add_excess(a, add_excess(b, c)));
                if b <= c {
                    assert!(sum <= add_excess(a, c));
                }
            }
        }
    }
}

fn event(kind: EventKind, start: u64, end: u64, n: u64) -> ScheduledEvent {
    ScheduledEvent {
        kind,
        start: Millis(start),
        end: Millis(end),
        adjustment: EventAdjustment::new(
            Finite(Lots(100 - n)),
            Finite(Lots(50 + n)),
            Finite(Lots(n)),
            Finite(Millis(20 - n)),
            Finite(CentiBp(n)),
        ),
    }
}

#[test]
fn slices_match_each_instant() {
    use EventKind::*;
    // Vary all six endpoints. This includes coincident changes, empty intervals,
    // gaps and one event ending while another still applies.
    let intervals: Vec<_> = (0..=4).flat_map(|a| (a..=4).map(move |b| (a, b))).collect();
    for &(a, b) in &intervals {
        for &(c, d) in &intervals {
            for &(e, f) in &intervals {
                let mut events = vec![
                    event(UsFomcDecision, a, b, 10),
                    event(UsFomcPresser, c, d, 7),
                    event(OpecPlusDecision, e, f, 5),
                ];
                let segments = publish(Millis(0), CentiBp(5), &events).segments;
                assert!(Trajectory::new(&segments).is_some());
                for pair in segments.windows(2) {
                    assert_ne!(pair[0].overlay, pair[1].overlay);
                }
                for t in 0..=5 {
                    // Compute the two groups directly, without using the service's map or cuts.
                    let decision = (a..b).contains(&t);
                    let presser = (c..d).contains(&t);
                    let opec = (e..f).contains(&t);
                    let mut expected = Overlay::FREE;
                    for (active, n) in [(decision, 10), (presser, 7), (opec, 5)] {
                        if active {
                            expected.band = expected.band.min(Finite(Lots(100 - n)));
                            expected.gross = expected.gross.min(Finite(Lots(50 + n)));
                            expected.clip = expected.clip.min(Finite(Lots(n)));
                            expected.validity = expected.validity.min(Finite(Millis(20 - n)));
                        }
                    }
                    let fomc = if decision {
                        10
                    } else if presser {
                        7
                    } else {
                        0
                    };
                    expected.distance = Finite(CentiBp(5 + fomc + if opec { 5 } else { 0 }));
                    let actual = segments.iter().rev().find(|s| s.from <= Millis(t)).unwrap();
                    assert_eq!(actual.overlay, expected, "at {t} ms");
                }
                events.reverse();
                assert_eq!(publish(Millis(0), CentiBp(5), &events).segments, segments);
                events.push(event(UsFomcDecision, a, b, 10));
                assert_eq!(publish(Millis(0), CentiBp(5), &events).segments, segments);
            }
        }
    }
}
