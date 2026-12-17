use std::collections::BTreeMap;

use maker_risk::Bound::{Finite, Unbounded};
use maker_risk::{
    Action, CentiBp, Ledger, Lots, MakerSide, Millis, Overlay, Refusal, Segment, Source,
    Trajectory, Windows, commitment_of, fits,
};
use risk_calendar::{
    self, AdjustmentStep, CatalystId, Cursor, KindId, Occurrence, OccurrenceId, PublishError,
};

const BASE: CentiBp = CentiBp(500);
const WINDOWS: Windows = Windows {
    ahead: Millis(4_000),
    buf: Millis(1_000),
};

// Each event gives an occurrence ID, kind ID, catalyst ID and steps. Input distances
// are increases above base. The expected calendar carries absolute floors.
#[derive(Clone, Copy, Debug)]
struct Event<'a> {
    id: u64,
    kind: u64,
    catalyst: u64,
    steps: &'a [Segment],
}

const fn floor(centi_bp: u64) -> Overlay {
    Overlay {
        distance: Finite(CentiBp(centi_bp)),
        ..Overlay::FREE
    }
}

const fn step(ms: u64, centi_bp: u64) -> Segment {
    Segment {
        from: Millis(ms),
        overlay: floor(centi_bp),
    }
}

const DECISION: &[Segment] = &[
    step(0, 0),
    step(10_000, 1_000),
    step(30_000, 500),
    step(40_000, 0),
];
const EVENTS: [Event<'static>; 3] = [
    Event {
        id: 1,
        kind: 1,
        catalyst: 1,
        steps: DECISION,
    },
    Event {
        id: 2,
        kind: 2,
        catalyst: 1,
        steps: &[step(0, 0), step(20_000, 700), step(40_000, 0)],
    },
    Event {
        id: 3,
        kind: 3,
        catalyst: 2,
        steps: &[step(0, 0), step(25_000, 500), step(45_000, 0)],
    },
];
const WORKED: [Segment; 6] = [
    step(0, 500),
    step(10_000, 1_500),
    step(25_000, 2_000),
    step(30_000, 1_700),
    step(40_000, 1_000),
    step(45_000, 500),
];

const SENTINEL: Segment = Segment {
    from: Millis(u64::MAX),
    overlay: Overlay::TOP,
};

fn inputs(events: &[Event<'_>]) -> (Vec<Occurrence>, Vec<AdjustmentStep>) {
    let mut records = Vec::new();
    let mut steps = Vec::new();
    for event in events {
        records.push(Occurrence {
            id: OccurrenceId(event.id),
            kind: KindId(event.kind),
            catalyst: CatalystId(event.catalyst),
            step_count: event.steps.len(),
        });
        steps.extend(event.steps.iter().map(|s| AdjustmentStep {
            from: s.from,
            band: s.overlay.band,
            gross: s.overlay.gross,
            clip: s.overlay.clip,
            validity: s.overlay.validity,
            excess_dist: s.overlay.distance,
        }));
    }
    (records, steps)
}

fn publish_flat(
    base: CentiBp,
    records: &[Occurrence],
    steps: &[AdjustmentStep],
) -> Result<Vec<Segment>, PublishError> {
    let mut output = vec![SENTINEL; steps.len().max(1)];
    let count = risk_calendar::publish(
        base,
        records,
        steps,
        &mut vec![Cursor::default(); records.len()],
        &mut vec![Overlay::TOP; 4 * records.len()],
        &mut output,
    )
    .inspect_err(|_| assert!(output.iter().all(|&s| s == SENTINEL)))?;
    assert!(Trajectory::new(&output[..count]).is_some());
    output.truncate(count);
    Ok(output)
}

fn published(base: CentiBp, events: &[Event<'_>]) -> Vec<Segment> {
    let (records, steps) = inputs(events);
    publish_flat(base, &records, &steps).unwrap()
}

fn at(segments: &[Segment], t: Millis) -> Overlay {
    segments.iter().rfind(|s| s.from <= t).unwrap().overlay
}

fn reference_at(base: CentiBp, events: &[Event<'_>], t: Millis) -> Overlay {
    let mut limits = Overlay::FREE;
    let mut maxima = BTreeMap::new();
    for Event {
        catalyst, steps, ..
    } in events
    {
        let current = at(steps, t);
        limits.band = limits.band.min(current.band);
        limits.gross = limits.gross.min(current.gross);
        limits.clip = limits.clip.min(current.clip);
        limits.validity = limits.validity.min(current.validity);
        let extra = maxima.entry(catalyst).or_insert(Finite(CentiBp(0)));
        *extra = (*extra).max(current.distance);
    }

    // Sum the catalyst maxima in a wider type and clamp only once.
    let mut total = u128::from(base.0);
    for extra in maxima.into_values() {
        let Finite(x) = extra else {
            limits.distance = Unbounded;
            return limits;
        };
        total += u128::from(x.0);
    }
    limits.distance = Finite(CentiBp(u64::try_from(total).unwrap_or(u64::MAX)));
    limits
}

// The fixtures are short enough to scan every millisecond without computing
// breakpoints or keeping track of active events.
fn checked_schedule(base: CentiBp, events: &[Event<'_>]) -> Vec<Segment> {
    let actual = published(base, events);
    let last = events
        .iter()
        .flat_map(|Event { steps, .. }| *steps)
        .map(|s| s.from.0)
        .max()
        .unwrap_or(0);
    let mut segments: Vec<Segment> = Vec::new();
    // Check through 5 ms even when all intervals in the endpoint grid are empty.
    for ms in (0..=last.max(5)).chain([u64::MAX]) {
        let from = Millis(ms);
        let overlay = reference_at(base, events, from);
        assert_eq!(at(&actual, from), overlay, "at {ms} ms for {events:?}");
        if segments.last().map(|s| s.overlay) != Some(overlay) {
            segments.push(Segment { from, overlay });
        }
    }
    assert_eq!(actual, segments);

    let mut reversed = events.to_vec();
    reversed.reverse();
    assert_eq!(published(base, &reversed), actual);
    if let Some(&first) = events.first() {
        reversed.push(first);
        assert_eq!(published(base, &reversed), actual);
    }
    actual
}

fn source(segments: &[Segment]) -> Source<'_> {
    Source {
        trajectory: Trajectory::new(segments).unwrap(),
        published_at: Millis(20_000),
        lease: Millis(30_000),
        horizon: Millis(300_000),
        stale: Overlay {
            gross: Finite(Lots(0)),
            ..Overlay::FREE
        },
    }
}

fn quote(validity_ms: u64, centi_bp: u64) -> Action {
    Action::Quote {
        side: MakerSide::Buy,
        size: Lots(1),
        validity: Millis(validity_ms),
        distance: CentiBp(centi_bp),
    }
}

fn check(limits: Overlay, action: &Action) -> Result<(), Refusal> {
    fits(&limits, &Ledger::default(), &commitment_of(action).unwrap())
}

#[test]
fn worked_schedule_omits_the_masked_presser_start() {
    // At 20 s the decision still contributes 10 bp. Both FOMC steps end at 40 s.
    assert_eq!(checked_schedule(BASE, &EVENTS), WORKED);
}

#[test]
fn settlement_window_includes_its_endpoint() {
    let segments = published(BASE, &EVENTS);
    let calendar = source(&segments);
    let guard = floor(1_700);
    for (validity, calendar_floor, effective_floor, result) in [
        (999, 1_500, 1_700, Ok(())),
        (1_000, 2_000, 2_000, Err(Refusal::Distance)),
    ] {
        let action = quote(validity, 1_800);
        let limits = calendar.overlay_for(Millis(23_000), WINDOWS, &action);
        assert_eq!(limits, floor(calendar_floor));
        let effective = limits.join(guard);
        assert_eq!(effective, floor(effective_floor));
        assert_eq!(check(effective, &action), result);
    }
}

#[test]
fn seventeen_bp_passes_each_event_but_fails_the_calendar() {
    let now = Millis(25_000);
    let action = quote(1_000, 1_700);
    for (event, distance) in EVENTS.into_iter().zip([1_500, 1_200, 1_000]) {
        let solo = checked_schedule(BASE, &[event]);
        let limits = source(&solo).overlay_for(now, WINDOWS, &action);
        assert_eq!(limits, floor(distance), "{}", event.id);
        assert_eq!(check(limits, &action), Ok(()));
    }
    let segments = published(BASE, &EVENTS);
    let combined = source(&segments).overlay_for(now, WINDOWS, &action);
    assert_eq!(check(combined, &action), Err(Refusal::Distance));
    assert_eq!(check(combined, &quote(1_000, 2_000)), Ok(()));
}

#[test]
fn lease_includes_fifty_seconds() {
    let segments = published(BASE, &EVENTS);
    let calendar = source(&segments);
    let action = quote(1_000, 500);
    let live = calendar.overlay_for(Millis(50_000), WINDOWS, &action);
    assert_eq!(live, floor(500));
    assert_eq!(check(live, &action), Ok(()));

    let stale = calendar.overlay_for(Millis(50_001), WINDOWS, &action);
    assert_eq!(stale.distance, Finite(BASE));
    assert_eq!(check(stale, &action), Err(Refusal::Gross));
}

#[test]
fn repeated_reports_share_a_meeting_but_distinct_meetings_add() {
    let [decision, presser, _] = EVENTS;
    let other = Event {
        id: 4,
        kind: 1,
        catalyst: 3,
        steps: DECISION,
    };
    let t = Millis(25_000);
    let repeated = checked_schedule(BASE, &[decision, presser, decision, presser]);
    let distinct = checked_schedule(BASE, &[decision, other]);
    assert_eq!(at(&repeated, t), floor(1_500));
    assert_eq!(at(&distinct, t), floor(2_500));
}

#[test]
fn simultaneous_handoff_leaves_the_last_floor_in_force() {
    const HANDOFF: [Event<'static>; 2] = [
        Event {
            id: 1,
            kind: 1,
            catalyst: 1,
            steps: &[step(0, 0), step(1, 500), step(2, 0)],
        },
        Event {
            id: 2,
            kind: 2,
            catalyst: 2,
            steps: &[step(0, 0), step(2, 500)],
        },
    ];
    assert_eq!(checked_schedule(BASE, &[]), [step(0, 500)]);
    let segments = checked_schedule(BASE, &HANDOFF);
    assert_eq!(segments, [step(0, 500), step(1, 1_000)]);
    assert_eq!(at(&segments, Millis(u64::MAX)), floor(1_000));
}

#[test]
fn finite_saturation_and_infinity_both_clear_on_recovery() {
    const INFINITE: Segment = Segment {
        from: Millis(3),
        overlay: Overlay {
            distance: Unbounded,
            ..Overlay::FREE
        },
    };
    const EXTREMES: [Event<'static>; 2] = [
        Event {
            id: 1,
            kind: 1,
            catalyst: 1,
            steps: &[step(0, u64::MAX - 400), step(2, 100)],
        },
        Event {
            id: 2,
            kind: 2,
            catalyst: 2,
            steps: &[step(0, 0), step(1, 500), INFINITE, step(4, 0)],
        },
    ];
    // At zero only the base pushes the sum past MAX. At 1 ms the increases
    // alone exceed MAX. At 2 ms the smaller increase must take effect exactly.
    let segments = checked_schedule(BASE, &EXTREMES);
    assert_eq!(
        segments,
        [step(0, u64::MAX), step(2, 1_100), INFINITE, step(4, 600)]
    );
    let farthest = quote(0, u64::MAX);
    assert_eq!(check(segments[0].overlay, &farthest), Ok(()));
    assert_eq!(
        check(segments[2].overlay, &farthest),
        Err(Refusal::Distance)
    );
}

fn interval(start: u64, end: u64, n: u64) -> Vec<Segment> {
    // An empty interval never turns on. A start at zero replaces the free step.
    if start == end {
        return vec![step(0, 0)];
    }
    let active = Segment {
        from: Millis(start),
        overlay: Overlay {
            band: Finite(Lots(100 - n)),
            gross: Finite(Lots(50 + n)),
            clip: Finite(Lots(n)),
            validity: Finite(Millis(20 - n)),
            distance: Finite(CentiBp(n)),
        },
    };
    if start == 0 {
        vec![active, step(end, 0)]
    } else {
        vec![step(0, 0), active, step(end, 0)]
    }
}

#[test]
fn all_three_interval_endpoint_combinations() {
    let intervals: Vec<_> = (0..=4).flat_map(|a| (a..=4).map(move |b| (a, b))).collect();
    for &(a, b) in &intervals {
        for &(c, d) in &intervals {
            for &(e, f) in &intervals {
                checked_schedule(
                    CentiBp(5),
                    &[
                        Event {
                            id: 3,
                            kind: 1,
                            catalyst: 10,
                            steps: &interval(a, b, 10),
                        },
                        Event {
                            id: 1,
                            kind: 2,
                            catalyst: 10,
                            steps: &interval(c, d, 7),
                        },
                        Event {
                            id: 2,
                            kind: 3,
                            catalyst: 20,
                            steps: &interval(e, f, 5),
                        },
                    ],
                );
            }
        }
    }
}

const VALIDITY_ONLY: Segment = Segment {
    from: Millis(1),
    overlay: Overlay {
        validity: Finite(Millis(3)),
        ..Overlay::FREE
    },
};

#[test]
fn interleaved_catalysts_and_uneven_groups() {
    // The full input has five catalysts with group sizes 3, 3, 1, 1 and 1.
    // At 1 ms only validity changes, under a larger distance in the same group.
    let events: [Event<'_>; 9] = [
        Event {
            id: 90,
            kind: 1,
            catalyst: 7,
            steps: &[step(0, 9), step(2, 0)],
        },
        Event {
            id: 40,
            kind: 1,
            catalyst: 3,
            steps: &[step(0, 6), step(3, 0)],
        },
        Event {
            id: 50,
            kind: 2,
            catalyst: 7,
            steps: &[step(0, 8), step(3, 0)],
        },
        Event {
            id: 0,
            kind: 3,
            catalyst: 0,
            steps: &[step(0, 1)],
        },
        Event {
            id: 30,
            kind: 4,
            catalyst: 3,
            steps: &[step(0, 3), step(4, 4)],
        },
        Event {
            id: 60,
            kind: 5,
            catalyst: 7,
            steps: &[step(0, 7)],
        },
        Event {
            id: u64::MAX,
            kind: 1,
            catalyst: u64::MAX,
            steps: &[step(0, 2)],
        },
        Event {
            id: 10,
            kind: 6,
            catalyst: 3,
            steps: &[step(0, 0), VALIDITY_ONLY, step(4, 0)],
        },
        Event {
            id: 20,
            kind: 7,
            catalyst: 9,
            steps: &[step(0, 4)],
        },
    ];
    for len in 1..=events.len() {
        checked_schedule(BASE, &events[..len]);
    }
}

#[test]
fn a_step_can_start_at_the_last_millisecond() {
    let steps = [step(0, 0), step(u64::MAX, 50)];
    assert_eq!(
        published(
            BASE,
            &[Event {
                id: 1,
                kind: 1,
                catalyst: 1,
                steps: &steps
            }]
        ),
        [step(0, 500), step(u64::MAX, 550)]
    );
}

#[test]
fn malformed_steps_are_rejected_before_compression() {
    use PublishError::InvalidSteps;

    // Every adjustment in the second record is masked by the first.
    let invalid: &[&[Segment]] = &[
        &[step(1, 0)],
        &[step(0, 0), step(0, 0)],
        &[step(0, 0), step(2, 0), step(1, 0)],
    ];
    for &bad in invalid {
        let (records, steps) = inputs(&[
            Event {
                id: 1,
                kind: 1,
                catalyst: 1,
                steps: &[step(0, 10)],
            },
            Event {
                id: 2,
                kind: 2,
                catalyst: 1,
                steps: bad,
            },
        ]);
        assert_eq!(publish_flat(BASE, &records, &steps), Err(InvalidSteps));
    }

    let (mut records, steps) = inputs(&EVENTS[..2]);
    assert_eq!(publish_flat(BASE, &[], &steps), Err(InvalidSteps));
    // The second record has three steps. Check zero, trailing and missing entries.
    for count in [0, 2, 4, usize::MAX] {
        records[1].step_count = count;
        assert_eq!(publish_flat(BASE, &records, &steps), Err(InvalidSteps));
    }
    records[1].step_count = 0;
    assert_eq!(publish_flat(BASE, &records, &steps[..3]), Err(InvalidSteps));
}

#[test]
fn replays_must_match_the_original_uncompressed_record() {
    let original = Event {
        id: 7,
        kind: 1,
        catalyst: 8,
        steps: &[step(0, 0), step(1, 0)],
    };
    let conflicts: [Event<'_>; 6] = [
        Event {
            kind: 2,
            ..original
        },
        Event {
            catalyst: 9,
            ..original
        },
        Event {
            id: 7,
            kind: 1,
            catalyst: 8,
            steps: &[step(0, 0)],
        },
        Event {
            id: 7,
            kind: 1,
            catalyst: 8,
            steps: &[step(0, 0), step(2, 0)],
        },
        Event {
            id: 7,
            kind: 1,
            catalyst: 8,
            steps: &[step(0, 0), step(1, 1)],
        },
        Event {
            id: 7,
            kind: 1,
            catalyst: 8,
            steps: &[step(0, 0), VALIDITY_ONLY],
        },
    ];
    for conflict in conflicts {
        let (records, steps) = inputs(&[original, conflict]);
        assert_eq!(
            publish_flat(BASE, &records, &steps),
            Err(PublishError::ConflictingOccurrence)
        );
    }
}

#[test]
fn capacity_errors_leave_output_unchanged_and_scratch_reusable() {
    use PublishError::{CursorCapacity, OutputCapacity, TreeCapacity};

    let [decision, presser, opec] = EVENTS;
    let (records, steps) = inputs(&[presser, opec, decision, presser]);
    // Four records, three distinct occurrences and six compressed segments.
    let mut cursors = [Cursor::default(); 4];
    let mut tree = [Overlay::TOP; 12];
    let mut output = [SENTINEL; WORKED.len()];
    for (n, slots, capacity, error) in [
        (3, 12, 6, CursorCapacity),
        (4, 11, 6, TreeCapacity),
        (4, 12, 5, OutputCapacity),
        (4, 12, 0, OutputCapacity),
    ] {
        let result = risk_calendar::publish(
            BASE,
            &records,
            &steps,
            &mut cursors[..n],
            &mut tree[..slots],
            &mut output[..capacity],
        );
        assert_eq!(result, Err(error));
        assert_eq!(output, [SENTINEL; WORKED.len()]);
    }

    let result =
        risk_calendar::publish(BASE, &records, &steps, &mut cursors, &mut tree, &mut output);
    assert_eq!(result, Ok(WORKED.len()));
    assert_eq!(output, WORKED);
    assert_eq!(
        risk_calendar::publish(BASE, &[], &[], &mut [], &mut [], &mut []),
        Err(OutputCapacity)
    );
}
