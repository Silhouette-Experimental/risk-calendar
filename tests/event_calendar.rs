use std::collections::BTreeMap;

use risk_calendar::{
    self, AdjustmentStep, CatalystId, Cursor, KindId, Occurrence, OccurrenceId, PublishError,
};
use risk_kernel::Bound::{Finite, Unbounded};
use risk_kernel::{
    Action, CentiBp, Ledger, Lots, Millis, Overlay, Refusal, Segment, Side, Source, Trajectory,
    Windows, commitment_of, fits,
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

const fn event(id: u64, kind: u64, catalyst: u64, steps: &[Segment]) -> Event<'_> {
    Event {
        id,
        kind,
        catalyst,
        steps,
    }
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
    event(1, 1, 1, DECISION),
    event(2, 2, 1, &[step(0, 0), step(20_000, 700), step(40_000, 0)]),
    event(3, 3, 2, &[step(0, 0), step(25_000, 500), step(45_000, 0)]),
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
const VALIDITY_ONLY: Segment = Segment {
    from: Millis(1),
    overlay: Overlay {
        validity: Finite(Millis(3)),
        ..Overlay::FREE
    },
};

fn inputs(events: &[Event<'_>]) -> (Vec<Occurrence>, Vec<AdjustmentStep>) {
    let records = events
        .iter()
        .map(|e| Occurrence {
            id: OccurrenceId(e.id),
            kind: KindId(e.kind),
            catalyst: CatalystId(e.catalyst),
            step_count: e.steps.len(),
        })
        .collect();
    let steps = events
        .iter()
        .flat_map(|e| e.steps)
        .map(|s| AdjustmentStep {
            from: s.from,
            band: s.overlay.band,
            gross: s.overlay.gross,
            clip: s.overlay.clip,
            validity: s.overlay.validity,
            excess_dist: s.overlay.distance,
        })
        .collect();
    (records, steps)
}

fn publish_flat(
    base: CentiBp,
    records: &[Occurrence],
    steps: &[AdjustmentStep],
) -> Result<Vec<Segment>, PublishError> {
    let mut output = vec![SENTINEL; steps.len().max(1) + 2];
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
    assert!(output[count..].iter().all(|&s| s == SENTINEL));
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
    for e in events {
        let current = at(e.steps, t);
        limits.band = limits.band.min(current.band);
        limits.gross = limits.gross.min(current.gross);
        limits.clip = limits.clip.min(current.clip);
        limits.validity = limits.validity.min(current.validity);
        let extra = maxima.entry(e.catalyst).or_insert(Finite(CentiBp(0)));
        *extra = (*extra).max(current.distance);
    }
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

fn checked_schedule(base: CentiBp, events: &[Event<'_>]) -> Vec<Segment> {
    let actual = published(base, events);
    let last = events
        .iter()
        .flat_map(|e| e.steps)
        .map(|s| s.from.0)
        .max()
        .unwrap_or(0);
    let mut segments: Vec<Segment> = Vec::new();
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
        side: Side::Buy,
        size: Lots(1),
        validity: Millis(validity_ms),
        distance: CentiBp(centi_bp),
    }
}

fn check(limits: Overlay, action: &Action) -> Result<(), Refusal> {
    fits(&limits, &Ledger::default(), &commitment_of(action))
}

#[test]
fn worked_schedule_omits_the_masked_presser_start() {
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
    for (ev, distance) in EVENTS.into_iter().zip([1_500, 1_200, 1_000]) {
        let solo = checked_schedule(BASE, &[ev]);
        let limits = source(&solo).overlay_for(now, WINDOWS, &action);
        assert_eq!(limits, floor(distance), "{}", ev.id);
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
    let t = Millis(25_000);
    let repeated = checked_schedule(BASE, &[decision, presser, decision, presser]);
    let distinct = checked_schedule(BASE, &[decision, event(4, 1, 3, DECISION)]);
    assert_eq!(at(&repeated, t), floor(1_500));
    assert_eq!(at(&distinct, t), floor(2_500));
}

#[test]
fn simultaneous_handoff_leaves_the_last_floor_in_force() {
    const HANDOFF: [Event<'static>; 2] = [
        event(1, 1, 1, &[step(0, 0), step(1, 500), step(2, 0)]),
        event(2, 2, 2, &[step(0, 0), step(2, 500)]),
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
        event(1, 1, 1, &[step(0, u64::MAX - 400), step(2, 100)]),
        event(2, 2, 2, &[step(0, 0), step(1, 500), INFINITE, step(4, 0)]),
    ];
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
                let s1 = interval(a, b, 10);
                let s2 = interval(c, d, 7);
                let s3 = interval(e, f, 5);
                checked_schedule(
                    CentiBp(5),
                    &[
                        event(3, 1, 10, &s1),
                        event(1, 2, 10, &s2),
                        event(2, 3, 20, &s3),
                    ],
                );
            }
        }
    }
}

#[test]
fn interleaved_catalysts_and_uneven_groups() {
    const UNEVEN: [Event<'static>; 9] = [
        event(90, 1, 7, &[step(0, 9), step(2, 0)]),
        event(40, 1, 3, &[step(0, 6), step(3, 0)]),
        event(50, 2, 7, &[step(0, 8), step(3, 0)]),
        event(0, 3, 0, &[step(0, 1)]),
        event(30, 4, 3, &[step(0, 3), step(4, 4)]),
        event(60, 5, 7, &[step(0, 7)]),
        event(u64::MAX, 1, u64::MAX, &[step(0, 2)]),
        event(10, 6, 3, &[step(0, 0), VALIDITY_ONLY, step(4, 0)]),
        event(20, 7, 9, &[step(0, 4)]),
    ];
    let mut prev = checked_schedule(BASE, &[]);
    for len in 1..=UNEVEN.len() {
        let cur = checked_schedule(BASE, &UNEVEN[..len]);
        // E2 insertion monotonicity: inserting occurrences only tightens limits.
        for ms in 0..=5 {
            let t = Millis(ms);
            assert_eq!(at(&prev, t).join(at(&cur, t)), at(&cur, t));
        }
        prev = cur;
    }
}

#[test]
fn a_step_can_start_at_the_last_millisecond() {
    let steps = [step(0, 0), step(u64::MAX, 50)];
    assert_eq!(
        published(BASE, &[event(1, 1, 1, &steps)]),
        [step(0, 500), step(u64::MAX, 550)]
    );
}

#[test]
fn malformed_steps_are_rejected_before_compression() {
    use PublishError::InvalidSteps;

    let invalid: &[&[Segment]] = &[
        &[step(1, 0)],
        &[step(0, 0), step(0, 0)],
        &[step(0, 0), step(2, 0), step(1, 0)],
    ];
    for &bad in invalid {
        let (records, steps) = inputs(&[event(1, 1, 1, &[step(0, 10)]), event(2, 2, 1, bad)]);
        assert_eq!(publish_flat(BASE, &records, &steps), Err(InvalidSteps));
    }

    let (mut records, steps) = inputs(&EVENTS[..2]);
    assert_eq!(publish_flat(BASE, &[], &steps), Err(InvalidSteps));
    for count in [0, 2, 4, usize::MAX] {
        records[1].step_count = count;
        assert_eq!(publish_flat(BASE, &records, &steps), Err(InvalidSteps));
    }
    records[1].step_count = 0;
    assert_eq!(publish_flat(BASE, &records, &steps[..3]), Err(InvalidSteps));
}

#[test]
fn replays_must_match_the_original_uncompressed_record() {
    const ORIGINAL: Event<'static> = event(7, 1, 8, &[step(0, 0), step(1, 0)]);
    const CONFLICTS: [Event<'static>; 6] = [
        Event {
            kind: 2,
            ..ORIGINAL
        },
        Event {
            catalyst: 9,
            ..ORIGINAL
        },
        event(7, 1, 8, &[step(0, 0)]),
        event(7, 1, 8, &[step(0, 0), step(2, 0)]),
        event(7, 1, 8, &[step(0, 0), step(1, 1)]),
        event(7, 1, 8, &[step(0, 0), VALIDITY_ONLY]),
    ];
    for conflict in CONFLICTS {
        let (records, steps) = inputs(&[ORIGINAL, conflict]);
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

#[test]
fn a_reused_buffer_yields_only_the_new_schedule() {
    let (records, steps) = inputs(&EVENTS);
    // The leftover entry would extend the schedule without making it invalid.
    let mut output = [SENTINEL; WORKED.len() + 1];
    let segments = risk_calendar::publish_schedule(
        BASE,
        &records,
        &steps,
        &mut [Cursor::default(); EVENTS.len()],
        &mut [Overlay::TOP; 4 * EVENTS.len()],
        &mut output,
    );
    assert_eq!(segments, Ok(&WORKED[..]));
    assert!(Trajectory::new(&output).is_some());
}
