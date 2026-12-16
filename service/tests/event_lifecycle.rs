use maker_risk::Bound::{Finite, Unbounded};
use maker_risk::MakerSide::{Buy, Sell};
use maker_risk::book::{AdmitError, Book};
use maker_risk::{
    Action, Bound, CentiBp, Kind, Ledger, Lots, Millis, Mismatch, Overlay, Pending, Refusal,
    Segment, Step, Windows,
};
use risk_calendar_core::{
    self, AdjustmentStep, CatalystId, Cursor, KindId, Occurrence, OccurrenceId,
};
use risk_calendar_service::handoff::{Decision, Maker, Mode, Report};
use std::num::NonZeroUsize;

fn worked(opec_clip: Bound<Lots>) -> [Segment; 6] {
    let event = |id, catalyst, step_count| Occurrence {
        id: OccurrenceId(id),
        kind: KindId(id),
        catalyst: CatalystId(catalyst),
        step_count: NonZeroUsize::new(step_count).unwrap(),
    };
    let step = |ms, excess| AdjustmentStep {
        from: Millis(ms),
        band: Unbounded,
        gross: Unbounded,
        clip: Unbounded,
        validity: Unbounded,
        excess_dist: Finite(CentiBp(excess)),
    };
    // The decision and press conference share the FOMC catalyst.
    let events = [event(1, 1, 4), event(2, 1, 3), event(3, 2, 3)];
    let steps = [
        step(0, 0),
        step(10_000, 1_000),
        step(30_000, 500),
        step(40_000, 0),
        step(0, 0),
        step(20_000, 700),
        step(40_000, 0),
        step(0, 0),
        AdjustmentStep {
            clip: opec_clip,
            ..step(25_000, 500)
        },
        step(45_000, 0),
    ];
    let mut segments = [Segment {
        from: Millis(0),
        overlay: Overlay::FREE,
    }; 6];
    let count = risk_calendar_core::publish(
        CentiBp(500),
        &events,
        &steps,
        &mut [Cursor::default(); 3],
        &mut [Overlay::FREE; 12],
        &mut segments,
    )
    .unwrap();
    assert_eq!(count, segments.len());
    segments
}

fn ledger(position: i64, bids: u64, sell_closes: u64) -> Ledger {
    Ledger::new(
        position,
        Pending {
            buys: Lots(bids),
            ..Pending::default()
        },
        Pending {
            sells: Lots(sell_closes),
            ..Pending::default()
        },
    )
    .unwrap()
}

#[test]
fn worked_calendar_through_handoff_settlement_and_revision_recovery() {
    let segments = worked(Unbounded);
    let tighter = worked(Finite(Lots(3)));
    let report = Report {
        revision: 1,
        segments: &segments,
        published_at: Millis(20_000),
        lease: Millis(30_000),
        horizon: Millis(300_000),
        stale: Overlay::TOP,
    };
    let windows = Windows {
        ahead: Millis(4_000),
        buf: Millis(1_000),
    };
    let mut m = Maker::new(Book::<2>::new(0), windows, Overlay::FREE);
    let quote = |size, distance| Action::Quote {
        side: Buy,
        size: Lots(size),
        validity: Millis(1_000),
        distance: CentiBp(distance),
    };
    let drop_bid = |size| Step::Drop {
        side: Buy,
        kind: Kind::Quote,
        size: Lots(size),
    };

    let issue = Millis(25_000);
    assert_eq!(segments[2].from, issue);
    assert_eq!(segments[2].overlay.distance, Finite(CentiBp(2_000)));
    assert_eq!(m.install(issue, report), Decision::Installed);
    assert_eq!(m.mode(), Mode::Normal);
    assert_eq!(
        m.handoff(issue, quote(4, 1_700)),
        Err(AdmitError::Refused(Refusal::Distance))
    );
    assert_eq!(m.book().ledger(), &Ledger::default());

    let at_floor = quote(4, 2_000);
    let first = m.handoff(issue, at_floor).unwrap().unwrap();
    let second = m.handoff(issue, at_floor).unwrap().unwrap();
    assert_ne!(first, second);
    let untouched = m.book().get(second).unwrap();
    assert_eq!(untouched.remaining(), Lots(4));
    assert_eq!(m.book().ledger(), &ledger(0, 8, 0));

    let fill = Step::Fill {
        side: Buy,
        kind: Kind::Quote,
        size: Lots(2),
    };
    m.confirm(first, fill).unwrap();
    let partial = m.book().get(first).unwrap();
    assert_eq!(partial.issued_at(), issue);
    assert_eq!(partial.deadline(), 27_000);
    assert_eq!(partial.commitment().size, Lots(4));
    assert_eq!(partial.remaining(), Lots(2));
    assert_eq!(m.book().get(second), Some(untouched));
    assert_eq!(m.book().ledger(), &ledger(2, 6, 0));

    let now = Millis(26_000);
    assert_eq!(m.handoff(now, Action::CancelOrders), Ok(None));
    assert_eq!(m.book().get(first), Some(partial));
    assert_eq!(m.book().get(second), Some(untouched));
    assert_eq!(m.book().ledger(), &ledger(2, 6, 0));
    assert_eq!(m.confirm(first, drop_bid(4)), Err(Mismatch));
    m.confirm(second, drop_bid(4)).unwrap();
    assert_eq!(m.book().get(second), None);
    assert_eq!(m.book().get(first), Some(partial));
    assert_eq!(m.book().ledger(), &ledger(2, 2, 0));

    // The remaining two lots fit the new clip, but the original four do not.
    let revision = Report {
        revision: 2,
        segments: &tighter,
        published_at: now,
        ..report
    };
    assert_eq!(m.install(now, revision), Decision::Installed);
    assert_eq!(m.mode(), Mode::Restricted);
    let installed = m.installed();
    assert_eq!(installed.unwrap().0, 2);
    let conflict = Report {
        segments: &segments,
        ..revision
    };
    for (packet, expected) in [
        (report, Decision::Stale),
        (revision, Decision::Replay),
        (conflict, Decision::Conflict),
    ] {
        assert_eq!(m.install(now, packet), expected);
        assert_eq!(m.installed(), installed);
        assert_eq!(m.mode(), Mode::Restricted);
        assert_eq!(m.book().get(first), Some(partial));
    }
    let small = quote(1, 2_000);
    assert_eq!(
        m.handoff(now, small),
        Err(AdmitError::Refused(Refusal::Band))
    );
    assert_eq!(m.book().ledger(), &ledger(2, 2, 0));

    // The original deadline is inclusive, even after a fill and a revision.
    let end = Millis(27_000);
    assert_eq!(m.recheck(end), Mode::Restricted);
    let reduce = Action::Close {
        side: Sell,
        size: Lots(1),
    };
    let close_id = m.handoff(end, reduce).unwrap().unwrap();
    let close = m.book().get(close_id).unwrap();
    assert_eq!(close.deadline(), 28_000);
    assert_eq!(m.book().ledger(), &ledger(2, 2, 1));
    m.confirm(first, drop_bid(2)).unwrap();
    assert_eq!(m.book().get(first), None);
    assert_eq!(m.book().ledger(), &ledger(2, 0, 1));
    assert_eq!(m.mode(), Mode::Restricted);
    assert_eq!(m.recheck(end), Mode::Normal);
    assert_eq!(
        m.handoff(end, at_floor),
        Err(AdmitError::Refused(Refusal::Clip))
    );
    let reopened = m.handoff(end, small).unwrap().unwrap();
    assert_ne!(reopened, first);
    assert_eq!(m.confirm(first, drop_bid(1)), Err(Mismatch));
    assert_eq!(m.book().get(reopened).unwrap().deadline(), 29_000);
    assert_eq!(m.book().ledger(), &ledger(2, 1, 1));

    // Reconciliation finds the uncertain close still pending at its deadline.
    // One millisecond later A2 has failed; neither reservation can be released.
    m.suspend();
    assert_eq!(m.mode(), Mode::Suspended);
    assert_eq!(
        m.handoff(end, reduce),
        Err(AdmitError::Refused(Refusal::Clip))
    );
    assert_eq!(m.resume_after_reconciliation(Millis(28_000)), Mode::Normal);
    assert_eq!(m.recheck(Millis(28_001)), Mode::Suspended);
    assert_eq!(m.book().get(close_id), Some(close));
    assert_eq!(m.book().ledger(), &ledger(2, 1, 1));
}
