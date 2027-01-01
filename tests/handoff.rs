mod common;

use common::{OPEN, at, clip, close, drop_step, fill_step, floor, gross, maker, quote, report};
use maker_risk::Bound::Finite;
use maker_risk::MakerSide::{Buy, Sell};
use maker_risk::{
    Action, AdmitError, Book, Kind, Lots, Millis, Mismatch, Overlay, Refusal, Stamp, Windows,
};
use risk_calendar::handoff::{Decision, Maker, Mode, Report};

#[test]
fn inherited_entries_must_be_issued_and_match_the_makers_buffer() {
    let issued_at = Millis(10);
    let stamp = Stamp {
        applied: 0,
        dispatch_by: issued_at,
    };
    for (action, buf, check_at, expected) in [
        (quote(Buy, 1, 2, 0), 1, 9, Mode::Suspended),
        (quote(Buy, 1, 2, 0), 1, 10, Mode::Normal),
        (quote(Buy, 1, 2, 0), 2, 10, Mode::Suspended),
        (close(Buy, 1), 0, 10, Mode::Suspended),
    ] {
        let now = Millis(check_at);
        let mut book = Book::<1>::new(0);
        let (_, id) = book
            .reserve(&Overlay::FREE, action, stamp, issued_at, Millis(1))
            .unwrap();
        let id = id.unwrap();
        let original = book.get(id).unwrap();
        let windows = Windows {
            ahead: Millis(0),
            buf: Millis(buf),
        };
        let mut m = Maker::new(book, windows, Overlay::FREE);
        assert_eq!(m.install(now, report(1, &OPEN)), Decision::Installed);
        assert_eq!(m.mode(), expected);
        assert_eq!(m.resume_after_reconciliation(now), expected);
        assert_eq!(m.book().get(id), Some(original));
    }
}

#[test]
fn mixed_inherited_buffers_suspend_until_the_mismatched_entry_is_settled() {
    let now = Millis(10);
    let stamp = Stamp {
        applied: 0,
        dispatch_by: now,
    };
    let mut book = Book::<2>::new(0);
    let mut reserve = |buf| {
        let (_, id) = book
            .reserve(&Overlay::FREE, quote(Buy, 1, 2, 0), stamp, now, Millis(buf))
            .unwrap();
        id.unwrap()
    };
    let keep = reserve(1);
    let mismatch = reserve(2);
    let first = book.get(keep).unwrap();
    let second = book.get(mismatch).unwrap();
    assert_eq!((first.deadline(), second.deadline()), (13, 14));

    let windows = Windows {
        ahead: Millis(0),
        buf: Millis(1),
    };
    let mut m = Maker::new(book, windows, Overlay::FREE);
    assert_eq!(m.install(now, report(1, &OPEN)), Decision::Installed);
    assert_eq!(m.mode(), Mode::Suspended);
    assert_eq!(m.resume_after_reconciliation(now), Mode::Suspended);
    assert_eq!(m.book().get(keep), Some(first));
    assert_eq!(m.book().get(mismatch), Some(second));
    assert_eq!(m.book().ledger().live(), 2);

    m.confirm(mismatch, drop_step(Buy, Kind::Quote, 1)).unwrap();
    assert_eq!(m.recheck(now), Mode::Suspended);
    assert_eq!(m.resume_after_reconciliation(now), Mode::Normal);
    assert_eq!(m.book().get(keep), Some(first));
    assert_eq!(m.book().get(mismatch), None);
    assert_eq!(m.book().ledger().live(), 1);
}

#[test]
fn inclusive_survivors_restrict_and_recovery_requires_a_recheck() {
    let tighter = [
        at(0, gross(8)),
        at(
            3,
            Overlay {
                clip: Finite(Lots(5)),
                ..gross(5)
            },
        ),
        at(4, gross(4)),
    ];
    let mut m = maker::<3>(10, 0, 1);
    assert_eq!(m.install(Millis(0), report(1, &OPEN)), Decision::Installed);
    let buy = m.handoff(Millis(0), quote(Buy, 4, 4, 0)).unwrap().unwrap();
    let sell = m.handoff(Millis(0), quote(Sell, 4, 2, 0)).unwrap().unwrap();
    assert_eq!(m.book().get(sell).unwrap().deadline(), 3);
    assert_eq!(m.book().ledger().live(), 8);

    // At 2 the gross cap is 8. Both quotes can survive at 3, not just the buy.
    let now = Millis(2);
    assert_eq!(m.install(now, report(2, &tighter)), Decision::Installed);
    assert_eq!(m.mode(), Mode::Restricted);
    assert_eq!(m.handoff(now, Action::CancelQuote), Ok(None));
    assert_eq!(m.book().ledger().live(), 8);
    assert_eq!(
        m.handoff(now, close(Sell, 7)),
        Err(AdmitError::Refused(Refusal::Band))
    );
    assert_eq!(
        m.handoff(now, close(Sell, 6)),
        Err(AdmitError::Refused(Refusal::Clip))
    );
    let reducing = m.handoff(now, close(Sell, 5)).unwrap().unwrap();
    assert_eq!(m.book().get(reducing).unwrap().deadline(), 3);
    m.confirm(sell, drop_step(Sell, Kind::Quote, 3)).unwrap();
    assert_eq!(m.mode(), Mode::Restricted);
    // Gross is now 5 through 3 and only 4 at 4. The close never counts as gross.
    assert_eq!(m.recheck(now), Mode::Normal);
    assert_eq!(m.book().get(buy).unwrap().remaining(), Lots(4));
    assert_eq!(m.book().get(sell).unwrap().remaining(), Lots(1));
}

#[test]
fn lease_expiry_restricts_pending_quotes_and_closes_until_rechecked() {
    let r = Report {
        lease: Millis(5),
        stale: Overlay {
            clip: Finite(Lots(1)),
            ..Overlay::FREE
        },
        ..report(1, &OPEN)
    };
    let last = Millis(5);
    let now = Millis(6);
    let small = quote(Buy, 1, 1, 0);
    for (action, kind) in [
        (quote(Buy, 2, 1, 0), Kind::Quote),
        (close(Buy, 2), Kind::Close),
    ] {
        let mut m = maker::<2>(2, 0, 1);
        assert_eq!(m.install(Millis(0), r), Decision::Installed);
        let id = m.handoff(last, action).unwrap().unwrap();
        let original = m.book().get(id).unwrap();
        let ledger = m.book().ledger().clone();

        // Replaying the expired report cannot renew it. Cancellation bypasses
        // the expiry check without releasing the outstanding two lots.
        assert_eq!(m.install(now, r), Decision::Replay);
        assert_eq!(m.handoff(now, Action::CancelQuote), Ok(None));
        assert_eq!(m.mode(), Mode::Normal);
        assert_eq!(
            m.handoff(now, small),
            Err(AdmitError::Refused(Refusal::Band))
        );
        assert_eq!(m.mode(), Mode::Restricted);
        assert_eq!(m.book().get(id), Some(original));
        assert_eq!(m.book().ledger(), &ledger);
        assert_eq!(m.recheck(now), Mode::Restricted);

        // A reducing close fits the fallback. Clearing the incompatible entry
        // and replaying the report still do not replace a compatibility check.
        assert!(m.handoff(now, close(Sell, 1)).unwrap().is_some());
        m.confirm(id, drop_step(Buy, kind, 2)).unwrap();
        assert_eq!(m.install(now, r), Decision::Replay);
        assert_eq!(m.mode(), Mode::Restricted);
        assert_eq!(m.recheck(now), Mode::Normal);
        assert!(m.handoff(now, small).unwrap().is_some());
    }
}

#[test]
fn expiry_without_pending_entries_applies_the_fallback_directly() {
    let r = Report {
        lease: Millis(0),
        stale: floor(10),
        ..report(1, &OPEN)
    };
    let mut m = maker::<2>(2, 0, 0);
    assert_eq!(m.install(Millis(0), r), Decision::Installed);
    let now = Millis(1);
    assert_eq!(
        m.handoff(now, quote(Buy, 1, 1, 9)),
        Err(AdmitError::Refused(Refusal::Distance))
    );
    // Both reservations are checked under the fallback from the outset.
    for side in [Buy, Sell] {
        assert!(m.handoff(now, quote(side, 1, 1, 10)).unwrap().is_some());
    }
    assert_eq!(m.mode(), Mode::Normal);
    assert_eq!(m.book().ledger().live(), 2);
}

#[test]
fn only_a_newer_valid_report_can_replace_or_renew_the_lease() {
    let original = [at(0, Overlay::FREE), at(90, floor(10))];
    let replay = [
        at(0, Overlay::FREE),
        at(8, Overlay::FREE),
        at(90, floor(10)),
    ];
    let changed = [at(0, Overlay::FREE), at(90, floor(11))];
    let invalid = [at(0, Overlay::FREE), at(0, Overlay::TOP)];
    let r = Report {
        published_at: Millis(10),
        lease: Millis(5),
        horizon: Millis(100),
        ..report(7, &original)
    };
    let mut m = maker::<2>(0, 0, 0);
    let action = quote(Buy, 1, 10, 0);
    assert!(m.handoff(Millis(9), action).is_err());
    assert_eq!(m.handoff(Millis(9), Action::CancelOrders), Ok(None));
    assert_eq!(m.install(Millis(10), r), Decision::Installed);
    let id = m.handoff(Millis(15), action).unwrap().unwrap();
    let installed = m.installed();
    let renewal = Report {
        published_at: Millis(16),
        ..r
    };
    for (packet, expected) in [
        (Report { revision: 6, ..r }, Decision::Stale),
        (r, Decision::Replay),
        (
            Report {
                segments: &replay,
                ..r
            },
            Decision::Replay,
        ),
        (renewal, Decision::Conflict),
        (
            Report {
                segments: &changed,
                ..r
            },
            Decision::Conflict,
        ),
        (
            Report {
                lease: Millis(6),
                ..r
            },
            Decision::Conflict,
        ),
        (
            Report {
                horizon: Millis(99),
                ..r
            },
            Decision::Conflict,
        ),
        (
            Report {
                stale: Overlay::FREE,
                ..r
            },
            Decision::Conflict,
        ),
        (report(8, &invalid), Decision::Invalid),
        (report(8, &[]), Decision::Invalid),
        (report(8, &original[1..]), Decision::Invalid),
    ] {
        assert_eq!(m.install(Millis(16), packet), expected);
        assert_eq!(m.installed(), installed);
        assert_eq!(m.mode(), Mode::Normal);
        assert_eq!(m.book().get(id).unwrap().remaining(), Lots(1));
    }
    assert!(m.handoff(Millis(16), action).is_err());
    assert_eq!(m.mode(), Mode::Restricted);
    assert_eq!(m.book().ledger().live(), 1);

    // A future publication cannot clear the restriction or consume revision 8.
    let future = Report {
        revision: 8,
        published_at: Millis(17),
        ..r
    };
    assert_eq!(m.install(Millis(16), future), Decision::Invalid);
    assert_eq!(m.installed(), installed);
    assert_eq!(m.mode(), Mode::Restricted);
    assert_eq!(m.book().get(id).unwrap().remaining(), Lots(1));
    let renewed = Report {
        revision: 8,
        ..renewal
    };
    assert_eq!(m.install(Millis(16), renewed), Decision::Installed);
    assert_eq!(m.mode(), Mode::Normal);
    assert!(m.handoff(Millis(16), action).unwrap().is_some());
}

#[test]
fn handoff_uses_the_actual_millisecond_and_current_local_limits() {
    let schedule = [at(0, floor(1500)), at(25_000, floor(2000))];
    let mut m = maker::<2>(0, 5_000, 1_000);
    let early = Millis(23_000);
    let late = Millis(23_001);
    assert_eq!(m.install(early, report(1, &schedule)), Decision::Installed);
    assert_eq!(m.set_local(early, floor(1700)), Mode::Normal);
    let proposal = quote(Buy, 1, 999, 1800);
    let id = m.handoff(early, proposal).unwrap().unwrap();
    assert_eq!(m.book().get(id).unwrap().deadline(), 24_999);
    assert_eq!(
        m.handoff(late, proposal),
        Err(AdmitError::Refused(Refusal::Distance))
    );
    assert_eq!(m.book().ledger().live(), 1);

    assert_eq!(m.set_local(late, floor(1900)), Mode::Restricted);
    // Even a quote meeting both floors is barred until the old book fits.
    assert!(m.handoff(late, quote(Sell, 1, 0, 2000)).is_err());
    m.confirm(id, drop_step(Buy, Kind::Quote, 1)).unwrap();
    assert_eq!(m.recheck(late), Mode::Normal);
    assert_eq!(
        m.handoff(late, quote(Buy, 1, 0, 1800)),
        Err(AdmitError::Refused(Refusal::Distance))
    );
    assert!(m.handoff(late, quote(Buy, 1, 0, 1900)).unwrap().is_some());
}

#[test]
fn original_terms_and_whole_book_band_have_different_windows() {
    let validity = Overlay {
        validity: Finite(Millis(2)),
        ..Overlay::FREE
    };
    let band = Overlay {
        band: Finite(Lots(2)),
        ..Overlay::FREE
    };
    let incompatible = [
        (2, [at(0, Overlay::FREE), at(2, clip(5))]),
        (3, [at(0, Overlay::FREE), at(3, clip(3))]),
        (4, [at(0, Overlay::FREE), at(5, validity)]),
        (5, [at(0, Overlay::FREE), at(5, floor(11))]),
        (6, [at(0, Overlay::FREE), at(6, band)]),
    ];
    let compatible = [
        at(0, Overlay::TOP),
        at(1, gross(2)),
        at(3, gross(2).join(clip(4))),
        at(6, gross(0).join(clip(0))),
        at(7, Overlay::TOP),
    ];
    let mut m = maker::<2>(0, 5, 2);
    assert_eq!(m.install(Millis(0), report(1, &OPEN)), Decision::Installed);
    let q = m.handoff(Millis(0), quote(Buy, 4, 3, 10)).unwrap().unwrap();
    let c = m.handoff(Millis(0), close(Buy, 6)).unwrap().unwrap();
    m.confirm(q, drop_step(Buy, Kind::Quote, 2)).unwrap();
    m.confirm(c, drop_step(Buy, Kind::Close, 5)).unwrap();
    assert_eq!(m.book().ledger().hi(), 3);
    // The close deadline is 2, the quote deadline 5 and the band endpoint 6.
    let now = Millis(1);
    for (revision, segments) in &incompatible {
        assert_eq!(
            m.install(now, report(*revision, segments)),
            Decision::Installed
        );
        assert_eq!(m.mode(), Mode::Restricted, "revision {revision}");
    }
    // Ignore elapsed limits and commitment limits after the respective deadlines.
    assert_eq!(m.install(now, report(7, &compatible)), Decision::Installed);
    assert_eq!(m.mode(), Mode::Normal);
}

#[test]
fn horizon_cut_and_gross_remain_exact_beyond_signed_and_clock_ranges() {
    let max = u64::MAX;
    let now = Millis(max);
    let mut m = maker::<1>(i64::MIN, 0, 1);
    let r = Report {
        published_at: now,
        lease: Millis(0),
        horizon: Millis(max),
        stale: gross(max - 1),
        ..report(1, &OPEN)
    };
    assert_eq!(m.install(now, r), Decision::Installed);
    let id = m
        .handoff(now, quote(Buy, max, max - 1, 0))
        .unwrap()
        .unwrap();
    assert_eq!(m.book().get(id).unwrap().deadline(), 2 * u128::from(max));
    assert_eq!(m.recheck(now), Mode::Normal);
    // The first uncovered instant is now the exact inclusive deadline.
    let shorter = Report {
        revision: 2,
        horizon: Millis(max - 1),
        ..r
    };
    assert_eq!(m.install(now, shorter), Decision::Installed);
    assert_eq!(m.mode(), Mode::Restricted);
    m.confirm(id, drop_step(Buy, Kind::Quote, 1)).unwrap();
    assert_eq!(m.recheck(now), Mode::Normal);
}

#[test]
fn uncertain_delivery_and_timeout_never_release_a_reservation() {
    let mut m = maker::<2>(4, 0, 1);
    assert_eq!(m.install(Millis(10), report(1, &OPEN)), Decision::Installed);
    let id = m.handoff(Millis(10), quote(Buy, 2, 1, 0)).unwrap().unwrap();
    let original = m.book().get(id).unwrap();
    assert_eq!(original.issued_at(), Millis(10));
    assert_eq!(original.deadline(), 12);
    assert_eq!(m.handoff(Millis(11), Action::CancelOrders), Ok(None));
    assert_eq!(
        m.confirm(id, drop_step(Sell, Kind::Quote, 1)),
        Err(Mismatch)
    );
    assert_eq!(m.book().get(id), Some(original));

    m.suspend();
    assert_eq!(m.install(Millis(11), report(2, &OPEN)), Decision::Installed);
    assert_eq!(m.recheck(Millis(11)), Mode::Suspended);
    assert!(m.handoff(Millis(11), close(Sell, 1)).is_err());
    assert_eq!(m.handoff(Millis(11), Action::CancelQuote), Ok(None));
    assert_eq!(m.resume_after_reconciliation(Millis(12)), Mode::Normal);
    assert_eq!(m.recheck(Millis(13)), Mode::Suspended);
    assert_eq!(m.resume_after_reconciliation(Millis(13)), Mode::Suspended);
    assert_eq!(m.book().get(id), Some(original));

    let fill = fill_step(Buy, Kind::Quote, 1);
    m.confirm(id, fill).unwrap();
    assert_eq!(m.book().ledger().position(), 5);
    assert_eq!(m.book().get(id).unwrap().remaining(), Lots(1));
    m.confirm(id, drop_step(Buy, Kind::Quote, 1)).unwrap();
    assert_eq!(m.confirm(id, fill), Err(Mismatch));
    assert_eq!(m.recheck(Millis(13)), Mode::Suspended);
    assert_eq!(m.resume_after_reconciliation(Millis(13)), Mode::Normal);
}

#[test]
fn an_inherited_position_restricts_either_side_and_only_closes_reduce_it() {
    const TIGHT: [maker_risk::Segment; 1] = [at(
        0,
        Overlay {
            band: Finite(Lots(4)),
            ..Overlay::FREE
        },
    )];
    let now = Millis(0);
    for (position, side) in [(5, Sell), (-5, Buy)] {
        let mut m = maker::<3>(position, 0, 1);
        assert_eq!(m.install(now, report(1, &OPEN)), Decision::Installed);
        let reducing = quote(side, 1, 1, 0);
        assert!(m.handoff(now, reducing).unwrap().is_some());
        // The pending quote fits the new limits. The position alone breaks the band.
        assert_eq!(m.install(now, report(2, &TIGHT)), Decision::Installed);
        assert_eq!(m.mode(), Mode::Restricted);
        assert_eq!(
            m.handoff(now, reducing),
            Err(AdmitError::Refused(Refusal::Gross))
        );
        assert!(m.handoff(now, close(side, 1)).unwrap().is_some());
    }
}

#[test]
fn rebuilding_from_the_live_book_frees_both_schedule_buffers() {
    let now = Millis(0);
    let windows = Windows {
        ahead: now,
        buf: now,
    };
    let mut m = maker::<1>(0, 0, 0);
    assert_eq!(m.install(now, report(1, &OPEN)), Decision::Installed);
    let id = m.handoff(now, quote(Buy, 1, 0, 3)).unwrap().unwrap();
    let mut book = m.into_book();

    // A rejected report leaves the old one serving, so the spare buffer is
    // known only at run time.
    let (mut revision, mut serving, mut spare) = (1, OPEN, OPEN);
    for offered in [2, 1, 3, 1] {
        let mut m = Maker::new(book, windows, Overlay::FREE);
        let current = report(revision, &serving);
        assert_eq!(m.install(now, current), Decision::Installed);
        spare[0] = at(0, floor(offered));
        let decision = m.install(now, report(offered, &spare));
        book = m.into_book();
        if decision == Decision::Installed {
            revision = offered;
            std::mem::swap(&mut serving, &mut spare);
        }
    }
    assert_eq!((revision, serving[0]), (3, at(0, floor(3))));
    book.apply(id, drop_step(Buy, Kind::Quote, 1)).unwrap();
    assert_eq!(book.ledger().live(), 0);
}
