use maker_risk::MakerSide::Buy;
use maker_risk::book::Book;
use maker_risk::{Action, CentiBp, Kind, Lots, Millis, Overlay, Segment, Step, Windows};
use risk_calendar_service::handoff::{Decision, Maker, Mode, Report};

const HANDOFF: Millis = Millis(23_000);
const VALIDITY: Millis = Millis(999);
const BUF: Millis = Millis(1_000);
const BID: Action = Action::Quote {
    side: Buy,
    size: Lots(1),
    validity: VALIDITY,
    distance: CentiBp(1_800),
};
const REPORT: Report<'static> = Report {
    revision: 1,
    segments: &[Segment {
        from: Millis(0),
        overlay: Overlay::FREE,
    }],
    published_at: HANDOFF,
    lease: Millis(30_000),
    horizon: Millis(30_000),
    stale: Overlay::TOP,
};

fn maker() -> Maker<'static, 2> {
    let windows = Windows {
        ahead: Millis(0),
        buf: BUF,
    };
    let mut m = Maker::new(Book::new(0), windows, Overlay::FREE);
    assert_eq!(m.install(HANDOFF, REPORT), Decision::Installed);
    m
}

#[test]
fn venue_delay_consumes_the_settlement_buffer() {
    let mut m = maker();
    let id = m.handoff(HANDOFF, BID).unwrap().unwrap();
    let original = m.book().get(id).unwrap();
    assert_eq!(original.issued_at(), HANDOFF);
    assert_eq!(original.deadline(), 24_999);

    // The venue starts validity on acceptance and may need the full buffer afterward.
    let accepted = Millis(23_001);
    let expiry = accepted.0 + VALIDITY.0;
    let latest_settlement = Millis(expiry + BUF.0);
    assert_eq!(original.deadline() - u128::from(expiry), 999);
    assert_eq!(latest_settlement, Millis(25_000));
    assert_eq!(u128::from(latest_settlement.0), original.deadline() + 1);

    // The caller cannot guarantee A2 for this bid.
    m.suspend();
    let newer = Report {
        revision: 2,
        published_at: accepted,
        ..REPORT
    };
    assert_eq!(m.install(accepted, newer), Decision::Installed);
    assert_eq!(m.mode(), Mode::Suspended);
    assert!(m.handoff(accepted, BID).is_err());
    assert_eq!(m.handoff(accepted, Action::CancelQuote), Ok(None));
    assert_eq!(m.book().get(id), Some(original));

    assert_eq!(m.recheck(latest_settlement), Mode::Suspended);
    assert_eq!(m.book().get(id), Some(original));
    let fill = Step::Fill {
        side: Buy,
        kind: Kind::Quote,
        size: Lots(1),
    };
    m.confirm(id, fill).unwrap();
    assert_eq!(m.book().ledger().position(), 1);
    assert_eq!(m.recheck(latest_settlement), Mode::Suspended);
    assert_eq!(
        m.resume_after_reconciliation(latest_settlement),
        Mode::Normal
    );
    assert!(m.handoff(latest_settlement, BID).unwrap().is_some());
}

#[test]
fn confirmed_non_send_releases_only_its_own_reservation() {
    let mut m = maker();
    let sent = m.handoff(HANDOFF, BID).unwrap().unwrap();
    let original = m.book().get(sent).unwrap();
    let unsent = m.handoff(HANDOFF, BID).unwrap().unwrap();
    assert_eq!(m.book().ledger().live(), 2);

    // Transport confirms that the second bid never left the sender.
    let drop = Step::Drop {
        side: Buy,
        kind: Kind::Quote,
        size: Lots(1),
    };
    m.confirm(unsent, drop).unwrap();
    assert_eq!(m.book().get(unsent), None);
    assert_eq!(m.book().get(sent), Some(original));
    assert_eq!(m.book().ledger().live(), 1);
    assert_eq!(m.book().ledger().position(), 0);
    assert_eq!(m.mode(), Mode::Normal);
}
