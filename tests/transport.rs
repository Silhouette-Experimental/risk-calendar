mod common;

use common::{OPEN, drop_step, fill_step, maker, quote};
use maker_risk::MakerSide::Buy;
use maker_risk::{Action, Kind, Millis, Overlay};
use risk_calendar::handoff::{Decision, Maker, Mode, Report};

const HANDOFF: Millis = Millis(23_000);
const VALIDITY: u64 = 999;
const BUF: u64 = 1_000;
const BID: Action = quote(Buy, 1, VALIDITY, 1_800);
const REPORT: Report<'static> = Report {
    revision: 1,
    segments: &OPEN,
    published_at: HANDOFF,
    lease: Millis(30_000),
    horizon: Millis(30_000),
    stale: Overlay::TOP,
};

fn ready() -> Maker<'static, 2> {
    let mut m = maker(0, 0, BUF);
    assert_eq!(m.install(HANDOFF, REPORT), Decision::Installed);
    m
}

#[test]
fn venue_delay_consumes_the_settlement_buffer() {
    let mut m = ready();
    let id = m.handoff(HANDOFF, BID).unwrap().unwrap();
    let original = m.book().get(id).unwrap();
    assert_eq!(original.issued_at(), HANDOFF);
    assert_eq!(original.deadline(), 24_999);

    let accepted = Millis(23_001);
    let expiry = accepted.0 + VALIDITY;
    let latest_settlement = Millis(expiry + BUF);
    assert_eq!(original.deadline() - u128::from(expiry), 999);
    assert_eq!(latest_settlement, Millis(25_000));
    assert_eq!(u128::from(latest_settlement.0), original.deadline() + 1);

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
    m.confirm(id, fill_step(Buy, Kind::Quote, 1)).unwrap();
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
    let mut m = ready();
    let sent = m.handoff(HANDOFF, BID).unwrap().unwrap();
    let original = m.book().get(sent).unwrap();
    let unsent = m.handoff(HANDOFF, BID).unwrap().unwrap();
    assert_eq!(m.book().ledger().live(), 2);

    m.confirm(unsent, drop_step(Buy, Kind::Quote, 1)).unwrap();
    assert_eq!(m.book().get(unsent), None);
    assert_eq!(m.book().get(sent), Some(original));
    assert_eq!(m.book().ledger().live(), 1);
    assert_eq!(m.book().ledger().position(), 0);
    assert_eq!(m.mode(), Mode::Normal);
}
