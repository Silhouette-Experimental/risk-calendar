#![allow(dead_code)]

use maker_risk::Bound::Finite;
use maker_risk::{
    Action, Book, CentiBp, Kind, Lots, MakerSide, Millis, Overlay, Segment, Step, Windows,
};
use risk_calendar::handoff::{Maker, Report};

pub const OPEN: [Segment; 1] = [Segment {
    from: Millis(0),
    overlay: Overlay::FREE,
}];

pub const fn at(ms: u64, overlay: Overlay) -> Segment {
    Segment {
        from: Millis(ms),
        overlay,
    }
}

pub const fn gross(size: u64) -> Overlay {
    Overlay {
        gross: Finite(Lots(size)),
        ..Overlay::FREE
    }
}

pub const fn clip(size: u64) -> Overlay {
    Overlay {
        clip: Finite(Lots(size)),
        ..Overlay::FREE
    }
}

pub const fn floor(distance: u64) -> Overlay {
    Overlay {
        distance: Finite(CentiBp(distance)),
        ..Overlay::FREE
    }
}

pub const fn report(revision: u64, segments: &[Segment]) -> Report<'_> {
    Report {
        revision,
        segments,
        published_at: Millis(0),
        lease: Millis(u64::MAX),
        horizon: Millis(u64::MAX),
        stale: Overlay::TOP,
    }
}

pub fn maker<'a, const N: usize>(position: i64, ahead: u64, buf: u64) -> Maker<'a, N> {
    Maker::new(
        Book::new(position),
        Windows {
            ahead: Millis(ahead),
            buf: Millis(buf),
        },
        Overlay::FREE,
    )
}

pub const fn quote(side: MakerSide, size: u64, validity: u64, distance: u64) -> Action {
    Action::Quote {
        side,
        size: Lots(size),
        validity: Millis(validity),
        distance: CentiBp(distance),
    }
}

pub const fn close(side: MakerSide, size: u64) -> Action {
    Action::Close {
        side,
        size: Lots(size),
    }
}

pub const fn fill_step(side: MakerSide, kind: Kind, size: u64) -> Step {
    Step::Fill {
        side,
        kind,
        size: Lots(size),
    }
}

pub const fn drop_step(side: MakerSide, kind: Kind, size: u64) -> Step {
    Step::Drop {
        side,
        kind,
        size: Lots(size),
    }
}
