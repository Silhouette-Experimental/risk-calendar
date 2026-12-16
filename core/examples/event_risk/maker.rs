//! `MakerEnvelope` keeps the ledger and the latest event schedule for one asset.
//! The volatility guard and operator override change only when we update them,
//! so each needs just its current limits. The calendar can also tighten limits
//! while a quote is still open.

use maker_risk::{
    Action, Admitted, Ledger, Millis, Mismatch, Overlay, Refusal, Source, Stamp, Step, Trajectory,
    Windows, admit,
};

use crate::wire::TrajectoryPacket;

#[derive(Clone, Copy, Debug)]
pub struct EnvelopeConfig {
    /// How far ahead to check inventory and how long settlement can take.
    pub windows: Windows,
    /// The maximum age of a report before the maker applies the fallback.
    pub lease: Millis,
    /// How far into the future the report covers, measured from publication.
    /// Even a fresh report might not cover the whole settlement window.
    pub horizon: Millis,
    /// These limits supplement the schedule if the lease expires or a check
    /// looks beyond the forecast horizon.
    pub stale: Overlay,
}

pub struct MakerEnvelope {
    cfg: EnvelopeConfig,
    base: Overlay,
    vol_guard: Overlay,
    override_now: Overlay,
    event_packet: Option<TrajectoryPacket>,
    // If this counter changes after admission, a sender knows the maker has
    // received new limits since it checked the action.
    applied: u64,
    ledger: Ledger,
}

impl MakerEnvelope {
    pub fn new(cfg: EnvelopeConfig, base: Overlay, ledger: Ledger) -> Self {
        Self {
            cfg,
            base,
            vol_guard: Overlay::FREE,
            override_now: Overlay::FREE,
            event_packet: None,
            applied: 0,
            ledger,
        }
    }

    pub fn on_event_packet(&mut self, packet: TrajectoryPacket) -> bool {
        // `Trajectory::new` requires a first entry at zero and strictly increasing
        // start times. An invalid update leaves the previous packet and its original
        // lease in place. The example assumes reports arrive in order.
        if Trajectory::new(&packet.segments).is_none() {
            return false;
        }
        self.event_packet = Some(packet);
        self.applied += 1;
        true
    }

    pub fn set_vol_guard(&mut self, overlay: Overlay) {
        self.vol_guard = overlay;
        self.applied += 1;
    }

    pub fn set_override(&mut self, overlay: Overlay) {
        self.override_now = overlay;
        self.applied += 1;
    }

    // A fill or cancellation can be partial, but it cannot exceed the amount
    // still pending on that side for that kind of order. A mismatch means the
    // caller needs to reconcile the ledger before quoting again.
    pub fn apply_step(&mut self, step: Step) -> Result<(), Mismatch> {
        self.ledger = self.ledger.clone().apply(step)?;
        Ok(())
    }

    pub fn ledger(&self) -> &Ledger {
        &self.ledger
    }

    pub fn propose(
        &mut self,
        now: Millis,
        action: Action,
        dispatch_by: Millis,
    ) -> Result<Admitted, Refusal> {
        // A quote can satisfy the volatility guard's distance requirement
        // and still exceed the operator's size limit.
        let local = self.base.join(self.vol_guard).join(self.override_now);

        // Until the first valid packet arrives we don't know whether a halt
        // is in effect. The example uses TOP as its fallback, so we can't trade.
        let scheduled = match &self.event_packet {
            None => self.cfg.stale,
            Some(pkt) => {
                // The packet owns the segment list. `Trajectory` borrows it for
                // this proposal. `Source` pairs it with the maker's rules for
                // how long to trust the report.
                let trajectory = Trajectory::new(&pkt.segments).ok_or(Refusal::Overflow)?;
                let source = Source {
                    trajectory,
                    published_at: pkt.published_at,
                    lease: self.cfg.lease,
                    horizon: self.cfg.horizon,
                    stale: self.cfg.stale,
                };
                // A close has no quote lifetime, so its clip check looks ahead
                // only through settlement. Its fill can still change inventory,
                // so the position band uses the same window as for a quote.
                source.overlay_for(now, self.cfg.windows, &action)
            }
        };

        // `join` keeps the smaller cap and the larger distance floor. A quote
        // must pass both sets of limits, even when they reflect the same event.
        let effective = local.join(scheduled);
        // `dispatch_by` is the deadline for sending the action. A sender would
        // check the deadline and update counter before dispatch. We omit the
        // network send and supply the venue's responses in main.rs.
        let stamp = Stamp {
            applied: self.applied,
            dispatch_by,
        };
        // `admit` calls `fits` before reserving the full size of a quote or close.
        // The next proposal must count that size even if no fill has arrived yet.
        // A refusal leaves the ledger unchanged.
        admit(&effective, &mut self.ledger, action, stamp)
    }
}
