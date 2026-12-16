//! The service sends the times when limits change. Each maker decides how early
//! to apply them, since quotes and settlement can take longer on some venues.

use maker_risk::{Millis, Segment};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrajectoryPacket {
    /// The maker measures the report's age from publication. A delayed packet
    /// has already used up part of its lease when it arrives.
    pub published_at: Millis,
    /// Each segment takes effect at `Segment::from` and lasts until the next
    /// segment starts. The last segment stays in force. Beyond the forecast
    /// horizon the maker also applies its fallback limits.
    pub segments: Vec<Segment>,
}
