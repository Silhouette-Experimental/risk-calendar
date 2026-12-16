//! Report installation, handoff and settlement for the event risk service.

pub mod handoff;

pub use handoff::{Decision, Maker, Mode, Report};
