//! Monthly execution order shared by simulation paths.
use std::ops::{ControlFlow, Range};

#[path = "accounts/turn.rs"]
pub(crate) mod scheduled;

/// A month's policy decision, observations, trading, settlement, and reporting.
pub trait Turn {
    type Decision;
    type Draw;
    type Settlement;
    type Error;

    fn decide(&mut self) -> Result<Self::Decision, Self::Error>;
    fn draw(&mut self, decision: &Self::Decision) -> Result<Self::Draw, Self::Error>;
    fn trade(&mut self, decision: &Self::Decision, draw: &Self::Draw) -> Result<(), Self::Error>;
    fn settle(
        &mut self,
        decision: Self::Decision,
        draw: Self::Draw,
    ) -> Result<Self::Settlement, Self::Error>;
    fn close(&mut self, settlement: Self::Settlement) -> Result<ControlFlow<()>, Self::Error>;
}

/// Execute the phases in order, stopping immediately on an error.
pub fn step_turn<T: Turn>(mut turn: T) -> Result<ControlFlow<()>, T::Error> {
    step_turn_in_place(&mut turn)
}

pub(crate) fn step_turn_in_place<T: Turn>(turn: &mut T) -> Result<ControlFlow<()>, T::Error> {
    let decision = turn.decide()?;
    let draw = turn.draw(&decision)?;
    turn.trade(&decision, &draw)?;
    let settlement = turn.settle(decision, draw)?;
    turn.close(settlement)
}

/// Advance through absolute month indices and count each completed month.
pub fn advance<E>(
    months: Range<usize>,
    mut step: impl FnMut(usize) -> Result<ControlFlow<()>, E>,
) -> Result<usize, E> {
    advance_in_place(months, &mut step)
}

/// The month's index and the mutable state carried across months.
pub(crate) trait MonthStep<E> {
    fn step(&mut self, month: usize) -> Result<ControlFlow<()>, E>;
}

impl<E, F: FnMut(usize) -> Result<ControlFlow<()>, E>> MonthStep<E> for F {
    fn step(&mut self, month: usize) -> Result<ControlFlow<()>, E> {
        self(month)
    }
}

pub(crate) fn advance_in_place<E>(
    months: Range<usize>,
    step: &mut impl MonthStep<E>,
) -> Result<usize, E> {
    let mut completed = 0;
    for month in months {
        let stop = step.step(month)?;
        completed += 1;
        match stop {
            ControlFlow::Break(()) => break,
            ControlFlow::Continue(()) => {}
        }
    }
    Ok(completed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha256};

    #[test]
    fn monthly_proof_is_about_this_driver_and_account_adapter() {
        check_translation(
            "Monthly",
            &[
                "crates/sim/src/runner/monthly.rs",
                "crates/sim/src/runner/accounts.rs",
                "crates/sim/src/runner/accounts/turn.rs",
                "crates/sim/src/runner/accounts/settlement.rs",
                "crates/sim/src/account_ledger.rs",
                "crates/sim/src/account_ledger/holdings.rs",
                "crates/sim/src/account_ledger/order.rs",
                "spec/Merrillfront/Simulator/Run/Monthly.lean",
            ],
        );
    }

    fn check_translation(module: &str, files: &[&str]) {
        let shared = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let manifest = shared.join(format!(
            "spec/Merrillfront/Simulator/Run/{module}.sha256.toml"
        ));
        let hashes: std::collections::BTreeMap<String, String> =
            toml::from_str(&std::fs::read_to_string(manifest).unwrap()).unwrap();
        assert_eq!(hashes.len(), files.len());
        for &file in files {
            let bytes = std::fs::read(shared.join(file)).unwrap();
            assert_eq!(
                hashes[file],
                format!("{:x}", Sha256::digest(&bytes)),
                "{file} changed. Run sh shared/spec/Merrillfront/Simulator/Run/extract.sh",
            );
        }
    }

    struct RecordedTurn<'a> {
        phases: &'a mut Vec<&'static str>,
        reject_trade: bool,
    }

    impl Turn for RecordedTurn<'_> {
        type Decision = i32;
        type Draw = i32;
        type Settlement = i32;
        type Error = &'static str;

        fn decide(&mut self) -> Result<Self::Decision, Self::Error> {
            self.phases.push("decide");
            Ok(3)
        }

        fn draw(&mut self, decision: &Self::Decision) -> Result<Self::Draw, Self::Error> {
            self.phases.push("draw");
            Ok(decision + 4)
        }

        fn trade(
            &mut self,
            decision: &Self::Decision,
            draw: &Self::Draw,
        ) -> Result<(), Self::Error> {
            self.phases.push("trade");
            assert_eq!((*decision, *draw), (3, 7));
            if self.reject_trade {
                return Err("trade refused");
            }
            Ok(())
        }

        fn settle(
            &mut self,
            decision: Self::Decision,
            draw: Self::Draw,
        ) -> Result<Self::Settlement, Self::Error> {
            self.phases.push("settle");
            Ok(decision + draw)
        }

        fn close(&mut self, settlement: Self::Settlement) -> Result<ControlFlow<()>, Self::Error> {
            self.phases.push("close");
            assert_eq!(settlement, 10);
            Ok(ControlFlow::Break(()))
        }
    }

    #[test]
    fn monthly_phases_run_in_order_and_terminal_month_counts() {
        let mut phases = Vec::new();
        let completed = advance(2..5, |month| {
            assert_eq!(month, 2);
            step_turn(RecordedTurn {
                phases: &mut phases,
                reject_trade: false,
            })
        });
        assert_eq!(completed, Ok(1));
        assert_eq!(phases, ["decide", "draw", "trade", "settle", "close"]);
    }

    #[test]
    fn refusal_stops_remaining_phases_and_months() {
        let mut phases = Vec::new();
        let completed = advance(2..5, |month| {
            assert_eq!(month, 2);
            step_turn(RecordedTurn {
                phases: &mut phases,
                reject_trade: true,
            })
        });
        assert_eq!(completed, Err("trade refused"));
        assert_eq!(phases, ["decide", "draw", "trade"]);
    }
}
