//! Monthly execution order shared by simulation paths.
use std::ops::{ControlFlow, Range};

/// A month's policy decision, trading, observations, settlement, and reporting.
pub trait Turn {
    type Decision;
    type Draw;
    type Settlement;
    type Error;

    fn decide(&mut self) -> Result<Self::Decision, Self::Error>;
    fn trade(&mut self, decision: &Self::Decision) -> Result<(), Self::Error>;
    fn draw(&mut self, decision: &Self::Decision) -> Result<Self::Draw, Self::Error>;
    fn settle(
        &mut self,
        decision: Self::Decision,
        draw: Self::Draw,
    ) -> Result<Self::Settlement, Self::Error>;
    fn close(&mut self, settlement: Self::Settlement) -> Result<ControlFlow<()>, Self::Error>;
}

/// Execute the phases in order, stopping immediately on an error.
pub fn step_turn<T: Turn>(mut turn: T) -> Result<ControlFlow<()>, T::Error> {
    let decision = turn.decide()?;
    turn.trade(&decision)?;
    let draw = turn.draw(&decision)?;
    let settlement = turn.settle(decision, draw)?;
    turn.close(settlement)
}

/// Advance through absolute month indices and count each completed month.
pub fn advance<E>(
    months: Range<usize>,
    mut step: impl FnMut(usize) -> Result<ControlFlow<()>, E>,
) -> Result<usize, E> {
    let mut completed = 0;
    for month in months {
        let stop = step(month)?;
        completed += 1;
        if stop.is_break() {
            break;
        }
    }
    Ok(completed)
}

#[cfg(test)]
mod tests {
    use super::*;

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

        fn trade(&mut self, decision: &Self::Decision) -> Result<(), Self::Error> {
            self.phases.push("trade");
            assert_eq!(*decision, 3);
            if self.reject_trade {
                return Err("trade refused");
            }
            Ok(())
        }

        fn draw(&mut self, decision: &Self::Decision) -> Result<Self::Draw, Self::Error> {
            self.phases.push("draw");
            Ok(decision + 4)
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
        assert_eq!(phases, ["decide", "trade", "draw", "settle", "close"]);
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
        assert_eq!(phases, ["decide", "trade"]);
    }
}
