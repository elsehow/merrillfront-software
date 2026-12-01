use super::at;
use domain::rate::ReturnRate;
use domain::{id::EventId, symbol::Symbol, time::Timestamp};
use events::{Actor, EventEnvelope, SamplerId, SystemActor};
use sim::{Sampler, view::SimView};
pub struct Tape<'a>(pub &'a [f64]);
impl Sampler for Tape<'_> {
    type PathState = ();
    fn init_path(&self, _: &SimView, _: u64) {}
    fn sample(
        &self,
        _: &SimView,
        _: &mut (),
        t: Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        ["SYNTH_STOCKS", "SYNTH_BONDS"]
            .into_iter()
            .map(|symbol| {
                let event = market::events::MarketEvent::ReturnsObserved {
                    symbol: Symbol::new(symbol),
                    return_: ReturnRate::new(
                        rust_decimal::Decimal::from_f64_retain(
                            self.0[t.months_since(at(0)) as usize],
                        )
                        .unwrap(),
                    ),
                };
                let id = EventId::from_path_local(seed, *counter);
                *counter += 1;
                market::codec::encode(
                    &event,
                    id,
                    t,
                    t,
                    Actor::System(SystemActor::Sampler(SamplerId("synthetic-tape".into()))),
                )
            })
            .collect()
    }
}
