//! Forced-death sampler + market-then-death chain (gr9g — P1 life
//! turn-placement).
//!
//! Lifted from the per-test copies in
//! `strategy/tests/{annuity,life}_cash_mechanics.rs` (the reusable seam those
//! tests independently grew). Forcing death via the SAMPLER — not a prior-log
//! inject — is load-bearing: `HouseholdSnapshot::from_log` does not date-gate
//! `MemberDeceased`, so a prior-log death would mark the member dead from path
//! init. The sampler emits `MemberDeceased` at exactly `death_month`, folded by
//! the runner at step 1 that turn.

use domain::currency::{Currency, USD};
use domain::id::{EventId, HouseholdId, MemberId};
use domain::time::Timestamp;
use events::{Actor, SystemActor};
use rust_decimal::Decimal;

/// A deterministic sampler that emits ONE `MemberDeceased` for `member` at
/// month-offset `death_month` from the horizon start (folded at step 1 that
/// turn). Emits nothing on other turns / when `death_month` is `None`.
pub struct ForcedDeathSampler {
    pub household: HouseholdId,
    pub member: MemberId,
    pub death_month: Option<usize>,
}

impl sim::sampler::Sampler for ForcedDeathSampler {
    type PathState = ();
    fn init_path(&self, _v: &sim::view::SimView, _s: u64) {}
    fn sample(
        &self,
        v: &sim::view::SimView,
        _s: &mut (),
        t: Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<events::EventEnvelope> {
        let Some(dm) = self.death_month else {
            return Vec::new();
        };
        let m = t.months_since(v.horizon().start_at) as usize;
        if m != dm {
            return Vec::new();
        }
        let id = EventId::from_path_local(seed, *counter);
        *counter += 1;
        vec![plan::codec::household::encode(
            &plan::HouseholdEvent::MemberDeceased {
                household: self.household,
                member: self.member,
                wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
            },
            id,
            t,
            t,
            Actor::System(SystemActor::InitialPlanIngest),
        )]
    }
}

/// A market sampler + a forced-death sampler: like the joint chain, each
/// month opens with the market's opening level and, once it is decided,
/// draws the death and then the market.
/// Used by the P1-life turn-placement probe, which needs a SPECIFIC death month
/// to assert the proceeds `ExogenousCredit` lands at the right turn (the
/// high-hazard joint chain gives deaths but not a controlled month).
pub struct MarketPlusDeath {
    pub market: sim::BlockBootstrapSampler,
    pub death: ForcedDeathSampler,
}

impl sim::sampler_chain::SamplerChain for MarketPlusDeath {
    type PathState = <sim::BlockBootstrapSampler as sim::sampler::Sampler>::PathState;
    fn init_path(&self, v: &sim::view::SimView, seed: u64) -> Self::PathState {
        sim::sampler::Sampler::init_path(&self.market, v, seed)
    }
    fn opening(
        &self,
        v: &sim::view::SimView,
        s: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<events::EventEnvelope> {
        sim::sampler::Sampler::opening(&self.market, v, s, t, seed, counter)
    }
    fn fire(
        &self,
        v: &sim::view::SimView,
        s: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<events::EventEnvelope> {
        let mut unit = ();
        let mut out = sim::sampler::Sampler::sample(&self.death, v, &mut unit, t, seed, counter);
        out.extend(sim::sampler::Sampler::sample(
            &self.market,
            v,
            s,
            t,
            seed,
            counter,
        ));
        out
    }
}
