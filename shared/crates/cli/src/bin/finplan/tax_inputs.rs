//! Shared authored tax inputs for detailed scoring and the fast planner.
use anyhow::Context;
use domain::currency::{CAD, Currency, USD};
use domain::id::MemberId;
use rust_decimal::Decimal;
use std::collections::BTreeMap;
use tax::ca::CaLossCarryforward;

/// Seed the tax-loss carryovers from the plan YAML.
///
/// Per-member CA net-capital-loss carryforward (ADR 0045 §3): Canada files
/// per-individual, so each member's bank is seeded + threaded separately. The
/// config map is keyed by member NAME; resolve each name to its canonical
/// `MemberId` via the loader's `members_by_name` (the same resolution the
/// loader uses for `AccountSpec.owner`). Names absent from the household are
/// an error; members absent from the config map simply have no entry
/// (`settle_year` defaults missing members to $0).
///
/// US §1212 capital-loss carryover (nqt Task 5): single household-level seed
/// (MFJ-joint), not per-member — short/long buckets from the household.yaml
/// `us_capital_loss_carryover` field, mirroring the CA seed's f64→Decimal
/// conversion. Seed from the configured fields, never a hardcoded zero.
#[allow(clippy::type_complexity)]
pub(crate) fn seed_loss_carryovers(
    authored: &plan_loader::schema::Plan,
    members_by_name: &std::collections::HashMap<String, MemberId>,
) -> anyhow::Result<(
    BTreeMap<MemberId, CaLossCarryforward>,
    tax::us::loss_carryover::UsCapitalLossCarryover,
)> {
    let mut initial_ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward> = BTreeMap::new();
    for (name, &amount) in &authored.ca_net_capital_loss_carryforward {
        let member = *members_by_name.get(name).ok_or_else(|| {
            anyhow::anyhow!(
                "ca_net_capital_loss_carryforward names member '{}' not in the household",
                name
            )
        })?;
        let dec = Decimal::try_from(amount).with_context(|| {
            format!("ca_net_capital_loss_carryforward[{name}] ({amount}) is not a finite decimal")
        })?;
        initial_ca_loss_banks.insert(member, CaLossCarryforward::new(Currency::<CAD>::new(dec)));
    }
    let us_st = Decimal::try_from(authored.us_capital_loss_carryover.short_term)
        .context("us_capital_loss_carryover.short_term is not a finite decimal")?;
    let us_lt = Decimal::try_from(authored.us_capital_loss_carryover.long_term)
        .context("us_capital_loss_carryover.long_term is not a finite decimal")?;
    let initial_us_carryover = tax::us::loss_carryover::UsCapitalLossCarryover::new(
        Currency::<USD>::new(us_st),
        Currency::<USD>::new(us_lt),
    );
    Ok((initial_ca_loss_banks, initial_us_carryover))
}
