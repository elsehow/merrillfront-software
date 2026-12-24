use super::{BTreeMap, Basket, Decimal, Receipt, ledger::SoldLot};
use books::postings::{RATE, convert};
use cashflow::TaxFacet;
use portfolio::units::{cents, from_cents};
use rust_decimal::prelude::ToPrimitive;
use serde::{Deserialize, Serialize};
use tax::engine::trial::{Trial, TrialYear, trial_with_sales};
use tax::engine::{
    Sale,
    figures::{dollars, signed_cents},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct TaxContext {
    pub owner_index: usize,
    pub owner_evidenced: bool,
    pub reference: Trial,
    pub low: Option<Trial>,
    pub high: Option<Trial>,
    pub native_basis: BTreeMap<usize, CanadianBasis>,
    pub buy_pools: BTreeMap<String, String>,
    pub provenance: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct CanadianBasis {
    pub pool: String,
    /// Reference, low gain and high gain assumptions for the opening CAD cost.
    pub costs_cad: [Decimal; 3],
}

#[derive(Serialize)]
pub struct SaleSourcing {
    pub canadian_gain_usd: Decimal,
    pub treaty_gain_usd: Decimal,
    pub foreign_loss_usd: Decimal,
    pub domestic_loss_usd: Decimal,
    pub estimated_payments: usize,
}

#[derive(Serialize)]
pub struct AnnualScenario {
    /// Selling owner's full-year amounts before the loss limitation, including carry.
    pub sourcing: SaleSourcing,
    pub before: TrialYear,
    pub after: TrialYear,
    pub sale_gain_cad: Decimal,
    pub incremental_household_tax_usd: Decimal,
}

#[derive(Serialize)]
pub struct TaxReceipt {
    pub reference: AnnualScenario,
    pub low: Option<AnnualScenario>,
    pub high: Option<AnnualScenario>,
    pub tax_owner_index: usize,
    pub usd_per_cad: Decimal,
    pub owner_evidenced: bool,
    pub sale_gain_st_usd: Decimal,
    pub sale_gain_lt_usd: Decimal,
    pub provenance: String,
}

impl TaxContext {
    pub(super) fn validate(&self, as_of_year: i32) -> Result<(), String> {
        if self.owner_index >= self.reference.people.len()
            || self.owner_index >= 2
            || self.reference.usd_per_cad < Decimal::new(1, 6)
            || self.reference.usd_per_cad > Decimal::from(1_000_000)
            || self.provenance.trim().is_empty()
            || self.native_basis.values().any(|b| {
                b.pool.is_empty()
                    || b.costs_cad
                        .iter()
                        .any(|v| *v < Decimal::ZERO || *v > super::AMOUNT_LIMIT)
            })
        {
            return Err("Invalid tax owner, FX, provenance or Canadian basis evidence".into());
        }
        for scenario in [Some(&self.reference), self.low.as_ref(), self.high.as_ref()]
            .into_iter()
            .flatten()
        {
            if scenario.year != as_of_year
                || scenario.usd_per_cad != self.reference.usd_per_cad
                || scenario.joint != self.reference.joint
                || scenario.people.iter().map(|p| p.born).ne(self
                    .reference
                    .people
                    .iter()
                    .map(|p| p.born))
            {
                return Err(
                    "Annual tax scenarios must describe the same tax year, owners and valuation FX"
                        .into(),
                );
            }
        }
        Ok(())
    }

    /// The US dollars one Canadian dollar buys, over `books::postings::RATE`: the
    /// stated rate to twelve decimals, for the rule and the books alike. Zero, at
    /// which nothing converts, when it does not fit.
    pub(crate) fn rate(&self) -> u64 {
        (self.reference.usd_per_cad.checked_mul((RATE as u64).into()))
            .and_then(|rate| rate.round().to_u64())
            .unwrap_or(0)
    }

    /// `usd`, in whole cents, in Canadian dollars to the nearest cent.
    pub(super) fn in_cad(&self, usd: Decimal) -> Result<Decimal, String> {
        let cad =
            convert(cents(usd.abs())?, self.rate()).ok_or("CAD value exceeds the cent book")?;
        let cad = from_cents(cad);
        Ok(if usd < Decimal::ZERO { -cad } else { cad })
    }

    /// The Canadian pool a purchase of `symbol` joins: the one stated for it,
    /// else its own.
    pub(crate) fn buy_pool<'a>(&'a self, symbol: &'a str) -> &'a str {
        self.buy_pools.get(symbol).map_or(symbol, String::as_str)
    }

    pub(super) fn covers_book(&self, count: usize) -> bool {
        self.native_basis.len() == count && (0..count).all(|i| self.native_basis.contains_key(&i))
    }
}

/// The year's tax with the basket and without it, in each stated scenario.
pub(super) fn assess(
    t: &TaxContext,
    basket: &Basket,
    sells: &[SoldLot],
    out: &mut Receipt,
) -> Result<Option<TaxReceipt>, String> {
    if sells.iter().any(|sale| sale.ca_gain_cad.is_none()) {
        out.unsupported("Native CAD basis coverage is incomplete. An annual assessment with these sales was skipped.");
        return Ok(None);
    }
    if !sells.is_empty() || !basket.buys.is_empty() {
        out.unsupported("Annual pricing excludes CAD tax on disposition of pre-existing USD cash without its native cash basis.");
    }
    let mut st = Decimal::ZERO;
    let mut lt = Decimal::ZERO;
    let mut ca = [Decimal::ZERO; 3];
    for sale in sells {
        if sale.long_term {
            lt += sale.tax_gain_usd;
        } else {
            st += sale.tax_gain_usd;
        }
        for (total, gain) in ca.iter_mut().zip(
            sale.ca_gain_cad
                .ok_or("Missing verified native CAD disposition")?,
        ) {
            *total += gain;
        }
    }
    if !sells.is_empty() {
        out.unsupported("Stock sale sourcing estimates Canadian tax per sale using positive Canadian gains after annual netting. Opening aggregates and loss carryovers lack sale evidence.");
    }
    let assessment = |base: &Trial, index: usize| -> Result<AnnualScenario, String> {
        let ca_gain = ca[index];
        let mut sales = vec![Vec::new(); base.people.len()];
        for sale in sells {
            let gain = sale
                .ca_gain_cad
                .ok_or("Missing verified native CAD disposition")?[index];
            let us = signed_cents(sale.tax_gain_usd);
            sales[t.owner_index].push(Sale::projection(
                us,
                signed_cents(gain * base.usd_per_cad),
                if sale.long_term { us } else { 0 },
            ));
        }
        let mut with_trades = base.clone();
        let owner = &mut with_trades.people[t.owner_index];
        owner.us.extend([
            (TaxFacet::RealizedSTCGUS, st),
            (TaxFacet::RealizedLTCGUS, lt),
        ]);
        owner.canada.push((TaxFacet::RealizedGainCA, ca_gain));
        let (before, _) = trial_with_sales(base, &[]).map_err(|e| e.to_string())?;
        let (after, sources) = trial_with_sales(&with_trades, &sales).map_err(|e| e.to_string())?;
        let owner = sources[t.owner_index];
        Ok(AnnualScenario {
            sourcing: SaleSourcing {
                canadian_gain_usd: dollars(owner.canadian_gain),
                treaty_gain_usd: dollars(owner.treaty_gain),
                foreign_loss_usd: dollars(owner.foreign_loss),
                domestic_loss_usd: dollars(owner.domestic_loss),
                estimated_payments: owner.estimated,
            },
            incremental_household_tax_usd: after.tax - before.tax,
            before,
            after,
            sale_gain_cad: ca_gain,
        })
    };
    Ok(Some(TaxReceipt {
        reference: assessment(&t.reference, 0)?,
        low: t.low.as_ref().map(|base| assessment(base, 1)).transpose()?,
        high: t
            .high
            .as_ref()
            .map(|base| assessment(base, 2))
            .transpose()?,
        tax_owner_index: t.owner_index,
        usd_per_cad: t.reference.usd_per_cad,
        owner_evidenced: t.owner_evidenced,
        sale_gain_st_usd: st,
        sale_gain_lt_usd: lt,
        provenance: t.provenance.clone(),
    }))
}
