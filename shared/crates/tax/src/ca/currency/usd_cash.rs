//! Custody for explicitly admitted individual capital USD cash, with its
//! owner-wide nominal CAD cost. Uses the same ACB primitive as securities.
//! Authority: ITA §39(1.1), §40(1), §47(1); CRA IT-95R paragraph 13 describes
//! spending/conversion versus transfers between deposits (archived guidance).
//! <https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-39.html>
//! <https://www.canada.ca/en/revenue-agency/services/forms-publications/publications/it95r/archived-foreign-exchange-gains-losses.html>
//!
//! Admission must establish tax ownership, capital treatment, complete pooled
//! USD custody and sourced historical cost. A broker's ending balance/FX is
//! not that evidence. No trusts, business cash, debt, sheltered cash, CAD cash
//! or US foreign-currency treatment are inferred. Operations take nominal
//! currency units and source-valued proceeds, never real portfolio dollars.
use crate::ca::acb::AcbProjection;
use crate::quantity::{ExactCurrency, ExactQuantity, ExactUnits, cents_as_decimal, exact_cents};
use domain::{
    currency::{CAD, Currency, USD},
    id::{AccountId, MemberId},
    quantity::{Quantity, UnitTag},
    time::Date,
};
use rust_decimal::Decimal;
use std::collections::BTreeMap;

pub mod archive;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Dollar;
impl UnitTag for Dollar {
    fn label() -> &'static str {
        "nominal USD"
    }
}
const PROPERTY: &str = "USD cash";

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Custody<Q = Currency<USD>> {
    pub owner: MemberId,
    pub units: Q,
}

/// Live custody uses exact nominal units; opening evidence remains Decimal.
pub type Held = Custody<ExactCurrency<USD>>;

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct Book {
    custody: BTreeMap<AccountId, Held>,
    costs: AcbProjection<Dollar>,
}

/// Raw currency disposition, before annual netting, allowance and inclusion.
/// Tax projection applies those rules once across all admitted currency facts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Disposition {
    pub account: AccountId,
    pub owner: MemberId,
    pub units: ExactCurrency<USD>,
    pub proceeds: Currency<CAD>,
    pub cost: Currency<CAD>,
    pub gain: Currency<CAD>,
}

impl Disposition {
    /// Tax-only observation: cash has already moved in the custody ledger.
    /// Nominal CAD avoids inflating historical cost or applying spot FX twice.
    /// CurrencyCapitalGainCA is ignored by the US return (USD functional cash).
    /// Observation for ITA §39(1.1); annual netting and allowance are applied downstream.
    pub fn tax_observation(&self, id: smol_str::SmolStr, at: Date) -> cashflow::CashflowEvent {
        cashflow::CashflowEvent::IncomeObserved {
            id,
            category: "currency-disposition".into(),
            member: self.owner,
            amount: Currency::<USD>::new(self.gain.amount()),
            at,
            facets: cashflow::FacetBag {
                category: cashflow::CategoryFacet::TaxObservation,
                tax: cashflow::TaxFacet::CurrencyCapitalGainCA,
                currency: cashflow::CurrencyFacet::Cad,
                path_dependence: cashflow::PathDependenceFacet::Nominal,
                social_insurance: Default::default(),
            },
        }
    }
}

impl Book {
    /// Stable evidence binding for ITA §39(1.1) / §47 accounting, not tax admission.
    pub fn named_binding<'a>(
        &'a self,
        names: &'a crate::custody_identity::Names,
    ) -> Result<impl serde::Serialize + 'a, &'static str> {
        names.validate()?;
        let Self { custody, costs } = self;
        let custody = custody
            .iter()
            .map(|(account, held)| {
                let Custody { owner, units } = held;
                Ok((names.account(*account)?, (names.member(*owner)?, units)))
            })
            .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
        Ok((custody, costs.named_binding(names)?))
    }

    /// Explicit opening custody plus ONE independently sourced nominal cost
    /// for each owner's entire USD pool. Costs are not allocated per account.
    /// Zero-balance owners require an explicit zero cost, so omitted evidence
    /// is never silently replaced by a zero-basis assumption.
    /// Initializes admitted ITA §39(1.1) currency custody with ITA §47 pooled costs.
    pub fn from_opening(
        custody: BTreeMap<AccountId, Custody>,
        owner_costs: &BTreeMap<MemberId, Currency<CAD>>,
    ) -> Result<Self, &'static str> {
        let mut totals = BTreeMap::<MemberId, ExactUnits>::new();
        for held in custody.values() {
            if held.units.amount() < Decimal::ZERO {
                return Err("negative USD cash requires a liability model");
            }
            let total = totals.entry(held.owner).or_default();
            *total = total.add(&ExactUnits::from_decimal(held.units.amount()));
        }
        if totals.keys().ne(owner_costs.keys()) {
            return Err("USD cash needs exactly one sourced cost per owner");
        }
        let mut costs = AcbProjection::new();
        for (owner, units) in totals {
            let cost = owner_costs[&owner];
            if cost.amount() < Decimal::ZERO || (units.is_zero() && !cost.amount().is_zero()) {
                return Err("invalid opening USD cash cost");
            }
            if units > Decimal::ZERO {
                checked_unit_cost(cost.amount(), &units)?;
                costs.observe_exact_cost(owner, PROPERTY, ExactQuantity::new(units), cost);
            }
        }
        let custody = custody
            .into_iter()
            .map(|(id, held)| {
                (
                    id,
                    Held {
                        owner: held.owner,
                        units: ExactCurrency::new(ExactUnits::from_decimal(held.units.amount())),
                    },
                )
            })
            .collect();
        Ok(Self { custody, costs })
    }

    /// Reads admitted custody supporting ITA §39(1.1) disposition accounting.
    pub fn custody(&self, account: AccountId) -> Result<Held, &'static str> {
        self.custody
            .get(&account)
            .cloned()
            .ok_or("USD cash custody is missing")
    }

    /// Lists admitted custody supporting ITA §39(1.1) disposition accounting.
    pub fn accounts(&self) -> impl Iterator<Item = (AccountId, Held)> + '_ {
        self.custody.iter().map(|(id, held)| (*id, held.clone()))
    }

    /// Reads the taxpayer-wide ITA §47 cost used for admitted capital USD cash.
    pub fn owner_cost(&self, owner: MemberId) -> Result<Currency<CAD>, &'static str> {
        if !self.custody.values().any(|held| held.owner == owner) {
            return Err("USD cash owner is missing");
        }
        Ok(self.costs.total_acb(owner, PROPERTY))
    }

    /// Read-only valuation of an admitted individual's currency at death.
    /// ITA 70(5)(a) deems capital property disposed at FMV; the resulting
    /// individual currency gains still enter the shared annual 39(1.1) net.
    /// Caller establishes terminal/residency eligibility and supplies the
    /// contemporaneous USD-per-CAD rate. This is not a cash sale or payment.
    /// <https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-70.html>
    /// ITA §39(1.1) / §40(1) computation for caller-authorized dispositions only.
    pub fn terminal_dispositions(
        &self,
        owner: MemberId,
        cad_to_usd: Decimal,
    ) -> Result<Vec<Disposition>, &'static str> {
        if cad_to_usd <= Decimal::ZERO {
            return Err("terminal USD valuation requires positive FX");
        }
        let mut staged = self.clone();
        self.accounts()
            .filter(|(_, held)| held.owner == owner && held.units.amount() > Decimal::ZERO)
            .map(|(id, held)| {
                let proceeds = held
                    .units
                    .amount()
                    .ratio_money(&ExactUnits::from_decimal(cad_to_usd))
                    .ok_or("terminal USD valuation overflow")?;
                staged.dispose_exact(id, held.units, Currency::new(proceeds))
            })
            .collect()
    }

    /// The book's side of [`Self::terminal_dispositions`]: deem all of
    /// `owner`'s USD disposed of at its value (ITA §70(5)(a)) and reacquired at
    /// that value (§70(5)(b)), so the value is the pool's cost and a later
    /// disposition realizes only what the rate moved after the death. No
    /// custody moves. The caller reports the gain, and establishes that the
    /// deemed disposition applies, as for `terminal_dispositions`.
    /// <https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-70.html>
    pub fn deem_owner_disposed(
        &mut self,
        owner: MemberId,
        cad_to_usd: Decimal,
    ) -> Result<(), &'static str> {
        if cad_to_usd <= Decimal::ZERO {
            return Err("terminal USD valuation requires positive FX");
        }
        let units = self.costs.units(owner, PROPERTY).amount();
        if units.is_zero() {
            return Ok(());
        }
        let value = units
            .ratio_money(&ExactUnits::from_decimal(cad_to_usd))
            .ok_or("terminal USD valuation overflow")?;
        let mut costs = self.costs.clone();
        costs.deem_pool_disposed(owner, PROPERTY, Currency::new(value))?;
        self.costs = costs;
        Ok(())
    }

    pub(crate) fn exchange_position(&self, held: &Held) -> Option<books::CurrencyPosition> {
        let pool = self.costs.units(held.owner, PROPERTY).amount();
        Some(books::CurrencyPosition {
            balance: exact_cents(held.units.amount().to_decimal()?)?,
            units: exact_cents(pool.to_decimal()?)?,
            basis: exact_cents(self.costs.total_acb(held.owner, PROPERTY).amount())?,
        })
    }

    pub(crate) fn post_exchange(
        &mut self,
        account: AccountId,
        owner: MemberId,
        position: books::CurrencyPosition,
    ) {
        self.costs.set_aggregate_pool(
            owner,
            PROPERTY,
            ExactUnits::from_decimal(cents_as_decimal(position.units)),
            Currency::new(cents_as_decimal(position.basis)),
        );
        self.custody.get_mut(&account).unwrap().units =
            ExactCurrency::new(ExactUnits::from_decimal(cents_as_decimal(position.balance)));
    }

    /// Actual receipt of new USD (e.g. security sale proceeds), at its sourced
    /// nominal CAD acquisition cost. Caller establishes execution chronology;
    /// this is neither an income observation nor a mark-to-market operation.
    /// Adds admitted acquisition cost to the ITA §47 USD pool.
    pub fn acquire(
        &mut self,
        account: AccountId,
        units: Currency<USD>,
        cost: Currency<CAD>,
    ) -> Result<(), &'static str> {
        positive(units)?;
        if cost.amount() < Decimal::ZERO {
            return Err("negative USD acquisition cost");
        }
        let held = self.custody(account)?;
        let after = held
            .units
            .amount()
            .add(&ExactUnits::from_decimal(units.amount()));
        let pool_units = self
            .costs
            .units(held.owner, PROPERTY)
            .amount()
            .add(&ExactUnits::from_decimal(units.amount()));
        // FX conversion and pooled unit cost can have recurring decimals.
        // Match AcbProjection's Decimal rounding for money; unlike custody
        // units, cost cannot require an exact inverse addition at every scale.
        let pool_cost = self
            .owner_cost(held.owner)?
            .amount()
            .checked_add(cost.amount())
            .ok_or("USD cash cost overflow")?;
        if self.costs.aggregate_basis(held.owner, PROPERTY).is_none() {
            checked_unit_cost(pool_cost, &pool_units)?;
        }
        self.costs
            .observe_cost(held.owner, PROPERTY, Quantity::new(units.amount()), cost);
        self.custody.get_mut(&account).unwrap().units = ExactCurrency::new(after);
        Ok(())
    }

    /// Spend or convert existing USD at independently source-valued CAD
    /// proceeds. It is not enough that some other account has sufficient cash.
    /// This operation cannot borrow or anticipate later receipts.
    /// Computes raw ITA §39(1.1) / §40(1) gain using ITA §47 pooled cost.
    pub fn dispose(
        &mut self,
        account: AccountId,
        units: Currency<USD>,
        proceeds: Currency<CAD>,
    ) -> Result<Disposition, &'static str> {
        positive(units)?;
        self.dispose_exact(
            account,
            ExactCurrency::new(ExactUnits::from_decimal(units.amount())),
            proceeds,
        )
    }

    /// Dispose exact nominal custody under ITA §39(1.1), §40(1) and §47(1).
    pub fn dispose_exact(
        &mut self,
        account: AccountId,
        units: ExactCurrency<USD>,
        proceeds: Currency<CAD>,
    ) -> Result<Disposition, &'static str> {
        let held = self.available(account, &units)?;
        self.costs
            .units(held.owner, PROPERTY)
            .amount()
            .checked_sub(&units.amount())
            .ok_or("USD disposition exceeds owner pool")?;
        if proceeds.amount() < Decimal::ZERO {
            return Err("negative USD disposition proceeds");
        }
        let cost = self
            .costs
            .basis_of(held.owner, PROPERTY, &units.amount())
            .ok_or("USD disposition cost overflow")?;
        proceeds
            .amount()
            .checked_sub(cost.amount())
            .ok_or("USD disposition gain overflow")?;
        let realized = self.costs.observe_exact_proceeds(
            held.owner,
            PROPERTY,
            ExactQuantity::new(units.amount()),
            proceeds,
        );
        self.custody.get_mut(&account).unwrap().units =
            ExactCurrency::new(held.units.amount().checked_sub(&units.amount()).unwrap());
        Ok(Disposition {
            account,
            owner: held.owner,
            units,
            proceeds,
            cost,
            gain: realized.gain,
        })
    }

    /// Same-owner deposit transfer: preserve pooled cost and emit no tax
    /// disposition. Different owners require separate transfer/tax admission.
    /// Custody-only transfer within an admitted ITA §47 pool; no disposition inferred.
    pub fn transfer(
        &mut self,
        from: AccountId,
        to: AccountId,
        units: Currency<USD>,
    ) -> Result<(), &'static str> {
        positive(units)?;
        self.transfer_exact(
            from,
            to,
            ExactCurrency::new(ExactUnits::from_decimal(units.amount())),
        )
    }

    /// Transfer exact custody within one admitted ITA §47 owner pool.
    pub fn transfer_exact(
        &mut self,
        from: AccountId,
        to: AccountId,
        units: ExactCurrency<USD>,
    ) -> Result<(), &'static str> {
        if from == to {
            return Err("USD transfer requires different accounts");
        }
        let source = self.available(from, &units)?;
        let target = self.custody(to)?;
        if source.owner != target.owner {
            return Err("USD cash transfer changes tax owner");
        }
        let after = target.units.amount().add(&units.amount());
        self.custody.get_mut(&from).unwrap().units =
            ExactCurrency::new(source.units.amount().checked_sub(&units.amount()).unwrap());
        self.custody.get_mut(&to).unwrap().units = ExactCurrency::new(after);
        Ok(())
    }

    /// Apply an independently admitted cost-carryover ownership transition.
    /// Preserve every deposit and its USD units, merging the historical CAD
    /// cost through the same ACB operation used for securities. This does not
    /// establish rollover eligibility or create a currency disposition.
    /// Carries ITA §47 accounting cost only when the caller has admitted rollover treatment.
    pub fn carry_owner_cost(
        &mut self,
        from: MemberId,
        to: MemberId,
    ) -> Result<Vec<AccountId>, &'static str> {
        if from == to {
            return Err("USD cost carryover requires a different owner");
        }
        let accounts: Vec<_> = self
            .accounts()
            .filter_map(|(id, held)| (held.owner == from).then_some(id))
            .collect();
        if accounts.is_empty() {
            return Err("USD cost carryover owner has no bound accounts");
        }
        for owner in [from, to] {
            let units = self
                .custody
                .values()
                .filter(|held| held.owner == owner)
                .fold(ExactUnits::default(), |total, held| {
                    total.add(&held.units.amount())
                });
            if units != self.costs.units(owner, PROPERTY).amount() {
                return Err("USD carryover custody differs from owner pool");
            }
        }
        let mut costs = self.costs.clone();
        if costs.units(from, PROPERTY).amount() > Decimal::ZERO {
            costs.carry_pool_cost(from, to, PROPERTY)?;
        }
        // Commit only after the pooled cost operation has validated precision.
        for account in &accounts {
            self.custody.get_mut(account).unwrap().owner = to;
        }
        self.costs = costs;
        Ok(accounts)
    }

    fn available(
        &self,
        account: AccountId,
        units: &ExactCurrency<USD>,
    ) -> Result<Held, &'static str> {
        if units.amount().is_zero() {
            return Err("USD cash movement must be positive");
        }
        let held = self.custody(account)?;
        if units.amount() > held.units.amount() {
            return Err("USD disposition exceeds this account's cash");
        }
        Ok(held)
    }
}

fn positive(units: Currency<USD>) -> Result<(), &'static str> {
    if units.amount() <= Decimal::ZERO {
        return Err("USD cash movement must be positive");
    }
    Ok(())
}

fn checked_unit_cost(cost: Decimal, units: &ExactUnits) -> Result<(), &'static str> {
    let unit = units
        .divide_money(cost)
        .ok_or("USD cash unit cost overflow")?;
    if cost > Decimal::ZERO && unit.is_zero() {
        return Err("USD cash unit cost loses precision");
    }
    units
        .multiply_money(unit)
        .ok_or("USD cash total cost overflow")?;
    Ok(())
}
