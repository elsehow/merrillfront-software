//! Explicit bridge from native selected-lot pricing to taxpayer-pooled CA ACB.
//! Nominal CAD cost/gain stays in tax::ca::acb_book; US pricing and holding
//! classification stay in the existing realizer. This is an opt-in transaction
//! primitive, not installation of a complete household accounting policy.
use super::{GiftLine, IncomeLine, LotDecrement, Realization, realize_selected_lots_at_fx};
use cashflow::{TaxFacet, accounting::AccountingValuation};
use domain::{
    currency::Currency,
    id::{AccountId, LotId},
    time::Date,
};
use rust_decimal::{
    Decimal,
    prelude::{FromPrimitive, ToPrimitive},
};
use std::collections::BTreeMap;
use tax::ca::acb_book::Book;

/// Compact with the existing native lot-equivalence/holding-period policy,
/// keeping the pooled book's exact custody in step. No gain, acquisition or
/// change in pooled cost occurs. Returns the number of retired lot identities.
pub fn coalesce_long_term(
    account_id: AccountId,
    account: &mut crate::portfolio_state::RuntimeAccount,
    at: Date,
    book: &mut Book,
) -> Result<usize, &'static str> {
    validate_custody_account(account_id, account, book)?;
    validate_result(account_id, account, account, book)?;
    let prices = [account.equity.common_quote(), account.bond.common_quote()];
    let mut staged_account = account.clone();
    let mut staged_book = book.clone();
    let mut merges = Vec::new();
    staged_account.coalesce_long_term_recording(
        at,
        Some(&mut merges),
        |lot| {
            (lot.quantity > 0.0).then(|| {
                let (property, units) = book
                    .property_units(account_id, lot.id)
                    .expect("live custody was validated before compaction");
                (property.to_owned(), units)
            })
        },
        |sources, next, displayed| {
            let quantity =
                tax::quantity::ExactUnits::total(sources.iter().copied().chain([next]).map(|id| {
                    book.native_position(account_id, id)
                        .expect("validated live custody")
                        .1
                }))
                .and_then(|total| total.to_decimal());
            quantity.is_some_and(|quantity| {
                quantity.to_f64() == Some(displayed)
                    && book
                        .historical_property_shares(account_id, next, quantity)
                        .is_ok()
            })
        },
    );
    let mut retired = 0;
    for merge in merges {
        let units = merge
            .sources
            .iter()
            .map(|lot| staged_book.native_position(account_id, *lot).map(|p| p.1))
            .collect::<Result<Vec<_>, _>>()?;
        let quantity = tax::quantity::ExactUnits::total(units)
            .and_then(|total| total.to_decimal())
            .ok_or("coalesced custody quantity is not exactly representable")?;
        staged_book.repartition(account_id, &merge.sources, &[(merge.destination, quantity)])?;
        let lot = staged_account
            .equity
            .lots
            .iter_mut()
            .chain(&mut staged_account.bond.lots)
            .find(|lot| lot.id == merge.destination)
            .ok_or("coalesced native lot is missing")?;
        lot.quantity = quantity
            .to_f64()
            .ok_or("coalesced quantity cannot be displayed")?;
        retired += merge.sources.len() - 1;
    }
    for (sleeve, price) in [
        (&mut staged_account.equity, prices[0]),
        (&mut staged_account.bond, prices[1]),
    ] {
        sleeve.retain_source_quote(price)?;
    }
    validate_result(account_id, account, &staged_account, &staged_book)?;
    *account = staged_account;
    *book = staged_book;
    Ok(retired)
}

/// Already-matched adjustments for one acquisition. Eligibility, original
/// acquisition capacity and loss-income reversals remain owned by the shared
/// replacement journal. This operation only applies its established result.
pub struct Replacement {
    pub source: LotId,
    pub segments: Vec<crate::portfolio_state::ReplacementSegment>,
    pub valuation: AccountingValuation,
    pub seed: u64,
}

fn replacement_endpoint(
    source_units: Decimal,
    displayed: f64,
    value: f64,
) -> Result<Decimal, &'static str> {
    if value == displayed {
        Ok(source_units)
    } else if value == 0. {
        Ok(Decimal::ZERO)
    } else {
        Decimal::from_f64(value)
            .filter(|q| *q > Decimal::ZERO && *q < source_units)
            .ok_or("replacement endpoint is unrepresentable")
    }
}

fn replacement_quantity(
    source_units: Decimal,
    displayed: f64,
    start: f64,
    end: f64,
) -> Result<tax::quantity::ExactUnits, &'static str> {
    let start = replacement_endpoint(source_units, displayed, start)?;
    let end = replacement_endpoint(source_units, displayed, end)?;
    tax::quantity::ExactUnits::from_decimal(end)
        .checked_sub(&tax::quantity::ExactUnits::from_decimal(start))
        .filter(|q| !q.is_zero())
        .ok_or("replacement partition loses shares")
}

/// Exact custody coordinates needed to admit a replacement partition. The
/// source native units and each part's property conversion must remain exact.
/// Aggregate pool totals use the shared unbounded quantity arithmetic.
#[derive(Clone, Copy)]
pub(crate) struct ReplacementCustody {
    pub(crate) units: Decimal,
    scale: Decimal,
}

impl ReplacementCustody {
    pub(crate) fn from_book(
        book: &Book,
        account: AccountId,
        lot: LotId,
    ) -> Result<Self, &'static str> {
        Ok(Self {
            units: book.native_position(account, lot)?.1,
            scale: book.property_units(account, lot)?.1,
        })
    }

    #[cfg(test)]
    pub(crate) fn isolated(units: Decimal) -> Self {
        Self {
            units,
            scale: Decimal::ONE,
        }
    }
}

fn replacement_span(
    custody: ReplacementCustody,
    displayed: f64,
    start: f64,
    end: f64,
) -> Option<tax::quantity::ExactUnits> {
    let quantity = replacement_quantity(custody.units, displayed, start, end).ok()?;
    // Pool totals use unbounded arithmetic. Each native lot and its converted
    // property receipt must still fit exactly in Decimal.
    quantity.decimal_parts(custody.scale)?;
    Some(quantity)
}

/// Admission before the journal consumes a loss. A floating-point residue
/// must not create a zero-share Decimal lot or consume replacement capacity.
/// Check both jurisdictions' combined boundaries; each alone may be valid.
pub(crate) fn replacement_partition_representable(
    custody: ReplacementCustody,
    displayed: f64,
    boundaries: impl Iterator<Item = f64>,
) -> bool {
    let source_units = custody.units;
    let mut cuts: Vec<_> = boundaries.chain([0., displayed]).collect();
    if cuts
        .iter()
        .any(|q| !q.is_finite() || *q < 0. || *q > displayed)
    {
        return false;
    }
    cuts.sort_by(f64::total_cmp);
    cuts.dedup();
    let mut assigned = tax::quantity::ExactUnits::default();
    for span in cuts.windows(2) {
        let Some(quantity) = replacement_span(custody, displayed, span[0], span[1]) else {
            return false;
        };
        assigned = assigned.add(&quantity);
    }
    assigned == source_units
}

/// Call-local admission of successive replacement boundaries. Previously
/// admitted intervals cannot change except where a new boundary splits them.
/// Check those neighbors exactly; the final transaction still validates the
/// complete partition. No state survives this acquisition's matching pass.
pub(crate) struct ReplacementPartition {
    custody: ReplacementCustody,
    displayed: f64,
    cuts: std::collections::BTreeSet<tax::quantity::ExactUnits>,
    floating_cuts: std::collections::BTreeMap<tax::quantity::ExactUnits, u64>,
    valid: bool,
}

impl ReplacementPartition {
    pub(crate) fn new(custody: ReplacementCustody, displayed: f64) -> Self {
        let quantity = tax::quantity::ExactUnits::from_decimal(custody.units);
        Self {
            custody,
            displayed,
            cuts: [tax::quantity::ExactUnits::default(), quantity.clone()].into(),
            floating_cuts: [
                (tax::quantity::ExactUnits::default(), 0),
                (quantity, displayed.to_bits()),
            ]
            .into(),
            valid: replacement_partition_representable(custody, displayed, std::iter::empty()),
        }
    }

    pub(crate) fn quantity(&self) -> tax::quantity::ExactUnits {
        tax::quantity::ExactUnits::from_decimal(self.custody.units)
    }

    pub(crate) fn coordinate(&self, displayed: f64) -> Option<tax::quantity::ExactUnits> {
        if !displayed.is_finite() || displayed < 0. || displayed > self.displayed {
            return None;
        }
        replacement_endpoint(self.custody.units, self.displayed, displayed)
            .ok()
            .map(tax::quantity::ExactUnits::from_decimal)
    }

    pub(crate) fn admit(&mut self, start: f64, end: f64) -> bool {
        let (Some(a), Some(b)) = (self.coordinate(start), self.coordinate(end)) else {
            return false;
        };
        // Distinct floating cuts which alias in Decimal cannot silently merge.
        if start != end && a == b {
            return false;
        }
        let keys = [
            (a.clone(), if start == 0. { 0 } else { start.to_bits() }),
            (b.clone(), if end == 0. { 0 } else { end.to_bits() }),
        ];
        if keys
            .iter()
            .any(|(q, bits)| self.floating_cuts.get(q).is_some_and(|old| old != bits))
        {
            return false;
        }
        if !self.admit_exact(&a, &b) {
            return false;
        }
        self.floating_cuts.extend(keys);
        true
    }

    pub(crate) fn admit_exact(
        &mut self,
        start: &tax::quantity::ExactUnits,
        end: &tax::quantity::ExactUnits,
    ) -> bool {
        if !self.valid || start > &self.quantity() || end > &self.quantity() {
            return false;
        }
        let mut inserted = Vec::with_capacity(2);
        for q in [start, end] {
            if self.cuts.insert(q.clone()) {
                inserted.push(q.clone());
            }
        }
        let intervals: Vec<_> = inserted
            .iter()
            .flat_map(|key| {
                let left = self.cuts.range(..key.clone()).next_back();
                let right = self
                    .cuts
                    .range((
                        std::ops::Bound::Excluded(key.clone()),
                        std::ops::Bound::Unbounded,
                    ))
                    .next();
                left.map(|left| (left, key))
                    .into_iter()
                    .chain(right.map(|right| (key, right)))
                    .map(|(a, b)| (a.clone(), b.clone()))
            })
            .collect();
        let valid = intervals.into_iter().all(|(start, end)| {
            let Some(pieces) = end
                .checked_sub(&start)
                .and_then(|width| width.decimal_parts(self.custody.scale))
            else {
                return false;
            };
            let mut cursor = start;
            for piece in pieces {
                cursor = cursor.add(&tax::quantity::ExactUnits::from_decimal(piece));
                if self.cuts.insert(cursor.clone()) {
                    inserted.push(cursor.clone());
                }
            }
            cursor == end
        });
        if !valid {
            for key in inserted {
                self.cuts.remove(&key);
            }
        }
        valid
    }
}

/// Apply the native US lot partition and a Canadian owner-wide pool adjustment
/// as one transaction. Repartitioning creates no shares, purchase or tax income.
/// The ID counter also advances only after successful custody validation.
pub fn apply_replacement(
    account_id: AccountId,
    account: &mut crate::portfolio_state::RuntimeAccount,
    request: Replacement,
    counter: &mut u64,
    book: &mut Book,
) -> Result<Vec<LotId>, &'static str> {
    let mut staged_account = account.clone();
    let mut staged_book = book.clone();
    let mut next = *counter;
    let parts = apply_replacement_staged(
        account_id,
        &mut staged_account,
        request,
        &mut next,
        &mut staged_book,
    )?;
    *account = staged_account;
    *book = staged_book;
    *counter = next;
    Ok(parts.into_iter().map(|(id, _)| id).collect())
}

// Private subtransaction: the caller must discard all staged state on error.
// Returning original acquisition intervals lets the shared journal retain
// consumed capacity without reconstructing it from rounded basis amounts.
pub(crate) fn apply_replacement_staged(
    account_id: AccountId,
    account: &mut crate::portfolio_state::RuntimeAccount,
    request: Replacement,
    counter: &mut u64,
    book: &mut Book,
) -> Result<Vec<(LotId, crate::portfolio_state::wash_sale::AcquisitionPart)>, &'static str> {
    use crate::portfolio_state::UsReplacementTreatment;
    validate_custody_account(account_id, account, book)?;
    validate_result(account_id, account, account, book)?;
    let taxable = book.tax_owner(account_id).is_ok();
    let destination = if taxable {
        UsReplacementTreatment::TaxableBasis
    } else if matches!(
        account.account_type,
        domain::AccountType::TraditionalIra | domain::AccountType::RothIra
    ) {
        UsReplacementTreatment::IraPermanentDenial
    } else {
        return Err("replacement posting requires taxable custody or an admitted IRA");
    };
    if request.segments.iter().any(|s| {
        s.us_treatment != destination || (!taxable && (s.ca != 0. || s.holding_start.is_some()))
    }) {
        return Err("replacement treatment differs from its custody destination");
    }
    let mut next = *counter;
    let sleeve = if account.equity.lots.iter().any(|l| l.id == request.source) {
        &mut account.equity
    } else {
        &mut account.bond
    };
    let source_quote = sleeve.common_quote();
    let index = sleeve
        .lots
        .iter()
        .position(|lot| lot.id == request.source)
        .ok_or("replacement acquisition is missing")?;
    let original = sleeve.lots[index].clone();
    let custody_precision = ReplacementCustody::from_book(book, account_id, request.source)?;
    let source_units = book.native_position(account_id, request.source)?.1;
    let displayed = original.quantity;
    let mut admission = ReplacementPartition::new(custody_precision, displayed);
    let spans = request
        .segments
        .iter()
        .map(|s| {
            let span = match &s.exact_span {
                Some(span) => span.clone(),
                None => (
                    admission
                        .coordinate(s.start)
                        .ok_or("replacement start is unrepresentable")?,
                    admission
                        .coordinate(s.end)
                        .ok_or("replacement end is unrepresentable")?,
                ),
            };
            if span.0 >= span.1 || !admission.admit_exact(&span.0, &span.1) {
                return Err("replacement partition cannot preserve exact pooled custody");
            }
            Ok(span)
        })
        .collect::<Result<Vec<_>, &'static str>>()?;
    let mut parts = crate::portfolio_state::wash_sale::partition::exact_parts(
        original,
        tax::quantity::ExactUnits::from_decimal(source_units),
        &request.segments,
        crate::portfolio_state::wash_sale::partition::ExactGeometry {
            spans: &spans,
            cuts: &admission.cuts.iter().cloned().collect::<Vec<_>>(),
        },
        request.seed,
        &mut next,
        |start, end| {
            end.checked_sub(start)
                .and_then(|width| width.to_decimal())
                .and_then(|quantity| {
                    tax::arithmetic::exact_nonnegative_product(quantity, custody_precision.scale)
                })
                .is_some_and(|quantity| quantity > Decimal::ZERO)
        },
    )?;
    // The partitioner uses these same exact intervals for custody, lineage and
    // per-unit US basis. Rounded display endpoint differences are not quantities.
    let mut custody = Vec::with_capacity(parts.len());
    let mut exact_start = tax::quantity::ExactUnits::default();
    for (lot, span) in &mut parts {
        let (start, end) = span
            .exact_span
            .as_ref()
            .ok_or("native replacement lost exact interval")?;
        if start != &exact_start {
            return Err("native replacement intervals are not contiguous");
        }
        let quantity = end
            .checked_sub(start)
            .and_then(|width| width.to_decimal())
            .ok_or("native replacement quantity cannot be represented")?;
        exact_start = end.clone();
        lot.quantity = quantity
            .to_f64()
            .ok_or("replacement quantity is unrepresentable")?;
        custody.push((lot.id, quantity));
    }
    if exact_start != source_units {
        return Err("replacement lineage differs from custody");
    }
    book.repartition(account_id, &[request.source], &custody)?;
    let added_cost = request
        .segments
        .iter()
        .try_fold(Decimal::ZERO, |total, segment| {
            Decimal::from_f64_retain(segment.ca)
                .and_then(|cost| cost.checked_mul(request.valuation.usd_price_level()))
                .and_then(|cost| total.checked_add(cost))
                .ok_or("replacement CAD adjustment overflow")
        })?;
    if taxable {
        book.increase_basis(account_id, request.source, Currency::new(added_cost))?;
    }
    let lineage = parts
        .iter()
        .map(|(lot, span)| (lot.id, span.clone()))
        .collect();
    sleeve
        .lots
        .splice(index..=index, parts.into_iter().map(|(lot, _)| lot));
    sleeve.retain_source_quote(source_quote)?;
    // These are display/native-selection coordinates; the Book remains the
    // authority for Canadian sales, including holdings in other accounts.
    for lot in account
        .equity
        .lots
        .iter_mut()
        .chain(&mut account.bond.lots)
        .filter(|lot| taxable && lot.quantity > 0.)
    {
        lot.basis.ca_per_unit = book
            .basis_for_lot(account_id, lot.id)?
            .amount()
            .checked_div(request.valuation.usd_price_level())
            .and_then(|basis| basis.to_f64())
            .ok_or("replacement CAD basis is unrepresentable")?;
    }
    validate_custody_account(account_id, account, book)?;
    validate_result(account_id, account, account, book)?;
    *counter = next;
    Ok(lineage)
}

/// An already-funded purchase into one sleeve's installed instrument basket.
/// Every new lot has an explicit identity/property/unit binding; a ticker or
/// purchase price is not evidence that two holdings are identical property.
pub struct Purchase {
    pub asset: domain::asset_class::AssetClass,
    pub amount: f64,
    pub at: Date,
    pub valuation: AccountingValuation,
    pub bindings: BTreeMap<domain::symbol::Symbol, tax::ca::acb_book::PropertyBinding>,
}

#[derive(Debug)]
pub struct PurchasedLot {
    pub lot_id: LotId,
    pub symbol: domain::symbol::Symbol,
    pub quantity: domain::quantity::Quantity<domain::quantity::Share>,
    pub amount_real_usd: f64,
    pub unit_price_real_usd: f64,
    /// Taxable Canadian acquisition cost. Observed retirement custody has no
    /// cost pool; `None` distinguishes that from a genuine zero tax basis.
    pub cost_nominal_cad: Option<Currency<domain::currency::CAD>>,
}

/// Register an already-funded, source-priced acquisition. Opening execution
/// supplies exact ledger shares; the in-path minter supplies its admitted share
/// conversion. Both use the original dollars paid, not rounded shares times a
/// reconstructed quote. This changes only the book; callers stage the matching
/// custody and acquisition receipt in the same transaction.
pub fn record_acquisition(
    binding: tax::ca::acb_book::PropertyBinding,
    symbol: domain::symbol::Symbol,
    quantity: domain::quantity::Quantity<domain::quantity::Share>,
    amount_real_usd: f64,
    valuation: AccountingValuation,
    book: &mut Book,
) -> Result<Currency<domain::currency::CAD>, &'static str> {
    if book.account_currency(binding.account)? != domain::currency::CurrencyFacet::Usd {
        return Err("pooled native acquisition currently requires USD custody");
    }
    let cost = Decimal::from_f64_retain(amount_real_usd)
        .and_then(|cost| cost.checked_mul(valuation.usd_price_level()))
        .and_then(|cost| cost.checked_div(valuation.cad_to_usd()))
        .filter(|cost| *cost > Decimal::ZERO)
        .map(Currency::new)
        .ok_or("purchase CAD cost is unrepresentable")?;
    book.acquire(binding, symbol, quantity.amount(), cost)?;
    Ok(cost)
}

/// Turnover from the existing allocation controller, after external net flows.
pub struct Rebalance {
    pub plan: crate::rebalance::RebalancePlan,
    pub at: Date,
    pub valuation: AccountingValuation,
    pub bindings: BTreeMap<domain::symbol::Symbol, tax::ca::acb_book::PropertyBinding>,
}

#[derive(Debug)]
pub struct Rebalanced {
    /// Already reflected in both custody books; emit without draining again.
    pub sale: Realization,
    pub purchases: Vec<PurchasedLot>,
}

// Dollar-valued comparisons need an absolute as well as a relative numerical
// bound. Requiring relative f64 precision of a sub-dollar residue can exceed
// Decimal custody's available scale. Below one real USD use eight epsilons of
// that unit (under $2e-15); above it retain the existing relative bound. This is
// not a trading minimum: exact custody remains authoritative, adjusted modeled
// fills are repriced, and no source quantity or supplied order is rounded here.
fn modeled_value_precision(real_usd: f64) -> f64 {
    real_usd.abs().max(1.) * 8. * f64::EPSILON
}

/// Account for one balance-neutral rebalance selected by the shared planner.
/// No new allocation rule is introduced. Sale and purchases commit together;
/// tax/loss posting uses the returned source receipts after successful commit.
pub fn rebalance(
    account_id: AccountId,
    account: &mut crate::portfolio_state::RuntimeAccount,
    request: Rebalance,
    book: &mut Book,
) -> Result<Rebalanced, &'static str> {
    let mut staged_account = account.clone();
    let mut staged_book = book.clone();
    let result = rebalance_staged(account_id, &mut staged_account, request, &mut staged_book)?;
    *account = staged_account;
    *book = staged_book;
    Ok(result)
}

// Private subtransaction; discard all staged state after an error.
pub(crate) fn rebalance_staged(
    account_id: AccountId,
    account: &mut crate::portfolio_state::RuntimeAccount,
    request: Rebalance,
    book: &mut Book,
) -> Result<Rebalanced, &'static str> {
    use crate::withdrawal_sourcing::SleevePriority;
    use domain::asset_class::AssetClass;
    validate_custody_account(account_id, account, book)?;
    validate_result(account_id, account, account, book)?;
    let plan = &request.plan;
    if [
        plan.equity_sell,
        plan.bond_sell,
        plan.equity_buy,
        plan.bond_buy,
    ]
    .iter()
    .any(|v| !v.is_finite() || *v < 0.)
    {
        return Err("invalid pooled rebalance turnover");
    }
    if *plan == crate::rebalance::RebalancePlan::default() && request.bindings.is_empty() {
        return Ok(Rebalanced {
            sale: Realization::default(),
            purchases: Vec::new(),
        });
    }
    let (asset, priority, amount, available) = if plan.equity_sell > 0.
        && plan.bond_sell == 0.
        && plan.equity_buy == 0.
        && plan.bond_buy == plan.equity_sell
    {
        (
            AssetClass::Bond,
            SleevePriority::EquityFirst,
            plan.equity_sell,
            account.equity.value(),
        )
    } else if plan.bond_sell > 0.
        && plan.equity_sell == 0.
        && plan.bond_buy == 0.
        && plan.equity_buy == plan.bond_sell
    {
        (
            AssetClass::Equity,
            SleevePriority::BondFirst,
            plan.bond_sell,
            account.bond.value(),
        )
    } else {
        return Err("rebalance must sell one sleeve to fund the other");
    };
    if amount > available {
        return Err("rebalance exceeds the source sleeve");
    }
    let opening_value = account.balance();
    let receipt = withdraw_for_consumption_staged(
        account_id,
        account,
        &Withdrawal {
            amount,
            priority,
            at: request.at,
            valuation: request.valuation,
            charitable_inkind: 0.,
        },
        book,
    )?;
    let sale = if asset == AssetClass::Bond {
        receipt.equity
    } else {
        receipt.bond
    };
    let funded: f64 = sale
        .sells
        .iter()
        .map(|s| s.quantity * s.unit_proceeds)
        .sum();
    if !funded.is_finite()
        || funded < 0.
        || (funded - amount).abs() > modeled_value_precision(opening_value)
    {
        return Err("rebalance fills differ from the requested funding beyond precision");
    }
    let purchases = if funded == 0. {
        Vec::new()
    } else {
        credit_purchase_staged(
            account_id,
            account,
            &Purchase {
                asset,
                amount: funded,
                at: request.at,
                valuation: request.valuation,
                bindings: request.bindings,
            },
            book,
        )?
    };
    validate_result(account_id, account, account, book)?;
    Ok(Rebalanced { sale, purchases })
}

/// Credit an already-funded acquisition using the native basket/minting policy.
/// The funding cashflow belongs to the caller; this neither emits income nor
/// debits another account. Both custody ledgers commit together, or neither.
pub fn credit_purchase(
    account_id: AccountId,
    account: &mut crate::portfolio_state::RuntimeAccount,
    request: Purchase,
    book: &mut Book,
) -> Result<Vec<PurchasedLot>, &'static str> {
    validate_custody_account(account_id, account, book)?;
    validate_result(account_id, account, account, book)?;
    let mut staged_account = account.clone();
    let mut staged_book = book.clone();
    let result =
        credit_purchase_staged(account_id, &mut staged_account, &request, &mut staged_book)?;
    validate_result(account_id, account, &staged_account, &staged_book)?;
    *account = staged_account;
    *book = staged_book;
    Ok(result)
}

// Private subtransaction; discard both staged ledgers after an error.
pub(crate) fn credit_purchase_staged(
    account_id: AccountId,
    account: &mut crate::portfolio_state::RuntimeAccount,
    request: &Purchase,
    book: &mut Book,
) -> Result<Vec<PurchasedLot>, &'static str> {
    use domain::asset_class::AssetClass;
    if !matches!(request.asset, AssetClass::Equity | AssetClass::Bond)
        || !request.amount.is_finite()
        || request.amount <= 0.
    {
        return Err("invalid funded purchase");
    }
    let policy = account
        .purchase_policy
        .as_ref()
        .ok_or("funded purchase lacks an instrument policy")?;
    policy.validate()?;
    let basket = policy.basket(request.asset);
    if request.bindings.len() != basket.len()
        || basket
            .keys()
            .any(|symbol| !request.bindings.contains_key(symbol))
        || request
            .bindings
            .values()
            .any(|binding| binding.account != account_id)
    {
        return Err("purchase bindings differ from the account and instrument basket");
    }
    let minted = account.purchase_named_staged(
        request.asset,
        request.amount,
        request.at,
        request
            .valuation
            .cad_to_usd()
            .to_f64()
            .ok_or("unrepresentable purchase FX")?,
        |symbol, _, _| Ok(request.bindings[symbol].lot),
    )?;
    register_purchases_staged(
        account_id,
        account,
        request.asset,
        request.valuation,
        minted,
        &request.bindings,
        book,
    )
}

/// Fit only generated units to their declared native/property conversion. Dollars
/// remain the original funded cost for positive fills. Sub-quantum generated
/// fills may become zero only within the same dollar precision budget; those
/// create no acquisition or basis. Quotes/custody corrections remain within the sleeve's
/// existing arithmetic bound. Source acquisitions never use this adapter.
fn fit_modeled_acquisition(
    book: &Book,
    binding: &tax::ca::acb_book::PropertyBinding,
    quantity: f64,
    price: f64,
    value_budget: f64,
) -> Result<Decimal, &'static str> {
    if !quantity.is_finite()
        || quantity <= 0.
        || !price.is_finite()
        || price <= 0.
        || !value_budget.is_finite()
        || value_budget < 0.
    {
        return Err("invalid modeled acquisition precision inputs");
    }
    let proposed = Decimal::from_f64(quantity).ok_or("purchase shares are unrepresentable")?;
    // Generated funding below the custody quantum may round down to no fill,
    // but only within the same marked-dollar budget as every other adjustment.
    // Source acquisitions and opening instructions never use this adapter.
    if proposed.is_zero() {
        book.validate_acquisition_binding(binding)?;
        return if quantity * price <= value_budget {
            Ok(Decimal::ZERO)
        } else {
            Err("modeled purchase adjustment exceeds sleeve value precision")
        };
    }
    let admitted = |units: Decimal| -> Result<Option<Decimal>, &'static str> {
        if units <= Decimal::ZERO {
            return Ok(None);
        }
        if book.acquisition_shares(binding, units)?.is_none() {
            return Ok(None);
        }
        let fitted = units;
        let adjustment = (fitted
            .to_f64()
            .ok_or("purchase shares cannot be displayed")?
            - quantity)
            .abs()
            * price;
        Ok((adjustment <= value_budget).then_some(fitted))
    };
    if let Some(fitted) = admitted(proposed)? {
        return Ok(fitted);
    }
    for candidate in tax::quantity::conversion_neighbors(proposed, binding.shares_per_native_unit)?
    {
        // Never turn sub-quantum funding into a minimum-size purchase.
        if candidate.is_zero() {
            if quantity * price <= value_budget {
                return Ok(Decimal::ZERO);
            }
            break;
        }
        if let Some(fitted) = admitted(candidate)? {
            return Ok(fitted);
        }
    }
    Err("modeled purchase cannot preserve property conversion within sleeve value precision")
}

/// Record funded acquisitions from the shared native minter.
/// Caller stages custody, journal and book together before invoking this.
pub(crate) fn register_purchases_staged(
    account_id: AccountId,
    account: &mut crate::portfolio_state::RuntimeAccount,
    asset: domain::asset_class::AssetClass,
    valuation: AccountingValuation,
    minted: Vec<crate::portfolio_state::purchases::NamedPurchase>,
    bindings: &BTreeMap<domain::symbol::Symbol, tax::ca::acb_book::PropertyBinding>,
    book: &mut Book,
) -> Result<Vec<PurchasedLot>, &'static str> {
    use domain::asset_class::AssetClass;
    validate_custody_account(account_id, account, book)?;
    if minted.len() != bindings.len()
        || minted.iter().any(|p| {
            !bindings
                .get(&p.symbol)
                .is_some_and(|b| b.account == account_id && b.lot == p.lot_id)
        })
    {
        return Err("minted purchase identities differ from admitted bindings");
    }
    let sleeve = match asset {
        AssetClass::Equity => &mut account.equity,
        AssetClass::Bond => &mut account.bond,
        _ => unreachable!(),
    };
    let source_quote = sleeve.common_quote();
    let mut result = Vec::with_capacity(minted.len());
    let mut value_adjustment = 0.;
    for purchase in minted {
        let units = fit_modeled_acquisition(
            book,
            &bindings[&purchase.symbol],
            purchase.quantity,
            purchase.unit_price,
            modeled_value_precision(sleeve.value()) - value_adjustment,
        )?;
        let quantity = units
            .to_f64()
            .ok_or("purchase shares cannot be displayed")?;
        value_adjustment += if units.is_zero() {
            purchase.amount.abs()
        } else {
            (quantity - purchase.quantity).abs() * purchase.unit_price
        };
        if !value_adjustment.is_finite()
            || value_adjustment > modeled_value_precision(sleeve.value())
        {
            return Err("modeled purchase adjustment exceeds sleeve value precision");
        }
        if units.is_zero() {
            // Remove only the unregistered generated lot. No acquisition,
            // tax basis or replacement capacity may be created for a zero fill.
            // Its funded value is the bounded arithmetic correction above;
            // retain the instrument quote for a later representable purchase.
            let quotes = sleeve.disposal_quotes();
            let index = sleeve
                .lots
                .iter()
                .position(|lot| lot.id == purchase.lot_id)
                .ok_or("minted purchase lot is missing")?;
            sleeve.lots.remove(index);
            sleeve.set_value(sleeve.value() - purchase.amount);
            sleeve.retain_exited_quotes(quotes);
            continue;
        }
        let cost_per_unit = purchase.amount / quantity;
        let cad_cost_per_unit = cost_per_unit
            / valuation
                .cad_to_usd()
                .to_f64()
                .ok_or("purchase FX cannot be displayed")?;
        if !cost_per_unit.is_finite() || !cad_cost_per_unit.is_finite() {
            return Err("purchase unit cost cannot be displayed");
        }
        let cost = if book.tax_owner(account_id).is_ok() {
            Some(record_acquisition(
                bindings[&purchase.symbol].clone(),
                purchase.symbol.clone(),
                domain::quantity::Quantity::new(units),
                purchase.amount,
                valuation,
                book,
            )?)
        } else {
            book.observe_purchase(
                bindings[&purchase.symbol].clone(),
                purchase.symbol.clone(),
                units,
            )?;
            None
        };
        let lot = sleeve
            .lots
            .iter_mut()
            .find(|lot| lot.id == purchase.lot_id)
            .ok_or("minted purchase lot is missing")?;
        lot.quantity = quantity;
        lot.basis = portfolio::LotBasis {
            us_per_unit: cost_per_unit,
            ca_per_unit: cad_cost_per_unit,
        };
        result.push(PurchasedLot {
            lot_id: purchase.lot_id,
            symbol: purchase.symbol,
            quantity: domain::quantity::Quantity::new(units),
            amount_real_usd: purchase.amount,
            unit_price_real_usd: cost_per_unit,
            cost_nominal_cad: cost,
        });
    }
    sleeve.reconcile_source_quote(source_quote)?;
    Ok(result)
}

/// Inputs to the shared consumption-withdrawal policy, priced at one instant.
pub struct Withdrawal {
    pub amount: f64,
    pub priority: crate::withdrawal_sourcing::SleevePriority,
    pub at: Date,
    pub valuation: AccountingValuation,
    pub charitable_inkind: f64,
}

/// Apply a complete gift/equity-sale/bond-sale withdrawal to both ledgers.
/// Any error leaves both the runtime account and pooled book unchanged. The
/// returned receipt is already drained and must be emitted without reapplying
/// its decrements. This primitive does not install a runner accounting policy.
pub fn withdraw_for_consumption(
    account_id: AccountId,
    account: &mut crate::portfolio_state::RuntimeAccount,
    request: Withdrawal,
    book: &mut Book,
) -> Result<super::AccountWithdrawal, &'static str> {
    let mut staged_book = book.clone();
    let mut staged_account = account.clone();
    let receipt = withdraw_for_consumption_staged(
        account_id,
        &mut staged_account,
        &request,
        &mut staged_book,
    )?;
    validate_result(account_id, account, &staged_account, &staged_book)?;
    *account = staged_account;
    *book = staged_book;
    Ok(receipt)
}

// Private subtransaction: discard both staged ledgers on failure.
pub(crate) fn withdraw_for_consumption_staged(
    account_id: AccountId,
    account: &mut crate::portfolio_state::RuntimeAccount,
    request: &Withdrawal,
    book: &mut Book,
) -> Result<super::AccountWithdrawal, &'static str> {
    validate_custody_account(account_id, account, book)?;
    validate_result(account_id, account, account, book)?;
    if !request.amount.is_finite()
        || request.amount < 0.
        || !request.charitable_inkind.is_finite()
        || request.charitable_inkind < 0.
    {
        return Err("invalid pooled consumption withdrawal");
    }
    let marks = withdrawal_marks(account);
    let mut accounting = PooledWithdrawal {
        account: account_id,
        book,
        retained: BTreeMap::new(),
    };
    let receipt = super::plan_account_withdrawal_using(
        account,
        request.amount,
        request.priority,
        request.at,
        request.valuation,
        request.charitable_inkind,
        &mut accounting,
    )?;
    account.apply_consumption_withdrawal(&receipt, Some(&accounting.retained));
    restore_retained_marks(account, marks)?;
    Ok(receipt)
}

/// Preserve source quotes across exact custody updates. Subtracting a large
/// equity sleeve from an aggregate balance can otherwise erase an untouched
/// small bond sleeve, or erase a positive near-full-sale remainder. No return,
/// new money or basis is introduced; discrepancies beyond arithmetic precision
/// remain errors in the staged transaction.
fn withdrawal_marks(account: &crate::portfolio_state::RuntimeAccount) -> [(f64, f64); 2] {
    [&account.equity, &account.bond].map(|sleeve| {
        let units = sleeve.pricing_units();
        (
            sleeve.value(),
            if units > 0. {
                sleeve.common_quote()
            } else {
                0.
            },
        )
    })
}

fn restore_retained_marks(
    account: &mut crate::portfolio_state::RuntimeAccount,
    marks: [(f64, f64); 2],
) -> Result<(), &'static str> {
    // The aggregate subtraction may have rounded away a whole tiny sleeve;
    // bound that correction by the original account's arithmetic precision.
    let tolerance = modeled_value_precision(marks[0].0 + marks[1].0);
    let mut adjustment = 0.;
    for (sleeve, (_, price)) in [&mut account.equity, &mut account.bond]
        .into_iter()
        .zip(marks)
    {
        let marked = sleeve.pricing_units() * price;
        adjustment += (marked - sleeve.value()).abs();
        if !marked.is_finite() || marked < 0. || !adjustment.is_finite() || adjustment > tolerance {
            return Err("retained custody value differs from the priced withdrawal");
        }
        sleeve.set_value(marked);
        sleeve.retain_source_quote(price)?;
    }
    Ok(())
}

/// Fund a tax payment with the existing native sourcing/lot policy. Taxable
/// accounts use pooled Canadian cost; observed wrappers only record custody.
/// Both ledgers commit atomically. The Decimal payment keeps an
/// almost-full debit from erasing a positive remainder before selection.
pub fn withdraw_for_tax(
    account_id: AccountId,
    account: &mut crate::portfolio_state::RuntimeAccount,
    payment: Currency<domain::currency::USD>,
    at: Date,
    valuation: AccountingValuation,
    book: &mut Book,
) -> Result<super::AccountWithdrawal, &'static str> {
    let mut staged_account = account.clone();
    let mut staged_book = book.clone();
    let result = withdraw_for_tax_staged(
        account_id,
        &mut staged_account,
        payment,
        at,
        valuation,
        &mut staged_book,
    )?;
    *account = staged_account;
    *book = staged_book;
    Ok(result)
}

// Private subtransaction; discard all staged state after an error.
pub(crate) fn withdraw_for_tax_staged(
    account_id: AccountId,
    account: &mut crate::portfolio_state::RuntimeAccount,
    payment: Currency<domain::currency::USD>,
    at: Date,
    valuation: AccountingValuation,
    book: &mut Book,
) -> Result<super::AccountWithdrawal, &'static str> {
    validate_custody_account(account_id, account, book)?;
    validate_result(account_id, account, account, book)?;
    let marks = withdrawal_marks(account);
    if payment.amount() < Decimal::ZERO {
        return Err("negative tax payment");
    }
    let remaining = super::tax_remaining_balance(account, payment);
    let mut withdrawal = super::plan_tax_withdrawal(account, remaining, at, valuation);
    let mut retained = withdrawal.selected_retained.clone().unwrap_or_else(|| {
        [
            (&account.equity, withdrawal.equity_retained_fraction),
            (&account.bond, withdrawal.bond_retained_fraction),
        ]
        .map(|(sleeve, fraction)| {
            sleeve
                .lots
                .iter()
                .map(|lot| (lot.id, lot.quantity * fraction))
                .collect()
        })
    });
    for (index, (source, receipt)) in [
        (&account.equity, &mut withdrawal.receipt.equity),
        (&account.bond, &mut withdrawal.receipt.bond),
    ]
    .into_iter()
    .enumerate()
    {
        let realized = account_priced_sales_staged(
            account_id,
            source,
            std::mem::take(receipt),
            FillSource::RetainedQuantities(&retained[index]),
            at,
            valuation,
            book,
        )?;
        *receipt = realized.realization;
        retained[index].extend(realized.retained_quantities);
    }
    withdrawal.selected_retained = Some(retained);
    account.apply_tax_withdrawal(&withdrawal);
    restore_retained_marks(account, marks)?;
    validate_result(account_id, account, account, book)?;
    Ok(withdrawal.receipt)
}

pub(crate) fn validate_account(
    account_id: AccountId,
    account: &crate::portfolio_state::RuntimeAccount,
    book: &Book,
) -> Result<(), &'static str> {
    use domain::{AccountType, currency::CurrencyFacet};
    if !matches!(
        account.account_type,
        AccountType::Taxable | AccountType::CaNonRegistered
    ) || account.currency != CurrencyFacet::Usd
        || book.account_currency(account_id)? != CurrencyFacet::Usd
        || !account.balance().is_finite()
    {
        return Err("unsupported pooled withdrawal account");
    }
    validate_native_custody(account)
}

/// Custody-only operations also support explicitly bound retirement accounts.
/// Financial realization keeps the narrower taxable-account admission above.
pub(crate) fn validate_custody_account(
    account_id: AccountId,
    account: &crate::portfolio_state::RuntimeAccount,
    book: &Book,
) -> Result<(), &'static str> {
    if !book.observed_accounts().any(|(id, _)| id == account_id) {
        return validate_account(account_id, account, book);
    }
    if matches!(
        account.account_type,
        domain::AccountType::Taxable
            | domain::AccountType::CaNonRegistered
            | domain::AccountType::Cash
            | domain::AccountType::Ucrp
            | domain::AccountType::InsuranceCashValue
    ) || account.currency != domain::currency::CurrencyFacet::Usd
        || book.account_currency(account_id)? != domain::currency::CurrencyFacet::Usd
        || !account.balance().is_finite()
    {
        return Err("unsupported observed custody account");
    }
    validate_native_custody(account)
}

fn validate_native_custody(
    account: &crate::portfolio_state::RuntimeAccount,
) -> Result<(), &'static str> {
    let mut ids = std::collections::BTreeSet::new();
    for sleeve in [&account.equity, &account.bond] {
        validate_sleeve(sleeve, account.lot_selection)?;
        if sleeve.lots.iter().any(|lot| !ids.insert(lot.id)) {
            return Err("duplicate withdrawal source lot");
        }
    }
    Ok(())
}

pub(crate) fn validate_result(
    account_id: AccountId,
    account: &crate::portfolio_state::RuntimeAccount,
    staged_account: &crate::portfolio_state::RuntimeAccount,
    book: &Book,
) -> Result<(), &'static str> {
    // Cleanup cannot discard an exact remainder, and a rounded full sale cannot
    // leave positive dollars without securities. Reject before either commit.
    for sleeve in [&staged_account.equity, &staged_account.bond] {
        validate_sleeve(sleeve, staged_account.lot_selection)?;
    }
    let retained: BTreeMap<_, _> = staged_account
        .equity
        .lots
        .iter()
        .chain(&staged_account.bond.lots)
        .map(|lot| (lot.id, lot.quantity))
        .collect();
    for lot in account
        .equity
        .lots
        .iter()
        .chain(&account.bond.lots)
        .filter(|lot| lot.quantity > 0.)
    {
        let (symbol, quantity) = book.native_position(account_id, lot.id)?;
        if symbol != &lot.symbol
            || quantity.to_f64() != Some(retained.get(&lot.id).copied().unwrap_or(0.))
        {
            return Err("withdrawal leaves runtime and pooled custody inconsistent");
        }
    }
    for (lot, _, quantity) in book.account_positions(account_id)? {
        if quantity > Decimal::ZERO && quantity.to_f64() != retained.get(&lot).copied() {
            return Err("withdrawal omits live pooled custody");
        }
    }
    Ok(())
}

fn validate_sleeve(
    sleeve: &crate::portfolio_state::Sleeve,
    selection: crate::lot_selection::LotSelection,
) -> Result<(), &'static str> {
    crate::lot_selection::select(sleeve, 1., selection)?;
    let units = sleeve.pricing_units();
    if !sleeve.value().is_finite()
        || sleeve.value() < 0.
        || !units.is_finite()
        || ((sleeve.value() > 0.) != (units > 0.))
    {
        return Err("withdrawal sleeve has inconsistent value and custody");
    }
    Ok(())
}

struct PooledWithdrawal<'a> {
    account: AccountId,
    book: &'a mut Book,
    retained: BTreeMap<LotId, f64>,
}

fn disposal_units(source: Decimal, displayed: f64, removed: f64) -> Result<Decimal, &'static str> {
    if !displayed.is_finite() || !removed.is_finite() || removed <= 0. || removed > displayed {
        return Err("invalid disposal quantity");
    }
    if removed == displayed {
        return Ok(source);
    }
    // The runner emits partial native quantities with Decimal::from_f64, not
    // from_f64_retain. Keeping binary representation noise here can exceed
    // Decimal precision when subtracting from a larger household pool.
    let mut units = Decimal::from_f64(removed).ok_or("disposal quantity is unrepresentable")?;
    if units >= source {
        // The usual f64 conversion can round a near-full sale UP past exact
        // source custody. Its shortest decimal spelling retains the intended
        // float without the long binary tail of from_f64_retain. Preserve a
        // positive source remainder; never turn a partial order into an exit.
        units = Decimal::from_str_exact(&removed.to_string())
            .map_err(|_| "disposal quantity is unrepresentable")?;
    }
    if units <= Decimal::ZERO || units >= source {
        return Err("partial disposal loses its positive custody remainder");
    }
    Ok(units)
}

/// For modeled partial fills only, preserve the nearest representable positive
/// remainder when the shortest f64 spelling exceeds Decimal's scale. The caller
/// still validates pooled subtraction and bounds the marked dollar adjustment.
fn modeled_disposal_units(
    source: Decimal,
    displayed: f64,
    removed: f64,
) -> Result<Decimal, &'static str> {
    match disposal_units(source, displayed, removed) {
        Ok(units) => Ok(units),
        Err(error) if removed.is_finite() && removed > 0. && removed < displayed => {
            let rounded = Decimal::from_f64(removed).ok_or(error)?;
            if rounded == Decimal::ZERO {
                return Ok(Decimal::ZERO);
            }
            if rounded >= source {
                let mut expanded = source;
                expanded.rescale(Decimal::MAX_SCALE);
                if expanded != source {
                    return Err(error);
                }
                let previous =
                    Decimal::from_i128_with_scale(expanded.mantissa() - 1, expanded.scale());
                if previous >= Decimal::ZERO && previous.to_f64().is_some_and(|q| q <= removed) {
                    return Ok(previous);
                }
            }
            Err(error)
        }
        Err(error) => Err(error),
    }
}

impl super::WithdrawalAccounting for PooledWithdrawal<'_> {
    fn after_gifts(
        &mut self,
        source: &crate::portfolio_state::Sleeve,
        fmv: f64,
        _: &[LotDecrement],
        gifts: &[GiftLine],
    ) -> Result<crate::portfolio_state::Sleeve, &'static str> {
        let removed = remove_gifts_staged(self.account, source, gifts, self.book)?;
        self.retained.extend(
            removed
                .iter()
                .map(|g| (g.source.lot_id, g.retained_quantity)),
        );
        let mut remaining = source.clone();
        remaining.set_value((source.value() - fmv).max(0.));
        for lot in &mut remaining.lots {
            if let Some(quantity) = self.retained.get(&lot.id) {
                lot.quantity = *quantity;
            }
        }
        Ok(remaining)
    }

    fn realize(
        &mut self,
        account: &crate::portfolio_state::RuntimeAccount,
        source: &crate::portfolio_state::Sleeve,
        amount: f64,
        at: Date,
        valuation: AccountingValuation,
    ) -> Result<Realization, &'static str> {
        // Use the existing selection policy; never infer cash sales from the
        // final combined gift/sale decrements on AccountWithdrawal.
        let native = account.realize_withdrawal_at_fx(
            source,
            amount,
            at,
            valuation
                .cad_to_usd()
                .to_f64()
                .ok_or("unrepresentable withdrawal FX")?,
        );
        let selected: Vec<_> = native
            .sells
            .iter()
            .map(|sale| LotDecrement {
                lot_id: sale.lot_id,
                shares: sale.quantity,
            })
            .collect();
        let priced = realize_selected_lots_staged(
            self.account,
            source,
            &selected,
            at,
            valuation,
            self.book,
        )?;
        self.retained.extend(priced.retained_quantities);
        Ok(priced.realization)
    }
}

#[derive(Debug)]
pub struct PooledRealization {
    pub realization: Realization,
    /// Apply these quantities directly, rather than subtracting the f64 sale
    /// a second time and drifting away from the bound tax book's custody.
    pub retained_quantities: BTreeMap<LotId, f64>,
}

#[derive(Debug)]
pub struct PooledGift {
    pub source: GiftLine,
    pub consumed_cost_nominal_cad: Currency<domain::currency::CAD>,
    pub retained_quantity: f64,
}

/// Apply separately identified in-kind gift custody reductions, atomically.
/// No SellLine, loss-journal entry or taxable income is manufactured here.
/// The existing donation policy still owns qualification and tax treatment.
/// `source` must be the sleeve that priced the gifts, before gift or sale debits.
pub fn remove_gifts(
    account: AccountId,
    source: &crate::portfolio_state::Sleeve,
    gifts: &[GiftLine],
    book: &mut Book,
) -> Result<Vec<PooledGift>, &'static str> {
    let mut staged = book.clone();
    let result = remove_gifts_staged(account, source, gifts, &mut staged)?;
    *book = staged;
    Ok(result)
}

// Private subtransaction: callers must discard their staged book on failure.
fn remove_gifts_staged(
    account: AccountId,
    source: &crate::portfolio_state::Sleeve,
    gifts: &[GiftLine],
    book: &mut Book,
) -> Result<Vec<PooledGift>, &'static str> {
    if book.account_currency(account)? != domain::currency::CurrencyFacet::Usd {
        return Err("pooled native gift pricing currently requires USD custody");
    }
    if gifts.is_empty() {
        return Ok(Vec::new());
    }
    let price = source.common_quote();
    if !price.is_finite() || price <= 0. {
        return Err("gift source is not priced");
    }
    let lots: BTreeMap<_, _> = source.lots.iter().map(|l| (l.id, l)).collect();
    if lots.len() != source.lots.len() {
        return Err("duplicate gift source lot");
    }
    let mut seen = std::collections::BTreeSet::new();
    let mut result = Vec::new();
    for gift in gifts {
        let lot = lots.get(&gift.lot_id).ok_or("gift source lot is absent")?;
        let (symbol, units) = book.native_position(account, lot.id)?;
        if !seen.insert(lot.id)
            || symbol != &gift.symbol
            || gift.symbol != lot.symbol
            || units.to_f64() != Some(lot.quantity)
            || !gift.quantity.is_finite()
            || gift.quantity <= 0.
            || gift.quantity > lot.quantity
            || !gift.unit_fmv.is_finite()
            || gift.unit_fmv <= 0.
            || gift.unit_fmv != price * lot.price_weight
        {
            return Err("gift differs from its priced custody source");
        }
        let quantity = disposal_units(units, lot.quantity, gift.quantity)?;
        let cost = book.remove_units(account, lot.id, quantity)?;
        result.push(PooledGift {
            source: gift.clone(),
            consumed_cost_nominal_cad: cost,
            retained_quantity: book
                .native_position(account, lot.id)?
                .1
                .to_f64()
                .ok_or("gift remainder is unrepresentable")?,
        });
    }
    Ok(result)
}

/// Price instructions at this source valuation and commit their CA disposals
/// atomically. An error leaves the supplied tax book unchanged. The caller
/// applies the returned holdings quantities and emits income exactly once.
/// US inputs/receipts retain the existing convention. Tax observations in CAD
/// use the USD-numeraire price level, as in the shared annual income assembler.
pub fn realize_selected_lots(
    account: AccountId,
    sleeve: &crate::portfolio_state::Sleeve,
    selected: &[LotDecrement],
    at: Date,
    valuation: AccountingValuation,
    book: &mut Book,
) -> Result<PooledRealization, &'static str> {
    book.tax_owner(account)?;
    let mut staged = book.clone();
    let result = price_selected_lots(
        account,
        sleeve,
        selected,
        at,
        valuation,
        &mut staged,
        FillSource::OpeningInstruction,
    )?;
    *book = staged;
    Ok(result)
}

// Private subtransaction: callers must discard their staged book on failure.
fn realize_selected_lots_staged(
    account: AccountId,
    sleeve: &crate::portfolio_state::Sleeve,
    selected: &[LotDecrement],
    at: Date,
    valuation: AccountingValuation,
    book: &mut Book,
) -> Result<PooledRealization, &'static str> {
    price_selected_lots(
        account,
        sleeve,
        selected,
        at,
        valuation,
        book,
        FillSource::ModeledOrder,
    )
}

enum FillSource<'a> {
    OpeningInstruction,
    ModeledOrder,
    RetainedQuantities(&'a BTreeMap<LotId, f64>),
}

fn price_selected_lots(
    account: AccountId,
    sleeve: &crate::portfolio_state::Sleeve,
    selected: &[LotDecrement],
    at: Date,
    valuation: AccountingValuation,
    book: &mut Book,
    source: FillSource<'_>,
) -> Result<PooledRealization, &'static str> {
    if book.account_currency(account)? != domain::currency::CurrencyFacet::Usd {
        return Err("pooled native lot pricing currently requires USD custody");
    }
    let receipt = realize_selected_lots_at_fx(
        sleeve,
        selected,
        at,
        valuation
            .cad_to_usd()
            .to_f64()
            .ok_or("pooled sale FX is unrepresentable")?,
    )?;
    account_priced_sales_staged(account, sleeve, receipt, source, at, valuation, book)
}

/// Fit only a modeled partial order to the nearest representable quantity so
/// native custody and individual property receipts remain exact. Source facts
/// and full exits retain their units. The caller bounds the aggregate marked
/// dollar adjustment by the sleeve's existing arithmetic precision and reprices
/// all fitted fills. Explicit opening instructions additionally retain their
/// source-relative quantity bound and may never increase. A modeled partial
/// order below the conversion quantum may become zero, retaining the lot.
fn fit_modeled_disposal(
    book: &Book,
    account: AccountId,
    lot: LotId,
    source: Decimal,
    proposed: Decimal,
    allow_upward: bool,
) -> Result<Decimal, &'static str> {
    if book.disposition_shares(account, lot, proposed)?.is_some() {
        return Ok(proposed);
    }
    if proposed == source {
        return Err("full source disposal has an inexact property conversion");
    }
    let tolerance = source
        .to_f64()
        .ok_or("unrepresentable source quantity")?
        .abs()
        * 8.
        * f64::EPSILON;
    for rounded in
        tax::quantity::conversion_neighbors(proposed, book.property_units(account, lot)?.1)?
    {
        // A generated partial order must not become a full exit. Fitting
        // upward is permitted for modeled orders only. The caller enforces
        // the unchanged aggregate dollar bound before changing custody.
        if rounded >= source
            || (!allow_upward && rounded > proposed)
            || (!allow_upward
                && (proposed - rounded)
                    .abs()
                    .to_f64()
                    .ok_or("unrepresentable quantity adjustment")?
                    > tolerance)
        {
            continue;
        }
        if rounded == Decimal::ZERO || book.disposition_shares(account, lot, rounded)?.is_some() {
            return Ok(rounded);
        }
    }
    if proposed
        .to_f64()
        .ok_or("unrepresentable quantity adjustment")?
        <= tolerance
    {
        return Ok(Decimal::ZERO);
    }
    Err("modeled disposal cannot preserve exact custody within native unit precision")
}

// The receipt was priced by the shared realizer. Tax payments additionally
// supply directly computed retained quantities: an almost-full f64 sale can
// round to the opening quantity even when a positive remainder is intended.
fn account_priced_sales_staged(
    account: AccountId,
    sleeve: &crate::portfolio_state::Sleeve,
    mut receipt: Realization,
    source: FillSource<'_>,
    at: Date,
    valuation: AccountingValuation,
    book: &mut Book,
) -> Result<PooledRealization, &'static str> {
    if receipt.sells.iter().any(|sale| {
        !sale.quantity.is_finite()
            || sale.quantity <= 0.
            || !sale.unit_proceeds.is_finite()
            || !sale.tax.valid_us_character()
    }) || receipt.income.iter().any(|line| !line.amount.is_finite())
    {
        return Err("unrepresentable priced withdrawal");
    }
    let lots: BTreeMap<_, _> = sleeve.lots.iter().map(|l| (l.id, l)).collect();
    let mut exact_sales = BTreeMap::new();
    let mut quantized = false;
    let mut value_adjustment = 0.;
    for sale in &receipt.sells {
        let lot = lots[&sale.lot_id];
        let (symbol, units) = book.native_position(account, lot.id)?;
        if symbol != &lot.symbol || units.to_f64() != Some(lot.quantity) {
            return Err("runtime sale lot differs from bound ACB custody");
        }
        // A full native sale consumes the exact source quantity, including any
        // sub-ULP difference from its runtime f64 display. Partial instructions
        // use the same Decimal conversion as native trade emission.
        let sold = if let FillSource::RetainedQuantities(remaining) = &source {
            let retained = remaining[&lot.id];
            if retained == lot.quantity {
                // The requested modeled debit is below the displayed lot's
                // precision. Preserve the source; the dollar bound below still
                // applies to the originally priced sale.
                Decimal::ZERO
            } else if retained == 0. {
                units
            } else {
                let retained = Decimal::from_f64(retained)
                    .filter(|q| *q > Decimal::ZERO && *q < units)
                    .ok_or("tax withdrawal remainder is unrepresentable")?;
                let sold = units - retained;
                if units - sold != retained {
                    return Err("tax withdrawal loses retained custody precision");
                }
                sold
            }
        } else {
            modeled_disposal_units(units, lot.quantity, sale.quantity)?
        };
        let fitted = if sold == Decimal::ZERO {
            Decimal::ZERO
        } else {
            fit_modeled_disposal(
                book,
                account,
                lot.id,
                units,
                sold,
                !matches!(source, FillSource::OpeningInstruction),
            )?
        };
        let adjustment = (sale.quantity
            - fitted
                .to_f64()
                .ok_or("unrepresentable modeled sale adjustment")?)
            * sale.unit_proceeds;
        value_adjustment += adjustment.abs();
        if !value_adjustment.is_finite()
            || value_adjustment > modeled_value_precision(sleeve.value())
        {
            return Err("modeled disposal adjustment exceeds sleeve value precision");
        }
        // Conversion to Decimal itself can change a very small modeled fill,
        // even when no additional pool fitting is needed. Reprice that too.
        quantized |= fitted != sold || fitted.to_f64() != Some(sale.quantity);
        exact_sales.insert(lot.id, fitted);
    }
    if quantized {
        // Reprice through the existing US/CA realizer, including US income
        // aggregates. Do not keep old gains after changing modeled quantities.
        let selected = receipt
            .sells
            .iter()
            .filter(|sale| exact_sales[&sale.lot_id] > Decimal::ZERO)
            .map(|sale| {
                Ok(LotDecrement {
                    lot_id: sale.lot_id,
                    shares: exact_sales[&sale.lot_id]
                        .to_f64()
                        .ok_or("unrepresentable modeled shares")?,
                })
            })
            .collect::<Result<Vec<_>, &'static str>>()?;
        receipt = realize_selected_lots_at_fx(
            sleeve,
            &selected,
            at,
            valuation
                .cad_to_usd()
                .to_f64()
                .ok_or("unrepresentable sale FX")?,
        )?;
    }
    // Rounded-away modeled orders retain exact source custody. This also
    // overrides any independently computed tax-withdrawal remainder; no shares,
    // basis, proceeds or gain can disappear merely because an order is tiny.
    let mut retained_quantities = exact_sales
        .iter()
        .filter(|(_, sold)| **sold == Decimal::ZERO)
        .map(|(lot, _)| {
            Ok((
                *lot,
                book.native_position(account, *lot)?
                    .1
                    .to_f64()
                    .ok_or("pooled retained quantity is unrepresentable")?,
            ))
        })
        .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
    let mut nominal_ca_gain = Decimal::ZERO;
    let taxable = book.tax_owner(account).is_ok();
    for sale in &mut receipt.sells {
        let lot = lots[&sale.lot_id];
        let sold = exact_sales[&lot.id];
        sale.exact_quantity = Some(domain::quantity::Quantity::new(sold));
        if taxable {
            let realized = book.dispose(
                account,
                lot.id,
                sold,
                sale_proceeds_nominal_cad(sale, valuation)?,
            )?;
            sale.acb_transaction = match book.accounting_point() {
                Some(tax::ca::acb_book::audit::Point::After(id)) => Some(id),
                _ => None,
            };
            sale.tax.ca_gain = display_cad_gain(realized.gain, valuation)?;
            nominal_ca_gain = nominal_ca_gain
                .checked_add(realized.gain.amount())
                .ok_or("pooled CA total overflow")?;
        } else {
            book.observe_disposal(account, lot.id, sold)?;
            // A custody observation is not a personal capital-gain assessment.
            // Taxation of money withdrawn from the wrapper remains owned by
            // the shared AccountWithdrawal/account-type emission policy.
            sale.acb_transaction = None;
            sale.tax.us_gain = 0.;
            sale.tax.us_short_term_loss_as_long_term = 0.;
            sale.tax.ca_gain = 0.;
        }
        retained_quantities.insert(
            lot.id,
            book.native_position(account, lot.id)?
                .1
                .to_f64()
                .ok_or("pooled retained quantity is unrepresentable")?,
        );
    }
    receipt
        .income
        .retain(|line| taxable && line.facet != TaxFacet::RealizedGainCA);
    if nominal_ca_gain != Decimal::ZERO {
        receipt.income.push(IncomeLine {
            facet: TaxFacet::RealizedGainCA,
            amount: nominal_ca_gain
                .checked_div(valuation.usd_price_level())
                .and_then(|g| g.to_f64())
                .ok_or("pooled CA income is unrepresentable")?,
        });
    }
    Ok(PooledRealization {
        realization: receipt,
        retained_quantities,
    })
}

pub(crate) fn display_cad_gain(
    gain: Currency<domain::currency::CAD>,
    valuation: AccountingValuation,
) -> Result<f64, &'static str> {
    gain.amount()
        .checked_div(valuation.usd_price_level())
        .and_then(|g| g.to_f64())
        .ok_or("pooled CA gain is unrepresentable")
}

/// One binding for opening and continuation receipts. The current raw gain may
/// differ after a historical cost revision; immutable sale coordinates may not.
pub(crate) fn accounted_sale(
    book: &Book,
    account: AccountId,
    member: domain::id::MemberId,
    at: Date,
    source: &crate::realization::SellLine,
    valuation: AccountingValuation,
) -> Result<tax::ca::acb_book::audit::RecordedSale, &'static str> {
    let sale = book.recorded_sale(
        source
            .acb_transaction
            .ok_or("sale predates the accounting checkpoint")?,
    )?;
    validate_accounted_sale(book, &sale, account, member, at, source, valuation)?;
    Ok(sale)
}

/// Validate a receipt resolved from the current immutable book, including a
/// bulk lookup. The caller must not retain the receipt across basis revisions.
pub(crate) fn validate_accounted_sale(
    book: &Book,
    sale: &tax::ca::acb_book::audit::RecordedSale,
    account: AccountId,
    member: domain::id::MemberId,
    at: Date,
    source: &crate::realization::SellLine,
    valuation: AccountingValuation,
) -> Result<(), &'static str> {
    if Some(sale.transaction) != source.acb_transaction
        || sale.account != account
        || sale.member != member
        || sale.at != at
        || sale.lot != source.lot_id
        || Some(sale.native_units) != source.exact_quantity
        || *book.native_position(sale.account, sale.lot)?.0 != source.tax.symbol
        || sale.proceeds != sale_proceeds_nominal_cad(source, valuation)?
    {
        return Err("sale differs from its accounted transaction");
    }
    Ok(())
}

/// One proceeds conversion for execution and immutable receipt verification.
/// The sale carries the runtime USD price; the tax book records nominal CAD.
pub(crate) fn sale_proceeds_nominal_cad(
    sale: &crate::realization::SellLine,
    valuation: cashflow::accounting::AccountingValuation,
) -> Result<Currency<domain::currency::CAD>, &'static str> {
    Decimal::from_f64_retain(sale.quantity * sale.unit_proceeds)
        .and_then(|p| p.checked_mul(valuation.usd_price_level()))
        .and_then(|p| p.checked_div(valuation.cad_to_usd()))
        .map(Currency::new)
        .ok_or("pooled sale proceeds are unrepresentable")
}

#[cfg(test)]
mod disposal_precision_tests {
    use super::*;

    #[test]
    fn subquantum_generated_purchase_requires_an_immaterial_marked_adjustment() {
        let (book, account, lots) = precision_book(["1", "1"]);
        let binding = tax::ca::acb_book::PropertyBinding {
            account,
            lot: LotId::new(),
            property: book.property_units(account, lots[0].id).unwrap().0.into(),
            shares_per_native_unit: Decimal::ONE,
        };
        let quantity = 5.633268099940706e-29;
        assert_eq!(
            fit_modeled_acquisition(
                &book,
                &binding,
                quantity,
                13.04751566545673,
                modeled_value_precision(0.)
            )
            .unwrap(),
            Decimal::ZERO
        );
        // A small number of units can still cost material money. Never turn
        // that funding into a zero fill or invent a minimum-size purchase.
        assert!(
            fit_modeled_acquisition(&book, &binding, quantity, 1e30, modeled_value_precision(0.))
                .is_err()
        );
        // Even tiny funding cannot bypass invalid/missing property admission.
        let invalid = tax::ca::acb_book::PropertyBinding {
            shares_per_native_unit: Decimal::ZERO,
            ..binding
        };
        assert!(
            fit_modeled_acquisition(&book, &invalid, 1., 1., modeled_value_precision(0.)).is_err()
        );
        assert!(
            fit_modeled_acquisition(&book, &invalid, quantity, 1., modeled_value_precision(0.))
                .is_err()
        );
    }

    #[test]
    fn incremental_partition_matches_full_admission_and_rolls_back_rejections() {
        for (units, scale) in [
            ("100", "1"),
            ("0.0022366819737684875", "0.006181998232"),
            ("19.99", "0.01"),
        ] {
            let custody = ReplacementCustody {
                units: Decimal::from_str_exact(units).unwrap(),
                scale: Decimal::from_str_exact(scale).unwrap(),
            };
            let displayed = custody.units.to_f64().unwrap();
            let mut partition = ReplacementPartition::new(custody, displayed);
            let mut accepted = Vec::new();
            let mut pairs = vec![
                (0., displayed * 0.45),
                (displayed * 0.3, displayed * 0.9), // Overlapping US/CA boundaries.
                (0., 1e-29),                        // Unrepresentable interval.
                (f64::NAN, displayed),
                (-1., 0.),
                (0., f64::INFINITY),
                (-0., displayed),
                (1e-27, displayed * 0.45),
            ];
            let mut seed = 73u64;
            for _ in 0..300 {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                let start = displayed * ((seed >> 32) % 10000) as f64 / 10000.;
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                let end = displayed * ((seed >> 32) % 10000) as f64 / 10000.;
                pairs.push((start, end));
            }
            let mut rejected = 0;
            for (start, end) in pairs {
                let expected = replacement_partition_representable(
                    custody,
                    displayed,
                    accepted.iter().copied().chain([start, end]),
                );
                let before = partition.cuts.clone();
                assert_eq!(
                    partition.admit(start, end),
                    expected,
                    "{units}: {start}..{end}"
                );
                if expected {
                    accepted.extend([start, end]);
                } else {
                    rejected += 1;
                    assert_eq!(partition.cuts, before);
                }
            }
            assert!(rejected > 0);
            assert!(replacement_partition_representable(
                custody,
                displayed,
                accepted.into_iter()
            ));
        }
    }

    #[test]
    fn fragmented_custody_keeps_its_quote_across_a_proportional_withdrawal() {
        use crate::portfolio_state::RuntimeLot;
        let state = crate::portfolio_state::test_helpers::single_account_state(100_000., 1.);
        let mut account = state.accounts().next().unwrap().1.clone();
        let at = Date::from_ymd(2026, 1, 1).unwrap();
        account.equity.lots = (0..1001)
            .map(|i| RuntimeLot {
                fund_history: None,
                id: LotId::new(),
                symbol: domain::symbol::Symbol::new("A"),
                quantity: if i == 0 { 1. } else { 1e-12 },
                price_weight: 1.,
                basis: portfolio::LotBasis {
                    us_per_unit: 1.,
                    ca_per_unit: 1.,
                },
                acquired_at: at,
                purchased_at: Some(at),
                asset_class: domain::AssetClass::Equity,
            })
            .collect();
        let units = account.equity.pricing_units();
        assert_eq!(units, 1.000000001);
        account.equity.lots.reverse();
        assert_eq!(account.equity.pricing_units(), units);
        account.equity.lots.reverse();
        let marks = withdrawal_marks(&account);
        for lot in &mut account.equity.lots {
            lot.quantity *= 0.7;
        }
        account.equity.set_value(70_000.);
        restore_retained_marks(&mut account, marks).unwrap();
        assert!((account.equity.value() - 70_000.).abs() <= modeled_value_precision(100_000.));
        // A real custody discrepancy must still fail; no tolerance was widened.
        account.equity.lots[0].quantity -= 0.00001;
        assert!(restore_retained_marks(&mut account, marks).is_err());
    }

    #[test]
    fn sub_dollar_model_fill_preserves_exact_custody_without_relative_precision_failure() {
        use crate::portfolio_state::{RuntimeLot, Sleeve};
        let (mut book, account, lots) = precision_book(["100", "0.000000000000002"]);
        let lot = &lots[1];
        let source = lot.quantity.amount();
        let sleeve = Sleeve::new(
            2e-13,
            vec![RuntimeLot {
                fund_history: None,
                id: lot.id,
                symbol: lot.symbol.clone(),
                quantity: source.to_f64().unwrap(),
                price_weight: 1.,
                basis: portfolio::LotBasis {
                    us_per_unit: 0.5,
                    ca_per_unit: 0.5,
                },
                acquired_at: lot.acquired_at,
                purchased_at: lot.purchased_at,
                asset_class: domain::AssetClass::Equity,
            }],
        );
        let requested = 2.7247309684753485e-17;
        let result = realize_selected_lots_staged(
            account,
            &sleeve,
            &[LotDecrement {
                lot_id: lot.id,
                shares: requested,
            }],
            lot.acquired_at,
            AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap(),
            &mut book,
        )
        .unwrap();
        let sale = &result.realization.sells[0];
        let exact = sale.exact_quantity.unwrap().amount();
        let retained = book.native_position(account, lot.id).unwrap().1;
        assert!(exact > Decimal::ZERO && retained > Decimal::ZERO);
        assert_eq!(source - retained, exact);
        assert_eq!(retained + exact, source);
        assert_eq!(sale.quantity, exact.to_f64().unwrap());
        let error = (requested - sale.quantity).abs() * sale.unit_proceeds;
        assert!(error > sleeve.value() * 8. * f64::EPSILON);
        assert!(error < 1e-23);
        assert!(error < modeled_value_precision(sleeve.value()));
        assert!(modeled_value_precision(sleeve.value()) < 2e-15);
    }

    #[test]
    fn replacement_partition_preserves_units_without_an_owner_pool_precision_limit() {
        let (book, account, lots) = precision_book(["0.01", "19.99"]);
        let custody = ReplacementCustody::from_book(&book, account, lots[0].id).unwrap();
        assert!(
            book.disposition_shares(account, lots[0].id, custody.units)
                .unwrap()
                .is_some()
        );
        // A large owner pool no longer prevents exact tiny-lot partitions.
        assert!(replacement_partition_representable(
            ReplacementCustody::isolated(custody.units),
            0.01,
            [1e-28].into_iter()
        ));
        assert!(replacement_partition_representable(
            custody,
            0.01,
            [1e-28].into_iter()
        ));
        assert!(replacement_partition_representable(
            custody,
            0.01,
            [0.005].into_iter()
        ));
        assert!(replacement_partition_representable(
            custody,
            0.01,
            std::iter::empty()
        ));
    }

    #[test]
    fn near_full_native_sale_preserves_its_exact_positive_remainder() {
        let source = Decimal::from_str_exact("46.123292280699471").unwrap();
        let displayed = source.to_f64().unwrap();
        let removed = 46.123292280699445;
        assert!(Decimal::from_f64(removed).unwrap() > source);
        let sold = disposal_units(source, displayed, removed).unwrap();
        assert!(sold > Decimal::ZERO && sold < source);
        assert_eq!(sold.to_f64(), Some(removed));
        assert_eq!(
            source - sold,
            Decimal::from_str_exact("0.000000000000026").unwrap()
        );
        assert_eq!(
            disposal_units(source, displayed, displayed).unwrap(),
            source
        );
        assert!(disposal_units(source, displayed, displayed + 1.).is_err());
    }

    fn precision_book(quantities: [&str; 2]) -> (Book, AccountId, Vec<portfolio::Lot>) {
        use domain::{
            AccountType, currency::CurrencyFacet, id::MemberId, quantity::Quantity, symbol::Symbol,
            tax_attribution::TaxAttribution,
        };
        use portfolio::{Account, AccountHoldings, Holdings, Lot, LotBasis};
        let account = AccountId::new();
        let owner = MemberId::new();
        let at = Date::from_ymd(2026, 1, 1).unwrap();
        let accounts = BTreeMap::from([(
            account,
            Account {
                id: account,
                legal_owners: [owner].into_iter().collect(),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at: at,
                closed_at: None,
                currency: CurrencyFacet::Usd,
            },
        )]);
        let lots: Vec<_> = quantities
            .into_iter()
            .map(|q| Lot {
                id: LotId::new(),
                symbol: Symbol::new("ABC"),
                quantity: Quantity::new(Decimal::from_str_exact(q).unwrap()),
                basis: LotBasis {
                    us_per_unit: Currency::from_f64(1.),
                    ca_per_unit: Currency::from_f64(1.),
                },
                market_unit_price: Currency::from_f64(1.),
                acquired_at: at,
                purchased_at: Some(at),
            })
            .collect();
        let bindings = lots
            .iter()
            .map(|l| tax::ca::acb_book::PropertyBinding {
                account,
                lot: l.id,
                property: "ABC common shares".into(),
                shares_per_native_unit: Decimal::ONE,
            })
            .collect::<Vec<_>>();
        let holdings = Holdings {
            per_account: BTreeMap::from([(
                account,
                AccountHoldings {
                    balance: Currency::new(lots.iter().map(|l| l.quantity.amount()).sum()),
                    lots: lots.clone(),
                },
            )]),
        };
        (
            Book::from_holdings(&accounts, &holdings, &bindings).unwrap(),
            account,
            lots,
        )
    }

    #[test]
    fn modeled_sale_retains_exact_requested_units_despite_a_larger_owner_pool() {
        let (mut book, account, lots) = precision_book(["72.363465386812355", "0.000000000000026"]);
        let tiny = lots[1].id;
        let source = lots[1].quantity.amount();
        let proposed = Decimal::from_str_exact("0.0000000000000003540538549423").unwrap();
        assert_eq!(
            book.disposition_shares(account, tiny, proposed).unwrap(),
            Some(domain::quantity::Quantity::new(proposed))
        );
        let fitted = fit_modeled_disposal(&book, account, tiny, source, proposed, false).unwrap();
        assert_eq!(fitted, proposed);
        book.dispose(account, tiny, fitted, Currency::zero())
            .unwrap();
        let remaining = book.native_position(account, tiny).unwrap().1;
        assert_eq!(source - remaining, fitted);
        assert!(remaining > Decimal::ZERO);
    }

    #[test]
    fn modeled_partial_sale_uses_exact_conversion_grid_instead_of_decimal_places() {
        let (mut book, account, _) = precision_book(["1", "1"]);
        let source = Decimal::from_str_exact("0.01160988077425030").unwrap();
        let proposed = Decimal::from_str_exact("0.00937319880047294").unwrap();
        let scale = Decimal::from_str_exact("0.006181998232").unwrap();
        let lot = LotId::new();
        let binding = tax::ca::acb_book::PropertyBinding {
            account,
            lot,
            property: "converted shares".into(),
            shares_per_native_unit: scale,
        };
        book.acquire(
            binding.clone(),
            domain::symbol::Symbol::new("ABC"),
            source,
            Currency::zero(),
        )
        .unwrap();
        assert!(
            book.disposition_shares(account, lot, proposed)
                .unwrap()
                .is_none()
        );
        let fitted = fit_modeled_disposal(&book, account, lot, source, proposed, true).unwrap();
        assert_eq!(
            fitted,
            Decimal::from_str_exact("0.0093731988004729375").unwrap()
        );
        assert_eq!(
            fit_modeled_disposal(&book, account, lot, source, proposed, false).unwrap(),
            fitted
        );
        let mut purchase_binding = binding.clone();
        purchase_binding.lot = LotId::new();
        let purchased = fit_modeled_acquisition(
            &book,
            &purchase_binding,
            proposed.to_f64().unwrap(),
            1.,
            1e-17,
        )
        .unwrap();
        assert!((purchased - proposed).abs().to_f64().unwrap() <= 1e-17);
        book.dispose(account, lot, fitted, Currency::zero())
            .unwrap();
        let retained = book.native_position(account, lot).unwrap().1;
        assert_eq!(
            tax::quantity::ExactUnits::total([fitted, retained])
                .unwrap()
                .to_decimal(),
            Some(source)
        );
        assert_eq!(book.archive().restore().unwrap(), book);
        book.dispose(account, lot, retained, Currency::zero())
            .unwrap();
        assert!(
            book.owner_pool_shares(account, lot)
                .unwrap()
                .amount()
                .is_zero()
        );
    }

    #[test]
    fn modeled_converted_fill_uses_unchanged_dollar_precision_and_exact_custody() {
        use crate::portfolio_state::{RuntimeLot, Sleeve};
        let source = Decimal::from_str_exact("0.0022366819737684875").unwrap();
        let proposed = Decimal::from_str_exact("0.000002315173496243543").unwrap();
        let scale = Decimal::from_str_exact("0.006181998232").unwrap();
        for price in [1., 1e18] {
            let (mut book, account, _) = precision_book(["1", "1"]);
            let id = LotId::new();
            let at = Date::from_ymd(2026, 1, 1).unwrap();
            book.acquire(
                tax::ca::acb_book::PropertyBinding {
                    account,
                    lot: id,
                    property: "converted shares".into(),
                    shares_per_native_unit: scale,
                },
                domain::symbol::Symbol::new("ABC"),
                source,
                Currency::zero(),
            )
            .unwrap();
            let sleeve = Sleeve::new(
                source.to_f64().unwrap() * price,
                vec![RuntimeLot {
                    fund_history: None,
                    id,
                    symbol: domain::symbol::Symbol::new("ABC"),
                    quantity: source.to_f64().unwrap(),
                    price_weight: 1.,
                    basis: portfolio::LotBasis {
                        us_per_unit: 0.,
                        ca_per_unit: 0.,
                    },
                    acquired_at: at,
                    purchased_at: Some(at),
                    asset_class: domain::asset_class::AssetClass::Equity,
                }],
            );
            let selected = [LotDecrement {
                lot_id: id,
                shares: proposed.to_f64().unwrap(),
            }];
            let value = AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap();
            let before = book.clone();
            assert!(
                realize_selected_lots(account, &sleeve, &selected, at, value, &mut book).is_err()
            );
            assert_eq!(book, before); // Explicit opening instructions retain their stricter guard.
            let result =
                realize_selected_lots_staged(account, &sleeve, &selected, at, value, &mut book);
            if price == 1. {
                let result = result.unwrap();
                let sold = &result.realization.sells[0];
                let exact = sold.exact_quantity.unwrap().amount();
                assert_eq!(
                    exact,
                    Decimal::from_str_exact("0.0000023151734962375").unwrap()
                );
                let error = (sold.quantity - selected[0].shares).abs() * price;
                assert!(error <= modeled_value_precision(sleeve.value()));
                assert!(error / price > source.to_f64().unwrap() * 8. * f64::EPSILON);
                assert_eq!(
                    tax::quantity::ExactUnits::total([
                        exact,
                        book.native_position(account, id).unwrap().1
                    ])
                    .unwrap(),
                    source
                );
                assert_eq!(book.archive().restore().unwrap(), book);
                assert_eq!(sold.tax.us_gain, sold.quantity * price);
            } else {
                assert_eq!(
                    result.unwrap_err(),
                    "modeled disposal adjustment exceeds sleeve value precision"
                );
                assert_eq!(book, before); // Reject before committing an economically larger correction.
            }
        }
    }

    #[test]
    fn native_and_opening_orders_preserve_small_sales_in_a_large_owner_pool() {
        use crate::portfolio_state::{RuntimeLot, Sleeve};
        let (mut book, account, lots) = precision_book(["100000000000000", "0.528614605973440"]);
        let source = &lots[1];
        let units = source.quantity.amount();
        let removed = 0.00019930649909938314;
        let price = 4.972516202566786;
        let sleeve = Sleeve::new(
            units.to_f64().unwrap() * price,
            vec![RuntimeLot {
                fund_history: None,
                id: source.id,
                symbol: source.symbol.clone(),
                quantity: units.to_f64().unwrap(),
                price_weight: 1.,
                basis: portfolio::LotBasis {
                    us_per_unit: 0.5,
                    ca_per_unit: 0.5,
                },
                acquired_at: source.acquired_at,
                purchased_at: source.purchased_at,
                asset_class: domain::AssetClass::Equity,
            }],
        );
        let before = book.clone();
        let mut opening_book = before.clone();
        let opening = realize_selected_lots(
            account,
            &sleeve,
            &[LotDecrement {
                lot_id: source.id,
                shares: removed,
            }],
            source.acquired_at,
            AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap(),
            &mut opening_book,
        )
        .unwrap();
        assert_eq!(book, before);
        let result = realize_selected_lots_staged(
            account,
            &sleeve,
            &[LotDecrement {
                lot_id: source.id,
                shares: removed,
            }],
            source.acquired_at,
            AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap(),
            &mut book,
        )
        .unwrap();
        let remaining = book.native_position(account, source.id).unwrap().1;
        let actual = units - remaining;
        assert_eq!(actual, Decimal::from_f64(removed).unwrap());
        assert_eq!(book, opening_book);
        assert_eq!(
            opening.realization.sells[0].exact_quantity,
            result.realization.sells[0].exact_quantity
        );
        assert!(remaining > Decimal::ZERO);
        let sale = &result.realization.sells[0];
        assert_eq!(sale.quantity, actual.to_f64().unwrap());
        assert!(
            ((sale.quantity - removed) * price).abs() <= modeled_value_precision(sleeve.value())
        );
        assert!((sale.tax.us_gain - sale.quantity * (sale.unit_proceeds - 0.5)).abs() < 1e-15);
    }

    #[test]
    fn sub_quantum_modeled_sale_retains_the_lot_and_emits_no_proceeds_or_gain() {
        use crate::portfolio_state::{RuntimeLot, Sleeve};
        let (mut book, account, lots) = precision_book([
            "86.38056330749002562887876108",
            "0.0000000000000000000000004500",
        ]);
        let original = book.clone();
        let tiny = lots[1].id;
        let source = lots[1].quantity.amount();
        let proposed = Decimal::from_str_exact("0.0000000000000000000000000059").unwrap();
        assert_eq!(
            book.disposition_shares(account, tiny, proposed).unwrap(),
            Some(domain::quantity::Quantity::new(proposed))
        );
        assert_eq!(
            fit_modeled_disposal(&book, account, tiny, source, proposed, false).unwrap(),
            proposed
        );
        let at = lots[0].acquired_at;
        let sleeve = Sleeve::new(
            lots.iter()
                .map(|l| l.quantity.amount().to_f64().unwrap())
                .sum(),
            lots.iter()
                .map(|lot| RuntimeLot {
                    fund_history: None,
                    id: lot.id,
                    symbol: lot.symbol.clone(),
                    quantity: lot.quantity.amount().to_f64().unwrap(),
                    price_weight: 1.,
                    basis: portfolio::LotBasis {
                        us_per_unit: 0.5,
                        ca_per_unit: 0.5,
                    },
                    acquired_at: lot.acquired_at,
                    purchased_at: lot.purchased_at,
                    asset_class: domain::AssetClass::Equity,
                })
                .collect(),
        );
        for removed in [5.9e-30, 1e-29] {
            let selected = [LotDecrement {
                lot_id: tiny,
                shares: removed,
            }];
            let result = realize_selected_lots_staged(
                account,
                &sleeve,
                &selected,
                at,
                AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap(),
                &mut book,
            )
            .unwrap();
            assert!(result.realization.sells.is_empty());
            assert!(result.realization.income.is_empty());
            assert!(result.realization.decrements.is_empty());
            assert_eq!(result.retained_quantities[&tiny], source.to_f64().unwrap());
            assert_eq!(book, original);

            // A large owner pool cannot justify dropping a material transaction in
            // another, tiny account: the marked sleeve-value bound applies too.
            let only_tiny = Sleeve::new(100., vec![sleeve.lots[1].clone()]);
            assert_eq!(
                realize_selected_lots_staged(
                    account,
                    &only_tiny,
                    &selected,
                    at,
                    AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap(),
                    &mut book
                )
                .unwrap_err(),
                "modeled disposal adjustment exceeds sleeve value precision"
            );
            assert_eq!(book, original);
        }
    }

    #[test]
    fn near_full_tiny_modeled_fill_keeps_one_exact_quantum_instead_of_dropping_the_order() {
        let (mut book, account, lots) = precision_book(["1", "0.000000000000026545673000709"]);
        let lot = lots[1].id;
        let source = lots[1].quantity.amount();
        let displayed = source.to_f64().unwrap();
        let removed = displayed.next_down();
        assert!(disposal_units(source, displayed, removed).is_err());
        let sold = modeled_disposal_units(source, displayed, removed).unwrap();
        assert!(sold > Decimal::ZERO && sold < source);
        assert!(sold.to_f64().unwrap() <= removed);
        assert_eq!(source - sold, Decimal::new(1, Decimal::MAX_SCALE));
        let fitted = fit_modeled_disposal(&book, account, lot, source, sold, false).unwrap();
        assert_eq!(fitted, sold);
        book.dispose(account, lot, sold, Currency::zero()).unwrap();
        assert_eq!(book.native_position(account, lot).unwrap().1, source - sold);
        assert_eq!(
            modeled_disposal_units(source, displayed, displayed).unwrap(),
            source
        );
    }
}
