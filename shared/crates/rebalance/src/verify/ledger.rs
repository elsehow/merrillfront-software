use super::cash::{self, Posting};
use super::{BTreeMap, Datelike, Decimal, Request, Serialize};
use books::{Books, Key, Part};
use portfolio::units::{from_cents, round_cents, spread_cents, to_cents};
use rust_decimal::prelude::ToPrimitive;
use tax::us::cap_gains::{GainCharacter, classify_holding_period};

#[derive(Serialize)]
pub struct SoldLot {
    pub source_index: usize,
    pub source_lot_id: Option<String>,
    pub symbol: String,
    pub quantity: Decimal,
    pub remaining_quantity: Decimal,
    pub gross_proceeds_usd: Decimal,
    pub commission_usd: Decimal,
    pub released_basis_usd: Decimal,
    pub remaining_basis_usd: Decimal,
    pub tax_gain_usd: Decimal,
    pub long_term: bool,
    pub owner_index: Option<usize>,
    /// Reference, low gain and high gain, in the supplied Canadian basis scenarios.
    pub ca_gain_cad: Option<[Decimal; 3]>,
    pub released_basis_cad: Option<[Decimal; 3]>,
    pub canadian_pool: Option<String>,
}

#[derive(Serialize)]
pub struct BoughtOrder {
    pub symbol: String,
    pub quantity: u64,
    pub mark_usd: Decimal,
    pub limit_usd: Decimal,
    pub commission_usd: Decimal,
    pub basis_usd: Decimal,
    pub basis_cad: Option<Decimal>,
    pub canadian_pool: Option<String>,
    pub owner_index: Option<usize>,
}

#[derive(Serialize)]
pub struct ClosingPool {
    pub shares: Decimal,
    /// Reference, low gain and high gain assumptions.
    pub basis_cad: [Decimal; 3],
}

#[derive(Serialize)]
pub struct Booking {
    pub opening_usd: Decimal,
    pub reported_settled_usd: Option<Decimal>,
    pub usable_cash_reserve_usd: Decimal,
    pub gross_proceeds_usd: Decimal,
    pub bought_at_marks_usd: Decimal,
    pub bought_at_limits_usd: Decimal,
    pub commissions_usd: Decimal,
    pub spread_allowance_usd: Decimal,
    /// The unrounded modeled transaction cost used for marked allocation.
    pub transaction_cost: Decimal,
    pub closing_usd_at_marks: Decimal,
    pub closing_usd_at_limits: Decimal,
    pub closing_cad_pools: Option<BTreeMap<String, ClosingPool>>,
}

pub(super) struct Execution {
    pub keeps_reserve: bool,
    pub booking: Booking,
    pub sells: Vec<SoldLot>,
    pub purchases: Vec<BoughtOrder>,
}

fn cents(v: Decimal) -> Result<u64, &'static str> {
    to_cents(round_cents(v)).ok_or("USD/CAD value exceeds the cent book")
}

// Source broker corporate actions can leave shares with nine decimal places.
// The proved book operates in integral share units and is agnostic to this scale.
pub(super) fn shares(v: Decimal) -> Result<u64, &'static str> {
    v.checked_mul(Decimal::from(1_000_000_000_u64))
        .filter(|s| s.fract().is_zero())
        .and_then(|s| s.to_u64())
        .ok_or("Share count exceeds the share book or its precision")
}

fn from_share_units(units: u64) -> Decimal {
    Decimal::from_i128_with_scale(i128::from(units), 9).normalize()
}

fn acquisition_day(date: chrono::NaiveDate) -> u64 {
    let date = domain::time::Date::from_ymd(date.year(), date.month(), date.day())
        .expect("validated Gregorian date");
    portfolio::units::book_day(date)
}

fn check_pool_capacity(
    book: &Books,
    account: usize,
    owner: usize,
    security: usize,
    quantity: u64,
    costs: &[u64],
) -> Result<(), String> {
    for (country, cost) in costs.iter().enumerate() {
        if book.pooled(country, account) {
            let (held, basis) = book.entry(country, owner, Key::Pool(security));
            if held.checked_add(quantity).is_none() || basis.checked_add(*cost).is_none() {
                return Err("Pooled shares or basis exceed the proved book's capacity".into());
            }
        }
    }
    Ok(())
}

pub(super) fn execute(r: &Request) -> Result<Execution, String> {
    if r.cash_usd < Decimal::ZERO {
        return Err(
            "Opening USD cash is negative. Margin funding requires separate evidence.".into(),
        );
    }
    let legal_owner = r
        .tax
        .as_ref()
        .filter(|t| t.owner_evidenced)
        .map(|t| t.owner_index);
    let owner = r.tax.as_ref().map_or(0, |t| t.owner_index);
    let owners = vec![Part {
        person: owner,
        shares: 1,
    }];
    let native = r.tax.as_ref().filter(|t| t.covers_book(r.lots.len()));
    let mut books = Books::new(if native.is_some() { 4 } else { 1 });
    let account = books.open_account(
        if native.is_some() {
            vec![false, true, true, true]
        } else {
            vec![false]
        },
        owners.clone(),
    );
    let limit_account = books.open_account(vec![false; books.countries()], owners);
    let opening = cents(r.cash_usd)?;
    books.deposit(account, opening);
    books.deposit(limit_account, opening);
    let mut security_keys = BTreeMap::new();
    for (i, lot) in r.lots.iter().enumerate() {
        let (key, mut costs) = (
            native.map_or(lot.symbol.as_str(), |t| t.native_basis[&i].pool.as_str()),
            vec![cents(lot.basis_usd)?],
        );
        if let Some(t) = native {
            for cost in t.native_basis[&i].costs_cad {
                costs.push(cents(cost)?);
            }
        }
        let next = security_keys.len();
        let security = *security_keys.entry(key).or_insert(next);
        let quantity = shares(lot.quantity)?;
        check_pool_capacity(&books, account, owner, security, quantity, &costs)?;
        if !books.acquire(
            account,
            security,
            acquisition_day(lot.acquired),
            quantity,
            0,
            &costs,
        ) {
            return Err(format!("Books refused source lot {i}"));
        }
    }

    // The exported basket has one sale order per symbol. Allocate its minimum
    // commission across the included lots in proportion to marked proceeds.
    let mut sale_groups = BTreeMap::<_, Vec<usize>>::new();
    for (i, s) in r.sells.iter().enumerate() {
        sale_groups.entry(&s.symbol).or_default().push(i);
    }
    let mut sale_commissions = vec![Decimal::ZERO; r.sells.len()];
    let mut spread_allowance = Decimal::ZERO;
    let mut transaction_cost = Decimal::ZERO;
    for indices in sale_groups.values() {
        let weights: Vec<_> = indices
            .iter()
            .map(|&i| {
                let s = &r.sells[i];
                r.lots[s.lot].price_usd * s.quantity
            })
            .collect();
        let quantity: Decimal = indices.iter().map(|&i| r.sells[i].quantity).sum();
        let commission = r
            .fees
            .min_commission
            .max(r.fees.commission_per_share * quantity);
        let spread = r.fees.spread_rate * weights.iter().sum::<Decimal>();
        spread_allowance += round_cents(spread);
        transaction_cost += commission + spread;
        let apportioned = spread_cents(round_cents(commission), &weights)
            .ok_or("Sale fee cannot be attributed to source lots")?;
        for (&idx, amount) in indices.iter().zip(apportioned) {
            sale_commissions[idx] = amount;
        }
    }
    let mut sale_rows = Vec::with_capacity(r.sells.len());
    for (s, commission) in r.sells.iter().zip(sale_commissions) {
        sale_rows.push(cash::Sale {
            slot: s.lot,
            shares: shares(s.quantity)?,
            gross: cents(s.quantity * r.lots[s.lot].price_usd)?,
            commission: cents(commission)?,
        });
    }
    let mut buy_rows = Vec::with_capacity(r.orders.len());
    let mut purchases = Vec::with_capacity(r.orders.len());
    for o in &r.orders {
        let quantity = Decimal::from(o.shares);
        let at_marks = o.mark * quantity;
        let commission = r
            .fees
            .min_commission
            .max(r.fees.commission_per_share * quantity);
        let spread = r.fees.spread_rate * at_marks;
        transaction_cost += commission + spread;
        spread_allowance += round_cents(spread);
        let commission = round_cents(commission);
        let gross = round_cents(at_marks);
        let basis = gross + commission;
        let basis_cad = native.map(|t| round_cents(basis / t.reference.usd_per_cad));
        let pool = native
            .and_then(|t| t.buy_pools.get(&o.symbol))
            .unwrap_or(&o.symbol);
        let next = security_keys.len();
        let security = *security_keys.entry(pool).or_insert(next);
        buy_rows.push(cash::Purchase {
            security,
            shares: shares(quantity)?,
            marked: cents(gross)?,
            limit: cents(o.limit_value)?,
            commission: cents(commission)?,
            cad_basis: basis_cad.map(cents).transpose()?,
        });
        purchases.push(BoughtOrder {
            symbol: o.symbol.clone(),
            quantity: o.shares,
            mark_usd: o.mark,
            limit_usd: o.limit,
            commission_usd: commission,
            basis_usd: basis,
            basis_cad,
            canadian_pool: native.map(|_| pool.clone()),
            owner_index: legal_owner,
        });
    }
    let spread_cents = cents(spread_allowance)?;
    let plan = cash::plan(
        account,
        limit_account,
        acquisition_day(r.as_of),
        &sale_rows,
        &buy_rows,
        spread_cents,
    )
    .ok_or("Rounded basket exceeds the cent book")?;
    let mut sells = Vec::with_capacity(r.sells.len());
    let mut buy_index = 0;
    for call in plan.calls {
        match call {
            Posting::Sell(account, slot, quantity, credit) => {
                let s = &r.sells[sells.len()];
                let row = &sale_rows[sells.len()];
                let gross = from_cents(row.gross);
                let commission = from_cents(row.commission);
                let net = gross - commission;
                let lot = &r.lots[slot];
                let sale = books
                    .sell(account, slot, quantity, credit)
                    .ok_or_else(|| format!("Books refused sale from source lot {slot}"))?;
                let released = from_cents(books::amount_of(owner, &sale.costs[0]));
                let released_basis_cad = native.map(|_| {
                    std::array::from_fn(|i| from_cents(books::amount_of(owner, &sale.costs[i + 1])))
                });
                let ca_gain_cad = native.zip(released_basis_cad).map(|(t, basis)| {
                    let cad_proceeds = round_cents(net / t.reference.usd_per_cad);
                    basis.map(|cost| cad_proceeds - cost)
                });
                let (remaining, basis) = books.entry(0, owner, Key::Lot(account, s.lot));
                sells.push(SoldLot {
                    source_index: s.lot,
                    source_lot_id: lot.lot_id.clone(),
                    symbol: s.symbol.clone(),
                    quantity: s.quantity,
                    remaining_quantity: from_share_units(remaining),
                    gross_proceeds_usd: gross,
                    commission_usd: commission,
                    released_basis_usd: released,
                    remaining_basis_usd: from_cents(basis),
                    tax_gain_usd: net - released,
                    long_term: classify_holding_period(lot.holding_started, r.as_of)
                        == GainCharacter::LongTerm,
                    owner_index: legal_owner,
                    ca_gain_cad,
                    released_basis_cad,
                    canadian_pool: native.map(|t| t.native_basis[&s.lot].pool.clone()),
                });
            }
            Posting::Deposit(account, credit) => books.deposit(account, credit),
            Posting::Withdraw(account, charge) => {
                if !books.withdraw(account, charge) {
                    return Err(
                        "Rounded order debits exceed available USD cash at marks or limits".into(),
                    );
                }
            }
            Posting::Acquire(account, security, day, quantity, paid, costs) => {
                check_pool_capacity(&books, account, owner, security, quantity, &costs)?;
                if !books.acquire(account, security, day, quantity, paid, &costs) {
                    return Err(format!(
                        "Rounded purchase of {} exceeds available USD cash at marks",
                        purchases[buy_index].symbol
                    ));
                }
                buy_index += 1;
            }
        }
    }
    let closing_at_marks = books.cash(account);
    let closing_at_limits = books.cash(limit_account);
    for (view, bought, closing) in [
        ("marks", plan.marked, closing_at_marks),
        ("limits", plan.limits, closing_at_limits),
    ] {
        if !cash::reconciles(
            opening,
            plan.gross,
            bought,
            plan.commissions,
            spread_cents,
            closing,
        ) {
            return Err(format!("Rounded basket cash does not reconcile at {view}"));
        }
    }
    let closing_cad_pools = native.map(|_| {
        security_keys
            .into_iter()
            .map(|(name, key)| {
                let key = Key::Pool(key);
                let shares = from_share_units(books.entry(1, owner, key).0);
                let basis_cad =
                    std::array::from_fn(|i| from_cents(books.entry(i + 1, owner, key).1));
                (name.to_owned(), ClosingPool { shares, basis_cad })
            })
            .collect()
    });
    // Compare the actual limit account with the original decimal thresholds.
    // Rounding either threshold to nearest could excuse a fractional shortfall.
    let ceiling = |v: Decimal| {
        to_cents(v.round_dp_with_strategy(2, rust_decimal::RoundingStrategy::ToPositiveInfinity))
            .ok_or("Cash threshold exceeds the cent book")
    };
    let keeps_reserve = cash::keeps_reserve(
        ceiling(r.cash_usd)?,
        ceiling(r.min_cash_reserve)?,
        closing_at_limits,
    );
    Ok(Execution {
        keeps_reserve,
        booking: Booking {
            opening_usd: from_cents(opening),
            reported_settled_usd: r.settled_cash_usd,
            usable_cash_reserve_usd: r.min_cash_reserve.min(r.cash_usd),
            gross_proceeds_usd: from_cents(plan.gross),
            bought_at_marks_usd: from_cents(plan.marked),
            bought_at_limits_usd: from_cents(plan.limits),
            commissions_usd: from_cents(plan.commissions),
            spread_allowance_usd: spread_allowance,
            transaction_cost,
            closing_usd_at_marks: from_cents(closing_at_marks),
            closing_usd_at_limits: from_cents(closing_at_limits),
            closing_cad_pools,
        },
        sells,
        purchases,
    })
}

#[test]
fn broker_lots_use_the_shared_book_epoch() {
    let date = chrono::NaiveDate::from_ymd_opt(1970, 1, 1).unwrap();
    assert_eq!(acquisition_day(date), 719_528);
}
