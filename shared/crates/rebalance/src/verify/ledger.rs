use super::cash::{self, Refusal};
use super::{BTreeMap, Datelike, Decimal, Request, Serialize};
use crate::cash_rows;
use books::{Books, Key, Part};
use portfolio::units::{cents, from_cents, round_cents};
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
    /// The proceeds after commission in Canadian dollars, rounded to the cent, as
    /// the Canadian results are measured against; negative when the commission
    /// exceeds the gross proceeds. The loss check reads it.
    #[serde(skip)]
    pub cad_proceeds: Option<Decimal>,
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

// Source broker corporate actions can leave shares with nine decimal places.
// The proved book operates in integral share units and is agnostic to this scale.
pub(super) fn shares(v: Decimal) -> Result<u64, &'static str> {
    portfolio::units::shares(v)
}

fn from_share_units(units: u64) -> Decimal {
    Decimal::from_i128_with_scale(i128::from(units), 9).normalize()
}

fn acquisition_day(date: chrono::NaiveDate) -> u64 {
    let date = domain::time::Date::from_ymd(date.year(), date.month(), date.day())
        .expect("validated Gregorian date");
    portfolio::units::book_day(date)
}

const POOL_OVERFLOW: &str = "Pooled shares or basis exceed the proved book's capacity";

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
    let thresholds = cash_rows::Opening::new(r.cash_usd, r.min_cash_reserve)?;
    let opening = thresholds.opening;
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
        if !cash::pool_room(&books, account, owner, security, quantity, &costs) {
            return Err(POOL_OVERFLOW.into());
        }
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
    let schedule = cash_rows::Schedule {
        min_commission: r.fees.min_commission,
        commission_per_share: r.fees.commission_per_share,
        spread_rate: r.fees.spread_rate,
    };
    let sold = r
        .sells
        .iter()
        .map(|s| {
            let lot = &r.lots[s.lot];
            cash_rows::Sold {
                slot: s.lot,
                symbol: &lot.symbol,
                held: lot.quantity,
                quantity: s.quantity,
                price: lot.price_usd,
            }
        })
        .collect::<Vec<_>>();
    let sale_book = cash_rows::sale_rows(&sold, &schedule)?;
    let sale_rows = sale_book.rows;
    let mut spread_allowance = sale_book.spread;
    let mut transaction_cost = sale_book.cost;
    let charges = schedule.charges()?;
    let mut buy_rows = Vec::with_capacity(r.orders.len());
    let mut purchases = Vec::with_capacity(r.orders.len());
    for o in &r.orders {
        let quantity = Decimal::from(o.shares);
        let commission =
            crate::costs::commission(r.fees.min_commission, r.fees.commission_per_share, quantity);
        transaction_cost +=
            commission + crate::costs::spread(r.fees.spread_rate, o.mark * quantity);
        let quote = cash_rows::quote(0, o.mark, cents(o.limit)?, o.shares)?;
        let (mut row, spread) = cash::price(&quote, &charges, o.shares)
            .ok_or("Rounded purchase exceeds the cent book")?;
        spread_allowance += from_cents(spread);
        let commission = from_cents(row.commission);
        let basis = from_cents(row.marked) + commission;
        let basis_cad = native.map(|t| round_cents(basis / t.reference.usd_per_cad));
        let pool = native
            .and_then(|t| t.buy_pools.get(&o.symbol))
            .unwrap_or(&o.symbol);
        let next = security_keys.len();
        let security = *security_keys.entry(pool).or_insert(next);
        row.security = security;
        row.limit = cents(o.limit_value)?;
        row.cad_basis = basis_cad.map(cents).transpose()?;
        buy_rows.push(row);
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
    let reports = cash::execute(&mut books, owner, &plan.calls).map_err(|why| match why {
        Refusal::Sale(slot) => format!("Books refused sale from source lot {slot}"),
        Refusal::Pool => POOL_OVERFLOW.into(),
        Refusal::Purchase(security) => {
            let name = security_keys
                .iter()
                .find(|(_, key)| **key == security)
                .map_or("security", |(name, _)| *name);
            format!("Rounded purchase of {name} exceeds available USD cash at marks")
        }
        Refusal::Cash => "Rounded order debits exceed available USD cash at marks or limits".into(),
    })?;
    if reports.len() != r.sells.len() {
        return Err("Missing sale report for a rounded order".into());
    }
    // A source slot occurs at most once and new lots append. The unpooled
    // balance for that slot is unchanged by the rest of the basket.
    let mut sells = Vec::with_capacity(r.sells.len());
    for ((s, row), sale) in r.sells.iter().zip(&sale_rows).zip(reports) {
        let slot = row.slot;
        let gross = from_cents(row.gross);
        let commission = from_cents(row.commission);
        let net = gross - commission;
        let lot = &r.lots[slot];
        let released = from_cents(books::amount_of(owner, &sale.costs[0]));
        let released_basis_cad = native.map(|_| {
            std::array::from_fn(|i| from_cents(books::amount_of(owner, &sale.costs[i + 1])))
        });
        let cad_proceeds = native.map(|t| round_cents(net / t.reference.usd_per_cad));
        let ca_gain_cad = cad_proceeds
            .zip(released_basis_cad)
            .map(|(proceeds, basis)| basis.map(|cost| proceeds - cost));
        let (remaining, basis) = books.entry(0, owner, Key::Lot(account, s.lot));
        sells.push(SoldLot {
            source_index: s.lot,
            source_lot_id: lot.lot_id.clone(),
            symbol: lot.symbol.clone(),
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
            cad_proceeds,
        });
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
    // Compare the actual limit account with the original decimal thresholds,
    // rounded up: rounding either to nearest could excuse a fractional shortfall.
    let keeps_reserve = cash::keeps_reserve(
        thresholds.cash_ceiling,
        thresholds.reserve_ceiling,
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
