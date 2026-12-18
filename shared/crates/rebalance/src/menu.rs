//! Which tax lots an optimization run may sell.
//!
//! Three pure decisions live here so the lists the optimizer receives have one
//! maintained source: the sale menu (funds, loss lots and stocks held back for
//! the long-term rate), the overweight fund lots eligible for a trim, and the
//! direct-holding trims of a composition run.
use chrono::{Datelike, Days, NaiveDate};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use tax::us::cap_gains::long_term_anniversary;

/// Relative band beyond target a class must exceed before its funds may be trimmed.
const REBALANCE_BAND: f64 = 0.20;

fn valid_date(date: NaiveDate) -> bool {
    (1..=9999).contains(&date.year())
}

// ---------------------------------------------------------------------------
// Sale menu
// ---------------------------------------------------------------------------

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MenuLot {
    idx: usize,
    symbol: String,
    fund: bool,
    gain: Decimal,
    holding_started: NaiveDate,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SaleMenu {
    as_of: NaiveDate,
    lots: Vec<MenuLot>,
}

#[derive(Debug, PartialEq, Serialize)]
pub struct SymbolMenu {
    pub symbol: String,
    /// Lots with a gain of zero or more, by source index.
    pub gains: Vec<usize>,
    /// Positions of this symbol's loss lots within `stock_losses`.
    pub losses: Vec<usize>,
    /// First long-term day of the latest gain lot not yet long-term.
    pub long_term_on: Option<NaiveDate>,
    /// Every gain lot is long-term before the end of the tax year.
    pub deferred: bool,
}

#[derive(Debug, PartialEq, Serialize)]
pub struct Menu {
    pub fund_lots: Vec<usize>,
    pub fund_losses: Vec<usize>,
    pub stock_losses: Vec<usize>,
    pub symbols: Vec<SymbolMenu>,
}

/// Wait for the long-term rate when the last gain lot turns long-term by Dec 31.
fn deferred(long_term_on: Option<NaiveDate>, as_of: NaiveDate) -> bool {
    match (long_term_on, NaiveDate::from_ymd_opt(as_of.year(), 12, 31)) {
        (Some(day), Some(year_end)) => day <= year_end,
        _ => false,
    }
}

pub fn sale_menu(request: SaleMenu) -> Result<Menu, String> {
    let as_of = request.as_of;
    if !valid_date(as_of) {
        return Err("as_of is outside years 1 to 9999".into());
    }
    let mut menu = Menu {
        fund_lots: vec![],
        fund_losses: vec![],
        stock_losses: vec![],
        symbols: vec![],
    };
    let mut position: BTreeMap<String, usize> = BTreeMap::new();
    for lot in &request.lots {
        if !valid_date(lot.holding_started) {
            return Err("holding_started is outside years 1 to 9999".into());
        }
        let loss = lot.gain < Decimal::ZERO;
        if lot.fund {
            menu.fund_lots.push(lot.idx);
            if loss {
                menu.fund_losses.push(lot.idx);
            }
            continue;
        }
        let at = *position.entry(lot.symbol.clone()).or_insert_with(|| {
            menu.symbols.push(SymbolMenu {
                symbol: lot.symbol.clone(),
                gains: vec![],
                losses: vec![],
                long_term_on: None,
                deferred: false,
            });
            menu.symbols.len() - 1
        });
        let entry = &mut menu.symbols[at];
        if loss {
            entry.losses.push(menu.stock_losses.len());
            menu.stock_losses.push(lot.idx);
            continue;
        }
        entry.gains.push(lot.idx);
        let anniversary = long_term_anniversary(lot.holding_started);
        if as_of <= anniversary {
            let first = anniversary
                .checked_add_days(Days::new(1))
                .ok_or("first long-term day exceeds the calendar range")?;
            if entry.long_term_on.is_none_or(|latest| first > latest) {
                entry.long_term_on = Some(first);
            }
        }
    }
    for entry in &mut menu.symbols {
        entry.deferred = deferred(entry.long_term_on, as_of);
    }
    Ok(menu)
}

// ---------------------------------------------------------------------------
// Overweight fund lots
// ---------------------------------------------------------------------------

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClassWeight {
    held: f64,
    target: f64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExposedLot {
    idx: usize,
    exposure: Vec<(String, Decimal)>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OverweightLots {
    lots: Vec<ExposedLot>,
    classes: BTreeMap<String, ClassWeight>,
    wealth: f64,
}

/// Fund lots with positive exposure to a class held beyond its target band.
pub fn overweight_lots(request: OverweightLots) -> Vec<usize> {
    let overweight = |class: &str| {
        let (held, target) = request
            .classes
            .get(class)
            .map_or((0.0, 0.0), |c| (c.held, c.target));
        held > (target * request.wealth) * (1.0 + REBALANCE_BAND)
    };
    request
        .lots
        .iter()
        .filter(|lot| {
            lot.exposure
                .iter()
                .any(|(class, weight)| *weight > Decimal::ZERO && overweight(class))
        })
        .map(|lot| lot.idx)
        .collect()
}

// ---------------------------------------------------------------------------
// Composition trims
// ---------------------------------------------------------------------------

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LossLot {
    idx: usize,
    symbol: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GainLot {
    idx: usize,
    long_term: bool,
    value: Decimal,
    gain: Decimal,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EligibleSymbol {
    symbol: String,
    gains: Vec<GainLot>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SaleTrims {
    direct: BTreeSet<String>,
    single: bool,
    losses: Vec<LossLot>,
    symbols: Vec<EligibleSymbol>,
}

/// Is `a.gain / a.value` below `b.gain / b.value`? Values are positive, so
/// cross-multiplication is exact.
fn cheaper(a: &GainLot, b: &GainLot) -> Result<bool, String> {
    let overflow = || "trim ratio comparison overflows".to_string();
    let left = a.gain.checked_mul(b.value).ok_or_else(overflow)?;
    let right = b.gain.checked_mul(a.value).ok_or_else(overflow)?;
    Ok(left < right || (left == right && a.idx < b.idx))
}

/// Direct-holding lots that may be partly sold: every loss lot, then the
/// long-term gain lots of each eligible symbol (only the cheapest in tax per
/// dollar when `single`).
pub fn sale_trims(request: SaleTrims) -> Result<Vec<usize>, String> {
    let mut trims: Vec<usize> = request
        .losses
        .iter()
        .filter(|lot| request.direct.contains(&lot.symbol))
        .map(|lot| lot.idx)
        .collect();
    for entry in &request.symbols {
        if !request.direct.contains(&entry.symbol) {
            continue;
        }
        let candidates = entry
            .gains
            .iter()
            .filter(|lot| lot.long_term && lot.value > Decimal::ZERO);
        if request.single {
            let mut best: Option<&GainLot> = None;
            for lot in candidates {
                best = match best {
                    Some(held) if !cheaper(lot, held)? => Some(held),
                    _ => Some(lot),
                };
            }
            trims.extend(best.map(|lot| lot.idx));
        } else {
            trims.extend(candidates.map(|lot| lot.idx));
        }
    }
    Ok(trims)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn d(text: &str) -> Decimal {
        text.parse().unwrap()
    }

    fn day(y: i32, m: u32, d: u32) -> NaiveDate {
        NaiveDate::from_ymd_opt(y, m, d).unwrap()
    }

    fn lot(idx: usize, symbol: &str, fund: bool, gain: Decimal, started: NaiveDate) -> MenuLot {
        MenuLot {
            idx,
            symbol: symbol.into(),
            fund,
            gain,
            holding_started: started,
        }
    }

    fn menu(as_of: NaiveDate, lots: Vec<MenuLot>) -> Menu {
        sale_menu(SaleMenu { as_of, lots }).unwrap()
    }

    // The day before `first` is the last short-term day; one year earlier is
    // therefore the start of holding that first turns long-term on `first`.
    fn started_for(first: NaiveDate) -> NaiveDate {
        let started = first
            .pred_opt()
            .unwrap()
            .with_year(first.year() - 1)
            .unwrap();
        assert_eq!(
            long_term_anniversary(started).succ_opt().unwrap(),
            first,
            "fixture must cross on the requested day"
        );
        started
    }

    // -- deferral rule ------------------------------------------------------

    #[test]
    fn already_long_term_is_not_deferred() {
        assert!(!deferred(None, day(2026, 12, 31)));
    }

    #[test]
    fn crossing_before_year_end_is_deferred() {
        assert!(deferred(Some(day(2026, 6, 15)), day(2026, 3, 30)));
    }

    #[test]
    fn crossing_on_year_end_is_deferred() {
        assert!(deferred(Some(day(2026, 12, 31)), day(2026, 3, 30)));
    }

    #[test]
    fn crossing_after_year_end_is_not_deferred() {
        assert!(!deferred(Some(day(2027, 1, 15)), day(2026, 3, 30)));
    }

    #[test]
    fn crossing_far_in_the_future_is_not_deferred() {
        assert!(!deferred(Some(day(2027, 9, 1)), day(2026, 12, 31)));
    }

    // -- partition by long-term crossing -------------------------------------

    #[test]
    fn all_long_term_symbol_is_eligible() {
        let m = menu(
            day(2026, 3, 30),
            vec![lot(0, "AAPL", false, d("200"), day(2020, 1, 2))],
        );
        assert_eq!(m.symbols.len(), 1);
        assert_eq!(m.symbols[0].long_term_on, None);
        assert!(!m.symbols[0].deferred);
    }

    #[test]
    fn crossing_before_year_end_is_held_back() {
        let first = day(2026, 9, 1);
        let m = menu(
            day(2026, 3, 30),
            vec![lot(0, "MSFT", false, d("200"), started_for(first))],
        );
        assert_eq!(m.symbols[0].long_term_on, Some(first));
        assert!(m.symbols[0].deferred);
    }

    #[test]
    fn crossing_after_year_end_is_eligible_now() {
        let first = day(2027, 2, 15);
        let m = menu(
            day(2026, 3, 30),
            vec![lot(0, "TSLA", false, d("200"), started_for(first))],
        );
        assert_eq!(m.symbols[0].long_term_on, Some(first));
        assert!(!m.symbols[0].deferred);
    }

    #[test]
    fn mixed_partition() {
        let m = menu(
            day(2026, 3, 30),
            vec![
                lot(0, "LT_NOW", false, d("50"), day(2020, 1, 2)),
                lot(1, "LT_SOON", false, d("50"), started_for(day(2026, 8, 1))),
                lot(
                    2,
                    "LT_NEXT_YEAR",
                    false,
                    d("50"),
                    started_for(day(2027, 3, 1)),
                ),
            ],
        );
        let held: Vec<_> = m
            .symbols
            .iter()
            .map(|s| (s.symbol.as_str(), s.deferred))
            .collect();
        assert_eq!(
            held,
            [
                ("LT_NOW", false),
                ("LT_SOON", true),
                ("LT_NEXT_YEAR", false)
            ]
        );
    }

    #[test]
    fn year_end_follows_as_of() {
        let lots = || vec![lot(0, "SYM", false, d("50"), started_for(day(2028, 6, 1)))];
        assert!(menu(day(2028, 1, 15), lots()).symbols[0].deferred);
        assert!(!menu(day(2027, 6, 1), lots()).symbols[0].deferred);
    }

    #[test]
    fn last_short_term_day_still_counts_as_not_long_term() {
        let started = day(2025, 3, 30);
        let anniversary = long_term_anniversary(started);
        let on_anniversary = menu(anniversary, vec![lot(0, "A", false, d("1"), started)]);
        assert_eq!(
            on_anniversary.symbols[0].long_term_on,
            Some(day(2026, 3, 31))
        );
        let after = menu(
            anniversary.succ_opt().unwrap(),
            vec![lot(0, "A", false, d("1"), started)],
        );
        assert_eq!(after.symbols[0].long_term_on, None);
    }

    #[test]
    fn leap_day_acquisition_rolls_back_to_february_28() {
        let m = menu(
            day(2027, 1, 4),
            vec![lot(0, "A", false, d("1"), day(2024, 2, 29))],
        );
        // Held since 2024: already long-term. A 2028 leap-day lot is not.
        assert_eq!(m.symbols[0].long_term_on, None);
        let m = menu(
            day(2028, 6, 1),
            vec![lot(0, "A", false, d("1"), day(2028, 2, 29))],
        );
        assert_eq!(m.symbols[0].long_term_on, Some(day(2029, 3, 1)));
    }

    #[test]
    fn latest_gain_lot_sets_the_date_and_losses_never_count() {
        let m = menu(
            day(2026, 3, 30),
            vec![
                lot(4, "S", false, d("10"), started_for(day(2026, 5, 1))),
                lot(5, "S", false, d("-10"), started_for(day(2027, 5, 1))),
                lot(6, "S", false, d("0"), started_for(day(2026, 7, 1))),
                lot(7, "S", false, d("10"), day(2019, 1, 1)),
            ],
        );
        let s = &m.symbols[0];
        assert_eq!(s.gains, [4, 6, 7]);
        assert_eq!(s.long_term_on, Some(day(2026, 7, 1)));
        assert!(s.deferred);
    }

    #[test]
    fn lists_keep_book_order_and_split_funds_from_stocks() {
        let old = day(2019, 1, 1);
        let m = menu(
            day(2026, 3, 30),
            vec![
                lot(0, "VT", true, d("5"), old),
                lot(1, "B", false, d("-3"), old),
                lot(2, "A", false, d("3"), old),
                lot(3, "BND", true, d("-2"), old),
                lot(4, "B", false, d("1"), old),
                lot(5, "A", false, d("-1"), old),
            ],
        );
        assert_eq!(m.fund_lots, [0, 3]);
        assert_eq!(m.fund_losses, [3]);
        assert_eq!(m.stock_losses, [1, 5]);
        let names: Vec<_> = m.symbols.iter().map(|s| s.symbol.as_str()).collect();
        assert_eq!(names, ["B", "A"]);
        assert_eq!(
            (m.symbols[0].gains.clone(), m.symbols[0].losses.clone()),
            (vec![4], vec![0])
        );
        assert_eq!(
            (m.symbols[1].gains.clone(), m.symbols[1].losses.clone()),
            (vec![2], vec![1])
        );
    }

    #[test]
    fn dates_outside_the_calendar_are_refused() {
        let far = NaiveDate::from_ymd_opt(10000, 1, 1).unwrap();
        let bad_lot = SaleMenu {
            as_of: day(2026, 1, 1),
            lots: vec![lot(0, "A", false, d("1"), far)],
        };
        assert!(sale_menu(bad_lot).is_err());
        assert!(
            sale_menu(SaleMenu {
                as_of: far,
                lots: vec![]
            })
            .is_err()
        );
    }

    #[test]
    fn menu_request_wire_shape() {
        let request: SaleMenu = serde_json::from_str(
            r#"{"as_of":"2026-03-30","lots":[{"idx":0,"symbol":"A","fund":false,
                "gain":"1.50","holding_started":"2026-01-02"}]}"#,
        )
        .unwrap();
        let reply = serde_json::to_value(sale_menu(request).unwrap()).unwrap();
        assert_eq!(reply["symbols"][0]["long_term_on"], "2027-01-03");
        assert_eq!(reply["symbols"][0]["deferred"], false);
        assert!(
            serde_json::from_str::<SaleMenu>(r#"{"as_of":"2026-03-30","lots":[],"x":1}"#).is_err()
        );
    }

    // -- overweight fund lots ---------------------------------------------------

    fn fund(idx: usize, class: &str) -> ExposedLot {
        ExposedLot {
            idx,
            exposure: vec![(class.into(), Decimal::ONE)],
        }
    }

    fn classes(rows: &[(&str, f64, f64)]) -> BTreeMap<String, ClassWeight> {
        rows.iter()
            .map(|(name, held, target)| {
                (
                    name.to_string(),
                    ClassWeight {
                        held: *held,
                        target: *target,
                    },
                )
            })
            .collect()
    }

    fn overweight(lots: Vec<ExposedLot>, rows: &[(&str, f64, f64)]) -> Vec<usize> {
        overweight_lots(OverweightLots {
            lots,
            classes: classes(rows),
            wealth: 1_000_000.0,
        })
    }

    #[test]
    fn overweight_class_included() {
        let kept = overweight(
            vec![fund(0, "Bonds")],
            &[("US", 600000.0, 0.99), ("Bonds", 400000.0, 0.01)],
        );
        assert_eq!(kept, [0]);
    }

    #[test]
    fn within_band_excluded() {
        let kept = overweight(
            vec![fund(0, "Bonds")],
            &[("US", 890000.0, 0.90), ("Bonds", 110000.0, 0.10)],
        );
        assert!(kept.is_empty());
    }

    #[test]
    fn empty_lots_give_nothing() {
        assert!(overweight(vec![], &[("US", 600000.0, 0.60)]).is_empty());
    }

    #[test]
    fn only_overweight_classes_are_kept() {
        let kept = overweight(
            vec![fund(0, "Bonds"), fund(1, "US")],
            &[("US", 600000.0, 0.60), ("Bonds", 400000.0, 0.01)],
        );
        assert_eq!(kept, [0]);
    }

    #[test]
    fn every_lot_in_an_overweight_class_is_kept() {
        let kept = overweight(
            vec![fund(0, "Bonds"), fund(1, "Bonds")],
            &[("US", 600000.0, 0.99), ("Bonds", 400000.0, 0.01)],
        );
        assert_eq!(kept, [0, 1]);
    }

    #[test]
    fn exactly_at_the_band_edge_is_not_overweight() {
        // 100000 * 1.2 is 120000 in this floating-point order; strict > excludes it.
        let kept = overweight(
            vec![fund(0, "Bonds")],
            &[("US", 880000.0, 0.88), ("Bonds", 120000.0, 0.10)],
        );
        assert!(kept.is_empty());
    }

    #[test]
    fn unknown_class_has_no_holding_or_target() {
        assert!(overweight(vec![fund(0, "Gold")], &[("US", 1.0, 0.0)]).is_empty());
    }

    #[test]
    fn zero_weight_exposure_does_not_count() {
        let rows = [("US", 100.0, 0.0), ("Bonds", 900000.0, 0.0)];
        let lot = |exposure: Vec<(String, Decimal)>| ExposedLot { idx: 3, exposure };
        let zero_bonds = lot(vec![("Bonds".into(), Decimal::ZERO)]);
        assert!(overweight(vec![zero_bonds], &rows).is_empty());
        let mixed = lot(vec![
            ("Bonds".into(), Decimal::ZERO),
            ("US".into(), d("0.5")),
        ]);
        assert_eq!(overweight(vec![mixed], &rows), [3]);
    }

    // -- composition trims -----------------------------------------------------

    fn gain(idx: usize, long_term: bool, value: Decimal, gain: Decimal) -> GainLot {
        GainLot {
            idx,
            long_term,
            value,
            gain,
        }
    }

    fn trims(
        single: bool,
        losses: &[(usize, &str)],
        symbols: Vec<EligibleSymbol>,
    ) -> Result<Vec<usize>, String> {
        sale_trims(SaleTrims {
            direct: ["A", "B"].iter().map(|s| s.to_string()).collect(),
            single,
            losses: losses
                .iter()
                .map(|(idx, symbol)| LossLot {
                    idx: *idx,
                    symbol: symbol.to_string(),
                })
                .collect(),
            symbols,
        })
    }

    fn eligible(symbol: &str, gains: Vec<GainLot>) -> EligibleSymbol {
        EligibleSymbol {
            symbol: symbol.into(),
            gains,
        }
    }

    #[test]
    fn losses_of_direct_symbols_come_first_then_long_term_gains() {
        let got = trims(
            false,
            &[(1, "A"), (2, "OTHER"), (3, "B")],
            vec![
                eligible("OTHER", vec![gain(9, true, d("10"), d("1"))]),
                eligible(
                    "B",
                    vec![
                        gain(4, true, d("10"), d("1")),
                        gain(5, false, d("10"), d("1")),
                        gain(6, true, d("0"), d("0")),
                        gain(7, true, d("10"), d("2")),
                    ],
                ),
            ],
        )
        .unwrap();
        assert_eq!(got, [1, 3, 4, 7]);
    }

    #[test]
    fn single_keeps_the_lowest_gain_ratio_per_symbol() {
        let got = trims(
            true,
            &[],
            vec![
                eligible(
                    "A",
                    vec![
                        gain(1, true, d("100"), d("50")),
                        gain(2, true, d("10"), d("1")),
                        gain(3, true, d("10"), d("-4")),
                    ],
                ),
                eligible("B", vec![gain(8, false, d("10"), d("1"))]),
            ],
        )
        .unwrap();
        assert_eq!(got, [3]);
    }

    #[test]
    fn single_breaks_ratio_ties_by_index_and_compares_exactly() {
        let got = trims(
            true,
            &[],
            vec![eligible(
                "A",
                vec![
                    gain(5, true, d("3"), d("1")),
                    gain(2, true, d("6"), d("2")),
                    gain(9, true, d("3"), d("1")),
                ],
            )],
        )
        .unwrap();
        assert_eq!(got, [2]);
        // 1/3 against 0.3333333333333333333333333333: exact comparison sees 1/3 as larger.
        let got = trims(
            true,
            &[],
            vec![eligible(
                "A",
                vec![
                    gain(1, true, d("3"), d("1")),
                    gain(
                        2,
                        true,
                        d("10000000000000000000000000000"),
                        d("3333333333333333333333333333"),
                    ),
                ],
            )],
        )
        .unwrap();
        assert_eq!(got, [2]);
    }

    #[test]
    fn trim_ratio_overflow_is_an_error() {
        let huge = Decimal::MAX;
        let err = trims(
            true,
            &[],
            vec![eligible(
                "A",
                vec![gain(1, true, huge, huge), gain(2, true, huge, d("2"))],
            )],
        );
        assert!(err.is_err());
    }
}
