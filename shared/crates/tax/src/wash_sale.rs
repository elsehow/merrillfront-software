//! Wash sales and superficial losses on the proved books: the matching of
//! `shared/spec/Merrillfront/Simulator/Register/Spec.lean` (`Books.settle`), run on
//! the books `portfolio::HoldingsProjection` keeps in the ledgers proved in
//! `shared/spec`.
//!
//! [`settle`] reads every sale and every lot the books keep beside their
//! ledgers, matches each loss to the shares that replace it in each country,
//! in the order of the sales and then of the acquisitions
//! (`portfolio::replacement::match_all`), and gives each match as a
//! [`TradeEvent::OwnedLossMatched`]. Appended to the log and projected, each runs
//! on that country's ledger: added to the replacement's basis (`defer`),
//! or denied when the country shelters the replacement's account. The country
//! of each sale decides, under the treatment of its tax year
//! ([`crate::treatment`]): how long its period is, whether the replacement
//! must still be held when it ends, and which accounts it shelters. A loss in
//! an account the country shelters is no loss it allows or disallows, and is
//! not matched.
//!
//! Which securities are identical, and who is affiliated with whom, are given
//! ([`Told`]). Each taxpayer matches to shares they or an affiliated person
//! acquired. The custody projection retains each owner’s basis and holding
//! period separately.

use crate::treatment::{CANADA, TaxTreatment, US};
use domain::account_type::AccountType;
use domain::id::{AccountId, EventId, MemberId};
use domain::quantity::Quantity;
use domain::symbol::Symbol;
use domain::time::Date;
use portfolio::replacement::{Candidate, Loss, Matching, Shares, match_all};
use portfolio::{Books, TaxCountry, TradeEvent, units};
use std::collections::BTreeSet;

/// What the matching is told, not worked out: which securities are taken as
/// identical to which, beyond each to itself, and which members are
/// affiliated with which (a spouse or common-law partner, s. 251.1(1)(a); a
/// spouse, Pub. 550). Each pair is read both ways.
#[derive(Debug, Clone, Default)]
pub struct Told {
    pub identical: BTreeSet<(Symbol, Symbol)>,
    pub affiliated: BTreeSet<(MemberId, MemberId)>,
}

impl Matching<(MemberId, AccountId), Symbol> for Told {
    fn identical(&self, sold: &Symbol, bought: &Symbol) -> bool {
        self.identical.contains(&(sold.clone(), bought.clone()))
            || self.identical.contains(&(bought.clone(), sold.clone()))
    }

    fn acquires_for(&self, sold: &(MemberId, AccountId), bought: &(MemberId, AccountId)) -> bool {
        let (seller, buyer) = (sold.0, bought.0);
        seller == buyer
            || self.affiliated.contains(&(seller, buyer))
            || self.affiliated.contains(&(buyer, seller))
    }
}

/// The treatment of a sale's tax year. Production's treatments do not change
/// from year to year.
fn treatment(country: TaxCountry, _year: i32) -> TaxTreatment {
    match country {
        TaxCountry::Us => US,
        TaxCountry::Canada => CANADA,
    }
}

/// Which wrappers a country shelters, as the matcher asks it of a candidate.
fn shelters(country: TaxCountry) -> fn(AccountType) -> bool {
    match country {
        TaxCountry::Us => |wrapper| US.shelters(wrapper),
        TaxCountry::Canada => |wrapper| CANADA.shelters(wrapper),
    }
}

/// **Settle on `now`**, before anything else is done that day: match every
/// loss the books keep to the shares that may replace it, in each country,
/// and give each match as a [`TradeEvent::OwnedLossMatched`] to append and project,
/// the US's first. `cad_proceeds` gives a sale's proceeds in Canadian cents,
/// which the `Sell` does not carry; a sale it gives none for has no
/// Canadian loss to match.
pub fn settle(
    books: &Books,
    told: &Told,
    now: Date,
    cad_proceeds: impl Fn(EventId) -> Option<u64>,
) -> Vec<TradeEvent> {
    let acquisitions = books.owned_acquisitions();
    let mut events = Vec::new();
    for country in [TaxCountry::Us, TaxCountry::Canada] {
        let c = match country {
            TaxCountry::Us => 0,
            TaxCountry::Canada => 1,
        };
        let mut sales = Vec::new();
        let mut losses = Vec::new();
        for (id, sale) in books.sales() {
            let law = treatment(country, sale.at.year());
            let Some((wrapper, _)) = books.account(&sale.account) else {
                continue;
            };
            if law.shelters(wrapper) {
                continue;
            }
            if sale.at > now {
                continue;
            }
            let gross = match country {
                TaxCountry::Us => None,
                TaxCountry::Canada => match cad_proceeds(id) {
                    Some(gross) => Some(gross),
                    None => continue,
                },
            };
            let mut cursor = 0;
            for (source, part) in books.owner_portions(id, country).iter().enumerate() {
                let proceeds = gross.map_or(part.proceeds, |gross| {
                    u64::part_of(gross, cursor + part.shares, sale.shares)
                        - u64::part_of(gross, cursor, sale.shares)
                });
                cursor += part.shares;
                let Some(amount) = part.basis.checked_sub(proceeds).filter(|loss| *loss > 0) else {
                    continue;
                };
                sales.push((id, source, amount));
                losses.push(Loss {
                    date: sale.at,
                    account: (part.owner, sale.account),
                    security: sale.symbol.clone(),
                    shares: part.shares,
                    amount,
                    matched: part.matched,
                    replacing: law.replacing(),
                    shelters: shelters(country),
                });
            }
        }
        let mut candidates: Vec<_> = acquisitions
            .iter()
            .filter(|lot| lot.acquired <= now && lot.free[c] != 0)
            .filter_map(|lot| {
                let (wrapper, _) = books.account(&lot.account)?;
                Some(Candidate {
                    acquired: lot.acquired,
                    account: (lot.owner, lot.account),
                    lot: lot.lot_id,
                    security: lot.symbol.clone(),
                    wrapper,
                    free: lot.free[c],
                })
            })
            .collect();
        for found in match_all(told, now, &mut losses, &mut candidates) {
            let (sale, source, loss_cents) = sales[found.sale];
            events.push(TradeEvent::OwnedLossMatched {
                sale,
                country,
                source,
                loss_cents,
                account: found.account.1,
                lot_id: found.lot,
                acquirer: found.account.0,
                shares: Quantity::new(units::from_share_units(found.shares)),
                amount_cents: found.amount,
                denied: found.denied,
            });
        }
    }
    events
}
