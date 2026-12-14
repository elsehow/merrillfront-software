//! Matching without a pooled cost book, across the household's accounts: the
//! spec's `Kept.settle` (`Simulator/Lots/Spec.lean`) on the simulator's lots.
//!
//! Every loss not yet matched is matched to the shares that may replace it by
//! the one shared matcher, `portfolio::replacement`, in `match_all`'s order:
//! the losses in the order of their sales, each to the acquisitions in the
//! order they were made, each share at most once, and the loss on matched
//! shares rounded down to a cent of the sale's currency with the rounding
//! carried. The country of each sale decides through its treatment
//! (`tax::treatment`): the US as soon as both trades are past, so a purchase
//! before the sale counts as far as it is still held at the sale; Canada once
//! the period has ended, from what is held then (ITA s. 54(b)). Each match
//! splits its replacement lot, so the loss goes to the matched shares only:
//! added to their basis, with the US holding period carried over, or denied
//! when the country shelters the replacement's account. Either way it is
//! realized back, dated to the sale, so it falls in the sale's tax year however
//! late it is matched.
//!
//! Whose acquisitions count: those in the sold account itself, and in any
//! account every owner of the sold account owns too or is married to an owner
//! of (Pub. 550, a spouse; ITA s. 251.1(1)(a)), as the runner binds each
//! account's owners and the plan its marriages. Which securities are
//! identical: each security to itself only, in whichever of those accounts it
//! is held. A synthetic sleeve counts as one security in all of them, a
//! conservative assumption, unless it stands for its account's own fund
//! ([`ReplacementJournal::security`]); its shares in another account are
//! counted at what they are worth in the sold account's shares at the sale's
//! prices ([`model_shares_worth`]). Shares sold out of a lot that has been
//! split are whichever parts the sale chose, not the unmatched ones first. A
//! lot merged with other shares since its acquisition was recorded replaces
//! nothing, as with a pooled book.

use super::*;
use portfolio::TaxCountry;
use portfolio::replacement::{Candidate, Loss, Matching, match_loss};
use std::hash::{DefaultHasher, Hash, Hasher};

/// Whose a sale or an acquisition is, and when it was made.
#[derive(Debug, Clone)]
struct Holder {
    account: AccountId,
    owners: Option<TaxAttribution>,
    at: Date,
}

/// What a lot is a lot of, for matching: its security, and, for a synthetic
/// sleeve that stands for its account's own fund, the account it is in.
type Security = (Symbol, Option<AccountId>);

/// What the matching is told: the plan's marriages.
struct Scope<'a> {
    marriages: Option<&'a [spousal::Marriage]>,
}

impl Matching<Holder, Security> for Scope<'_> {
    fn identical(&self, _: &Security, _: &Security) -> bool {
        false
    }

    fn acquires_for(&self, sold: &Holder, bought: &Holder) -> bool {
        if sold.account == bought.account {
            return true;
        }
        let (Some(sellers), Some(buyers)) = (&sold.owners, &bought.owners) else {
            return false;
        };
        let buyers = buyers.owners();
        sellers.owners().iter().all(|seller| {
            buyers.iter().any(|buyer| {
                buyer == seller
                    || spousal::spouses(self.marriages, *seller, *buyer, sold.at, bought.at)
            })
        })
    }
}

/// How many shares of a model sleeve in account `sold` one share of it in
/// account `bought` is worth at the prices of a sale's date, when a Canadian
/// dollar bought `cad_to_usd` US dollars: the ratio of the two accounts'
/// prices for it, each in US dollars. One for anything but a model sleeve, or
/// when either account has no price for it.
///
/// Every account's model sleeve earns the same returns in its own currency
/// (`PortfolioState::grow_account_markets`), so two accounts' prices for it,
/// each in its own currency, keep their ratio from day to day: the ratio is
/// read from the prices on the day of the match, and only the exchange rate is
/// the sale's.
fn model_shares_worth(
    accounts: &BTreeMap<AccountId, RuntimeAccount>,
    security: &Security,
    sold: AccountId,
    bought: AccountId,
    cad_to_usd: f64,
) -> f64 {
    let (symbol, None) = security else {
        return 1.;
    };
    if !symbol.as_str().starts_with("SYNTH_") {
        return 1.;
    }
    let usd = |id: AccountId| {
        let account = accounts.get(&id)?;
        let sleeve = if AssetClass::classify_symbol(symbol) == AssetClass::Bond {
            &account.bond
        } else {
            &account.equity
        };
        let fx = match account.currency {
            domain::currency::CurrencyFacet::Usd => 1.,
            domain::currency::CurrencyFacet::Cad => cad_to_usd,
        };
        Some(sleeve.quote_of(symbol)? * fx)
    };
    match (usd(sold), usd(bought)) {
        (Some(sold), Some(bought)) if (bought / sold).is_finite() && bought / sold > 0. => {
            bought / sold
        }
        _ => 1.,
    }
}

fn treatment(country: TaxCountry) -> tax::treatment::TaxTreatment {
    match country {
        TaxCountry::Us => tax::treatment::US,
        TaxCountry::Canada => tax::treatment::CANADA,
    }
}

fn shelters(country: TaxCountry) -> fn(domain::AccountType) -> bool {
    match country {
        TaxCountry::Us => |wrapper| tax::treatment::US.shelters(wrapper),
        TaxCountry::Canada => |wrapper| tax::treatment::CANADA.shelters(wrapper),
    }
}

impl LossSale {
    fn balance(&self, country: TaxCountry) -> &LossBalance {
        match country {
            TaxCountry::Us => &self.us,
            TaxCountry::Canada => &self.ca,
        }
    }

    fn balance_mut(&mut self, country: TaxCountry) -> &mut LossBalance {
        match country {
            TaxCountry::Us => &mut self.us,
            TaxCountry::Canada => &mut self.ca,
        }
    }
}

impl AcquisitionPart {
    fn matched_in(&self, country: TaxCountry) -> bool {
        match country {
            TaxCountry::Us => self.us_matched,
            TaxCountry::Canada => self.ca_matched,
        }
    }
}

/// A match as the proved books take it, the moment it is made: its
/// replacement lot split into parts, the lot's own first, and the loss each
/// part replaced deferred into it (`portfolio_state::proved`).
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct BookMatch {
    pub(crate) account: AccountId,
    /// The lot as it stood before the match split it.
    pub(crate) before: RuntimeLot,
    pub(crate) parts: Vec<BookPart>,
}

/// One part of a split replacement lot.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct BookPart {
    pub(crate) id: LotId,
    pub(crate) quantity: f64,
    /// Its cost per share in the floating-point book, the US's then Canada's,
    /// once the match has added its loss.
    pub(crate) per_unit: [f64; 2],
    /// The loss deferred into it, in cents of the books, the US's then
    /// Canada's: its part of each matched loss, by its shares, the parts of
    /// one loss adding up to it.
    pub(crate) cents: [u64; 2],
}

/// The cents of `cents`, spread over the shares from `start` to `end`, that
/// fall from `start` up to `at`, rounded down; all of them at `end`.
fn cents_up_to(cents: u64, start: f64, end: f64, at: f64) -> u64 {
    if at >= end {
        return cents;
    }
    if at <= start {
        return 0;
    }
    ((cents as f64) * (at - start) / (end - start)).floor() as u64
}

/// The parts of a replacement lot as the books take them: each part's share
/// of each segment's loss, by the shares it covers.
fn book_parts(
    parts: &[(RuntimeLot, AcquisitionPart)],
    segments: &[(TaxCountry, f64, f64, u64)],
) -> Vec<BookPart> {
    parts
        .iter()
        .map(|(lot, part)| {
            let mut cents = [0u64; 2];
            for &(country, start, end, total) in segments {
                let (from, to) = (part.start.max(start), part.end.min(end));
                if to <= from {
                    continue;
                }
                let index = match country {
                    TaxCountry::Us => 0,
                    TaxCountry::Canada => 1,
                };
                cents[index] +=
                    cents_up_to(total, start, end, to) - cents_up_to(total, start, end, from);
            }
            BookPart {
                id: lot.id,
                quantity: lot.quantity,
                per_unit: [lot.basis.us_per_unit, lot.basis.ca_per_unit],
                cents,
            }
        })
        .collect()
}

/// One match, as applied to its replacement lot.
struct Applied {
    sale: (AccountId, usize),
    shares: f64,
    real: f64,
    cents: u64,
    denied: bool,
}

impl ReplacementJournal {
    /// A journal with each account's owners bound.
    pub(in crate::portfolio_state) fn with_owners(
        owners: impl IntoIterator<Item = (AccountId, TaxAttribution)>,
    ) -> Self {
        let mut journal = Self::default();
        journal.bind_owners(owners);
        journal
    }

    /// Bind each account's owners, as they stand now: whose acquisitions an
    /// account holds when matching without a pooled book.
    /// The lot a matched loss split `lot` off, if it is such a part.
    pub(in crate::portfolio_state) fn split_from(
        &self,
        account: AccountId,
        lot: LotId,
    ) -> Option<LotId> {
        self.parts
            .get(&(account, lot))
            .map(|part| part.acquisition)
            .filter(|acquisition| *acquisition != lot)
    }

    /// Each account's owners, as the runner last bound them.
    pub(in crate::portfolio_state) fn account_owners(
        &self,
    ) -> &BTreeMap<AccountId, TaxAttribution> {
        &self.owners
    }

    pub(in crate::portfolio_state) fn bind_owners(
        &mut self,
        owners: impl IntoIterator<Item = (AccountId, TaxAttribution)>,
    ) {
        self.owners = owners.into_iter().collect();
    }

    /// Bind the accounts whose synthetic sleeves stand for their own named
    /// fund or credited contract, as the plan routes them at the opening and
    /// the market growth binds them each month.
    pub(in crate::portfolio_state) fn bind_own_markets(
        &mut self,
        markets: impl IntoIterator<Item = (AccountId, OwnMarket)>,
    ) {
        self.own_markets = markets.into_iter().collect();
    }

    /// What a lot of `symbol` in `account` is a lot of, for matching.
    ///
    /// A named security is itself in every account: the same fund in two
    /// accounts is one security, two funds are two.
    ///
    /// A synthetic sleeve (`SYNTH_STOCKS`, `SYNTH_BONDS`) is a model
    /// coordinate, not a real fund. It stands for one index fund the
    /// household might hold in several accounts, so it is one security across
    /// all of them: a purchase of the sleeve in an IRA, a 457(b) or another
    /// taxable account replaces a taxable account's loss on it, deferred or
    /// denied as each country's treatment says. This is a realism assumption,
    /// and a conservative one: it credits no tax-loss harvesting between
    /// accounts, which a household holding the same fund everywhere would not
    /// get (one holding different funds might). Each account buys the same
    /// units, including on its first purchase after the opening. A CAD
    /// account still quotes its units in CAD, so matching values them at
    /// the sale's exchange rate ([`model_shares_worth`]).
    ///
    /// Real funds are matched as before. A sleeve whose account's market
    /// routes it to a named fund, or whose account is a credited contract
    /// ([`OwnMarket`]), stands for that fund or contract, not the model's: it
    /// is identical only to itself within its account. A sleeve no route
    /// names, such as a dated market's stock sleeve, is the model's.
    pub(in crate::portfolio_state) fn security(
        &self,
        symbol: &Symbol,
        account: AccountId,
    ) -> Security {
        let own = symbol.as_str().starts_with("SYNTH_")
            && match self.own_markets.get(&account) {
                Some(OwnMarket::Account) => true,
                Some(OwnMarket::Bonds) => AssetClass::classify_symbol(symbol) == AssetClass::Bond,
                None => false,
            };
        (symbol.clone(), own.then_some(account))
    }

    /// Record lots just acquired in `account`, each as its own acquisition,
    /// none of its shares matched yet. Matching is [`Self::settle_unbound`]'s.
    pub(in crate::portfolio_state) fn register_unbound(
        &mut self,
        account_id: AccountId,
        account: &RuntimeAccount,
        acquired: impl IntoIterator<Item = (AssetClass, LotId)>,
        at: Date,
    ) -> Result<(), &'static str> {
        for (asset, id) in acquired {
            let sleeve = match asset {
                AssetClass::Bond => &account.bond,
                AssetClass::Equity => &account.equity,
                _ => return Err("unsupported acquisition sleeve"),
            };
            let lot = sleeve
                .lots
                .iter()
                .find(|lot| lot.id == id)
                .ok_or("new acquisition must exist before disposal")?;
            if lot.purchased_at != Some(at)
                || !lot.quantity.is_finite()
                || lot.quantity <= 0.
                || self.parts.contains_key(&(account_id, id))
                || self.acquisitions.contains_key(&(account_id, id))
            {
                return Err("capture requires an unprocessed original acquisition");
            }
            self.register_bound_acquisition(account_id, id, lot.symbol.clone(), at, lot.quantity);
            self.parts.insert(
                (account_id, id),
                AcquisitionPart {
                    partition_quantity: lot.quantity,
                    exact_span: None,
                    acquisition: id,
                    start: 0.,
                    end: lot.quantity,
                    us_matched: false,
                    ca_matched: false,
                },
            );
        }
        Ok(())
    }

    /// **Settle on `now`** in one country, before anything else is done that
    /// day: match every loss not yet matched to the shares that may replace
    /// it, across `accounts`, and apply each match to its replacement lot and
    /// as a reversal dated to its sale. A Canadian loss whose period has ended
    /// is decided now; what of it is unmatched is allowed.
    pub(in crate::portfolio_state) fn settle_unbound(
        &mut self,
        accounts: &mut BTreeMap<AccountId, RuntimeAccount>,
        country: TaxCountry,
        now: Date,
        valuation: AccountingValuation,
    ) -> Result<(), &'static str> {
        let law = treatment(country);
        let mut pending: Vec<(Date, u64, AccountId, usize)> = Vec::new();
        for (account, sales) in &self.sales {
            for (index, sale) in sales.iter().enumerate() {
                let balance = sale.balance(country);
                if balance.shares > 0. && balance.cents > 0 && sale.at <= now {
                    pending.push((sale.at, sale.order, *account, index));
                }
            }
        }
        if pending.is_empty() {
            return Ok(());
        }
        pending.sort_unstable();
        let mut losses: Vec<Loss<Holder, Security, domain::AccountType, f64>> = pending
            .iter()
            .map(|&(_, _, account, index)| {
                let sale = &self.sales[&account][index];
                let balance = sale.balance(country);
                Loss {
                    date: sale.at,
                    account: Holder {
                        account,
                        owners: Some(owners_of(sale.member, &sale.shared)),
                        at: sale.at,
                    },
                    security: self.security(&sale.source.tax.symbol, account),
                    shares: balance.whole,
                    amount: balance.cents,
                    matched: (balance.whole - balance.shares).max(0.),
                    replacing: law.replacing(),
                    shelters: shelters(country),
                }
            })
            .collect();
        // The live parts of every acquisition, in the order acquired.
        let mut available = Vec::new();
        for (account_id, account) in accounts.iter() {
            for lot in account.lots_iter().filter(|l| l.quantity > 0.) {
                let Some(part) = self.parts.get(&(*account_id, lot.id)) else {
                    continue;
                };
                let Some(acquisition) = self.acquisitions.get(&(*account_id, part.acquisition))
                else {
                    continue;
                };
                // A lot merged with other shares since its part was recorded
                // holds more than its part: it is no longer one acquisition's
                // own, so it replaces nothing, as with a pooled book. The
                // simulator merges lots outside the 30 days after their
                // purchase, and Canada decides only once the 30 days after the
                // sale have ended.
                if part.matched_in(country)
                    || (country == TaxCountry::Us && !acquisition.us_purchase_eligible)
                    || lot.quantity > part.partition_quantity
                {
                    continue;
                }
                available.push((
                    (acquisition.at, acquisition.order, part.start),
                    Candidate {
                        acquired: acquisition.at,
                        account: Holder {
                            account: *account_id,
                            owners: self.owners.get(account_id).cloned(),
                            at: acquisition.at,
                        },
                        lot: (*account_id, lot.id),
                        security: self.security(&lot.symbol, *account_id),
                        wrapper: account.account_type,
                        free: lot.quantity,
                    },
                ));
            }
        }
        // Purchases the household declares an affiliate of a member made
        // outside its accounts: each replaces that member's loss as their own
        // purchase would, and a loss it replaces is denied, its cost the
        // affiliate's (both countries shelter the wrapper they are given).
        // Canada counts only the shares the affiliate held at the end of the
        // period (ITA s. 54).
        let mut affiliates: BTreeMap<LotId, usize> = BTreeMap::new();
        if let Some(history) = &self.original_history {
            let declared = history.affiliate_purchases();
            self.affiliate_used.resize(declared.len(), [0.; 2]);
            for (index, purchase) in declared.iter().enumerate() {
                let used = self.affiliate_used[index][country as usize];
                let counted = match country {
                    TaxCountry::Us => purchase.shares,
                    TaxCountry::Canada => purchase.held_at_period_end,
                };
                let free = counted.to_f64().unwrap_or(0.) - used;
                if free <= 0. {
                    continue;
                }
                let lot = LotId::new();
                affiliates.insert(lot, index);
                available.push((
                    (purchase.on, u64::MAX, index as f64),
                    Candidate {
                        acquired: purchase.on,
                        account: Holder {
                            account: AccountId::new(),
                            owners: Some(TaxAttribution::SoleOwner(purchase.seller)),
                            at: purchase.on,
                        },
                        lot: (AccountId::new(), lot),
                        security: (purchase.symbol.clone(), None),
                        wrapper: domain::AccountType::Rrsp,
                        free,
                    },
                ));
            }
        }
        available
            .sort_by(|(a, _), (b, _)| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(a.2.total_cmp(&b.2)));
        let mut candidates: Vec<_> = available.into_iter().map(|(_, c)| c).collect();
        let before: Vec<f64> = losses.iter().map(|l| l.matched).collect();
        let scope = Scope {
            marriages: self.spousal_scope.as_deref(),
        };
        // `match_all`, a loss at a time, each loss reading every candidate's
        // free shares in its own account's units. Each match's shares are
        // then the candidate's, which its lot is split by.
        let mut found = Vec::new();
        let mut worth = Vec::new();
        for (sale, loss) in losses.iter_mut().enumerate() {
            let rule = loss.replacing;
            if rule.held_at_end && !rule.ended(loss.date, now) {
                continue;
            }
            // Acquisitions are sorted by date. Restrict price lookups and
            // conversion to the inclusive window, preserving tie order.
            // The shared matcher still decides eligibility within it.
            let first = candidates
                .partition_point(|c| c.acquired < loss.date && !rule.within(loss.date, c.acquired));
            let rest = &mut candidates[first..];
            let count = rest
                .partition_point(|c| c.acquired <= loss.date || rule.within(loss.date, c.acquired));
            let window = &mut rest[..count];
            if window.is_empty() {
                continue;
            }
            let (_, _, account, index) = pending[sale];
            let cad_to_usd = self.sales[&account][index]
                .valuation
                .cad_to_usd()
                .to_f64()
                .unwrap_or(1.);
            worth.clear();
            worth.extend(window.iter().map(|c| {
                if c.free <= 0. || c.security != loss.security || c.account.account == account {
                    return 1.;
                }
                model_shares_worth(
                    accounts,
                    &loss.security,
                    account,
                    c.account.account,
                    cad_to_usd,
                )
            }));
            let mut matches = if worth.iter().all(|w| *w == 1.) {
                match_loss(&scope, now, sale, loss, window)
            } else {
                let mut seen: Vec<_> = window
                    .iter()
                    .zip(&worth)
                    .map(|(c, w)| Candidate {
                        free: c.free * w,
                        ..c.clone()
                    })
                    .collect();
                let mut matches = match_loss(&scope, now, sale, loss, &mut seen);
                for m in &mut matches {
                    let c = &mut window[m.bought];
                    m.shares = if seen[m.bought].free > 0. {
                        (m.shares / worth[m.bought]).min(c.free)
                    } else {
                        c.free
                    };
                    c.free = c.free.less(m.shares);
                }
                matches
            };
            // The application pass addresses the entire acquisition list.
            for m in &mut matches {
                m.bought += first;
            }
            found.extend(matches);
        }
        // Each loss's unmatched loss in real units per unmatched cent, before
        // this settling: the real loss of a match is its cents at that rate.
        let per_cent: Vec<f64> = pending
            .iter()
            .zip(&before)
            .map(|(&(_, _, account, index), matched)| {
                let balance = self.sales[&account][index].balance(country);
                let unmatched =
                    balance.cents - f64::part_of(balance.cents, *matched, balance.whole);
                if unmatched == 0 {
                    0.
                } else {
                    balance.loss / unmatched as f64
                }
            })
            .collect();
        let mut by_lot: BTreeMap<usize, Vec<Applied>> = BTreeMap::new();
        for m in &found {
            let (_, _, account, index) = pending[m.sale];
            by_lot.entry(m.bought).or_default().push(Applied {
                sale: (account, index),
                shares: m.shares,
                real: m.amount as f64 * per_cent[m.sale],
                cents: m.amount,
                denied: m.denied,
            });
        }
        for (bought, applied) in by_lot {
            let (account_id, lot_id) = candidates[bought].lot;
            if let Some(&index) = affiliates.get(&lot_id) {
                self.apply_affiliate(country, index, &applied, now, valuation);
                continue;
            }
            self.apply_unbound(
                accounts, country, account_id, lot_id, &applied, now, valuation,
            )?;
        }
        // Each loss as matched. A Canadian loss whose period has ended has
        // been decided: what is unmatched is allowed, and is matched to
        // nothing later.
        for ((&(_, _, account, index), loss), rate) in pending.iter().zip(&losses).zip(&per_cent) {
            let sale = &mut self.sales.get_mut(&account).unwrap()[index];
            let decided = law.replacing().held_at_end && law.replacing().ended(sale.at, now);
            let balance = sale.balance_mut(country);
            if loss.matched >= balance.whole || decided {
                *balance = LossBalance::default();
                continue;
            }
            let unmatched =
                balance.cents - f64::part_of(balance.cents, loss.matched, balance.whole);
            balance.shares = balance.whole - loss.matched;
            balance.loss = unmatched as f64 * rate;
        }
        self.sales.retain(|_, sales| {
            sales.retain(|s| s.us.shares > 0. || s.ca.shares > 0.);
            !sales.is_empty()
        });
        Ok(())
    }

    /// Deny the losses a declared affiliate's purchase replaces: realized
    /// back, dated to their sales, with nothing added to any of the
    /// household's lots; the shares are the affiliate's, used once.
    fn apply_affiliate(
        &mut self,
        country: TaxCountry,
        index: usize,
        applied: &[Applied],
        now: Date,
        valuation: AccountingValuation,
    ) {
        for m in applied {
            self.affiliate_used[index][country as usize] += m.shares;
            let sale = &self.sales[&m.sale.0][m.sale.1];
            let lines: Vec<(TaxFacet, f64)> = match country {
                TaxCountry::Us => sale
                    .source
                    .tax
                    .us_loss_reversal(m.real)
                    .into_iter()
                    .map(|l| (l.facet, l.amount))
                    .collect(),
                TaxCountry::Canada => vec![(TaxFacet::RealizedGainCA, m.real)],
            };
            for (facet, amount) in lines.into_iter().filter(|(_, a)| *a > 0.) {
                self.pending_reversals.push(AcquisitionReversal {
                    member: sale.member,
                    shared: sale.shared.clone(),
                    facet,
                    amount,
                    at: now,
                    source_at: Some(sale.at),
                    valuation,
                });
            }
        }
    }

    /// Split one replacement lot at its matched shares, in the order matched,
    /// so each loss goes to its shares only, and realize each loss back,
    /// dated to its sale.
    #[allow(clippy::too_many_arguments)]
    fn apply_unbound(
        &mut self,
        accounts: &mut BTreeMap<AccountId, RuntimeAccount>,
        country: TaxCountry,
        account_id: AccountId,
        lot_id: LotId,
        applied: &[Applied],
        now: Date,
        valuation: AccountingValuation,
    ) -> Result<(), &'static str> {
        let account = accounts
            .get_mut(&account_id)
            .ok_or("replacement account is missing")?;
        let original = account
            .lots_iter()
            .find(|lot| lot.id == lot_id)
            .ok_or("replacement lot is missing")?
            .clone();
        let parent = self.parts[&(account_id, lot_id)].clone();
        let acquired = self.acquisitions[&(account_id, parent.acquisition)].at;
        if original.purchased_at != Some(acquired) || original.quantity > parent.partition_quantity
        {
            return Err("replacement differs from its original acquisition interval");
        }
        let held = original.quantity;
        let mut segments = Vec::new();
        let mut on_books = Vec::new();
        let mut reversals = Vec::new();
        let mut cursor = 0.;
        for m in applied {
            let sale = &self.sales[&m.sale.0][m.sale.1];
            match country {
                TaxCountry::Us => {
                    for line in sale
                        .source
                        .tax
                        .us_loss_reversal(m.real)
                        .into_iter()
                        .filter(|l| l.amount > 0.)
                    {
                        reversals.push(AcquisitionReversal {
                            member: sale.member,
                            shared: sale.shared.clone(),
                            facet: line.facet,
                            amount: line.amount,
                            at: now,
                            source_at: Some(sale.at),
                            valuation,
                        });
                    }
                }
                TaxCountry::Canada => {
                    if m.real > 0. {
                        reversals.push(AcquisitionReversal {
                            member: sale.member,
                            shared: sale.shared.clone(),
                            facet: TaxFacet::RealizedGainCA,
                            amount: m.real,
                            at: now,
                            source_at: Some(sale.at),
                            valuation,
                        });
                    }
                }
            }
            // Cut where the remainder is representable; a sub-ULP match
            // splits nothing.
            let Some(end) = LossBalance::floating_matching_end(m.shares, cursor, original.quantity)
            else {
                continue;
            };
            segments.push(MatchedShares {
                country,
                us_treatment: if country == TaxCountry::Us && m.denied {
                    UsReplacementTreatment::ShelteredDenial
                } else {
                    UsReplacementTreatment::TaxableBasis
                },
                exact_span: None,
                start: cursor,
                end,
                us: if country == TaxCountry::Us {
                    m.real
                } else {
                    0.
                },
                ca: if country == TaxCountry::Canada && !m.denied {
                    m.real
                } else {
                    0.
                },
                holding_start: (country == TaxCountry::Us && !m.denied)
                    .then(|| transferred_holding_start(sale, acquired)),
            });
            // The books retain nominal basis. Match-time real amounts are
            // for the runtime lots and dated tax observations.
            let cents = if m.denied { 0 } else { m.cents };
            on_books.push((country, cursor, end, cents));
            cursor = end;
        }
        self.pending_reversals.extend(reversals);
        if segments.is_empty() {
            return Ok(());
        }
        let mut hasher = DefaultHasher::new();
        ("unbound-replacement", country, account_id, lot_id, now).hash(&mut hasher);
        let parts = replacement_parts(original.clone(), &segments, hasher.finish(), &mut 0)?;
        // A whole-lot match keeps its id. For a split, index only
        // the new ids instead of rebuilding a set of every live lot
        // for every match.
        let created: std::collections::BTreeSet<_> = parts
            .iter()
            .map(|(lot, _)| lot.id)
            .filter(|id| *id != lot_id)
            .collect();
        if !created.is_empty()
            && (created.iter().any(|&id| {
                self.parts.contains_key(&(account_id, id))
                    || self.acquisitions.contains_key(&(account_id, id))
            }) || account.lots_iter().any(|lot| created.contains(&lot.id)))
        {
            return Err("replacement part collides with another lot");
        }
        self.book_matches.push(BookMatch {
            account: account_id,
            before: original,
            parts: book_parts(&parts, &on_books),
        });
        // Within a homogeneous part, dispositions remove its prefix: the live
        // shares are its last ones.
        let origin = (parent.end - held).max(parent.start);
        let sleeve = if account.equity.lots.iter().any(|l| l.id == lot_id) {
            &mut account.equity
        } else {
            &mut account.bond
        };
        let index = sleeve
            .lots
            .iter()
            .position(|l| l.id == lot_id)
            .ok_or("replacement sleeve is missing")?;
        let mut lots = Vec::with_capacity(parts.len());
        for (lot, mut part) in parts {
            part.acquisition = parent.acquisition;
            part.start = (origin + part.start).min(parent.end);
            part.end = (origin + part.end).min(parent.end);
            match country {
                TaxCountry::Us => part.ca_matched |= parent.ca_matched,
                TaxCountry::Canada => part.us_matched |= parent.us_matched,
            }
            self.parts.insert((account_id, lot.id), part);
            lots.push(lot);
        }
        sleeve.lots.splice(index..=index, lots);
        Ok(())
    }
}

#[cfg(test)]
// Amounts in cents, written as the spec writes them: the cents after the
// last `_`.
#[allow(clippy::inconsistent_digit_grouping)]
mod tests {
    //! Matching without a pooled book, on invented trades and on the official
    //! examples `Simulator/Lots/Examples.lean` pins (Treas. Reg. §1.1091-1(h),
    //! Pub. 550 and Rev. Rul. 2008-5). Each account starts with 10 shares of
    //! "A" bought in 2020 at $98, not an acquisition within any period.
    use super::*;
    use crate::realization::SoldLotTax;
    use domain::{AccountType, currency::Currency, quantity::Quantity};
    use portfolio::{Account, AccountHoldings, Holdings, Lot};
    use rust_decimal::Decimal;

    #[test]
    fn each_part_takes_its_share_of_a_matched_loss_in_whole_cents() {
        let part = |start: f64, end: f64| {
            let lot = RuntimeLot {
                fund_history: None,
                id: LotId::new(),
                symbol: Symbol::new("A"),
                quantity: end - start,
                price_weight: 1.,
                basis: portfolio::LotBasis {
                    us_per_unit: 1.,
                    ca_per_unit: 1.,
                },
                acquired_at: day(2026, 1, 1),
                purchased_at: None,
                asset_class: AssetClass::Equity,
            };
            let part = AcquisitionPart {
                partition_quantity: end - start,
                exact_span: None,
                acquisition: lot.id,
                start,
                end,
                us_matched: false,
                ca_matched: false,
            };
            (lot, part)
        };
        let parts = [part(0., 3.), part(3., 10.)];
        let split = book_parts(
            &parts,
            &[
                (TaxCountry::Us, 0., 10., 10_00),
                (TaxCountry::Canada, 2., 10., 9_99),
            ],
        );
        assert_eq!(split[0].cents, [3_00, 1_24]);
        assert_eq!(split[1].cents, [7_00, 8_75]);
    }

    fn day(y: i32, m: u32, d: u32) -> Date {
        Date::from_ymd(y, m, d).unwrap()
    }
    fn june(d: u32) -> Date {
        day(2026, 6, d)
    }
    fn valuation() -> AccountingValuation {
        AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap()
    }
    /// A Canadian dollar buys `usd` US dollars.
    fn valuation_at(usd: &str) -> AccountingValuation {
        AccountingValuation::new(Decimal::ONE, usd.parse().unwrap()).unwrap()
    }
    fn near(a: f64, b: f64) {
        assert!((a - b).abs() < 1e-9, "{a} != {b}");
    }

    /// Accounts of the given types, each held by its owner.
    fn household(accounts: &[(AccountType, MemberId)]) -> (PortfolioState, Vec<AccountId>) {
        let mut holdings = Holdings::default();
        let mut opened = BTreeMap::new();
        let mut ids = Vec::new();
        for &(account_type, owner) in accounts {
            let id = AccountId::new();
            ids.push(id);
            opened.insert(
                id,
                Account {
                    id,
                    legal_owners: [owner].into(),
                    tax_attribution: TaxAttribution::SoleOwner(owner),
                    account_type,
                    brokerage: None,
                    opened_at: day(2020, 1, 1),
                    closed_at: None,
                    currency: domain::currency::CurrencyFacet::Usd,
                },
            );
            holdings.per_account.insert(
                id,
                AccountHoldings {
                    cash: Currency::zero(),
                    lots: vec![Lot {
                        id: LotId::new(),
                        symbol: Symbol::new("A"),
                        quantity: Quantity::new(Decimal::from(10)),
                        us_basis: Currency::from_f64(980.),
                        ca_cost: Currency::from_f64(980.),
                        market_unit_price: Currency::from_f64(98.),
                        acquired_at: day(2020, 1, 1),
                        purchased_at: Some(day(2020, 1, 1)),
                    }],
                },
            );
        }
        let mut p = PortfolioState::from_holdings_with_accounts(&holdings, &opened);
        for account in p.accounts.values_mut() {
            account.equity.lots[0].price_weight = 1.;
        }
        (p, ids)
    }

    fn one() -> (PortfolioState, AccountId, MemberId) {
        let owner = MemberId::new();
        let (p, ids) = household(&[(AccountType::Taxable, owner)]);
        (p, ids[0], owner)
    }

    /// Buy `shares` of `symbol` at $98 into `account` on `at`, record them as
    /// an acquisition, and settle the US. Gives the new lot.
    fn buy(
        p: &mut PortfolioState,
        account: AccountId,
        symbol: &str,
        shares: f64,
        at: Date,
    ) -> LotId {
        let sleeve = &mut p.accounts.get_mut(&account).unwrap().equity;
        let mut lot = sleeve.lots[0].clone();
        lot.id = LotId::new();
        lot.symbol = Symbol::new(symbol);
        lot.quantity = shares;
        lot.basis = portfolio::LotBasis::uniform(98.);
        lot.acquired_at = at;
        lot.purchased_at = Some(at);
        lot.fund_history = None;
        let id = lot.id;
        sleeve.lots.push(lot);
        sleeve.set_value(sleeve.value() + 98. * shares);
        p.capture_rebalance_acquisitions(account, AssetClass::Equity, [id], at);
        id
    }

    /// [`buy`] into a sleeve [`empty`] or [`sold_out_at`] first, at `price` a
    /// share in the account's currency, at a cost of $98 a share.
    fn buy_at(
        p: &mut PortfolioState,
        account: AccountId,
        symbol: &str,
        shares: f64,
        price: f64,
        at: Date,
    ) -> LotId {
        let sleeve = &mut p.accounts.get_mut(&account).unwrap().equity;
        let lot = RuntimeLot {
            fund_history: None,
            id: LotId::new(),
            symbol: Symbol::new(symbol),
            quantity: shares,
            price_weight: if sleeve.lots.is_empty() {
                1.
            } else {
                price / sleeve.common_quote()
            },
            basis: portfolio::LotBasis::uniform(98.),
            acquired_at: at,
            purchased_at: Some(at),
            asset_class: AssetClass::Equity,
        };
        let id = lot.id;
        sleeve.lots.push(lot);
        sleeve.set_value(sleeve.value() + price * shares);
        p.capture_rebalance_acquisitions(account, AssetClass::Equity, [id], at);
        id
    }

    /// The shares of acquisition `id` that have replaced a loss, in the US and
    /// in Canada.
    fn used(p: &PortfolioState, account: AccountId, id: LotId) -> (f64, f64) {
        p.accounts[&account]
            .lots_iter()
            .filter_map(|lot| {
                let part = p.replacement_journal.parts.get(&(account, lot.id))?;
                (part.acquisition == id).then_some((lot.quantity, part))
            })
            .fold((0., 0.), |(us, ca), (shares, part)| {
                (
                    us + if part.us_matched { shares } else { 0. },
                    ca + if part.ca_matched { shares } else { 0. },
                )
            })
    }

    /// An account whose stock sleeve holds nothing yet.
    fn empty(p: &mut PortfolioState, account: AccountId) {
        let sleeve = &mut p.accounts.get_mut(&account).unwrap().equity;
        sleeve.lots.clear();
        sleeve.set_value(0.);
    }

    /// An account whose stock sleeve has sold its last share of
    /// `SYNTH_STOCKS` at `price`.
    fn sold_out_at(p: &mut PortfolioState, account: AccountId, price: f64) {
        empty(p, account);
        p.accounts
            .get_mut(&account)
            .unwrap()
            .equity
            .unheld_quotes
            .insert(Symbol::new("SYNTH_STOCKS"), price);
    }

    fn sale_of(symbol: &str, shares: f64, us_gain: f64, ca_gain: f64) -> SellLine {
        bought_on(symbol, shares, us_gain, ca_gain, day(2020, 1, 1))
    }

    /// A sale of shares bought on `bought`.
    fn bought_on(symbol: &str, shares: f64, us_gain: f64, ca_gain: f64, bought: Date) -> SellLine {
        SellLine {
            lot_id: LotId::new(),
            exact_quantity: None,
            acb_transaction: None,
            quantity: shares,
            unit_proceeds: 98.,
            tax: SoldLotTax {
                symbol: Symbol::new(symbol),
                acquired_at: bought,
                purchased_at: Some(bought),
                us_short_term_loss_as_long_term: 0.,
                us_facet: TaxFacet::RealizedLTCGUS,
                us_gain,
                ca_gain,
            },
        }
    }

    /// Record a sale in `account` on `at`, which settles the US.
    fn sell(p: &mut PortfolioState, account: AccountId, owner: MemberId, line: SellLine, at: Date) {
        p.record_sales(account, owner, &[line], at, valuation());
    }

    fn reversed(p: &mut PortfolioState, facets: &[TaxFacet]) -> f64 {
        p.take_acquisition_reversals()
            .iter()
            .filter(|r| facets.contains(&r.facet))
            .map(|r| r.amount)
            .sum()
    }
    const US: [TaxFacet; 2] = [TaxFacet::RealizedLTCGUS, TaxFacet::RealizedSTCGUS];
    const CA: [TaxFacet; 1] = [TaxFacet::RealizedGainCA];

    fn lot(p: &PortfolioState, account: AccountId, id: LotId) -> &RuntimeLot {
        p.accounts[&account]
            .lots_iter()
            .find(|lot| lot.id == id)
            .unwrap()
    }

    /// The basis each country gave the lots of acquisition `id`, above the
    /// $98 a share paid.
    fn added(p: &PortfolioState, account: AccountId, id: LotId) -> (f64, f64) {
        let journal = &p.replacement_journal;
        p.accounts[&account]
            .lots_iter()
            .filter(|lot| {
                journal
                    .parts
                    .get(&(account, lot.id))
                    .is_some_and(|part| part.acquisition == id)
                    || lot.id == id
            })
            .fold((0., 0.), |(us, ca), lot| {
                (
                    us + lot.quantity * (lot.basis.us_per_unit - 98.),
                    ca + lot.quantity * (lot.basis.ca_per_unit - 98.),
                )
            })
    }

    /// Ten shares bought replace ten percent of a hundred-share loss, once:
    /// $20 of the $200 in the US as soon as they are bought, and $30 of the
    /// $300 in Canada once the period has ended, on July 2.
    #[test]
    fn ten_of_a_hundred_shares_replace_a_tenth_of_the_loss_once() {
        let (mut p, account, owner) = one();
        sell(
            &mut p,
            account,
            owner,
            sale_of("A", 100., -200., -300.),
            june(1),
        );
        let id = buy(&mut p, account, "A", 10., june(2));
        near(reversed(&mut p, &US), 20.);
        near(added(&p, account, id).0, 20.);
        p.settle_unbound_canada(day(2026, 7, 1));
        assert!(p.take_acquisition_reversals().is_empty());
        p.settle_unbound_canada(day(2026, 7, 2));
        near(reversed(&mut p, &CA), 30.);
        near(added(&p, account, id).1, 30.);
        // Recording the acquisition again cannot reuse its shares.
        let before = p.replacement_journal.clone();
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                p.capture_rebalance_acquisitions(account, AssetClass::Equity, [id], june(2));
            }))
            .is_err()
        );
        assert_eq!(p.replacement_journal, before);
        let left = &p.replacement_journal.sales[&account][0].us;
        near(left.shares, 90.);
        near(left.loss, 180.);
    }

    /// A loss of an account split a quarter and three quarters was divided
    /// among its owners; its reversal is divided the same way.
    #[test]
    fn a_split_accounts_reversal_is_divided_as_its_loss_was() {
        use domain::ContributionShare;
        let (mut p, account, _) = one();
        let (a, b) = (MemberId::new(), MemberId::new());
        let (first, second) = (a.min(b), a.max(b));
        let share = |s: &str| ContributionShare::new(s.parse().unwrap()).unwrap();
        let split = TaxAttribution::split_by_contribution(BTreeMap::from([
            (first, share("0.25")),
            (second, share("0.75")),
        ]))
        .unwrap();
        p.record_account_sales(
            account,
            &split,
            &[sale_of("A", 100., -200., 0.)],
            june(1),
            valuation(),
        );
        buy(&mut p, account, "A", 50., june(2));
        let reversals = p.take_acquisition_reversals();
        assert_eq!(reversals.len(), 1);
        assert_eq!(reversals[0].source_at, Some(june(1)));
        let parts: Vec<_> = reversals[0]
            .income_events()
            .into_iter()
            .map(|event| match event {
                cashflow::CashflowEvent::IncomeObserved { member, amount, .. } => {
                    (member, amount.amount())
                }
                _ => unreachable!(),
            })
            .collect();
        assert_eq!(
            parts,
            vec![(first, Decimal::from(25)), (second, Decimal::from(75))]
        );
    }

    /// The jointly owned monthly sequence in `Register/Replacement.lean`.
    /// Two loss sales with distinct holding periods use one purchase. The US
    /// splits it immediately. Canada waits and increases the common pool.
    #[test]
    fn monthly_joint_replacements_tack_both_us_lots_and_preserve_the_canadian_pool() {
        compare_monthly_joint_replacements(0.);
        compare_monthly_joint_replacements(1.);
    }

    fn compare_monthly_joint_replacements(monthly_inflation: f64) {
        use crate::realization::{LotDecrement, realize_selected_lots_at_fx};
        use domain::currency::ExchangeRate;
        use domain::time::Timestamp;

        let account = AccountId::new();
        let owners = [MemberId::new(), MemberId::new()];
        let attribution = TaxAttribution::split_by_contribution(
            owners
                .into_iter()
                .map(|owner| {
                    (
                        owner,
                        domain::ContributionShare::new(Decimal::new(5, 1)).unwrap(),
                    )
                })
                .collect(),
        )
        .unwrap();
        let opened_at = day(2024, 1, 1);
        let sale = june(1);
        let buyback = day(2026, 7, 1);
        let start = [opened_at, day(2025, 10, 1), day(2026, 1, 1)];
        let ids = [LotId::new(), LotId::new(), LotId::new()];
        let holdings = Holdings {
            per_account: BTreeMap::from([(
                account,
                AccountHoldings {
                    cash: Currency::zero(),
                    lots: start
                        .into_iter()
                        .zip(ids)
                        .zip([80., 40., 60.])
                        .map(|((date, id), basis)| Lot {
                            id,
                            symbol: Symbol::new("SYNTH_STOCKS"),
                            quantity: Quantity::new(Decimal::from(4)),
                            us_basis: Currency::from_f64(basis),
                            ca_cost: Currency::from_f64(basis),
                            market_unit_price: Currency::from_f64(5.),
                            acquired_at: date,
                            purchased_at: Some(date),
                        })
                        .collect(),
                },
            )]),
        };
        let opened = BTreeMap::from([(
            account,
            Account {
                id: account,
                legal_owners: owners.into(),
                tax_attribution: attribution.clone(),
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at,
                closed_at: None,
                currency: domain::currency::CurrencyFacet::Usd,
            },
        )]);
        let mut book = PortfolioState::from_holdings_with_accounts(&holdings, &opened);
        book.set_cad_to_usd(Some(ExchangeRate::new(
            Decimal::ONE,
            Timestamp::from_date(sale),
        )));
        book.open_proved_books(true);
        let valuation = book.accounting_valuation();
        let sold = ids[1..]
            .iter()
            .map(|&lot_id| LotDecrement { lot_id, shares: 4. })
            .collect::<Vec<_>>();
        let mut realized =
            realize_selected_lots_at_fx(&book.accounts[&account].equity, &sold, sale, 1.).unwrap();
        book.sell_on_proved_books(account, &mut realized, false, sale, valuation);
        assert_eq!(
            realized
                .sells
                .iter()
                .map(|line| (line.tax.us_gain, line.tax.ca_gain))
                .collect::<Vec<_>>(),
            [(-20., -40.), (-40., -40.)],
        );
        book.drain_lots(&account, &realized.decrements);
        book.accounts
            .get_mut(&account)
            .unwrap()
            .equity
            .set_value(20.);
        book.record_account_sales(account, &attribution, &realized.sells, sale, valuation);

        // Keep the nominal quote fixed in the two runs. The books must post
        // the same nominal deferrals while the observed real dollars change.
        book.reexpress_basis(monthly_inflation);
        let july_level = book.basis_price_level();
        book.accounts
            .get_mut(&account)
            .unwrap()
            .equity
            .set_value(20. / july_level);
        book.settle_unbound_canada(buyback);
        assert!(book.take_acquisition_reversals().is_empty());
        book.apply_exogenous_credit(
            &BTreeMap::from([(account, Currency::from_f64(60. / july_level))]),
            buyback,
        );
        let reversals = |book: &mut PortfolioState| {
            let reversals = book.take_acquisition_reversals();
            assert!(
                reversals
                    .iter()
                    .all(|receipt| receipt.source_at == Some(sale))
            );
            let mut rows = reversals
                .iter()
                .flat_map(|receipt| receipt.income_events())
                .map(|event| match event {
                    cashflow::CashflowEvent::IncomeObserved { member, amount, .. } => {
                        (member, amount.amount())
                    }
                    _ => unreachable!("a replacement receipt posts income"),
                })
                .collect::<Vec<_>>();
            rows.sort_unstable();
            rows
        };
        let by_owner = |amounts: [i64; 2], level: f64| {
            let level = Decimal::from_f64_retain(level).unwrap();
            let mut rows = owners
                .into_iter()
                .flat_map(|owner| amounts.map(|amount| (owner, Decimal::from(amount) / level)))
                .collect::<Vec<_>>();
            rows.sort_unstable();
            rows
        };
        assert_eq!(reversals(&mut book), by_owner([10, 20], july_level));
        let parts = |book: &PortfolioState| {
            let mut lots = book.accounts[&account]
                .equity
                .lots
                .iter()
                .filter(|lot| lot.purchased_at == Some(buyback))
                .map(|lot| {
                    (
                        lot.acquired_at,
                        lot.quantity,
                        book.lot_us_basis(lot.id).unwrap(),
                    )
                })
                .collect::<Vec<_>>();
            lots.sort_by_key(|row| row.0);
            lots
        };
        let expected = [
            (day(2025, 10, 31), 4., 40_00),
            (day(2026, 1, 31), 4., 60_00),
            (buyback, 4., 20_00),
        ];
        assert_eq!(parts(&book), expected);
        near(book.current_ca_cost(account).unwrap(), 120. / july_level);

        let august = day(2026, 8, 1);
        book.reexpress_basis(monthly_inflation);
        let august_level = book.basis_price_level();
        book.settle_unbound_canada(august);
        assert_eq!(reversals(&mut book), by_owner([20, 20], august_level));
        near(book.current_ca_cost(account).unwrap(), 200. / august_level);
        assert_eq!(parts(&book), expected);
        book.settle_unbound_canada(august);
        assert!(book.take_acquisition_reversals().is_empty());
        near(book.current_ca_cost(account).unwrap(), 200. / august_level);

        let sleeve = &mut book.accounts.get_mut(&account).unwrap().equity;
        sleeve.set_value(320. / august_level);
        let selected = sleeve
            .lots
            .iter()
            .filter(|lot| lot.purchased_at == Some(buyback))
            .map(|lot| LotDecrement {
                lot_id: lot.id,
                shares: lot.quantity,
            })
            .collect::<Vec<_>>();
        let at = day(2027, 1, 21);
        let mut subsequent = realize_selected_lots_at_fx(sleeve, &selected, at, 1.).unwrap();
        book.sell_on_proved_books(
            account,
            &mut subsequent,
            false,
            at,
            book.accounting_valuation(),
        );
        subsequent.sells.sort_by_key(|line| line.tax.acquired_at);
        assert_eq!(
            subsequent
                .sells
                .iter()
                .map(|line| (line.tax.us_facet, line.tax.us_gain * august_level))
                .collect::<Vec<_>>(),
            [
                (TaxFacet::RealizedLTCGUS, 40.),
                (TaxFacet::RealizedSTCGUS, 20.),
                (TaxFacet::RealizedSTCGUS, 60.),
            ],
        );
    }

    /// Another lot's gain cannot erase a loss, nor supply shares to replace
    /// it, and a purchase of another security replaces nothing.
    #[test]
    fn another_lots_gain_cannot_erase_a_loss() {
        let (mut p, account, owner) = one();
        p.record_sales(
            account,
            owner,
            &[
                sale_of("A", 100., -200., 300.),
                sale_of("B", 100., 200., -600.),
            ],
            june(1),
            valuation(),
        );
        buy(&mut p, account, "A", 10., june(2));
        near(reversed(&mut p, &US), 20.);
        buy(&mut p, account, "B", 10., june(2));
        assert!(p.take_acquisition_reversals().is_empty());
        buy(&mut p, account, "C", 10000., june(2));
        p.settle_unbound_canada(day(2026, 7, 2));
        near(reversed(&mut p, &CA), 60.);
    }

    /// Each country uses each acquired share at most once, the earlier loss
    /// first: 15 shares replace the first sale's 10 at $10 and five of the
    /// second's at $20 in the US; in Canada only the second is a loss, and
    /// takes 10 of them.
    #[test]
    fn each_country_uses_each_share_once() {
        let (mut p, account, owner) = one();
        p.record_sales(
            account,
            owner,
            &[
                sale_of("A", 10., -100., 100.),
                sale_of("A", 10., -200., -300.),
            ],
            june(1),
            valuation(),
        );
        let id = buy(&mut p, account, "A", 15., june(2));
        near(reversed(&mut p, &US), 200.);
        let sales = &p.replacement_journal.sales[&account];
        assert_eq!(sales.len(), 1);
        near(sales[0].us.shares, 5.);
        p.settle_unbound_canada(day(2026, 7, 2));
        near(reversed(&mut p, &CA), 300.);
        let (us, ca) = added(&p, account, id);
        near(us, 200.);
        near(ca, 300.);
    }

    /// A loss's long- and short-term parts survive partial matches, a change
    /// in the price level, and saving and restoring the journal. The loss is
    /// $250 at the sale's prices, $200 in today's dollars when recorded at a
    /// price level of 1.25, and $100 after it doubles: 25 shares reverse $25,
    /// $20 long and $5 short, and the other 75 the rest.
    #[test]
    fn mixed_character_survives_partial_matches_inflation_and_restore() {
        let (mut p, account, owner) = one();
        let mut source = sale_of("FUND", 100., -250., 40.);
        source.tax.us_facet = TaxFacet::RealizedSTCGUS;
        source.tax.us_short_term_loss_as_long_term = 200.;
        p.replacement_journal.record(
            account,
            AccountType::Taxable,
            owner,
            &[source.clone()],
            june(1),
            valuation(),
            1.25,
        );
        p.replacement_journal.reexpress(2.);
        buy(&mut p, account, "FUND", 25., june(2));
        let first = p.take_acquisition_reversals();
        let amount = |rows: &[AcquisitionReversal], facet| {
            rows.iter()
                .filter(|r| r.facet == facet)
                .map(|r| r.amount)
                .sum::<f64>()
        };
        near(amount(&first, TaxFacet::RealizedLTCGUS), 20.);
        near(amount(&first, TaxFacet::RealizedSTCGUS), 5.);
        assert_eq!(p.replacement_journal.sales[&account][0].source, source);
        assert_eq!(p.replacement_journal.sales[&account][0].us.shares, 75.);
        let saved = p.replacement_journal.archive().unwrap();
        let restored = saved.restore(None, &p.accounts).unwrap();
        assert_eq!(restored, p.replacement_journal);
        buy(&mut p, account, "FUND", 100., june(3));
        let rest = p.take_acquisition_reversals();
        near(amount(&rest, TaxFacet::RealizedLTCGUS), 60.);
        near(amount(&rest, TaxFacet::RealizedSTCGUS), 15.);
        assert!(!p.replacement_journal.sales.contains_key(&account));
    }

    /// A change in the price level changes the loss's dollars, not the shares
    /// it is matched on: recorded at 1.25, reexpressed by two, 10 of 100
    /// shares reverse $8 in the US and $16 in Canada.
    #[test]
    fn inflation_changes_dollars_not_shares() {
        let (mut p, account, owner) = one();
        p.replacement_journal.record(
            account,
            AccountType::Taxable,
            owner,
            &[sale_of("A", 100., -200., -400.)],
            june(1),
            valuation(),
            1.25,
        );
        p.replacement_journal.reexpress(2.);
        buy(&mut p, account, "A", 10., june(2));
        near(reversed(&mut p, &US), 8.);
        p.settle_unbound_canada(day(2026, 7, 2));
        near(reversed(&mut p, &CA), 16.);
        assert_eq!(
            p.replacement_journal.sales[&account][0].source.tax.us_gain,
            -200.
        );
    }

    /// Excluding an older lot shifts every index in the matching window.
    /// Both countries must still post to the original lots, including the
    /// first of two same-day purchases when only one more share is needed.
    #[test]
    fn matching_window_keeps_original_lot_positions_and_order() {
        let (mut p, account, owner) = one();
        let early = buy(&mut p, account, "A", 1., day(2026, 5, 1));
        let first = buy(&mut p, account, "A", 1., day(2026, 5, 2));
        sell(
            &mut p,
            account,
            owner,
            sale_of("A", 2., -10., -12.),
            june(1),
        );
        let last = buy(&mut p, account, "A", 1., day(2026, 7, 1));
        let spare = buy(&mut p, account, "A", 1., day(2026, 7, 1));
        near(reversed(&mut p, &US), 10.);
        p.settle_unbound_canada(day(2026, 7, 1));
        assert!(p.take_acquisition_reversals().is_empty());
        p.settle_unbound_canada(day(2026, 7, 2));
        near(reversed(&mut p, &CA), 12.);
        for lot in [early, spare] {
            assert_eq!(used(&p, account, lot), (0., 0.));
        }
        for lot in [first, last] {
            assert_eq!(used(&p, account, lot), (1., 1.));
            assert_eq!(added(&p, account, lot), (5., 6.));
        }
    }

    /// The period is 30 days, both ends included, and a purchase in another
    /// account counts when the same person owns it or their spouse does,
    /// once the plan's marriages are bound; a child's does not.
    #[test]
    fn the_period_and_whose_acquisitions_count() {
        let (ada, ben, cy) = (MemberId::new(), MemberId::new(), MemberId::new());
        let (mut p, ids) = household(&[
            (AccountType::Taxable, ada),
            (AccountType::Taxable, ada),
            (AccountType::Taxable, ben),
            (AccountType::Taxable, cy),
        ]);
        p.bind_unbound_replacement_household(&spousal::test_household(
            ada,
            ben,
            day(2000, 1, 1),
            None,
        ))
        .unwrap();
        sell(&mut p, ids[0], ada, sale_of("A", 100., -200., 0.), june(1));
        buy(&mut p, ids[3], "A", 10., june(2));
        assert!(p.take_acquisition_reversals().is_empty());
        buy(&mut p, ids[1], "A", 10., june(2));
        near(reversed(&mut p, &US), 20.);
        buy(&mut p, ids[2], "A", 10., june(2));
        near(reversed(&mut p, &US), 20.);
        p.prune_recent_loss_sales(day(2026, 7, 1));
        buy(&mut p, ids[0], "A", 10., day(2026, 7, 1));
        near(reversed(&mut p, &US), 20.);
        p.prune_recent_loss_sales(day(2026, 7, 2));
        assert!(p.replacement_journal.sales.is_empty());
        buy(&mut p, ids[0], "A", 10., day(2026, 7, 2));
        assert!(p.take_acquisition_reversals().is_empty());
    }

    /// A purchase the household declares an affiliate of the seller made
    /// outside its accounts replaces the seller's loss as their own would:
    /// the matched loss is denied in both countries, nothing is added to any
    /// of the household's lots, and each declared share replaces once. An
    /// affiliate of someone else replaces nothing.
    #[test]
    fn a_declared_affiliate_purchase_replaces_the_sellers_loss_once() {
        let (mut p, account, owner) = one();
        let mut history = crate::opening_sales::history::AcquisitionHistory::default();
        for seller in [owner, MemberId::new()] {
            history
                .declare_affiliate_purchase(crate::opening_sales::history::AffiliatePurchase {
                    seller,
                    symbol: Symbol::new("A"),
                    on: june(1),
                    shares: rust_decimal::Decimal::from(10),
                    held_at_period_end: rust_decimal::Decimal::from(10),
                    source_sha256: "a".repeat(64),
                })
                .unwrap();
        }
        p.install_original_acquisition_history(history).unwrap();
        sell(
            &mut p,
            account,
            owner,
            sale_of("A", 100., -200., -300.),
            june(2),
        );
        near(reversed(&mut p, &US), 20.);
        p.settle_unbound_canada(day(2026, 7, 3));
        near(reversed(&mut p, &CA), 30.);
        sell(
            &mut p,
            account,
            owner,
            sale_of("A", 100., -200., -300.),
            june(3),
        );
        assert!(p.take_acquisition_reversals().is_empty());
        p.settle_unbound_canada(day(2026, 7, 4));
        assert!(p.take_acquisition_reversals().is_empty());
    }

    /// Canada counts only the shares an affiliate still held at the end of
    /// the period after the loss (ITA s. 54): of 10 bought, 4 held then
    /// replace 4 of the 100 shares sold, C$12 of the C$300 loss; the US
    /// counts all 10, $20 of the $200. A declaration holding more at the
    /// period's end than it bought is refused.
    #[test]
    fn canada_counts_only_the_affiliates_shares_held_at_the_periods_end() {
        let (mut p, account, owner) = one();
        let mut history = crate::opening_sales::history::AcquisitionHistory::default();
        let purchase = crate::opening_sales::history::AffiliatePurchase {
            seller: owner,
            symbol: Symbol::new("A"),
            on: june(1),
            shares: rust_decimal::Decimal::from(10),
            held_at_period_end: rust_decimal::Decimal::from(4),
            source_sha256: "a".repeat(64),
        };
        let mut too_many = purchase.clone();
        too_many.held_at_period_end = rust_decimal::Decimal::from(11);
        assert!(history.declare_affiliate_purchase(too_many).is_err());
        history.declare_affiliate_purchase(purchase).unwrap();
        p.install_original_acquisition_history(history).unwrap();
        sell(
            &mut p,
            account,
            owner,
            sale_of("A", 100., -200., -300.),
            june(2),
        );
        near(reversed(&mut p, &US), 20.);
        p.settle_unbound_canada(day(2026, 7, 3));
        near(reversed(&mut p, &CA), 12.);
    }

    /// A synthetic sleeve is one security in every account, a conservative
    /// assumption (`security`). Bought back in an IRA or a 457(b) the day
    /// after a taxable account sold it at a loss, it replaces the loss: denied
    /// in the US (Rev. Rul. 2008-5) and in Canada, which shelters both
    /// accounts too, and the replacement's shares take no basis. Its shares
    /// are used: the taxable account's own purchase later replaces nothing.
    #[test]
    fn a_sleeve_bought_in_a_retirement_account_replaces_a_taxable_loss_on_it() {
        for wrapper in [AccountType::TraditionalIra, AccountType::Plan457b] {
            let owner = MemberId::new();
            let (mut p, ids) = household(&[(AccountType::Taxable, owner), (wrapper, owner)]);
            sell(
                &mut p,
                ids[0],
                owner,
                sale_of("SYNTH_STOCKS", 10., -100., -150.),
                june(1),
            );
            let id = buy(&mut p, ids[1], "SYNTH_STOCKS", 10., june(2));
            near(reversed(&mut p, &US), 100.);
            p.settle_unbound_canada(day(2026, 7, 2));
            near(reversed(&mut p, &CA), 150.);
            assert_eq!(added(&p, ids[1], id), (0., 0.), "{wrapper:?}");
            let part = &p.replacement_journal.parts[&(ids[1], id)];
            assert!(part.us_matched && part.ca_matched, "{wrapper:?}");
            assert!(p.replacement_journal.sales.is_empty(), "{wrapper:?}");
            buy(&mut p, ids[0], "SYNTH_STOCKS", 10., june(3));
            assert!(p.take_acquisition_reversals().is_empty(), "{wrapper:?}");
        }
    }

    /// Bought in another of the owner's taxable accounts, a sleeve replaces
    /// the loss as the same fund would: each country adds it to the
    /// replacement's basis, and the US carries the sold shares' holding period
    /// over (held from January 1, 2020 to June 1, 2026, so from January 2,
    /// 2020 when bought on June 2). The other sleeve replaces nothing.
    #[test]
    fn a_sleeve_bought_in_another_taxable_account_replaces_a_loss_on_it() {
        let owner = MemberId::new();
        let (mut p, ids) =
            household(&[(AccountType::Taxable, owner), (AccountType::Taxable, owner)]);
        sell(
            &mut p,
            ids[0],
            owner,
            sale_of("SYNTH_STOCKS", 10., -100., -150.),
            june(1),
        );
        buy(&mut p, ids[1], "SYNTH_BONDS", 10., june(2));
        assert!(p.take_acquisition_reversals().is_empty());
        let id = buy(&mut p, ids[1], "SYNTH_STOCKS", 10., june(2));
        near(reversed(&mut p, &US), 100.);
        p.settle_unbound_canada(day(2026, 7, 2));
        near(reversed(&mut p, &CA), 150.);
        let (us, ca) = added(&p, ids[1], id);
        near(us, 100.);
        near(ca, 150.);
        assert_eq!(lot(&p, ids[1], id).acquired_at, day(2020, 1, 2));
        assert!(p.replacement_journal.sales.is_empty());
    }

    /// Real funds are matched by the actual fund, as before: a different fund
    /// bought in an IRA or another taxable account replaces nothing, and the
    /// same fund bought in the IRA does.
    #[test]
    fn a_different_fund_in_another_account_replaces_nothing() {
        let owner = MemberId::new();
        let (mut p, ids) = household(&[
            (AccountType::Taxable, owner),
            (AccountType::Taxable, owner),
            (AccountType::TraditionalIra, owner),
        ]);
        sell(
            &mut p,
            ids[0],
            owner,
            sale_of("VTI", 10., -100., -150.),
            june(1),
        );
        buy(&mut p, ids[1], "VXUS", 10., june(2));
        buy(&mut p, ids[2], "VXUS", 10., june(2));
        assert!(p.take_acquisition_reversals().is_empty());
        p.settle_unbound_canada(day(2026, 7, 2));
        assert!(p.take_acquisition_reversals().is_empty());

        let (mut p, ids) = household(&[
            (AccountType::Taxable, owner),
            (AccountType::TraditionalIra, owner),
        ]);
        sell(
            &mut p,
            ids[0],
            owner,
            sale_of("VTI", 10., -100., -150.),
            june(1),
        );
        let id = buy(&mut p, ids[1], "VTI", 10., june(2));
        near(reversed(&mut p, &US), 100.);
        p.settle_unbound_canada(day(2026, 7, 2));
        near(reversed(&mut p, &CA), 150.);
        assert_eq!(added(&p, ids[1], id), (0., 0.));
    }

    /// A sleeve's shares in a CAD account are counted at what they are worth
    /// in the sold account's (`model_shares_worth`). A USD taxable account
    /// sold 12 shares of the stock sleeve at $64 on June 1, when a Canadian
    /// dollar bought 75 US cents; an RRSP or a TFSA in CAD holds the sleeve at
    /// C$64, $48, so 4 of its shares are worth 3 of those sold. 8 bought on
    /// June 2 replace 6 of the 12 sold, half the loss: $60 of the US's $120,
    /// and $90 of Canada's $180 once the period has ended. 12 more bought on
    /// June 3 replace the other 6 with 8 of them, and 4 are left. Canada
    /// denies the loss in both accounts; the US denies it in the RRSP and adds
    /// it to the TFSA's shares.
    #[test]
    fn a_sleeve_bought_in_a_cad_account_replaces_what_its_shares_are_worth() {
        for (wrapper, us_added) in [(AccountType::Rrsp, 0.), (AccountType::Tfsa, 120.)] {
            let owner = MemberId::new();
            let (mut p, ids) = household(&[(AccountType::Taxable, owner), (wrapper, owner)]);
            sold_out_at(&mut p, ids[0], 64.);
            empty(&mut p, ids[1]);
            p.accounts.get_mut(&ids[1]).unwrap().currency = domain::currency::CurrencyFacet::Cad;
            p.record_sales(
                ids[0],
                owner,
                &[sale_of("SYNTH_STOCKS", 12., -120., -180.)],
                june(1),
                valuation_at("0.75"),
            );
            let first = buy_at(&mut p, ids[1], "SYNTH_STOCKS", 8., 64., june(2));
            near(reversed(&mut p, &US), 60.);
            let second = buy_at(&mut p, ids[1], "SYNTH_STOCKS", 12., 64., june(3));
            near(reversed(&mut p, &US), 60.);
            p.settle_unbound_canada(day(2026, 7, 2));
            near(reversed(&mut p, &CA), 180.);
            assert_eq!(used(&p, ids[1], first), (8., 8.), "{wrapper:?}");
            assert_eq!(used(&p, ids[1], second), (8., 8.), "{wrapper:?}");
            let (a, b) = (added(&p, ids[1], first), added(&p, ids[1], second));
            near(a.0 + b.0, us_added);
            near(a.1 + b.1, 0.);
            assert!(p.replacement_journal.sales.is_empty(), "{wrapper:?}");
        }
    }

    /// A sleeve an account first buys after the start begins at $1. A taxable
    /// account sold 10 shares of the stock sleeve at $64 on June 1; an IRA
    /// buying the sleeve for the first time pays $1 a share, so 64 of its
    /// shares are worth one of those sold. 320 bought on June 2 replace 5 of
    /// the 10 sold, half the loss; 640 bought on June 3 replace the other 5
    /// with 320 of them, and 320 are left. The taxable account's own purchase
    /// on June 4 replaces nothing.
    #[test]
    fn a_sleeve_an_account_buys_later_replaces_what_its_shares_are_worth() {
        let owner = MemberId::new();
        let (mut p, ids) = household(&[
            (AccountType::Taxable, owner),
            (AccountType::TraditionalIra, owner),
        ]);
        sold_out_at(&mut p, ids[0], 64.);
        empty(&mut p, ids[1]);
        sell(
            &mut p,
            ids[0],
            owner,
            sale_of("SYNTH_STOCKS", 10., -100., -150.),
            june(1),
        );
        let first = buy_at(&mut p, ids[1], "SYNTH_STOCKS", 320., 1., june(2));
        near(reversed(&mut p, &US), 50.);
        let second = buy_at(&mut p, ids[1], "SYNTH_STOCKS", 640., 1., june(3));
        near(reversed(&mut p, &US), 50.);
        buy_at(&mut p, ids[0], "SYNTH_STOCKS", 10., 64., june(4));
        assert!(p.take_acquisition_reversals().is_empty());
        p.settle_unbound_canada(day(2026, 7, 2));
        near(reversed(&mut p, &CA), 150.);
        assert_eq!(used(&p, ids[1], first), (320., 320.));
        assert_eq!(used(&p, ids[1], second), (320., 320.));
        assert!(p.replacement_journal.sales.is_empty());
    }

    /// A sleeve that stands for its account's own fund or contract is matched
    /// within its account only, as before: a credited 457(b)'s sleeve, as the
    /// month's growth binds it, and a bond sleeve routed to a named fund. The
    /// routed account's stock sleeve is still the model's.
    #[test]
    fn a_sleeve_standing_for_its_accounts_own_fund_is_matched_only_there() {
        let owner = MemberId::new();
        let (mut p, ids) = household(&[
            (AccountType::Taxable, owner),
            (AccountType::Plan457b, owner),
        ]);
        p.grow_with_nominal_contracts(0., 0., 0., &BTreeMap::from([(ids[1], 0.)]));
        sell(
            &mut p,
            ids[0],
            owner,
            sale_of("SYNTH_STOCKS", 10., -100., -150.),
            june(1),
        );
        buy(&mut p, ids[1], "SYNTH_STOCKS", 10., june(2));
        assert!(p.take_acquisition_reversals().is_empty());
        p.settle_unbound_canada(day(2026, 7, 2));
        assert!(p.take_acquisition_reversals().is_empty());

        let (mut p, ids) = household(&[
            (AccountType::Taxable, owner),
            (AccountType::TraditionalIra, owner),
        ]);
        p.replacement_journal
            .bind_own_markets([(ids[1], OwnMarket::Bonds)]);
        for symbol in ["SYNTH_BONDS", "SYNTH_STOCKS"] {
            sell(
                &mut p,
                ids[0],
                owner,
                sale_of(symbol, 10., -100., 0.),
                june(1),
            );
        }
        buy(&mut p, ids[1], "SYNTH_BONDS", 10., june(2));
        assert!(p.take_acquisition_reversals().is_empty());
        buy(&mut p, ids[1], "SYNTH_STOCKS", 10., june(2));
        near(reversed(&mut p, &US), 100.);
        buy(&mut p, ids[0], "SYNTH_BONDS", 10., june(3));
        near(reversed(&mut p, &US), 100.);
    }

    /// The simulator merges a lot's parts again once they are outside the 30
    /// days after their purchase. A merged lot is no longer one acquisition's
    /// own, so it replaces nothing when Canada decides, later, as with a
    /// pooled book: bought in an IRA on May 8 and matched in part by the US
    /// to a loss of June 1, it is merged on July 1, and on August 1 Canada
    /// allows the loss.
    #[test]
    fn a_lot_merged_since_its_purchase_replaces_nothing() {
        let owner = MemberId::new();
        let (mut p, ids) = household(&[
            (AccountType::Taxable, owner),
            (AccountType::TraditionalIra, owner),
        ]);
        buy(&mut p, ids[1], "X", 20., day(2026, 5, 8));
        sell(
            &mut p,
            ids[0],
            owner,
            sale_of("X", 10., -100., -150.),
            june(1),
        );
        near(reversed(&mut p, &US), 100.);
        let sleeve = |p: &PortfolioState| {
            p.accounts[&ids[1]]
                .lots_iter()
                .filter(|lot| lot.symbol.as_str() == "X")
                .map(|lot| lot.quantity)
                .collect::<Vec<_>>()
        };
        assert_eq!(sleeve(&p), [10., 10.]);
        p.coalesce_long_term_lots(day(2026, 7, 1));
        assert_eq!(sleeve(&p), [20.]);
        p.settle_unbound_canada(day(2026, 8, 1));
        assert!(p.take_acquisition_reversals().is_empty());
        assert!(p.replacement_journal.sales.is_empty());
    }

    /// ITA s. 54(b): Canada decides once the period has ended, from what is
    /// held then. Sold again on its last day, the replacement is not held at
    /// its end, and nothing is superficial; the US has already deferred.
    #[test]
    fn canada_decides_from_what_is_held_when_the_period_ends() {
        let (mut p, account, owner) = one();
        sell(
            &mut p,
            account,
            owner,
            sale_of("A", 20., -500., -500.),
            day(2026, 3, 2),
        );
        let id = buy(&mut p, account, "A", 20., day(2026, 3, 16));
        near(reversed(&mut p, &US), 500.);
        // Sold on April 1, the period's last day.
        let sold: Vec<_> = p.accounts[&account]
            .lots_iter()
            .filter(|lot| {
                p.replacement_journal
                    .parts
                    .get(&(account, lot.id))
                    .is_some_and(|part| part.acquisition == id)
            })
            .map(|lot| crate::realization::LotDecrement {
                lot_id: lot.id,
                shares: lot.quantity,
            })
            .collect();
        p.drain_lots(&account, &sold);
        p.settle_unbound_canada(day(2026, 4, 2));
        assert!(p.take_acquisition_reversals().is_empty());
        assert!(p.replacement_journal.sales.is_empty());
    }

    /// Rev. Rul. 2008-5 and each country's treatment: bought back in an IRA,
    /// the loss is denied in both countries, and the IRA's shares take no
    /// basis; bought back in a TFSA, the US defers it into the TFSA's shares
    /// and Canada denies it.
    #[test]
    fn a_sheltered_replacement_is_denied_where_its_country_shelters_it() {
        for (wrapper, us_added) in [(AccountType::TraditionalIra, 0.), (AccountType::Tfsa, 400.)] {
            let owner = MemberId::new();
            let (mut p, ids) = household(&[(AccountType::Taxable, owner), (wrapper, owner)]);
            let line = bought_on("X", 100., -400., -400., day(2007, 1, 2));
            sell(&mut p, ids[0], owner, line, day(2007, 12, 20));
            let id = buy(&mut p, ids[1], "X", 100., day(2007, 12, 21));
            near(reversed(&mut p, &US), 400.);
            p.settle_unbound_canada(day(2008, 1, 20));
            near(reversed(&mut p, &CA), 400.);
            let (us, ca) = added(&p, ids[1], id);
            near(us, us_added);
            near(ca, 0.);
            let part = &p.replacement_journal.parts[&(ids[1], id)];
            assert!(part.us_matched && part.ca_matched);
        }
    }

    /// A loss inside an account a country shelters is no loss there: sold in
    /// a TFSA, it is a loss in the US only; in an IRA, in neither.
    #[test]
    fn a_loss_inside_a_sheltered_account_is_no_loss_there() {
        for (wrapper, us, ca) in [
            (AccountType::Tfsa, 200., 0.),
            (AccountType::TraditionalIra, 0., 0.),
        ] {
            let owner = MemberId::new();
            let (mut p, ids) = household(&[(wrapper, owner), (AccountType::Taxable, owner)]);
            sell(
                &mut p,
                ids[0],
                owner,
                sale_of("A", 100., -200., -200.),
                june(1),
            );
            buy(&mut p, ids[1], "A", 100., june(2));
            near(reversed(&mut p, &US), us);
            p.settle_unbound_canada(day(2026, 7, 2));
            near(reversed(&mut p, &CA), ca);
        }
    }

    /// A loss is realized back in its sale's tax year, however late it is
    /// matched: sold on December 20, replaced on January 5.
    #[test]
    fn a_reversal_is_dated_to_its_sale() {
        let (mut p, account, owner) = one();
        sell(
            &mut p,
            account,
            owner,
            sale_of("A", 10., -100., -100.),
            day(2026, 12, 20),
        );
        buy(&mut p, account, "A", 10., day(2027, 1, 5));
        p.settle_unbound_canada(day(2027, 1, 20));
        let reversals = p.take_acquisition_reversals();
        assert_eq!(reversals.len(), 2);
        for reversal in &reversals {
            assert_eq!(reversal.source_at, Some(day(2026, 12, 20)));
            for event in reversal.income_events() {
                let cashflow::CashflowEvent::IncomeObserved { at, .. } = event else {
                    unreachable!()
                };
                assert_eq!(at, day(2026, 12, 20));
            }
        }
    }

    /// The loss on matched shares is rounded down to a cent with the rounding
    /// carried, and a match whose loss rounds to nothing still uses its
    /// shares: a 2-cent loss on 3 shares, replaced one share at a time.
    #[test]
    fn a_match_whose_loss_rounds_to_nothing_still_uses_its_shares() {
        let (mut p, account, owner) = one();
        sell(&mut p, account, owner, sale_of("A", 3., -0.02, 0.), june(1));
        let first = buy(&mut p, account, "A", 1., june(2));
        assert!(p.take_acquisition_reversals().is_empty());
        assert!(p.replacement_journal.parts[&(account, first)].us_matched);
        buy(&mut p, account, "A", 1., june(3));
        near(reversed(&mut p, &US), 0.01);
        buy(&mut p, account, "A", 1., june(4));
        near(reversed(&mut p, &US), 0.01);
        assert!(p.replacement_journal.sales.is_empty());
    }

    /// Treas. Reg. §1.1091-1(h) Examples 1 and 2, bought before the sale:
    /// the $1,000 loss is matched in full to the 100 shares bought on December
    /// 15; with 50 and 25 shares bought, $500 and $250 are matched in the
    /// order acquired and their bases are $3,250 and $1,375.
    #[test]
    fn treas_reg_1091_1_h_examples_1_and_2() {
        let (mut p, account, owner) = one();
        let id = buy(&mut p, account, "M", 100., day(1954, 12, 15));
        let bought = day(1954, 12, 1);
        let line = bought_on("M", 100., -1_000., -1_000., bought);
        sell(&mut p, account, owner, line, day(1955, 1, 3));
        near(reversed(&mut p, &US), 1_000.);
        near(added(&p, account, id).0, 1_000.);

        let (mut p, account, owner) = one();
        let first = buy(&mut p, account, "M", 50., day(1954, 12, 21));
        let second = buy(&mut p, account, "M", 25., day(1954, 12, 27));
        let line = bought_on("M", 100., -1_000., -1_000., day(1954, 9, 21));
        sell(&mut p, account, owner, line, day(1955, 1, 3));
        near(reversed(&mut p, &US), 750.);
        near(added(&p, account, first).0, 500.);
        near(added(&p, account, second).0, 250.);
        near(
            lot(&p, account, first).quantity * lot(&p, account, first).basis.us_per_unit,
            50. * 98. + 500.,
        );
    }

    /// Example 3: 50 shares bought on each of February 15 to 18, 1956 after a
    /// 100-share sale: the first 100 bought replace it, $500 each, and the
    /// others keep their cost.
    #[test]
    fn treas_reg_1091_1_h_example_3() {
        let (mut p, account, owner) = one();
        let line = bought_on("M", 100., -1_000., 0., day(1954, 9, 15));
        sell(&mut p, account, owner, line, day(1956, 2, 1));
        let ids: Vec<_> = (15..=18)
            .map(|d| buy(&mut p, account, "M", 50., day(1956, 2, d)))
            .collect();
        near(reversed(&mut p, &US), 1_000.);
        let added: Vec<f64> = ids.iter().map(|id| added(&p, account, *id).0).collect();
        for (got, want) in added.into_iter().zip([500., 500., 0., 0.]) {
            near(got, want);
        }
    }
}
