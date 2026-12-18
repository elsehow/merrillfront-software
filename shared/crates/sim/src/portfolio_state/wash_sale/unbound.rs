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
}
