//! `WithdrawalSequencer` — middleware that rewrites the per-account
//! attribution on a `WithdrawalDecision` for tax-efficient withdrawal
//! ordering.
//!
//! Strategies emit "withdraw $X total" (tax-blind); the sequencer
//! decides "from which accounts" given current tax position. Default
//! `ProportionalSequencer` is a no-op that preserves the strategy's
//! stated proportional attribution and serves as the baseline against
//! which tax-aware sequencers are monotonicity-tested.

use domain::AccountType;
use domain::currency::{CAD, Currency, USD};
use domain::id::AccountId;
use rust_decimal::Decimal;
use rust_decimal::prelude::FromPrimitive;
use sim::{PortfolioState, SimView, WithdrawalDecision};
use std::collections::BTreeMap;
use tax::annual::AnnualReturn;

/// Middleware contract for rewriting withdrawal attribution.
///
/// Implementors receive the strategy's emitted [`WithdrawalDecision`]
/// plus the current [`PortfolioState`] and year-to-date tax position
/// per jurisdiction ([`AnnualReturn`] for US and CA), and may rewrite
/// the per-account split.
///
/// Implementors **MUST** preserve the total dollar amount of the
/// withdrawal; only the per-account attribution may change. This
/// invariant is verified end-to-end by
/// `total_amount_preserved_under_sequencing` (later Sub-epic D tasks).
pub trait WithdrawalSequencer {
    /// Balance-only policies do not consume tax returns. Their adapter skips
    /// the legacy projection and supplies empty placeholders to `sequence`.
    /// Income-sensitive implementations retain the existing default behavior.
    fn needs_year_to_date_returns(&self) -> bool {
        true
    }

    fn sequence(
        &self,
        decision: WithdrawalDecision,
        portfolio: &PortfolioState,
        annual_so_far_us: &AnnualReturn<USD>,
        annual_so_far_ca: &AnnualReturn<CAD>,
        view: &SimView<'_>,
    ) -> WithdrawalDecision;
}

/// No-op baseline. Re-emits the strategy's [`WithdrawalDecision`]
/// verbatim.
///
/// Used as the benchmark against which tax-aware sequencers are
/// monotonicity-tested: no sequencer should make the post-tax outcome
/// worse than this baseline on a representative sweep.
#[derive(Debug, Clone, Copy, Default, serde::Serialize)]
pub struct ProportionalSequencer;

impl WithdrawalSequencer for ProportionalSequencer {
    fn needs_year_to_date_returns(&self) -> bool {
        false
    }
    fn sequence(
        &self,
        decision: WithdrawalDecision,
        _portfolio: &PortfolioState,
        _annual_so_far_us: &AnnualReturn<USD>,
        _annual_so_far_ca: &AnnualReturn<CAD>,
        _view: &SimView<'_>,
    ) -> WithdrawalDecision {
        decision
    }
}

/// Treaty-aware withdrawal hierarchy for the US-citizen / CA-resident
/// dual-filer household (see [[project-household-tax-residency]]).
///
/// **Order (tiers 0-4; lower tier drained first):**
///
/// 0. **Cash** ([`AccountType::Cash`]) — currency gains are accounted for by
///    the currency ledger; this fixed hierarchy does not optimize those gains.
/// 1. **Taxable** ([`AccountType::Taxable`], [`AccountType::CaNonRegistered`])
///    — only realized gain triggers tax; LTCG-favored in US, 50%
///    inclusion in CA.
/// 2. **TFSA** ([`AccountType::Tfsa`]) — US-taxable annually anyway for
///    US citizens (Treaty XXIX(2) savings clause — see task 28); the
///    growth has already been taxed federally each year, so realizing
///    it adds no incremental tax burden in the US, and Canada doesn't
///    tax TFSA withdrawals.
/// 3. **Deferred** ([`AccountType::TraditionalIra`],
///    [`AccountType::Plan401k`], [`AccountType::Plan457b`],
///    [`AccountType::Rrsp`], [`AccountType::Ucrp`],
///    [`AccountType::Hsa`], [`AccountType::InsuranceCashValue`]) —
///    bracket-fill in low-income years; fully taxable on withdrawal.
///    Whole-life cash value (`InsuranceCashValue`) is an accessible,
///    tax-deferred living asset and so joins this tier (spec §4; tier
///    choice is a documented modeling pick — merrillfront-7iky).
/// 4. **Roth** ([`AccountType::RothIra`]) — preserved last for
///    continued tax-free growth (unless RMD-forced; RMD enforcement is
///    a separate middleware, [`crate::rmd_rrif`]).
///
/// [`AccountType::Plan529`] is **excluded** from the hierarchy: the
/// tax treatment depends on whether the withdrawal is for qualified
/// education expenses, which the sequencer cannot determine. The
/// sequencer never draws on one.
///
/// **Construction-carried policy.** The sequencer holds an
/// `account_types` lookup at construction time so the
/// [`WithdrawalSequencer`] trait signature stays stable (the trait does
/// not need an `&BTreeMap<AccountId, AccountType>` parameter; the runner
/// builds one `TaxAwareSequencer` per simulation path from the parallel
/// `Account` projection).
///
/// **Pay and shortfall.** The month's pay is spent first, and the ranked
/// accounts pay what is left, in order, as `fund` does in `shared/spec`
/// (`Merrillfront/Simulator/Funding/Spec.lean`) with the pay listed first
/// ([`TaxAwareSequencer::attribution_for_fold`]). If the combined balances of
/// tiers 0-4 don't cover it, they pay all they hold and the rest is unpaid
/// ([`Sequenced::unpaid`]). The trait impl keeps the spending total and asks
/// the same ranked accounts for the unpaid rest; it never asks anything of
/// an account the hierarchy excludes, and when it ranks none of the accounts
/// it is offered, none of them pays. The fold gives what each account holds
/// and reports what is left (`PortfolioState::unpaid_spending_usd`); the
/// runner logs it, and scoring reads the month as what was paid.
///
/// **Dominance proptest.** The spec mandates an
/// `after_tax_wealth(TaxAware) ≥ after_tax_wealth(Proportional)`
/// proptest across MC paths. Deferred to a follow-up task because it
/// requires a full MC-path harness reachable from `tax-optimize`
/// integration tests; see the follow-up beads issue filed alongside
/// task 38.
#[derive(Debug, Clone, serde::Serialize)]
pub struct TaxAwareSequencer {
    account_types: BTreeMap<AccountId, AccountType>,
}

/// Hierarchy tier for an account type. Lower tier is drained first; tier 5
/// means "skip" (529 plan or unknown id). This is the SINGLE drainage
/// hierarchy shared by the withdrawal sequencer ([`TaxAwareSequencer`]) and
/// the tax-settlement debit ([`crate::TaxSettlementRewriter`]) — one match,
/// so the two can never diverge.
///
/// InsuranceCashValue joins the deferred group: cash value is an accessible,
/// tax-deferred living asset, so it is drawn after Cash/Taxable/TFSA but
/// before Roth (spec §4). The deferred tier is a documented modeling pick;
/// tier sensitivity is a follow-on (merrillfront-7iky).
pub(crate) use sim::portfolio_state::funding::tax_drain_tier as drain_tier;

impl TaxAwareSequencer {
    /// Build a sequencer with a per-`AccountId` → [`AccountType`] lookup.
    /// The runner constructs one per simulation path from the parallel
    /// `Account` projection.
    pub fn new(account_types: BTreeMap<AccountId, AccountType>) -> Self {
        Self { account_types }
    }

    /// Hierarchy tier for an account id — [`drain_tier`] on this sequencer's
    /// type lookup. Lower tier is drained first; tier 5 means "skip".
    fn tier(&self, id: &AccountId) -> u8 {
        drain_tier(self.account_types.get(id))
    }
}

/// What the hierarchy pays for a withdrawal: an amount per account, and what
/// the ranked accounts could not pay. The amounts add up to the total less
/// `unpaid`.
#[derive(Debug, Clone, PartialEq)]
pub struct Sequenced {
    pub attribution: BTreeMap<AccountId, Currency<USD>>,
    pub unpaid: Currency<USD>,
}

impl TaxAwareSequencer {
    /// The accounts the hierarchy draws on, in its order: tiers 0-4 (529 and
    /// unknown ids skipped), then `AccountId` within a tier.
    fn ranked<'a>(
        &self,
        accounts: impl Iterator<Item = (&'a AccountId, f64)>,
    ) -> Vec<(u8, AccountId, Decimal)> {
        let mut ranked: Vec<(u8, AccountId, Decimal)> = accounts
            .map(|(id, balance)| {
                let bal = Decimal::from_f64(balance).unwrap_or(Decimal::ZERO);
                (self.tier(id), *id, bal)
            })
            .filter(|(tier, _, _)| *tier < 5)
            .collect();
        ranked.sort_by_key(|(tier, id, _)| (*tier, *id));
        ranked
    }

    /// The overlay-managed amounts the decision gives accounts this hierarchy
    /// does not know, kept as they are, and the rest of the total, which the
    /// hierarchy sequences.
    ///
    /// y63g (exclude-and-preserve): attribution entries whose id is UNKNOWN to
    /// `account_types` are overlay-managed (e.g. the FX-hedge bucket's
    /// covered-essential routing, minted per path — sa3m §3) and are preserved
    /// VERBATIM; only the remainder is re-sequenced. This is distinct from a
    /// KNOWN tier-5 type (529), which is deliberately excluded from drainage
    /// and its slice redistributed. Pre-fix the whole attribution was rebuilt
    /// cash-first whenever tiers 0-4 covered the total, silently discarding
    /// the bucket routing on every funded turn — the covered CAD essential
    /// then re-realized US/CA gains once the cash tier dried.
    fn preserved(
        &self,
        decision: &WithdrawalDecision,
        total: Decimal,
    ) -> (BTreeMap<AccountId, Currency<USD>>, Decimal) {
        let preserved: BTreeMap<AccountId, Currency<USD>> = decision
            .per_account_attribution
            .iter()
            .filter(|(id, _)| !self.account_types.contains_key(id))
            .map(|(id, amt)| (*id, *amt))
            .collect();
        let preserved_total: Decimal = preserved.values().map(|c| c.amount()).sum();
        // Original attribution sums to `total` with non-negative entries, so
        // the remainder is non-negative whenever `preserved` is non-empty.
        (preserved, total - preserved_total)
    }

    /// Core sequencing logic, decoupled from `SimView` / `AnnualReturn` so
    /// it is unit-testable without standing up a full sim harness. Takes
    /// the strategy's `decision` plus an iterator of `(AccountId, balance)`
    /// in any order. Pays the total from the ranked accounts in order, each
    /// giving all it holds or what is still due, and reports what they could
    /// not pay, as the spec's `fund` does.
    ///
    /// `pub` (not `pub(crate)`) so integration tests under `tests/` can
    /// exercise hierarchy ordering without a full `SimView` fixture; the
    /// fixture-using dominance proptest is deferred (see type-level doc).
    pub fn rewrite_attribution<'a>(
        &self,
        decision: &WithdrawalDecision,
        accounts: impl Iterator<Item = (&'a AccountId, f64)>,
    ) -> Sequenced {
        let total = decision.essential.amount()
            + decision.flexible.amount()
            + decision.discretionary.amount();

        if total <= Decimal::ZERO {
            return Sequenced {
                attribution: BTreeMap::new(),
                unpaid: Currency::zero(),
            };
        }

        // Drain in (tier, id) order; an overlay-managed account is never
        // drained here — its draw is the overlay's own seam.
        let (mut new_attribution, to_sequence) = self.preserved(decision, total);
        let (draws, unpaid) = fund(&self.ranked(accounts), to_sequence);
        for (id, take) in draws {
            new_attribution.insert(id, Currency::<USD>::new(take));
        }

        Sequenced {
            attribution: new_attribution,
            unpaid: Currency::new(unpaid),
        }
    }

    /// The attribution the trait impl hands the fold. It names the whole
    /// total, unless the hierarchy ranks none of the accounts it is offered.
    ///
    /// The fold pays the month's pay first: it nets the decision's
    /// `income_offset` against every amount here in proportion, and each
    /// account then gives what is left of its amount or all it holds. So the
    /// ranked accounts give, in order, what is left after their share of the
    /// pay, as `fund` does with the pay listed first, and each is asked here
    /// for what it gives grossed back up by that proportion. With nothing
    /// left after pay, nothing is drawn whatever an account is asked, and
    /// they are asked as if there were no pay.
    ///
    /// When the ranked accounts hold too little, they give all they hold, and
    /// the unpaid rest is asked of the same accounts in proportion to what
    /// each gives (all of it of the first, if none gives anything). The fold
    /// takes no more than each account holds and reports what is still unpaid
    /// (`PortfolioState::unpaid_spending_usd`). Nothing is asked of an
    /// account the hierarchy excludes. When it ranks none of the accounts it
    /// is offered, as the spec's `fund` given an empty list, it asks each it
    /// knows for nothing, and the fold reports what it names no account for
    /// unpaid. Empty, which leaves the decision as it is, only when the total
    /// is not positive, or when there is nothing to name.
    pub fn attribution_for_fold<'a>(
        &self,
        decision: &WithdrawalDecision,
        accounts: impl Iterator<Item = (&'a AccountId, f64)>,
    ) -> BTreeMap<AccountId, Currency<USD>> {
        let total = decision.total().amount();
        if total <= Decimal::ZERO {
            return BTreeMap::new();
        }
        let accounts: Vec<(&AccountId, f64)> = accounts.collect();
        let (mut attribution, to_sequence) = self.preserved(decision, total);
        let pay = decision.income_offset.amount().clamp(Decimal::ZERO, total);
        let net = total - pay;
        let netted = pay > Decimal::ZERO && net > Decimal::ZERO;
        let due = if netted {
            to_sequence * net / total
        } else {
            to_sequence
        };
        let ranked = self.ranked(accounts.iter().copied());
        let (mut asked, unpaid) = fund(&ranked, due);
        if unpaid > Decimal::ZERO {
            let held: Decimal = asked.iter().map(|(_, a)| *a).sum();
            match ranked.first() {
                None => {
                    for (id, _) in &accounts {
                        if self.account_types.contains_key(id) {
                            attribution.insert(**id, Currency::zero());
                        }
                    }
                }
                Some((_, first, _)) if held <= Decimal::ZERO => {
                    asked = vec![(*first, unpaid)];
                }
                Some(_) => asked = split(&asked, held + unpaid, held),
            }
        }
        if netted {
            asked = split(&asked, to_sequence, due);
        }
        for (id, amount) in asked {
            attribution.insert(id, Currency::new(amount));
        }
        attribution
    }
}

/// Pay `due` from `ranked` in turn, each giving all it holds or what is still
/// due, whichever is less, as the spec's `fund` does. Gives what each gives,
/// in order, leaving out an account that gives nothing, and what is left
/// unpaid.
fn fund(ranked: &[(u8, AccountId, Decimal)], due: Decimal) -> (Vec<(AccountId, Decimal)>, Decimal) {
    let mut draws = Vec::new();
    let mut remaining = due;
    for (_, id, balance) in ranked {
        if remaining <= Decimal::ZERO {
            break;
        }
        let take = std::cmp::min(*balance, remaining);
        if take > Decimal::ZERO {
            draws.push((*id, take));
            remaining -= take;
        }
    }
    (draws, remaining.max(Decimal::ZERO))
}

/// `parts`, which add up to `of`, scaled to add up to `to`. The last absorbs
/// the rounding, so the parts add up exactly.
fn split(parts: &[(AccountId, Decimal)], to: Decimal, of: Decimal) -> Vec<(AccountId, Decimal)> {
    let mut given = Decimal::ZERO;
    parts
        .iter()
        .enumerate()
        .map(|(i, (id, part))| {
            let share = if i + 1 == parts.len() {
                to - given
            } else {
                *part * to / of
            };
            given += share;
            (*id, share)
        })
        .collect()
}

impl WithdrawalSequencer for TaxAwareSequencer {
    fn needs_year_to_date_returns(&self) -> bool {
        false
    }
    fn sequence(
        &self,
        decision: WithdrawalDecision,
        portfolio: &PortfolioState,
        _annual_so_far_us: &AnnualReturn<USD>,
        _annual_so_far_ca: &AnnualReturn<CAD>,
        _view: &SimView<'_>,
    ) -> WithdrawalDecision {
        match self.attribution_for_fold(
            &decision,
            portfolio
                .accounts()
                .filter(|(id, _)| portfolio.can_fund(id))
                .map(|(id, acct)| {
                    (
                        id,
                        if portfolio.cad_cash_book().is_some() {
                            acct.balance_in_numeraire(portfolio.cad_to_usd())
                        } else {
                            acct.balance()
                        },
                    )
                }),
        ) {
            new_attribution if !new_attribution.is_empty() => WithdrawalDecision::new(
                decision.essential,
                decision.flexible,
                decision.discretionary,
                new_attribution,
            )
            // Re-attribution rewrites only the per-account split; the strategy's
            // pre-clamp prescribed discretionary (uvzl.11) is unchanged, so carry
            // it across instead of letting `new` reset it to the realized value.
            .with_prescribed_discretionary(decision.prescribed_discretionary)
            // Likewise carry the income offset (rtc6sq) — re-attribution doesn't
            // change how much income funds consumption, and `new` would reset it
            // to zero, re-introducing the consumption-funded-by-selling artifact
            // on exactly the tax-aware path that exhibits it.
            .with_income_offset(decision.income_offset),
            // Total ≤ 0, or nothing to name ⇒ leave `decision` intact.
            _ => decision,
        }
    }
}
