//! Preserve US loss evidence when custody moves to a survivor. The default
//! remains unresolved; an explicit prospective convention can end matching at
//! spousal death, without posting income or transferring losses or basis.
use super::*;
use domain::currency::{Currency, USD};
use rust_decimal::Decimal;
use tax::ca::acb_book::Book;

pub const SPOUSAL_DEATH_LOSS_CONVENTION: &str =
    "us_unmatched_loss_window_ends_at_spousal_death_assumed";

/// Retained remaining US capacity at inheritance, in fixed nominal USD (not
/// tax savings). The containing journal distinguishes unresolved receipts from
/// receipts closed under its explicit spousal-death convention. Neither posts
/// new income/basis. Unresolved receipts continue to block publication.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InheritedLossWindow {
    pub account: AccountId,
    pub seller: MemberId,
    pub heir: MemberId,
    pub sold_at: Date,
    pub inherited_at: Date,
    pub source: SellLine,
    pub source_valuation: AccountingValuation,
    pub unmatched_us_shares: f64,
    pub unmatched_loss_nominal_usd: Currency<USD>,
}

impl InheritedLossWindow {
    pub(super) fn validate(&self, book: &Book) -> Result<(), &'static str> {
        if self.seller == self.heir
            || self.sold_at > self.inherited_at
            || !WINDOW.contains_delta(self.sold_at.days_until(&self.inherited_at))
            || !self.unmatched_us_shares.is_finite()
            || self.unmatched_us_shares <= 0.
            || self.unmatched_us_shares > self.source.quantity
            || self.unmatched_loss_nominal_usd.amount() <= Decimal::ZERO
            || self.source.tax.us_gain >= 0.
            || !self.source.tax.valid_us_character()
        {
            return Err("invalid unresolved inherited loss window");
        }
        crate::realization::pooled::accounted_sale(
            book,
            self.account,
            self.seller,
            self.sold_at,
            &self.source,
            self.source_valuation,
        )?;
        Ok(())
    }
}

impl ReplacementJournal {
    /// Called inside the staged ownership transaction, before retitling. CA
    /// windows retain their original seller independently. Imported unresolved
    /// purchase capacity and legacy CA matching are still unsupported here.
    pub(in crate::portfolio_state) fn interrupt_owner_windows(
        &mut self,
        from: MemberId,
        to: MemberId,
        at: Date,
        valuation: AccountingValuation,
        book: &Book,
    ) -> Result<(), &'static str> {
        if self.prior_windows.iter().any(|p| p.sale_owner == from) {
            return Err(
                "inheritance with unresolved imported replacement purchases is unsupported",
            );
        }
        let mut unresolved = Vec::new();
        for (account, sales) in &self.sales {
            for sale in sales.iter().filter(|sale| sale.member == from) {
                if self.canadian_finalization.is_none() || sale.ca != LossBalance::default() {
                    return Err(
                        "inheritance with legacy Canadian replacement matching is unsupported",
                    );
                }
                let loss = Decimal::from_f64_retain(sale.us.loss)
                    .and_then(|x| x.checked_mul(valuation.usd_price_level()))
                    .ok_or("inherited loss amount is unrepresentable")?;
                let record = InheritedLossWindow {
                    account: *account,
                    seller: from,
                    heir: to,
                    sold_at: sale.at,
                    inherited_at: at,
                    source: sale.source.clone(),
                    source_valuation: sale.valuation,
                    // This receipt's diagnostic field remains native shares;
                    // active household capacity uses common property units.
                    unmatched_us_shares: (sale.us.shares
                        / sale
                            .us_property_scale
                            .unwrap_or(Decimal::ONE)
                            .to_f64()
                            .unwrap())
                    .min(sale.source.quantity),
                    unmatched_loss_nominal_usd: Currency::new(loss),
                };
                record.validate(book)?;
                unresolved.push(record);
            }
        }
        // Do not let the survivor's later purchases consume another taxpayer's
        // capacity. Keep every removed source receipt in the unresolved ledger,
        // even after its calendar window ends or after checkpoint restoration.
        self.sales.retain(|_, sales| {
            sales.retain(|sale| sale.member != from);
            !sales.is_empty()
        });
        for record in unresolved {
            if self.spousal_death_loss_convention
                && self.spousal_scope.as_ref().is_some_and(|scope| {
                    spousal::closed_by_inheritance(scope, from, to, record.sold_at, at)
                })
            {
                // The loss was already posted to the original seller. Prior
                // matches were already reversed. Under the explicitly bound
                // convention, death ends eligibility for any further match;
                // inheritance itself is not a purchase. No income or basis is
                // posted here, and no loss is transferred to the survivor.
                if self
                    .us_assumptions
                    .insert(SPOUSAL_DEATH_LOSS_CONVENTION.into())
                {
                    eprintln!(
                        "WARN: {SPOUSAL_DEATH_LOSS_CONVENTION}; retaining the original seller's unmatched loss, with no survivor loss or basis transfer"
                    );
                }
                self.closed_inherited_losses.push(record);
            } else {
                self.inherited_losses.push(record);
            }
        }
        Ok(())
    }
}

impl PortfolioState {
    /// Explicit prospective model convention, bound before any execution.
    /// It cannot retroactively resolve historical interrupted receipts.
    pub fn assume_us_loss_windows_end_at_spousal_death(&mut self) -> Result<(), &'static str> {
        let journal = &mut self.replacement_journal;
        if !journal.household_us
            || journal.spousal_scope.is_none()
            || journal.opening_seeded
            || !journal.sales.is_empty()
            || !journal.acquisitions.is_empty()
            || !journal.parts.is_empty()
            || !journal.prior_windows.is_empty()
            || !journal.inherited_losses.is_empty()
            || !journal.closed_inherited_losses.is_empty()
            || !journal.pending_reversals.is_empty()
        {
            return Err(
                "spousal death loss convention requires unexecuted bound household matching",
            );
        }
        journal.spousal_death_loss_convention = true;
        Ok(())
    }

    pub fn unresolved_inherited_losses(&self) -> &[InheritedLossWindow] {
        &self.replacement_journal.inherited_losses
    }

    pub fn closed_inherited_losses(&self) -> &[InheritedLossWindow] {
        &self.replacement_journal.closed_inherited_losses
    }
}
