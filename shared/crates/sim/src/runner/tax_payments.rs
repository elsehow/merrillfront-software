//! Payment is a post-return cash operation, distinct from the tax assessment.
//! Tax law and loss-bank settlement remain in tax-optimize. This module only
//! conserves money and carries the unpaid balance; no interest/penalty model.
use super::*;
use crate::action::TaxObligation;
use domain::currency::{Currency, CurrencyFacet, USD};
use rust_decimal::Decimal;

/// Pay an assessed set of obligations, preserving the proposed account order
/// where possible and sourcing any shortage from other eligible accounts.
/// Attribution amounts at the existing realization/debit seam are native-face;
/// obligations and receipts are USD. Convert exactly once at that boundary.
pub(super) fn pay(
    obligations: Vec<TaxObligation>,
    proposed: &BTreeMap<AccountId, Currency<USD>>,
    realize_drains: bool,
    sell_emission: SellEmission,
    book: &mut PortfolioState,
    ctx: &mut EmitCtx<'_>,
    owners: &BTreeMap<AccountId, MemberId>,
) {
    let due: Decimal = obligations.iter().map(|p| p.amount.amount()).sum();
    assert!(
        obligations
            .iter()
            .all(|p| p.amount.amount() >= Decimal::ZERO)
    );
    if due <= Decimal::ZERO {
        return;
    }
    let mut ranked: Vec<_> = book
        .accounts()
        .filter(|(id, _)| book.can_pay_tax(id))
        .filter_map(|(id, a)| {
            let tier = crate::portfolio_state::funding::tax_drain_tier(Some(&a.account_type));
            (tier < 5 && a.balance() > 0.).then_some((!proposed.contains_key(id), tier, *id))
        })
        .collect();
    ranked.sort();
    let mut remaining = due;
    let mut attribution = BTreeMap::new();
    for (_, _, id) in ranked {
        let a = book.account(&id).unwrap();
        let rate = if a.currency == CurrencyFacet::Cad {
            book.cad_to_usd().map(|r| r.rate()).unwrap_or(Decimal::ONE)
        } else {
            Decimal::ONE
        };
        assert!(rate > Decimal::ZERO);
        let available = Currency::<USD>::from_f64_retain(a.balance()).amount();
        let take_usd = remaining.min(available * rate);
        if take_usd > Decimal::ZERO {
            // Preserve the full-account decision across FX division and the
            // later Decimal -> f64 boundary. Partial payments retain their
            // exact native-face remainder in withdraw_tax_attribution.
            let take_native = if take_usd == available * rate {
                available
            } else {
                take_usd / rate
            };
            attribution.insert(id, Currency::<USD>::new(take_native));
            remaining -= take_usd;
        }
        if remaining <= Decimal::ZERO {
            break;
        }
    }
    withdraw_tax_attribution(
        realize_drains,
        sell_emission,
        &attribution,
        book,
        ctx,
        owners,
    );
    // Allocate the actual funded amount pro rata across jurisdictions, with
    // the final row absorbing Decimal rounding. Never report the unpaid part.
    let funded = due - remaining;
    let mut paid_left = funded;
    let last = obligations.len() - 1;
    for (i, mut p) in obligations.into_iter().enumerate() {
        let paid = if funded == due {
            p.amount.amount()
        } else if i == last {
            paid_left
        } else {
            (p.amount.amount() * funded / due).min(paid_left)
        }
        .min(p.amount.amount());
        paid_left -= paid;
        if paid > Decimal::ZERO {
            ctx.append_valued_tax_observation(
                &cashflow::CashflowEvent::TaxPaid {
                    jurisdiction: p.jurisdiction,
                    year: p.year,
                    amount: Currency::new(paid),
                    paid_at: ctx.t.date(),
                },
                book.accounting_valuation(),
            );
        }
        p.amount = Currency::new(p.amount.amount() - paid);
        if p.amount.amount() > Decimal::ZERO {
            book.carry_unpaid_tax(p);
        }
    }
}
