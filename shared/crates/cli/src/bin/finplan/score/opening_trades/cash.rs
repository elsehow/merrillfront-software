//! One explicit funding account for an opening securities basket. Both books
//! remain staged until the candidate log and reserve have validated.
use super::*;
use domain::{AccountType, currency::CurrencyFacet, tax_attribution::TaxAttribution};
use sim::opening_sales::cash::FundingReceipt;
use tax::ca::currency::usd_cash::Book;

pub(super) struct Funding<'a> {
    pub account: AccountId,
    pub book: &'a mut Book,
    pub minimum_reserve: Currency<USD>,
}
pub(super) struct Staged {
    book: Book,
    receipt: FundingReceipt,
    opening_at: Date,
}

/// Validate USD funding custody only. CAD custody is validated independently
/// when the complete native opening is installed; it cannot fund this basket.
pub(super) fn validate_book(
    book: &Book,
    accounts: &BTreeMap<AccountId, portfolio::Account>,
    holdings: &portfolio::Holdings,
) -> Result<()> {
    for (id, held) in book.accounts() {
        let account = accounts
            .get(&id)
            .context("opening cash account is missing")?;
        let position = holdings
            .per_account
            .get(&id)
            .context("opening cash balance is missing")?;
        ensure!(
            account.account_type == AccountType::Cash
                && account.currency == CurrencyFacet::Usd
                && account.tax_attribution == TaxAttribution::SoleOwner(held.owner)
                && account.closed_at.is_none()
                && position.lots.is_empty()
                && held.units == position.cash,
            "opening cash book differs from source currency custody"
        );
    }
    ensure!(
        accounts
            .iter()
            .filter(|(_, a)| a.account_type == AccountType::Cash && a.currency == CurrencyFacet::Usd)
            .all(|(id, _)| book.custody(*id).is_ok()),
        "opening USD cash book does not cover all USD cash accounts"
    );
    Ok(())
}

/// `amount` to the nearest cent, ties to even.
fn cents(amount: f64) -> Result<Currency<USD>> {
    Ok(Currency::new(portfolio::units::round_cents(
        Decimal::from_f64(amount).context("invalid cash amount")?,
    )))
}

impl Staged {
    pub fn new(
        input: &Funding<'_>,
        log: &EventLog,
        investment: AccountId,
        opening: f64,
        valuation: cashflow::accounting::AccountingValuation,
        accounts: &BTreeMap<AccountId, portfolio::Account>,
        holdings: &portfolio::Holdings,
    ) -> Result<Self> {
        validate_book(input.book, accounts, holdings)?;
        let TaxAttribution::SoleOwner(owner) = accounts[&investment].tax_attribution else {
            anyhow::bail!("broker cash requires a sole tax owner");
        };
        let source = input
            .book
            .custody(input.account)
            .map_err(anyhow::Error::msg)?;
        let bindings = portfolio::broker_cash::openings(log).map_err(anyhow::Error::msg)?;
        let binding = bindings
            .iter()
            .find(|entry| entry.investment_account == investment)
            .context("opening funding requires its physical broker cash source binding")?;
        ensure!(
            input.account != investment
                && binding.cash_account == input.account
                && binding.owner == owner
                && source.units == binding.units
                && source.owner == owner
                && source.units.amount().to_f64() == Some(opening)
                && input.minimum_reserve.amount() >= Decimal::ZERO,
            "opening cash funding differs from the declared broker cash or owner"
        );
        Ok(Self {
            book: input.book.clone(),
            opening_at: binding.opening_at,
            receipt: FundingReceipt {
                investment_account: investment,
                cash_account: input.account,
                owner,
                opening: source
                    .units
                    .to_currency()
                    .context("opening cash is not an exact Decimal source")?,
                sale_proceeds: Currency::zero(),
                purchases: Currency::zero(),
                fees: Currency::zero(),
                closing: source
                    .units
                    .to_currency()
                    .context("opening cash is not an exact Decimal source")?,
                minimum_reserve: input.minimum_reserve,
                valuation,
            },
        })
    }
    pub fn account(&self) -> AccountId {
        self.receipt.cash_account
    }

    /// Declared execution order: all security sale receipts, net of their
    /// commission, then purchases, commission included. No future sale or
    /// endowment may fund a current payment.
    pub fn receive(&mut self, proceeds: f64) -> Result<()> {
        ensure!(valid_amount(proceeds), "invalid cash sale receipt");
        if proceeds == 0. {
            return Ok(());
        }
        // Cash is held in whole cents: rounded here, where it is received.
        let units = cents(proceeds)?;
        let cost = units
            .amount()
            .checked_div(self.receipt.valuation.cad_to_usd())
            .context("cash acquisition cost overflow")?;
        self.book
            .acquire(self.account(), units, Currency::new(cost))
            .map_err(anyhow::Error::msg)?;
        self.receipt.sale_proceeds = self.receipt.sale_proceeds + units;
        Ok(())
    }
    pub fn pay(
        &mut self,
        amount: f64,
        fee: bool,
        log: &mut EventLog,
        at: Timestamp,
        label: &str,
    ) -> Result<()> {
        ensure!(valid_amount(amount), "invalid opening cash payment");
        if amount == 0. {
            return Ok(());
        }
        let units = cents(amount)?;
        let proceeds = units
            .amount()
            .checked_div(self.receipt.valuation.cad_to_usd())
            .context("cash disposition proceeds overflow")?;
        let disposed = self
            .book
            .dispose(self.account(), units, Currency::new(proceeds))
            .map_err(anyhow::Error::msg)?;
        let event = disposed.tax_observation(label.into(), at.date());
        log.append(cashflow::codec::encode_accounted(
            &event,
            self.receipt.valuation,
            EventId::new(),
            at,
            at,
            actor(),
        ))?;
        if fee {
            self.receipt.fees = self.receipt.fees + units;
        } else {
            self.receipt.purchases = self.receipt.purchases + units;
        }
        Ok(())
    }
    pub fn finish(
        &mut self,
        log: &mut EventLog,
        at: Timestamp,
        accounts: &BTreeMap<AccountId, portfolio::Account>,
    ) -> Result<()> {
        ensure!(
            at.date() == self.opening_at,
            "broker cash opening epoch differs from execution"
        );
        self.receipt.closing = self
            .book
            .custody(self.account())
            .map_err(anyhow::Error::msg)?
            .units
            .to_currency()
            .context("closing cash cannot be represented by the funding receipt")?;
        self.receipt.validate().map_err(anyhow::Error::msg)?;
        log.append(build_account_event(
            &AccountEvent::OpeningCash {
                id: self.account(),
                amount: self.receipt.closing,
            },
            EventId::new(),
            at,
            actor(),
        ))?;
        log.append(self.receipt.encode(EventId::new(), at, actor()))?;
        let holdings = portfolio::project_holdings(log)?;
        validate_book(&self.book, accounts, &holdings)
    }
    pub fn commit(self, input: Funding<'_>) {
        *input.book = self.book;
    }
}
