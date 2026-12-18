//! Original acquisition evidence carried through interventions and path clones.
//! This is deliberately separate from the journal's known in-model acquisition
//! capacity: a broker position can already have absorbed a historical loss.
use domain::{id::AccountId, time::Date};
use events::EventLog;
use portfolio::acquisition_history::opening::BoundHistory;
use serde::{Serialize, Serializer};
use std::{collections::BTreeMap, sync::Arc};
pub mod declarations;
pub mod missing;

#[derive(Debug, Clone, Default)]
pub struct AcquisitionHistory(
    BTreeMap<AccountId, Arc<BoundHistory>>,
    Arc<Vec<declarations::NoAcquisitionDeclaration>>,
    /// The custody opening it is the history of, once a run installs it:
    /// derived from the opening, so neither compared nor serialized.
    Option<Arc<missing::Scope>>,
    /// Purchases by persons affiliated with a member but outside the
    /// household's accounts, as the household declares them.
    Arc<Vec<AffiliatePurchase>>,
);

/// A purchase an affiliate of `seller` made outside the household's
/// accounts, as the household declares it: it may replace the seller's loss
/// as a purchase in their own account does (IRC §1091; ITA s. 54, 251.1),
/// the loss then denied and its cost the affiliate's, outside the books.
/// Canada counts only the shares the affiliate still held at the end of the
/// period after the loss (ITA s. 54, "superficial loss": the substituted
/// property owned at the end of the period), which the declaration states.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct AffiliatePurchase {
    pub seller: domain::id::MemberId,
    pub symbol: domain::symbol::Symbol,
    pub on: Date,
    pub shares: rust_decimal::Decimal,
    /// Of `shares`, those the affiliate held at the end of the 30 days after
    /// the seller's loss: what may replace it in Canada.
    pub held_at_period_end: rust_decimal::Decimal,
    pub source_sha256: String,
}

impl PartialEq for AcquisitionHistory {
    fn eq(&self, other: &Self) -> bool {
        self.1 == other.1
            && self.3 == other.3
            && self.0.len() == other.0.len()
            && self
                .0
                .iter()
                .zip(&other.0)
                .all(|((a, x), (b, y))| a == b && (Arc::ptr_eq(x, y) || x == y))
    }
}

/// Screening evidence only. Same symbol and a nearby purchase do not establish
/// legal property equivalence, remaining capacity, or a US/Canadian tax result.
#[derive(Debug)]
pub struct PriorAcquisitionCandidate<'a> {
    pub sale_account: AccountId,
    pub sale_lot: domain::id::LotId,
    pub sold_at: Date,
    pub purchase_account: AccountId,
    pub purchase: &'a portfolio::acquisition_history::Purchase,
    pub unused_replacement_capacity: Option<rust_decimal::Decimal>,
}

impl Serialize for AcquisitionHistory {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if !self.3.is_empty() {
            return serde_json::json!({"reports":self.0,"declarations":self.1,
                "affiliate_purchases":self.3})
            .serialize(serializer);
        }
        if !self.1.is_empty() {
            return serde_json::json!({"reports":self.0,"declarations":self.1})
                .serialize(serializer);
        }
        self.0
            .iter()
            .map(|(account, history)| (account, history.as_ref()))
            .collect::<BTreeMap<_, _>>()
            .serialize(serializer)
    }
}

impl AcquisitionHistory {
    /// This history as the history of a custody opening on `checkpoint`.
    pub(crate) fn of_opening(mut self, custody: tax::custody::Custody, checkpoint: Date) -> Self {
        self.2 = Some(Arc::new(missing::Scope {
            custody,
            checkpoint,
        }));
        self
    }

    /// Declare an affiliate's purchase outside the household's accounts.
    pub fn declare_affiliate_purchase(
        &mut self,
        purchase: AffiliatePurchase,
    ) -> Result<(), &'static str> {
        if purchase.shares <= rust_decimal::Decimal::ZERO
            || purchase.held_at_period_end < rust_decimal::Decimal::ZERO
            || purchase.held_at_period_end > purchase.shares
            || purchase.symbol.as_str().trim().is_empty()
            || purchase.source_sha256.len() != 64
            || !purchase
                .source_sha256
                .bytes()
                .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
        {
            return Err(
                "an affiliate's purchase needs its shares, those held at the period's end, \
                 its security and source SHA256",
            );
        }
        if self.3.contains(&purchase) {
            return Err("duplicate affiliate purchase");
        }
        Arc::make_mut(&mut self.3).push(purchase);
        Ok(())
    }

    /// The affiliates' purchases the household declares.
    pub(crate) fn affiliate_purchases(&self) -> &[AffiliatePurchase] {
        &self.3
    }

    pub fn insert(&mut self, history: BoundHistory) -> Result<(), &'static str> {
        if !self.1.is_empty() {
            return Err("admit reports before household history declarations");
        }
        let account = history.opening().account;
        if self.0.contains_key(&account) {
            return Err("duplicate original acquisition history for account");
        }
        self.0.insert(account, Arc::new(history));
        Ok(())
    }

    pub fn accounts(&self) -> impl Iterator<Item = (AccountId, &BoundHistory)> {
        self.0.iter().map(|(id, h)| (*id, h.as_ref()))
    }

    pub(super) fn named_binding(
        &self,
        names: &tax::custody_identity::Names,
    ) -> Result<serde_json::Value, &'static str> {
        let accounts = self
            .accounts()
            .map(|(account, h)| {
                let o = h.opening();
                let positions = o
                    .positions
                    .iter()
                    .map(|p| {
                        Ok((
                            names.lot(account, p.lot_id)?,
                            p.position_row,
                            &p.purchase_trade_id,
                        ))
                    })
                    .collect::<Result<Vec<_>, &'static str>>()?;
                let unbound = o
                    .unbound_lots
                    .iter()
                    .map(|id| names.lot(account, *id))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok((
                    names.account(account)?,
                    serde_json::json!({
                        "opening_date":o.opening_date,"observed_through":o.observed_through,
                        "statement_sha256":o.statement_sha256,"positions_sha256":o.positions_sha256,
                        "positions":positions,"unbound_lots":unbound,"inventory":h.inventory(),
                        "coverage":h.coverage(),"reported_positions":h.reported_positions(),
                        "record_windows":h.record_windows(),
                    }),
                ))
            })
            .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
        if self.1.is_empty() && self.3.is_empty() {
            return Ok(serde_json::json!(accounts));
        }
        let declarations = self
            .1
            .iter()
            .map(|d| {
                Ok(serde_json::json!({"account":names.account(d.account)?,
                "properties":d.properties,"from":d.from,"through":d.through,
                "checkpoint":d.checkpoint,"source_sha256":d.source_sha256}))
            })
            .collect::<Result<Vec<_>, &'static str>>()?;
        if self.3.is_empty() {
            return Ok(serde_json::json!({"reports":accounts,"declarations":declarations}));
        }
        let affiliates = self
            .3
            .iter()
            .map(|p| {
                Ok(
                    serde_json::json!({"seller":names.member(p.seller)?,"symbol":p.symbol,
                "on":p.on,"shares":p.shares,"source_sha256":p.source_sha256}),
                )
            })
            .collect::<Result<Vec<_>, &'static str>>()?;
        Ok(
            serde_json::json!({"reports":accounts,"declarations":declarations,
            "affiliate_purchases":affiliates}),
        )
    }

    /// Validate retained original identities against the executed log, even for
    /// lots completely sold by the opening intervention. Decimal quantities are
    /// conserved; neither remaining balances nor adjusted holding dates replace
    /// the original execution facts. No historical tax adjustment is reapplied.
    pub(super) fn validate_executed(
        &self,
        log: &EventLog,
        start: Option<Date>,
    ) -> Result<(), String> {
        if !self.1.is_empty() {
            let accounts = events::project(log, &portfolio::AccountProjection, None)
                .map_err(|e| e.to_string())?;
            for declaration in self.1.iter() {
                if Some(declaration.checkpoint) != start
                    || !accounts.contains_key(&declaration.account)
                {
                    return Err(
                        "household history declaration checkpoint or account differs".into(),
                    );
                }
            }
        }
        if self.0.is_empty() {
            return Ok(());
        }
        let sources = events::project(log, &portfolio::OpeningLotSourcesProjection, None)
            .map_err(|e| e.to_string())?;
        let holdings = portfolio::project_holdings(log).map_err(|e| e.to_string())?;
        let mut sold = BTreeMap::new();
        for env in log.iter().filter(|e| e.variant == super::VARIANT) {
            let sale = super::OpeningSale::decode(env).map_err(|e| e.to_string())?;
            if sale.line.exact_quantity.is_none()
                || sold
                    .insert((sale.account, sale.line.lot_id), sale)
                    .is_some()
            {
                return Err("history requires one exact opening sale per lot".into());
            }
        }
        for (account, history) in self.accounts() {
            let opening = history.opening();
            if Some(opening.opening_date) != start {
                return Err("original acquisition history opening date differs".into());
            }
            for position in &opening.positions {
                let source = sources.get(&(account, position.lot_id));
                let original = &history.reported_positions()[position.position_row];
                if let Some(source) = source
                    && (source.positions_sha256 != opening.positions_sha256
                        || source.position_row != position.position_row
                        || source.originating_transaction_id != original.originating_transaction_id
                        || source.originating_order_id != original.originating_order_id)
                {
                    return Err("executed acquisition source differs from original history".into());
                }
                let live = holdings
                    .per_account
                    .get(&account)
                    .and_then(|h| h.lots.iter().find(|lot| lot.id == position.lot_id));
                if live.is_some() && source.is_none() {
                    return Err("remaining lot lacks original acquisition source identity".into());
                }
                if let Some(lot) = live
                    && (original.security.symbol.as_deref() != Some(lot.symbol.as_str())
                        || Some(original.purchased_at) != lot.purchased_at
                        || original.holding_period_start != lot.acquired_at)
                {
                    return Err(
                        "executed acquisition identity differs from original history".into(),
                    );
                }
                let remaining = live.map_or(rust_decimal::Decimal::ZERO, |l| l.quantity.amount());
                // A fully sold lot has no live source annotation. Its retained
                // exact sale and immutable admitted history carry the identity.
                let sale = sold.get(&(account, position.lot_id));
                if let Some(sale) = sale
                    && (original.security.symbol.as_deref() != Some(sale.line.tax.symbol.as_str())
                        || Some(original.purchased_at) != sale.line.tax.purchased_at
                        || original.holding_period_start != sale.line.tax.acquired_at)
                {
                    return Err("opening sale differs from original acquisition identity".into());
                }
                let disposed = sale.map_or(rust_decimal::Decimal::ZERO, |s| {
                    s.line.exact_quantity.unwrap().amount()
                });
                if remaining.checked_add(disposed) != Some(original.remaining_quantity) {
                    return Err(
                        "executed shares plus opening sales differ from original history".into(),
                    );
                }
            }
        }
        Ok(())
    }
}
