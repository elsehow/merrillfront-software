//! Prepare immutable opening arms once, before admission or world generation.
//! The source caller supplies evidenced books; no tax costs are inferred here.
use super::*;
use sim::opening_sales::{PairedOpening, PooledOpening};

pub(crate) struct CustodySource {
    pub opening: PooledOpening,
    pub canadian_loss_policy:
        Option<std::sync::Arc<dyn sim::portfolio_state::CanadianLossPolicy + Send + Sync>>,
    pub minimum_cash_usd: Currency<USD>,
    pub names: Option<tax::custody_identity::Names>,
}

impl CustodySource {
    /// Today's purchase need not be a future-policy purchase. Reuse an
    /// admitted live custody binding when that instrument is already held;
    /// otherwise require the explicit continuation binding. Neither path
    /// derives identical-property identity or unit scale from a ticker.
    fn opening_property(
        &self,
        account: AccountId,
        symbol: &Symbol,
    ) -> Result<sim::portfolio_state::purchases::PurchaseProperty> {
        use sim::portfolio_state::purchases::PurchaseProperty;
        let mut property = self
            .opening
            .purchase_properties
            .get(&account)
            .and_then(|p| p.get(symbol))
            .cloned();
        for (lot, held_symbol, units) in self
            .opening
            .book
            .account_positions(account)
            .map_err(anyhow::Error::msg)?
        {
            if held_symbol != symbol || units <= Decimal::ZERO {
                continue;
            }
            let (identity, scale) = self
                .opening
                .book
                .property_units(account, lot)
                .map_err(anyhow::Error::msg)?;
            let held = PurchaseProperty {
                property: identity.to_owned(),
                shares_per_native_unit: scale,
            };
            ensure!(
                property.as_ref().is_none_or(|p| p == &held),
                "opening purchase has conflicting admitted property/unit bindings"
            );
            property = Some(held);
        }
        property.context("opening buy lacks an admitted custody or continuation property")
    }

    pub fn validate_policy(&self) -> Result<()> {
        ensure!(
            self.canadian_loss_policy.as_ref().map(|p| p.identity())
                == self.opening.canadian_loss_policy.as_deref(),
            "source Canadian finalization authority differs from opening identity"
        );
        Ok(())
    }
}

pub(crate) struct PreparedArm {
    pub log: EventLog,
    pub custody: Option<PairedOpening>,
    pub original_acquisition_review: Option<serde_json::Value>,
}

pub(crate) struct PreparedBatch {
    arms: BTreeMap<String, PreparedArm>,
}

impl PreparedBatch {
    pub fn new(
        request: &Request,
        log: &EventLog,
        account: AccountId,
        source: Option<&CustodySource>,
    ) -> Result<Self> {
        Self::new_with_adopted_check(request, log, account, source, |_, _| Ok(()))
    }

    /// The adopted log is already marked to the shared quote snapshot. Check
    /// it before evaluating candidates, without duplicating the marking path.
    pub fn new_with_adopted_check(
        request: &Request,
        log: &EventLog,
        account: AccountId,
        source: Option<&CustodySource>,
        check: impl FnOnce(&EventLog, Option<&PooledOpening>) -> Result<()>,
    ) -> Result<Self> {
        if let Some(source) = source {
            source.validate_policy()?;
        }
        let hold = Candidate {
            id: "hold".into(),
            sales: vec![],
            buys: vec![],
            fees_usd: 0.,
            cash_topup_usd: 0.,
        };
        let execute = |candidate: &Candidate| -> Result<(EventLog, Option<PooledOpening>, Option<serde_json::Value>)> {
            let Some(source) = source else {
                return Ok((request.apply(log, account, candidate)?, None, None));
            };
            ensure!(
                source.opening.valuation == request.valuation()?,
                "source custody valuation differs from opening quote snapshot"
            );
            ensure!(
                source.minimum_cash_usd.amount() >= Decimal::ZERO,
                "negative opening cash minimum"
            );
            let mut opening = source.opening.clone();
            let properties = candidate
                .buys
                .iter()
                .map(|buy| {
                    let symbol = Symbol::new(&buy.symbol);
                    let property = source.opening_property(account, &symbol)?;
                    Ok((symbol, property))
                })
                .collect::<Result<BTreeMap<_, _>>>()?;
            let bindings = portfolio::broker_cash::openings(log).map_err(anyhow::Error::msg)?;
            let binding = bindings
                .iter()
                .find(|s| s.investment_account == account)
                .context("native opening comparison requires its sourced broker cash account")?;
            let cash = opening
                .usd_cash
                .as_mut()
                .context("native opening comparison requires currency cost custody")?;
            let executed = request.apply_accounted_with_funds(
                log,
                account,
                candidate,
                Some(&mut opening.book),
                &properties,
                Some(cash::Funding {
                    account: binding.cash_account,
                    book: cash,
                    minimum_reserve: if candidate.id == "hold" {
                        Currency::zero()
                    } else {
                        source.minimum_cash_usd
                    },
                }),
                Some(&opening.fund_history),
            )?;
            // Use the same admission as actual scoring, including future buys,
            // nominal currency custody and the bound continuation reserve.
            let state = sim::opening_sales::initial_state(
                &executed,
                Some(date(request.as_of)),
                Some(opening.clone()),
            )?;
            let candidates = state.prior_acquisition_candidates();
            let affected_sales = candidates.iter().map(|c| (c.sale_account,c.sale_lot,c.sold_at))
                .collect::<std::collections::BTreeSet<_>>().len();
            let review = serde_json::json!({
                "schema_version":1,"scope":"same_symbol_calendar_screening_only",
                "original_history_installed":state.original_acquisition_history().is_some(),
                "reported_accounts":opening.acquisition_history.accounts().count(),
                "observed_prior_purchase_candidates":candidates.len(),
                "loss_sales_with_observed_prior_candidates":affected_sales,
                "replacement_capacity_established":false,"household_history_complete":false,
                "tax_eligibility_evaluated":false,
            });
            Ok((executed, Some(opening), Some(review)))
        };
        let (baseline, adopted, adopted_review) = execute(&hold)?;
        // The adopted reference is a marked source snapshot, not a proposed
        // execution. Its zero funding receipt must not turn that snapshot
        // into an opening trade history. The trade minimum is not a condition
        // of observing the no-trade baseline.
        let baseline = if let Some(source) = source {
            let adopted = adopted.as_ref().expect("native hold custody");
            ensure!(
                adopted.book == source.opening.book
                    && adopted.usd_cash == source.opening.usd_cash
                    && adopted.cad_cash == source.opening.cad_cash,
                "holding changed source tax custody"
            );
            let mut clean = EventLog::in_memory();
            for env in baseline.iter() {
                if env.variant.starts_with("OpeningExecution::") {
                    let receipt = sim::opening_sales::cash::FundingReceipt::decode(env)
                        .context("holding unexpectedly executed a trade")?;
                    ensure!(
                        receipt.sale_proceeds == Currency::zero()
                            && receipt.purchases == Currency::zero()
                            && receipt.fees == Currency::zero()
                            && receipt.closing == receipt.opening,
                        "holding unexpectedly moved broker cash"
                    );
                } else {
                    clean.append(env.clone())?;
                }
            }
            clean
        } else {
            baseline
        };
        check(&baseline, adopted.as_ref())?;
        let mut arms = BTreeMap::new();
        let bind_pair =
            |a: &PooledOpening, e: PooledOpening, log: &EventLog| -> Result<PairedOpening> {
                let pair = PairedOpening::new(a.clone(), e).map_err(anyhow::Error::msg)?;
                let Some(names) = source.and_then(|s| s.names.as_ref()) else {
                    return Ok(pair);
                };
                let mut executed_names = names.clone();
                for (index, env) in log
                    .iter()
                    .filter(|env| env.variant == "OpeningExecution::Purchase")
                    .enumerate()
                {
                    let purchase = sim::opening_sales::OpeningPurchase::decode(env)?;
                    ensure!(
                        executed_names
                            .lots
                            .insert(
                                (purchase.account, purchase.lot_id),
                                format!("opening_buy/{index}")
                            )
                            .is_none(),
                        "opening purchase reused a source lot identity"
                    );
                }
                pair.with_names(names, &executed_names)
                    .map_err(anyhow::Error::msg)
            };
        let baseline_custody = adopted
            .as_ref()
            .map(|a| bind_pair(a, a.clone(), &baseline))
            .transpose()?;
        arms.insert(
            "hold".into(),
            PreparedArm {
                log: baseline,
                custody: baseline_custody,
                original_acquisition_review: adopted_review,
            },
        );
        for candidate in &request.candidates {
            ensure!(
                candidate.id != "hold" && !arms.contains_key(&candidate.id),
                "duplicate opening arm"
            );
            let (log, executed, original_acquisition_review) = execute(candidate)?;
            let custody = match (&adopted, executed) {
                (Some(a), Some(e)) => Some(bind_pair(a, e, &log)?),
                (None, None) => None,
                _ => unreachable!("one source mode for the entire comparison"),
            };
            arms.insert(
                candidate.id.clone(),
                PreparedArm {
                    log,
                    custody,
                    original_acquisition_review,
                },
            );
        }
        Ok(Self { arms })
    }

    pub fn arm(&self, id: &str) -> Result<&PreparedArm> {
        self.arms.get(id).context("unknown prepared opening arm")
    }
}
