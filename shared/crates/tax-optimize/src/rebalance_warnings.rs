//! User-facing findings, separate from admission and execution gates.
//! All quantitative findings reuse native projections/reviews. Missing checks
//! are explicit; an empty list never constitutes authorization.
use crate::composition::{Coverage, Projection, TargetBasis};
use crate::composition_optimizer::CompanyReview;
use domain::time::Date;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Severity {
    Information,
    Caution,
    Blocker,
}

macro_rules! codes {
    ($($code:ident => ($level:ident, $message:literal, $action:literal)),+ $(,)?) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
        #[serde(rename_all = "snake_case")]
        pub enum WarningCode { $($code),+ }
        impl WarningCode {
            fn describe(self) -> (Severity, &'static str, &'static str) {
                match self { $(Self::$code => (Severity::$level, $message, $action)),+ }
            }
        }
        pub fn catalog() -> Vec<Warning> { vec![$(Warning::new(WarningCode::$code, "catalog")),+] }
    }
}

codes! {
    DataSelectionMissing => (Blocker, "Composition data has not been explicitly selected.", "Select a registered source and pinned bundle."),
    SourceInvalid => (Blocker, "A source or its evidence failed validation.", "Repair the source or receipt; regenerate the review."),
    SourceMissing => (Blocker, "Exposure has no usable source.", "Supply a dated source for the affected instruments."),
    SourceAge => (Information, "Holdings describe a dated snapshot.", "Consider the holdings age, not just download time."),
    SourceDateMissing => (Caution, "A holdings or refresh date is unavailable.", "Obtain the missing source date."),
    FutureSourceDate => (Blocker, "A source date is after the evaluation date.", "Correct the source or evaluation date."),
    HoldingsStale => (Blocker, "Holdings exceed the selected age limit.", "Refresh holdings or explicitly revise the policy."),
    RefreshStale => (Blocker, "The source check exceeds its selected age limit.", "Check the registered source again."),
    FreshnessPolicyMissing => (Caution, "No freshness threshold was supplied.", "Select an explicit source-age policy."),
    SourceDatesDiffer => (Caution, "Fund snapshots describe different dates.", "Align dates or disclose and assess the mismatch."),
    RefreshFailed => (Caution, "The latest source refresh failed.", "Inspect the failure and the age of retained data."),
    SourceUnchanged => (Information, "A fresh retrieval contains unchanged holdings.", "Do not reset the underlying holdings date."),
    SourceChangePending => (Blocker, "A material source change awaits review.", "Review the changed composition before accepting it."),
    IdentityEstimated => (Caution, "Some security matches are estimates.", "Inspect the assumptions and their exposure impact."),
    IdentityUnresolved => (Caution, "Published stock exposure has unresolved identity.", "Resolve identities or apply an explicit bounded policy."),
    IssuerRelationshipUnverified => (Caution, "Security comparison groups do not verify issuer relationships.", "Review share classes, ADRs and issuer mappings."),
    IdentityConflict => (Blocker, "Identity evidence conflicts.", "Resolve the conflict without overwriting source identifiers."),
    CorporateActionUnresolved => (Caution, "A corporate action may invalidate a security mapping.", "Obtain dated security and issuer evidence."),
    IdentityEvidenceExpired => (Blocker, "Identity evidence is expired for this review.", "Refresh the dated identity evidence."),
    CrossDateIdentityAssumption => (Caution, "An identity mapping is assumed to apply across dates.", "Confirm historical applicability or retain the uncertainty."),
    MissingWeights => (Blocker, "Some stock rows have no weight.", "Obtain weights; an unknown-stock budget cannot bound absent amounts."),
    ZeroWeightRows => (Caution, "Some reported stock rows have zero displayed weight.", "Check market values and display precision; zero may be rounding."),
    NonstockExposureUnquantified => (Caution, "Reported non-stock rows are not fully modeled economic exposure.", "Review cash, financing and derivatives, including zero-weight rows."),
    FundNormalized => (Caution, "A fund is compared on its published, weighted stocks alone under the selected limit.", "Review the ignored share (reserves, derivatives, weightless stock rows); its exposure is assumed to follow the fund's stocks."),
    UnsourcedAccepted => (Caution, "A holding without a usable source is counted wholly as unidentified stock, as explicitly accepted.", "Obtain a source for it, or keep its size within the unidentified-stock budget."),
    OutsideStockBasis => (Caution, "Part of the fund lies outside the published stock basis.", "Do not classify the residual as cash or missing stocks without evidence."),
    LegacyCoverage => (Blocker, "Legacy coverage lacks the required source facts.", "Reimport explicit coverage evidence."),
    StockOnlyTarget => (Information, "The target is normalized to its published stock basket.", "Check whether stock-only or full economic tracking is intended."),
    StockOnlyScenario => (Caution, "The scenario treats fund balances as normalized physical stocks.", "Assess omitted cash, derivatives and financing separately."),
    ValuationBasisMismatch => (Caution, "Provider values and accounting NAV may use different prices or FX.", "Reconcile valuation bases before interpreting residuals."),
    UnsupportedExposure => (Blocker, "An exposure type or leverage assumption is unsupported.", "Supply a supported economic model or exclude the instrument explicitly."),
    RoundingAdjustment => (Information, "Finite-decimal arithmetic required a small allocation adjustment.", "Inspect the recorded adjustment if material."),
    UncertaintyBudget => (Information, "The result uses an explicit unidentified-stock budget.", "Review the budget and its before/after exposure bounds."),
    ImprovementUncertified => (Caution, "Improvement is not certified across the modeled uncertainty range.", "Review the range rather than relying only on the point estimate."),
    ErrorBoundIncomplete => (Caution, "The reported range is conditional and is not a total accuracy bound.", "Review excluded risks; this is not a statistical confidence interval."),
    AssumedErrorStress => (Caution, "An error budget is an assumed stress, not measured error.", "Keep stress assumptions distinct from evidence-backed bounds."),
    ScopeIncomplete => (Caution, "The declared account or asset scope may omit relevant exposures.", "Confirm accounts, sleeves, external holdings and currencies."),
    PortfolioValuationStale => (Blocker, "Portfolio balances or buy quotes are stale or undated.", "Supply current reconciled valuations and quote dates."),
    TaxBasisProvisional => (Caution, "Tax basis or holding-period facts are provisional.", "Reconcile lot basis, holding periods and tax jurisdictions."),
    MinimumTurnoverObjective => (Caution, "Trades minimize dollar turnover; tax costs do not drive selection in this mode.", "Select the tax-aware objective when taxes should affect the trade choice."),
    TaxesOmitted => (Caution, "This calculation omits tax costs.", "Use the tax-aware mode before assessing taxable trades."),
    CostsOmitted => (Caution, "Trading costs are omitted or assumed zero.", "Assess commissions, spreads and market impact."),
    HouseholdTaxScopeUnverified => (Caution, "Household wash-sale, superficial-loss or tax-credit scope is unverified.", "Review the relevant accounts and tax assumptions privately."),
    PolicyUnselected => (Blocker, "A required matching or uncertainty policy is unselected.", "Select the mandate explicitly."),
    InfeasibleMandate => (Blocker, "No feasible plan satisfies the selected constraints.", "Review the conflicting constraints; do not silently relax them."),
    ResidualDrift => (Caution, "The proposed trades retain company-weight drift.", "Review remaining drift against the selected tolerance."),
    BandViolation => (Blocker, "Emitted trades breach the selected company band.", "Regenerate or revise the proposal."),
    SolverDisagreement => (Caution, "Independent solvers disagree on the result.", "Inspect objective differences and feasibility checks."),
    FractionalShares => (Caution, "The proposal may require fractional shares or specific-lot matching.", "Check broker support and final rounded trades."),
    LotMatchingAmbiguous => (Blocker, "A selected tax lot cannot be matched unambiguously.", "Reconcile broker lot identifiers before order export."),
    SettlementUnverified => (Caution, "Available settled cash and FX settlement are unverified.", "Reconcile cash availability before submitting buys."),
    ReviewStale => (Blocker, "A retained review no longer matches its inputs, software or trades.", "Regenerate the review."),
    AnalysisOnly => (Blocker, "This is a conditional analysis, not an executable recommendation.", "Generate a verified plan from reviewed deployment inputs."),
    RecommendationUnverified => (Information, "Composition review alone does not authorize a recommendation or orders.", "Complete the existing account, tax and execution checks."),
    ExternalPlanningFinding => (Caution, "Another planner check reported a finding.", "Review the attached original message."),
    ExistingGateBlocked => (Blocker, "An existing validation gate rejected this result.", "Resolve the attached blocker; warnings do not override it."),
    AssessmentIncomplete => (Caution, "Some warning domains were not assessed by this report.", "Do not interpret absent findings as passed checks.")
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Warning {
    pub code: WarningCode,
    pub(crate) severity: Severity,
    /// actual, target, before/actual, after/actual, fund:SYMBOL, proposal, etc.
    pub scope: String,
    pub message: String,
    pub next_action: String,
    /// Named facts, preserving decimal strings and dates; no probability implied.
    pub evidence: BTreeMap<String, String>,
}
impl Warning {
    fn new(code: WarningCode, scope: &str) -> Self {
        let (severity, message, action) = code.describe();
        Self {
            code,
            severity,
            scope: scope.into(),
            message: message.into(),
            next_action: action.into(),
            evidence: BTreeMap::new(),
        }
    }
    fn fact(mut self, key: &str, value: impl ToString) -> Self {
        self.evidence.insert(key.into(), value.to_string());
        self
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct SourceFacts {
    pub(crate) symbol: String,
    pub(crate) as_of: Option<Date>,
    pub(crate) checked_on: Option<Date>,
    pub(crate) max_holdings_age_days: Option<u32>,
    pub(crate) max_checked_age_days: Option<u32>,
    pub(crate) source_id: String,
    #[serde(default)]
    pub(crate) zero_weight_rows: u64,
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Finding {
    pub(crate) code: WarningCode,
    pub(crate) scope: String,
    #[serde(default)]
    pub(crate) evidence: BTreeMap<String, String>,
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WarningRequest {
    pub(crate) evaluated_on: Date,
    pub(crate) projection: Option<Projection>,
    pub(crate) review: Option<CompanyReview>,
    #[serde(default)]
    pub(crate) sources: Vec<SourceFacts>,
    #[serde(default)]
    pub(crate) findings: Vec<Finding>,
    pub(crate) identity_basis: Option<String>,
    #[serde(default)]
    pub(crate) analysis_only: bool,
    #[serde(default)]
    pub(crate) assumptions: Vec<String>,
}
#[derive(Debug, Serialize)]
pub struct WarningReport {
    pub(crate) schema_version: u32,
    pub warnings: Vec<Warning>,
    pub unassessed_domains: Vec<&'static str>,
    pub execution_authority: bool,
}

fn stamp(day: Date) -> String {
    format!("{:04}-{:02}-{:02}", day.year(), day.month(), day.day())
}

fn coverage(out: &mut Vec<Warning>, scope: &str, c: &Coverage) {
    for (code, amount) in [
        (
            WarningCode::IdentityUnresolved,
            c.unidentified_published_stock_usd.amount(),
        ),
        (WarningCode::SourceMissing, c.missing_source_usd.amount()),
        (
            WarningCode::OutsideStockBasis,
            c.outside_published_stock_basis_usd.amount(),
        ),
        (
            WarningCode::LegacyCoverage,
            c.legacy_unclassified_usd.amount(),
        ),
        (
            WarningCode::RoundingAdjustment,
            c.arithmetic_rounding_adjustment_usd.amount(),
        ),
    ] {
        if amount != Decimal::ZERO {
            out.push(Warning::new(code, scope).fact("amount_usd", amount));
        }
    }
    for (symbol, fund) in &c.normalized_funds {
        out.push(
            Warning::new(WarningCode::FundNormalized, scope)
                .fact("fund", symbol.as_str())
                .fact("published_stock_weight", fund.published_stock_weight)
                .fact("ignored_weight", fund.ignored_weight)
                .fact("ignored_usd", fund.ignored_usd.amount())
                .fact("nonstock_rows", fund.nonstock_rows)
                .fact("unweighted_stock_rows", fund.unweighted_stock_rows),
        );
    }
    for (code, symbols) in [
        (WarningCode::UnsourcedAccepted, &c.unsourced_symbols),
        (WarningCode::MissingWeights, &c.unweighted_stock_symbols),
        (
            WarningCode::IdentityEstimated,
            &c.estimated_identity_symbols,
        ),
        (
            WarningCode::NonstockExposureUnquantified,
            &c.reported_nonstock_symbols,
        ),
        (WarningCode::LegacyCoverage, &c.legacy_unverified_symbols),
    ] {
        if !symbols.is_empty() {
            out.push(
                Warning::new(code, scope).fact(
                    "symbols",
                    symbols
                        .iter()
                        .map(|s| s.as_str().to_owned())
                        .collect::<Vec<_>>()
                        .join(","),
                ),
            );
        }
    }
}
fn projection(out: &mut Vec<Warning>, prefix: &str, p: &Projection) {
    coverage(out, &format!("{prefix}actual"), &p.actual_coverage);
    coverage(out, &format!("{prefix}target"), &p.target_coverage);
    if p.target_basis != TargetBasis::PublishedFund {
        out.push(
            Warning::new(WarningCode::StockOnlyTarget, "target")
                .fact("fund", p.target_fund.as_str()),
        );
    }
}

pub fn assess(
    input: WarningRequest,
) -> Result<WarningReport, crate::composition::CompositionError> {
    use WarningCode::*;
    if input.sources.len() > 10_000
        || input.findings.len() > 10_000
        || input.assumptions.len() > 100
    {
        return Err(crate::composition::CompositionError(
            "Oversized warning request".into(),
        ));
    }
    let mut out = Vec::new();
    let mut dates = BTreeSet::new();
    for s in &input.sources {
        let scope = format!("fund:{}", s.symbol);
        let base = |code| Warning::new(code, &scope).fact("source_id", &s.source_id);
        if s.zero_weight_rows > 0 {
            out.push(base(ZeroWeightRows).fact("rows", s.zero_weight_rows));
        }
        match s.as_of {
            Some(day) => {
                dates.insert(day);
                let age = day.days_until(&input.evaluated_on);
                out.push(
                    base(SourceAge)
                        .fact("as_of", stamp(day))
                        .fact("age_days", age),
                );
                if age < 0 {
                    out.push(base(FutureSourceDate).fact("as_of", stamp(day)));
                }
                if let Some(limit) = s.max_holdings_age_days {
                    if age > i64::from(limit) {
                        out.push(
                            base(HoldingsStale)
                                .fact("age_days", age)
                                .fact("limit_days", limit),
                        );
                    }
                } else {
                    out.push(base(FreshnessPolicyMissing));
                }
            }
            None => out.push(base(SourceDateMissing).fact("field", "holdings_as_of")),
        }
        match s.checked_on {
            Some(day) => {
                let age = day.days_until(&input.evaluated_on);
                if age < 0 {
                    out.push(base(FutureSourceDate).fact("checked_on", stamp(day)));
                }
                if let Some(limit) = s.max_checked_age_days {
                    if age > i64::from(limit) {
                        out.push(
                            base(RefreshStale)
                                .fact("age_days", age)
                                .fact("limit_days", limit),
                        );
                    }
                } else {
                    out.push(base(FreshnessPolicyMissing));
                }
            }
            None => out.push(base(SourceDateMissing).fact("field", "checked_on")),
        }
    }
    if dates.len() > 1 {
        out.push(
            Warning::new(SourceDatesDiffer, "portfolio").fact(
                "dates",
                dates
                    .iter()
                    .map(|d| stamp(*d))
                    .collect::<Vec<_>>()
                    .join(","),
            ),
        );
    }
    if let Some(p) = &input.projection {
        projection(&mut out, "", p);
    }
    if let Some(r) = &input.review {
        projection(&mut out, "before/", &r.before);
        projection(&mut out, "after/", &r.after);
        if !r.within_band {
            out.push(
                Warning::new(BandViolation, "proposal").fact("violations", r.violations.join(",")),
            );
        }
        let residual = r
            .fixed_target_drift_usd
            .values()
            .map(|v| v.abs())
            .max()
            .unwrap_or_default();
        if residual > Decimal::ZERO {
            out.push(
                Warning::new(ResidualDrift, "proposal")
                    .fact("max_absolute_drift_usd", residual)
                    .fact("band_usd", r.band_usd),
            );
        }
        if let Some(u) = &r.uncertainty {
            out.push(
                Warning::new(UncertaintyBudget, "proposal")
                    .fact("maximum_usd", u.maximum_usd)
                    .fact("actual_before_usd", u.actual_before_usd)
                    .fact("actual_after_usd", u.actual_after_usd)
                    .fact("target_usd", u.target_usd)
                    .fact("after_max_drift_lower_usd", u.after_max_drift_bounds_usd[0])
                    .fact("after_max_drift_upper_usd", u.after_max_drift_bounds_usd[1]),
            );
            out.push(Warning::new(ErrorBoundIncomplete, "proposal"));
            if !u.strict_improvement_certified {
                out.push(Warning::new(ImprovementUncertified, "proposal"));
            }
        }
    }
    if input
        .identity_basis
        .as_deref()
        .is_some_and(|basis| basis != "security_master_v1")
    {
        out.push(Warning::new(IssuerRelationshipUnverified, "portfolio"));
    }
    if input.analysis_only {
        out.push(Warning::new(AnalysisOnly, "proposal"));
        out.push(Warning::new(StockOnlyScenario, "portfolio"));
        out.push(
            Warning::new(ErrorBoundIncomplete, "proposal")
                .fact("assumptions", input.assumptions.join("\n")),
        );
    }
    for f in input.findings {
        let mut w = Warning::new(f.code, &f.scope);
        w.evidence = f.evidence;
        out.push(w);
    }
    // These are outside the native composition assessor's remit, even if an
    // external adapter supplies findings. No input can claim they passed here.
    let mut unassessed = vec![
        "household_scope",
        "tax_completeness",
        "execution_and_settlement",
        "total_error_bound",
    ];
    if input.sources.is_empty() {
        unassessed.push("source_freshness");
    }
    if input.identity_basis.is_none() {
        unassessed.push("identity_evidence");
    }
    if input.review.is_none() && input.projection.is_none() {
        unassessed.push("exposure_coverage");
    }
    unassessed.sort();
    out.push(Warning::new(AssessmentIncomplete, "report").fact("domains", unassessed.join(",")));
    out.push(Warning::new(RecommendationUnverified, "proposal"));
    // Stable ordering and exact deduplication; different scope/evidence survives.
    out.sort_by(|a, b| {
        a.code
            .cmp(&b.code)
            .then(a.scope.cmp(&b.scope))
            .then(a.evidence.cmp(&b.evidence))
    });
    out.dedup();
    Ok(WarningReport {
        schema_version: 1,
        warnings: out,
        unassessed_domains: unassessed,
        execution_authority: false,
    })
}
