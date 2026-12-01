//! One recommendation boundary. Economic comparisons come from goal-rank;
//! proposal-worker objective values are deliberately not accepted as evidence.
use crate::score::opening_trades::Request;
use anyhow::{Context, Result, ensure};
use domain::{asset_class::AssetClass, symbol::Symbol};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
};

#[derive(clap::Args)]
pub struct Args {
    #[arg(long)]
    input: PathBuf,
    /// Check the exact executable basket before spending time on simulations.
    #[arg(long)]
    validate_only: bool,
    /// Validate each exact joint basket against its own allocation mandate.
    #[arg(long, requires = "validate_only")]
    joint_inputs: bool,
    /// Exploratory native value only; cannot authorize publication.
    #[arg(long, conflicts_with = "validate_only")]
    screen: bool,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Mandate {
    cash_minimum_usd: f64,
    bond_floor_usd: f64,
    /// Exposure weights are broker instrument facts, not return assumptions.
    symbol_exposures: BTreeMap<String, BTreeMap<String, f64>>,
    allocation_anchor: BTreeMap<String, f64>,
    allocation_tolerances: BTreeMap<String, BTreeMap<String, f64>>,
    restricted_loss_lots: BTreeSet<usize>,
    blocked_buy_symbols: BTreeSet<String>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    schema_version: u32,
    /// Exact bytes scored by finplan, including source identity and selected lots.
    request_json: String,
    mandate: Mandate,
    proposals: Value,
    #[serde(default)]
    cases: Vec<Value>,
    #[serde(default)]
    holdout: Vec<Value>,
    #[serde(default)]
    holdout_request_json: Option<String>,
    #[serde(default)]
    cash_values: Value,
}

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}
fn nonnegative(v: f64) -> bool {
    v.is_finite() && v >= 0.0
}

fn feasibility(
    r: &Request,
    m: &Mandate,
    c: &crate::score::opening_trades::Candidate,
    tolerances: &BTreeMap<String, f64>,
) -> Result<Value> {
    let fractions = r.fractions(c)?;
    let mut allocation = BTreeMap::<String, f64>::new();
    let mut add = |symbol: &str, value: f64| -> Result<()> {
        let weights = m
            .symbol_exposures
            .get(symbol)
            .context("missing security exposure")?;
        for (class, weight) in weights {
            *allocation.entry(class.clone()).or_default() += value * weight;
        }
        Ok(())
    };
    let mut cash = r.cash_usd - c.fees_usd;
    for (i, lot) in r.lots.iter().enumerate() {
        ensure!(
            lot.value_usd.is_finite()
                && lot.value_usd > 0.0
                && nonnegative(lot.basis_usd)
                && nonnegative(lot.basis_cad)
                && lot.acquired <= r.as_of,
            "invalid snapshot lot"
        );
        let sold = lot.value_usd * fractions.get(&i).copied().unwrap_or(0.0);
        cash += sold;
        add(&lot.symbol, lot.value_usd - sold)?;
    }
    for b in &c.buys {
        cash -= b.value_usd;
        add(&b.symbol, b.value_usd)?;
    }

    ensure!(
        tolerances.values().all(|v| nonnegative(*v)),
        "invalid allocation tolerances"
    );
    let bonds = allocation.get("Bonds").copied().unwrap_or(0.0);
    let mut violations = Vec::new();
    if cash + 0.005 < m.cash_minimum_usd {
        violations.push("cash minimum".to_owned());
    }
    if bonds + 0.005 < m.bond_floor_usd {
        violations.push("bond floor".to_owned());
    }
    for (class, anchor) in &m.allocation_anchor {
        if (allocation.get(class).copied().unwrap_or(0.0) - anchor).abs()
            > tolerances.get(class).copied().unwrap_or(0.0) + 0.02
        {
            violations.push(format!("allocation mandate for {class}"));
        }
    }
    let turnover = fractions
        .iter()
        .map(|(i, f)| r.lots[*i].value_usd * f)
        .sum::<f64>()
        + c.buys.iter().map(|b| b.value_usd).sum::<f64>();
    Ok(
        json!({"feasible":violations.is_empty(),"violations":violations,
        "cash_usd":cash,"bonds_usd":bonds,"bond_shortfall_usd":(m.bond_floor_usd-bonds).max(0.0),
        "allocation":allocation,"turnover_usd":turnover,"fees_usd":c.fees_usd}),
    )
}

fn validate_request(r: &Request, m: &Mandate) -> Result<BTreeMap<String, Value>> {
    ensure!(
        r.schema_version == 2
            && r.source_revision.len() == 64
            && r.source_revision.bytes().all(|b| b.is_ascii_hexdigit()),
        "invalid trade snapshot identity"
    );
    ensure!(
        nonnegative(r.cash_usd) && r.cad_per_usd.is_finite() && r.cad_per_usd > 0.0,
        "invalid snapshot cash/FX"
    );
    ensure!(
        m.restricted_loss_lots.iter().all(|i| *i < r.lots.len()),
        "invalid restricted lot index"
    );
    ensure!(
        nonnegative(m.cash_minimum_usd) && nonnegative(m.bond_floor_usd),
        "invalid reserve mandate"
    );
    ensure!(
        !m.allocation_anchor.is_empty() && m.allocation_anchor.values().all(|v| nonnegative(*v)),
        "invalid allocation mandate"
    );
    for (symbol, weights) in &m.symbol_exposures {
        ensure!(
            !weights.is_empty()
                && weights.values().all(|w| nonnegative(*w))
                && (weights.values().sum::<f64>() - 1.0).abs() < 1e-8,
            "invalid exposure weights for {symbol}"
        );
        ensure!(
            weights.keys().all(|k| m.allocation_anchor.contains_key(k)),
            "exposure outside allocation mandate: {symbol}"
        );
        let bond = AssetClass::classify_symbol(&Symbol::new(symbol)) == AssetClass::Bond;
        ensure!(
            (weights.get("Bonds").copied().unwrap_or(0.0) - f64::from(bond)).abs() < 1e-8,
            "broker exposure disagrees with native bond classification: {symbol}"
        );
    }
    let mut ids = BTreeSet::new();
    let mut checked = BTreeMap::new();
    for c in &r.candidates {
        ensure!(
            !c.id.is_empty()
                && c.id != "hold"
                && c.id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                && ids.insert(c.id.clone()),
            "invalid or duplicate executable candidate"
        );
        ensure!(
            c.cash_topup_usd == 0.0,
            "valuation cash cannot enter an executable recommendation"
        );
        r.fractions(c)?;
        let loss_symbols: BTreeSet<_> = c
            .sales
            .iter()
            .filter_map(|sale| {
                let lot = &r.lots[sale.lot];
                (lot.value_usd < lot.basis_usd).then_some(lot.symbol.as_str())
            })
            .collect();
        ensure!(
            !c.sales
                .iter()
                .any(|s| m.restricted_loss_lots.contains(&s.lot)),
            "{} sells a restricted loss lot",
            c.id
        );
        ensure!(
            !c.buys
                .iter()
                .any(|b| m.blocked_buy_symbols.contains(&b.symbol)
                    || loss_symbols.contains(b.symbol.as_str())),
            "{} buys a restricted security or repurchases a loss sale",
            c.id
        );
        let tolerances = m
            .allocation_tolerances
            .get(&c.id)
            .context("missing candidate allocation tolerances")?;
        let facts = feasibility(r, m, c, tolerances)?;
        ensure!(
            facts["feasible"] == true,
            "{} breaches {}",
            c.id,
            facts["violations"]
        );
        checked.insert(c.id.clone(), facts);
    }
    Ok(checked)
}

fn validate(e: &Evidence) -> Result<Request> {
    ensure!(e.schema_version == 1, "unsupported trade-decision schema");
    let r: Request = serde_json::from_str(&e.request_json)?;
    let checked = validate_request(&r, &e.mandate)?;
    let ids: BTreeSet<_> = checked.keys().cloned().collect();
    let m = &e.mandate;
    ensure!(ids.contains("reference"), "missing tax-aware challenger");
    ensure!(
        ids.contains("baseline")
            && e.proposals["baseline_id"] == "baseline"
            && e.proposals["baseline_kind"] == "minimum_turnover",
        "missing feasible rebalance baseline"
    );
    ensure!(
        e.proposals["reference_kind"] == "tax_aware",
        "reference must preserve the tax-aware planner"
    );
    let proposed: BTreeSet<_> = e.proposals["candidates"]
        .as_array()
        .context("missing proposal manifest")?
        .iter()
        .map(|v| v["id"].as_str().unwrap_or("").to_owned())
        .collect();
    ensure!(
        ids == proposed,
        "proposal manifest does not match executable candidates"
    );
    ensure!(
        e.proposals["configured_cash_minimum_usd"].as_f64() == Some(m.cash_minimum_usd),
        "cash policy differs from proposal manifest"
    );
    Ok(r)
}

fn validate_joint(inputs: &Value) -> Result<Value> {
    ensure!(
        inputs["schema_version"] == 1 && inputs["kind"] == "selected_life_joint_inputs",
        "unsupported joint inputs"
    );
    let broker = &inputs["broker_proposals"];
    ensure!(
        broker["schema_version"] == 1
            && broker["kind"] == "joint_broker_proposals"
            && broker["context_id"] == inputs["context_id"]
            && broker["broker_book_sha256"] == inputs["broker_book_sha256"]
            && broker["selected"] == inputs["selected"]
            && broker["reference"] == "baseline"
            && inputs["reference"] == "baseline",
        "joint broker envelope differs from household inputs"
    );
    let r: Request = serde_json::from_value(inputs["request"].clone())?;
    let original: Request = serde_json::from_value(broker["opening_request"].clone())?;
    let facts = |r: &Request| -> Result<Value> {
        let mut v = serde_json::to_value(r)?;
        v.as_object_mut().unwrap().remove("candidates");
        Ok(v)
    };
    ensure!(
        facts(&r)? == facts(&original)? && inputs["context_id"] == r.source_revision,
        "joint opening facts differ from broker snapshot"
    );
    let mut ids = BTreeSet::new();
    for candidate in &r.candidates {
        ensure!(ids.insert(candidate.id.clone()), "duplicate joint basket");
        let originals: Vec<_> = original
            .candidates
            .iter()
            .filter(|c| c.id == candidate.id)
            .collect();
        ensure!(
            originals.len() == 1
                && serde_json::to_value(originals[0])? == serde_json::to_value(candidate)?,
            "joint basket differs from finalized broker orders"
        );
    }
    ensure!(ids.contains("baseline"), "missing executable baseline");
    let roots = inputs["arm_roots"]
        .as_object()
        .context("missing allocation roots")?;
    ensure!(
        roots.keys().cloned().collect::<BTreeSet<_>>()
            == ids.iter().cloned().chain(["hold".into()]).collect()
            && roots["hold"] == roots["baseline"],
        "incomplete joint allocation roots"
    );
    for (label, root) in roots {
        ensure!(
            broker["arm_roots"][label] == *root && root.is_string(),
            "substituted allocation root"
        );
    }
    let families = broker["families"]
        .as_object()
        .context("missing broker allocation families")?;
    let mut checked = BTreeMap::new();
    for root in roots
        .values()
        .filter_map(Value::as_str)
        .collect::<BTreeSet<_>>()
    {
        let family = families.get(root).context("missing allocation family")?;
        let m: Mandate = serde_json::from_value(family["mandate"].clone())?;
        let candidates: Vec<_> = r
            .candidates
            .iter()
            .filter(|c| roots[&c.id] == root)
            .map(serde_json::to_value)
            .collect::<Result<_, _>>()?;
        let mut family_request = serde_json::to_value(&r)?;
        family_request["candidates"] = json!(candidates);
        let family_request: Request = serde_json::from_value(family_request)?;
        let proposed = family["proposals"]["candidates"]
            .as_array()
            .context("missing proposal manifest")?;
        ensure!(
            family_request.candidates.iter().all(|c| proposed
                .iter()
                .filter(|v| v["id"] == c.id)
                .count()
                == 1),
            "joint candidate missing from its proposal manifest"
        );
        ensure!(
            family["proposals"]["configured_cash_minimum_usd"].as_f64() == Some(m.cash_minimum_usd),
            "joint cash reserve differs from broker policy"
        );
        checked.extend(validate_request(&family_request, &m)?);
    }
    if let Some(refinement) = broker.get("refinement") {
        let center = refinement["source_id"]
            .as_str()
            .context("missing refinement center")?;
        let additions = refinement["new_candidates"]
            .as_array()
            .context("missing refined candidates")?;
        ensure!(
            refinement["rounds"] == 1
                && refinement["limit"] == 4
                && (1..=4).contains(&additions.len()),
            "invalid refinement budget"
        );
        for id in additions {
            let id = id.as_str().context("invalid refined candidate")?;
            // Confirmation may retain only the winner and baseline. Validate
            // the original broker book, which retains the declared center.
            ensure!(
                same_security_book_against(&original, id, center)?,
                "lot refinement changed security exposure"
            );
        }
    }
    Ok(json!({"kind":"joint_executable_validation", "valid":true,
        "executable_sha256":digest(&std::fs::read(std::env::current_exe()?)?),
        "request_sha256":digest(&serde_json::to_vec(&inputs["request"])?),
        "broker_proposals_sha256":digest(&serde_json::to_vec(broker)?),
        "candidates":checked, "recommendation_eligible":false, "execution_authority":false}))
}

fn winners(case: &Value, ids: &BTreeSet<String>) -> Result<BTreeSet<String>> {
    ensure!(
        case["ranking"]["decision_framework"] == scoring::DECISION_FRAMEWORK,
        "ranking uses an obsolete household decision framework; rerun"
    );
    ensure!(
        case["ranking"]["provenance"]["status"] == "verified",
        "ranking lacks verified native futures"
    );
    ensure!(
        case["paths"].as_u64().is_some_and(|n| n >= 2)
            && case["ranking"]["n_common_seeds"] == case["paths"],
        "ranking path roster mismatch"
    );
    ensure!(
        case["receipt"]["seed_count"] == case["paths"]
            && case["receipt"]["seed_start"].as_u64().is_some(),
        "ranking lacks the declared seed range"
    );
    let ranked: BTreeSet<_> = case["ranking"]["candidates"]
        .as_array()
        .context("missing ranked candidates")?
        .iter()
        .map(|v| v["label"].as_str().unwrap_or("").to_owned())
        .chain(
            case["ranking"]["ess_gate_rejected"]
                .as_array()
                .context("missing rejected candidates")?
                .iter()
                .map(|v| v["label"].as_str().unwrap_or("").to_owned()),
        )
        .collect();
    ensure!(&ranked == ids, "native ranking omitted or added a proposal");
    let found: BTreeSet<_> = case["ranking"]["co_optimal"]
        .as_array()
        .context("missing native co-optimal set")?
        .iter()
        .map(|v| v.as_str().unwrap_or("").to_owned())
        .collect();
    ensure!(
        found.is_subset(ids),
        "native ranking names an unknown candidate"
    );
    Ok(found)
}

fn compatible(a: &Value, b: &Value, same_paths: bool) -> Result<()> {
    for key in [
        "executable_sha256",
        "adapter_sha256",
        "source_inputs_sha256",
        "risk_inputs_sha256",
        "household_inputs_sha256",
    ] {
        ensure!(
            a["receipt"][key].as_str().is_some_and(|s| !s.is_empty())
                && a["receipt"][key] == b["receipt"][key],
            "household engine or facts changed between risk cases: {key}"
        );
    }
    ensure!(
        a["policy"] == b["policy"] && a["params"] == b["params"],
        "continuation policy changed between cases"
    );
    if same_paths {
        ensure!(
            a["receipt"]["seed_digest"].as_str().is_some()
                && a["receipt"]["seed_digest"] == b["receipt"]["seed_digest"],
            "risk cases use different futures"
        );
    }
    Ok(())
}

/// A candidate's claim is independent of a new diversification forecast only
/// when every opening security's marked dollars match the baseline. This is
/// checked from exact lots, not from the broad stock/bond allocation or a flag.
pub(super) fn same_security_book(r: &Request, candidate: &str) -> Result<bool> {
    same_security_book_against(r, candidate, "baseline")
}

fn same_security_book_against(r: &Request, candidate: &str, reference: &str) -> Result<bool> {
    let book = |id: &str| -> Result<BTreeMap<String, f64>> {
        let c = r
            .candidates
            .iter()
            .find(|c| c.id == id)
            .context("candidate missing")?;
        let fractions = r.fractions(c)?;
        let mut values = BTreeMap::new();
        for (i, lot) in r.lots.iter().enumerate() {
            *values.entry(lot.symbol.clone()).or_insert(0.0) +=
                lot.value_usd * (1.0 - fractions.get(&i).copied().unwrap_or(0.0));
        }
        for buy in &c.buys {
            *values.entry(buy.symbol.clone()).or_insert(0.0) += buy.value_usd;
        }
        Ok(values)
    };
    let a = book(reference)?;
    let b = book(candidate)?;
    Ok(a.keys()
        .chain(b.keys())
        .all(|k| (a.get(k).unwrap_or(&0.0) - b.get(k).unwrap_or(&0.0)).abs() <= 0.01))
}

fn resource_evidence(
    case: &Value,
    r: &Request,
    ids: &BTreeSet<String>,
) -> Result<BTreeMap<String, scoring::trade_value::Comparison>> {
    let rows = case["candidates"]
        .as_array()
        .context("missing resource candidates")?;
    let base = rows
        .iter()
        .find(|v| v["opening_trade"]["id"] == "baseline")
        .context("missing resource baseline")?;
    let settings = &base["household_resources"];
    ensure!(
        settings["framework"] == scoring::trade_value::FRAMEWORK,
        "obsolete resource objective"
    );
    let gamma = settings["gamma"]
        .as_f64()
        .context("missing risk aversion")?;
    let expected = crate::score::resource_policy::settings(
        case["policy"].as_str().unwrap_or("legacy"),
        &case["params"],
    )?;
    ensure!(
        settings["gamma"].as_f64() == Some(expected.gamma)
            && settings["time_preference"]
                .as_f64()
                .is_some_and(|v| v.is_finite() && v >= 0.0)
            && settings["time_preference"].as_f64() == Some(expected.rho),
        "resource preferences differ from continuation"
    );
    let unpack = |row: &Value| -> Result<Vec<scoring::trade_value::Observation>> {
        ensure!(
            row["opening_trade"]["request_sha256"] == case["receipt"]["request_sha256"],
            "resource observations do not bind the scored request"
        );
        let v = &row["household_resources"];
        ensure!(
            v["framework"] == settings["framework"]
                && v["gamma"] == settings["gamma"]
                && v["time_preference"] == settings["time_preference"]
                && v["scope"] == expected.scope,
            "resource objective mismatch"
        );
        ensure!(
            row["goal_scorecard"]
                .as_array()
                .map(|x| x.iter().map(|g| g["id"].clone()).collect::<Vec<_>>())
                == base["goal_scorecard"]
                    .as_array()
                    .map(|x| x.iter().map(|g| g["id"].clone()).collect::<Vec<_>>()),
            "resource goals differ"
        );
        let paths = v["paths"].as_array().context("missing resource paths")?;
        ensure!(
            Some(paths.len() as u64) == case["paths"].as_u64(),
            "resource path count mismatch"
        );
        let start = case["receipt"]["seed_start"]
            .as_u64()
            .context("missing seeds")?;
        paths
            .iter()
            .enumerate()
            .map(|(i, p)| {
                ensure!(
                    p["seed"].as_u64() == Some(start + i as u64),
                    "unpaired resource futures"
                );
                Ok(serde_json::from_value(p["observation"].clone())?)
            })
            .collect()
    };
    let a = unpack(base)?;
    ids.iter()
        .map(|id| {
            ensure!(
                r.candidates.iter().any(|c| c.id == *id),
                "unknown resource candidate"
            );
            let row = rows
                .iter()
                .find(|v| v["opening_trade"]["id"] == *id)
                .context("resource candidate omitted")?;
            Ok((
                id.clone(),
                scoring::trade_value::compare(
                    &a,
                    &unpack(row)?,
                    gamma,
                    ids.len().saturating_sub(1).max(1),
                )?,
            ))
        })
        .collect()
}

fn resource_winners(case: &Value, r: &Request, ids: &BTreeSet<String>) -> Result<BTreeSet<String>> {
    let comparisons = resource_evidence(case, r, ids)?;
    let mut eligible = BTreeSet::new();
    for (id, c) in comparisons {
        if c.supported_improvement && same_security_book(r, &id)? {
            eligible.insert(id);
        }
    }
    if eligible.is_empty() {
        eligible.insert("baseline".to_owned());
    }
    Ok(eligible)
}

fn screen(e: &Evidence) -> Result<Value> {
    let r = validate(e)?;
    ensure!(
        e.cases.len() == 1 && e.holdout.is_empty(),
        "screen needs one exploratory case, never holdout"
    );
    let case = &e.cases[0];
    compatible(case, case, true)?;
    ensure!(
        case["receipt"]["request_sha256"] == digest(e.request_json.as_bytes())
            && case["security_risk"]["residual_scale"] == 1.0,
        "screen request or risk case mismatch"
    );
    let ids = r.candidates.iter().map(|c| c.id.clone()).collect();
    winners(case, &ids)?;
    let values = resource_evidence(case, &r, &ids)?;
    let mut selected = "baseline".to_owned();
    let mut best = 0.0;
    for (id, v) in &values {
        if v.guardrails_passed && same_security_book(&r, id)? && v.delta_ce_usd > best {
            selected = id.clone();
            best = v.delta_ce_usd;
        }
    }
    Ok(
        json!({"authority":"merrillfront-trade-screen-v1","request_sha256":digest(e.request_json.as_bytes()),
        "refine_id":selected,"comparisons":values,"publishable":false}),
    )
}

fn decide(e: &Evidence) -> Result<Value> {
    let r = validate(e)?;
    ensure!(
        e.cases.len() == 3,
        "three declared risk sensitivities required"
    );
    let ids: BTreeSet<_> = r.candidates.iter().map(|c| c.id.clone()).collect();
    let base = &e.cases[1];
    let resource_mode = base["candidates"].as_array().is_some_and(|rows| {
        rows.iter()
            .any(|row| row.get("household_resources").is_some())
    });
    let hash = digest(e.request_json.as_bytes());
    let mut shared = ids.clone();
    for (case, scale) in e.cases.iter().zip([0.5, 1.0, 2.0]) {
        compatible(base, case, true)?;
        ensure!(
            case["receipt"]["request_sha256"] == hash,
            "evidence does not score the exact proposed request"
        );
        ensure!(
            case["security_risk"]["residual_scale"].as_f64() == Some(scale),
            "risk sensitivity missing or duplicated"
        );
        let rejected = case["ranking"]["ess_gate_rejected"]
            .as_array()
            .context("missing essentials gate evidence")?;
        ensure!(
            !rejected.iter().any(|v| v["label"] == "baseline"),
            "feasible rebalance baseline fails household essentials gate; no recommendation"
        );
        let legacy = winners(case, &ids)?;
        let found = if resource_mode {
            resource_winners(case, &r, &ids)?
        } else {
            legacy
        };
        shared = shared.intersection(&found).cloned().collect();
    }
    // Require improvement at every sensitivity; among eligible resource
    // challengers maximize nominal CE. Sensitivity cases need not agree on
    // which improving candidate is best. Legacy goal ties remain unordered.
    let provisional = if shared.contains("baseline") {
        Some("baseline".to_owned())
    } else if resource_mode && !shared.is_empty() {
        let values = resource_evidence(base, &r, &ids)?;
        shared
            .iter()
            .max_by(|a, b| values[*a].delta_ce_usd.total_cmp(&values[*b].delta_ce_usd))
            .cloned()
    } else if shared.len() == 1 {
        shared.iter().next().cloned()
    } else {
        None
    };
    let needs_holdout = provisional.as_deref().is_some_and(|id| id != "baseline");
    let mut validation = Value::Null;
    if !e.holdout.is_empty() {
        ensure!(
            needs_holdout && e.holdout.len() == 3,
            "unexpected holdout evidence"
        );
        let id = provisional.as_ref().unwrap();
        let pair = BTreeSet::from(["baseline".to_owned(), id.clone()]);
        let raw = e
            .holdout_request_json
            .as_ref()
            .context("missing exact holdout request")?;
        let holdout_request: Request = serde_json::from_str(raw)?;
        let mut expected = serde_json::to_value(&r)?;
        expected["candidates"]
            .as_array_mut()
            .unwrap()
            .retain(|c| pair.contains(c["id"].as_str().unwrap()));
        ensure!(
            serde_json::to_value(holdout_request)? == expected,
            "holdout changes the exact candidate trades or snapshot"
        );
        let holdout_hash = digest(raw.as_bytes());
        let mut passed = true;
        for (case, scale) in e.holdout.iter().zip([0.5, 1.0, 2.0]) {
            compatible(base, case, false)?;
            compatible(&e.holdout[0], case, true)?;
            ensure!(
                case["receipt"]["request_sha256"] == holdout_hash,
                "holdout did not score the declared exact request"
            );
            let start = case["receipt"]["seed_start"]
                .as_u64()
                .context("missing holdout seed range")?;
            let count = case["paths"]
                .as_u64()
                .context("missing holdout path count")?;
            let training_start = base["receipt"]["seed_start"].as_u64().unwrap();
            let training_count = base["paths"].as_u64().unwrap();
            ensure!(
                start.checked_add(count).is_some()
                    && training_start.checked_add(training_count).is_some()
                    && (start + count <= training_start
                        || training_start + training_count <= start),
                "holdout overlaps training seeds"
            );
            ensure!(
                case["security_risk"]["residual_scale"].as_f64() == Some(scale)
                    && case["receipt"]["seed_digest"] != base["receipt"]["seed_digest"],
                "holdout must use fresh futures at each sensitivity"
            );
            let legacy = winners(case, &pair)?;
            let found = if resource_mode {
                resource_winners(case, &r, &pair)?
            } else {
                legacy
            };
            passed &= found.contains(id) && !found.contains("baseline");
        }
        validation = json!({"paths": e.holdout[0]["paths"], "passed": passed,
            "seed_digest": e.holdout[0]["receipt"]["seed_digest"],
            "resource_comparisons":if resource_mode {serde_json::to_value(resource_evidence(&e.holdout[1],&r,&pair)?)?} else {Value::Null}});
    }
    // Empirical gates belong to the model, never to a browser/worker flag.
    // Amplitude sensitivity and fresh MC seeds do not calibrate missing losses.
    let blockers = [
        "Company histories are survivor-conditioned; delisting losses are not calibrated.",
        "Residual shocks are independent of market crises; uncertainty in ETF company covariance is not yet validated.",
    ];
    let promoted = resource_mode && needs_holdout && validation["passed"] == true;
    let selected_id = if promoted {
        provisional.as_deref().unwrap()
    } else {
        "baseline"
    };
    let selected = r.candidates.iter().find(|c| c.id == selected_id).unwrap();
    let baseline_candidate = r.candidates.iter().find(|c| c.id == "baseline").unwrap();
    let baseline_facts = feasibility(
        &r,
        &e.mandate,
        baseline_candidate,
        &e.mandate.allocation_tolerances["baseline"],
    )?;
    let hold = crate::score::opening_trades::Candidate {
        id: "hold".into(),
        sales: vec![],
        buys: vec![],
        fees_usd: 0.0,
        cash_topup_usd: 0.0,
    };
    let hold_facts = feasibility(
        &r,
        &e.mandate,
        &hold,
        &e.mandate.allocation_tolerances["baseline"],
    )?;
    let search = json!({
        "recommended_id": selected_id, "provisional_id": provisional,
        "objective": if resource_mode {Some(scoring::trade_value::FRAMEWORK)} else {None},
        "resource_comparisons": if resource_mode {serde_json::to_value(resource_evidence(base,&r,&ids)?)?} else {Value::Null},
        "eligibility": ids.iter().map(|id| Ok((id.clone(),json!({"same_security_book":same_security_book(&r,id)?,
            "reason":if same_security_book(&r,id)? {"No opening security-exposure change; tax/basis and fee claim"} else {"Changes security exposure; company-risk calibration still required"}})))).collect::<Result<BTreeMap<_,_>>>()?,
        "decision_framework": scoring::DECISION_FRAMEWORK,
        "status": if promoted { "supported_household_improvement" } else if provisional.as_deref() == Some("baseline") { "no_supported_advantage" } else { "calibration_blocked" },
        "selection_eligible": promoted, "blockers": blockers, "validation": validation,
        "holdout_required": needs_holdout && e.holdout.is_empty(),
        "proposals": e.proposals, "cash_values": e.cash_values,
        "cases": e.cases.iter().map(|c| json!({"residual_scale":c["security_risk"]["residual_scale"],
            "co_optimal": c["ranking"]["co_optimal"], "decides_at":c["ranking"]["decides_at"],
            "comparisons":c["ranking"]["comparisons"],
            "ess_gate_rejected":c["ranking"]["ess_gate_rejected"]})).collect::<Vec<_>>(),
        "explanation": if promoted {"Selected a matched-security tax-lot improvement using native lifetime resource value, protected goals, three risk cases and independent holdout."} else {"No eligible challenger established a robust household resource improvement over the feasible rebalance. Company-exposure changes retain their calibration requirement."},
        "search_scope": "Bounded lot-neighborhood search; no certified global optimum. Resource CE is discounted lifetime spending plus post-tax estate, not cash compensation today. Goal/essentials guards protect sampled paths, not all possible worlds."
    });
    Ok(
        json!({"schema_version":1, "authority":if resource_mode {"merrillfront-trade-recommend-v3"} else {"merrillfront-trade-recommend-v2"},
        "recommendation_id": digest(&serde_json::to_vec(e)?),
        "source_revision": r.source_revision, "request_sha256": hash,
        "selected_candidate": selected, "mandate": e.mandate,
        "continuation": {"kind":"fixed_household_policy", "policy":base["policy"], "params":base["params"],
            "recurring_broker_harvesting":false},
        "selection_reason":if promoted {"validated_resource_improvement"} else {"feasible_baseline_pending_supported_improvement"}, "baseline_id":"baseline", "feasibility":{"baseline":baseline_facts,"hold":hold_facts}, "receipt":base["receipt"], "search":search}),
    )
}

pub fn run(args: Args) -> Result<()> {
    let bytes = std::fs::read(args.input)?;
    if args.joint_inputs {
        let result = validate_joint(&serde_json::from_slice(&bytes)?)?;
        println!("{}", serde_json::to_string(&result)?);
        return Ok(());
    }
    let e: Evidence = serde_json::from_slice(&bytes)?;
    let result = if args.validate_only {
        let r = validate(&e)?;
        let hold = crate::score::opening_trades::Candidate {
            id: "hold".into(),
            sales: vec![],
            buys: vec![],
            fees_usd: 0.0,
            cash_topup_usd: 0.0,
        };
        json!({"valid":true, "request_sha256":digest(e.request_json.as_bytes()),
            "hold_feasibility":feasibility(&r,&e.mandate,&hold,&e.mandate.allocation_tolerances["baseline"])?})
    } else if args.screen {
        screen(&e)?
    } else {
        decide(&e)?
    };
    println!("{}", serde_json::to_string(&result)?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn evidence() -> Evidence {
        let request = json!({"schema_version":2,"account":"broker","as_of":"2026-10-05",
            "source_revision":"a".repeat(64),"cash_usd":2100,"cad_per_usd":1.3,
            "lots":[{"symbol":"VTI","quantity":100,"value_usd":10000,"basis_usd":12000,"basis_cad":15000,"acquired":"2020-01-01"}],
            "candidates":[{"id":"baseline","sales":[],"buys":[],"fees_usd":1},
                {"id":"reference","sales":[],"buys":[],"fees_usd":2}]});
        let raw = request.to_string();
        let cases: Vec<_> = [0.5,1.0,2.0].iter().map(|scale| json!({
            "receipt":{"request_sha256":digest(raw.as_bytes()),"executable_sha256":"engine","adapter_sha256":"adapter",
                "source_inputs_sha256":"source","risk_inputs_sha256":"risk","household_inputs_sha256":"household","seed_digest":"seeds","seed_start":42,"seed_count":64},
            "policy":"tpawg-with-housing","params":{},"paths":64,
            "security_risk":{"residual_scale":scale},
            "ranking":{"decision_framework":scoring::DECISION_FRAMEWORK,"provenance":{"status":"verified"},"n_common_seeds":64,
                "candidates":[{"label":"baseline"},{"label":"reference"}],
                "co_optimal":["baseline","reference"],"ess_gate_rejected":[]}})).collect();
        serde_json::from_value(json!({"schema_version":1,"request_json":raw,
            "mandate":{"cash_minimum_usd":2000,"bond_floor_usd":0,
                "restricted_loss_lots":[],"blocked_buy_symbols":[],
                "symbol_exposures":{"VTI":{"US":1}},"allocation_anchor":{"US":10000},
                "allocation_tolerances":{"baseline":{},"reference":{}}},
            "proposals":{"reference_kind":"tax_aware","baseline_id":"baseline","baseline_kind":"minimum_turnover","configured_cash_minimum_usd":2000,
                "candidates":[{"id":"baseline"},{"id":"reference"}]},"cases":cases}))
        .unwrap()
    }

    fn joint_inputs() -> Value {
        let e = evidence();
        let mut request: Value = serde_json::from_str(&e.request_json).unwrap();
        request["candidates"][1] = json!({"id":"root_1_reference", "sales":[{"lot":0,"fraction":0.1}],
            "buys":[{"symbol":"VGSH","quantity":20,"value_usd":1000}],"fees_usd":2});
        let mut original = serde_json::to_value(&e.mandate).unwrap();
        original["symbol_exposures"]["VGSH"] = json!({"Bonds":1});
        original["allocation_anchor"]["Bonds"] = json!(0);
        let mut alternate = original.clone();
        alternate["allocation_anchor"] = json!({"US":9000,"Bonds":1000});
        alternate["bond_floor_usd"] = json!(1000);
        alternate["allocation_tolerances"] = json!({"root_1_reference":{}});
        let roots = json!({"hold":"80","baseline":"80","root_1_reference":"60"});
        let broker = json!({"schema_version":1,"kind":"joint_broker_proposals", "context_id":"a".repeat(64),
            "broker_book_sha256":"book","selected":["life"],"reference":"baseline",
            "opening_request":request,"arm_roots":roots,
            "families":{"80":{"mandate":original,"proposals":{"configured_cash_minimum_usd":2000,"candidates":[{"id":"baseline"}]}},
            "60":{"mandate":alternate,"proposals":{"configured_cash_minimum_usd":2000,"candidates":[{"id":"root_1_reference"}]}}}});
        json!({"schema_version":1,"kind":"selected_life_joint_inputs", "context_id":"a".repeat(64),
            "broker_book_sha256":"book","selected":["life"],"reference":"baseline",
            "request":request,"arm_roots":roots,"broker_proposals":broker})
    }

    #[test]
    fn joint_baskets_use_their_own_native_mandates_and_exact_broker_orders() {
        let inputs = joint_inputs();
        let checked = validate_joint(&inputs).unwrap();
        assert_eq!(
            checked["candidates"]["baseline"]["allocation"]["US"],
            10000.
        );
        assert_eq!(
            checked["candidates"]["root_1_reference"]["allocation"]["US"],
            9000.
        );
        assert_eq!(checked["execution_authority"], false);
        let mut changed = inputs.clone();
        changed["request"]["candidates"][1]["fees_usd"] = json!(3);
        assert!(
            validate_joint(&changed)
                .unwrap_err()
                .to_string()
                .contains("finalized broker orders")
        );
        let mut changed = inputs.clone();
        changed["arm_roots"]["root_1_reference"] = json!("80");
        assert!(
            validate_joint(&changed)
                .unwrap_err()
                .to_string()
                .contains("substituted allocation root")
        );
        let mut changed = inputs.clone();
        changed["broker_proposals"]["families"]["60"]["mandate"]["allocation_anchor"]["US"] =
            json!(10000);
        assert!(
            validate_joint(&changed)
                .unwrap_err()
                .to_string()
                .contains("allocation mandate")
        );
        let mut changed = inputs.clone();
        changed["broker_proposals"]["families"]["60"]["mandate"]["restricted_loss_lots"] =
            json!([0]);
        assert!(
            validate_joint(&changed)
                .unwrap_err()
                .to_string()
                .contains("restricted loss lot")
        );
        let mut changed = inputs;
        changed["broker_proposals"]["families"]["60"]["mandate"]["bond_floor_usd"] = json!(1001);
        assert!(
            validate_joint(&changed)
                .unwrap_err()
                .to_string()
                .contains("bond floor")
        );
    }

    #[test]
    fn frozen_joint_subset_keeps_original_broker_envelope() {
        let mut inputs = joint_inputs();
        // The original envelope remains bound when confirmation narrows the
        // candidate set; executable facts and retained baskets cannot change.
        let extra = json!({"id":"unused","sales":[],"buys":[],"fees_usd":1});
        inputs["broker_proposals"]["opening_request"]["candidates"]
            .as_array_mut()
            .unwrap()
            .push(extra);
        inputs["broker_proposals"]["arm_roots"]["unused"] = json!("80");
        assert!(validate_joint(&inputs).is_ok());
    }

    #[test]
    fn joint_refinement_checks_exact_security_book_against_its_declared_center() {
        let mut inputs = joint_inputs();
        let mut candidate = inputs["request"]["candidates"][1].clone();
        candidate["id"] = json!("joint_refined");
        candidate["fees_usd"] = json!(3);
        inputs["request"]["candidates"]
            .as_array_mut()
            .unwrap()
            .push(candidate);
        inputs["arm_roots"]["joint_refined"] = json!("60");
        inputs["broker_proposals"]["opening_request"] = inputs["request"].clone();
        inputs["broker_proposals"]["arm_roots"] = inputs["arm_roots"].clone();
        let family = &mut inputs["broker_proposals"]["families"]["60"];
        family["mandate"]["allocation_tolerances"]["joint_refined"] = json!({"Bonds":2});
        family["proposals"]["candidates"]
            .as_array_mut()
            .unwrap()
            .push(json!({"id":"joint_refined"}));
        inputs["broker_proposals"]["refinement"] = json!({"rounds":1,"limit":4,
            "source_id":"root_1_reference","new_candidates":["joint_refined"]});
        assert!(validate_joint(&inputs).is_ok());
        // An aggregate allocation tolerance cannot authorize changing the
        // supposedly matched-security lot neighborhood.
        inputs["request"]["candidates"][2]["buys"][0]["value_usd"] = json!(1001);
        inputs["broker_proposals"]["opening_request"] = inputs["request"].clone();
        assert!(
            validate_joint(&inputs)
                .unwrap_err()
                .to_string()
                .contains("changed security exposure")
        );
    }
    #[test]
    fn old_comparator_evidence_cannot_publish_a_new_recommendation() {
        let mut e = evidence();
        e.cases[0]["ranking"]
            .as_object_mut()
            .unwrap()
            .remove("decision_framework");
        assert!(
            decide(&e)
                .unwrap_err()
                .to_string()
                .contains("obsolete household decision framework")
        );
    }
    #[test]
    fn native_ties_preserve_feasible_baseline_and_no_dollar_value_is_invented() {
        let out = decide(&evidence()).unwrap();
        assert_eq!(out["selected_candidate"]["id"], "baseline");
        assert_eq!(out["search"]["provisional_id"], "baseline");
        assert!(out["search"]["cash_values"].is_null());
        assert_eq!(out["continuation"]["recurring_broker_harvesting"], false);
    }
    #[test]
    fn changed_facts_or_request_cannot_publish() {
        let mut e = evidence();
        e.cases[2]["receipt"]["risk_inputs_sha256"] = json!("changed");
        assert!(decide(&e).is_err());
        let mut e = evidence();
        e.request_json.push(' ');
        assert!(decide(&e).is_err());
    }
    #[test]
    fn baseline_rejected_by_essentials_has_no_tax_aware_fallback() {
        let mut e = evidence();
        e.cases[0]["ranking"]["ess_gate_rejected"] = json!([{"label":"baseline"}]);
        assert!(decide(&e).is_err());
    }
    #[test]
    fn no_forced_winner_for_cycles_or_nonrobust_evidence() {
        let mut e = evidence();
        e.cases[2]["ranking"]["co_optimal"] = json!([]);
        assert!(decide(&e).unwrap()["search"]["provisional_id"].is_null());
    }

    #[test]
    fn no_trade_diagnostic_can_be_infeasible_when_rebalance_is_feasible() {
        let mut e = evidence();
        let mut r: Request = serde_json::from_str(&e.request_json).unwrap();
        e.mandate.bond_floor_usd = 1000.;
        e.mandate
            .symbol_exposures
            .insert("VGSH".into(), BTreeMap::from([("Bonds".into(), 1.)]));
        e.mandate.allocation_anchor =
            BTreeMap::from([("US".into(), 9000.), ("Bonds".into(), 1000.)]);
        let hold: crate::score::opening_trades::Candidate =
            serde_json::from_value(serde_json::to_value(&r.candidates[0]).unwrap()).unwrap();
        r.candidates[0] = serde_json::from_value(json!({"id":"baseline","sales":[{"lot":0,"fraction":0.1}],"buys":[{"symbol":"VGSH","quantity":20,"value_usd":1000}],"fees_usd":1})).unwrap();
        assert_eq!(
            feasibility(&r, &e.mandate, &r.candidates[0], &BTreeMap::new()).unwrap()["feasible"],
            true
        );
        let diagnostic = feasibility(&r, &e.mandate, &hold, &BTreeMap::new()).unwrap();
        assert_eq!(diagnostic["feasible"], false);
        assert_eq!(diagnostic["bond_shortfall_usd"], 1000.);
    }
    #[test]
    fn cash_bonds_allocation_and_hypothetical_cash_are_hard_gates() {
        let mut e = evidence();
        e.mandate.cash_minimum_usd = 2200.;
        assert!(validate(&e).is_err());
        let mut e = evidence();
        e.mandate.bond_floor_usd = 1.;
        assert!(validate(&e).is_err());
        let mut e = evidence();
        e.mandate.allocation_anchor.insert("US".into(), 9000.);
        assert!(validate(&e).is_err());
        let mut e = evidence();
        let mut r: Value = serde_json::from_str(&e.request_json).unwrap();
        r["candidates"][0]["cash_topup_usd"] = json!(1000);
        e.request_json = r.to_string();
        assert!(validate(&e).is_err());
    }
    #[test]
    fn restricted_sales_repurchases_and_missing_candidates_are_rejected() {
        let mut e = evidence();
        let mut r: Value = serde_json::from_str(&e.request_json).unwrap();
        r["candidates"][0]["sales"] = json!([{"lot":0,"fraction":0.5}]);
        r["candidates"][0]["buys"] = json!([{"symbol":"VTI","quantity":50,"value_usd":5000}]);
        e.request_json = r.to_string();
        assert!(
            validate(&e)
                .err()
                .unwrap()
                .to_string()
                .contains("repurchases")
        );
        let mut e = evidence();
        e.cases[0]["ranking"]["candidates"] = json!([{"label":"baseline"}]);
        assert!(decide(&e).unwrap_err().to_string().contains("omitted"));
    }
    #[test]
    fn apparent_winner_needs_holdout_and_cannot_open_calibration_gate() {
        let mut e = evidence();
        for c in &mut e.cases {
            c["ranking"]["co_optimal"] = json!(["reference"]);
        }
        let out = decide(&e).unwrap();
        assert_eq!(out["search"]["holdout_required"], true);
        assert_eq!(out["selected_candidate"]["id"], "baseline");
        e.holdout = e.cases.clone();
        e.holdout_request_json = Some(e.request_json.clone());
        assert!(decide(&e).is_err()); // Reusing training paths is not holdout.
        for c in &mut e.holdout {
            c["receipt"]["seed_digest"] = json!("new-seeds");
            c["receipt"]["seed_start"] = json!(1000042);
        }
        let out = decide(&e).unwrap();
        assert_eq!(out["search"]["validation"]["passed"], true);
        assert_eq!(out["search"]["selection_eligible"], false);
        e.holdout[0]["ranking"]["co_optimal"] = json!(["baseline", "reference"]);
        assert_eq!(decide(&e).unwrap()["search"]["validation"]["passed"], false);
    }
    fn resource_fixture() -> Evidence {
        let mut e = evidence();
        for case in &mut e.cases {
            case["params"] = json!({"gamma":0.79,"time_preference":0.01});
            let rows:Vec<_>=[("baseline",1_000_000.0),("reference",1_001_000.0)].iter().map(|(id,x)|json!({
                "opening_trade":{"id":id,"request_sha256":case["receipt"]["request_sha256"]},
                "goal_scorecard":[{"id":"goal"}],
                "household_resources":{"framework":scoring::trade_value::FRAMEWORK,"gamma":0.79,"time_preference":0.01,
                    "scope":"fixed_rent_reference_discounted_spending_plus_post_tax_estate",
                    "paths":(42..106).map(|seed|json!({"seed":seed,"observation":{"resources_usd":x,
                        "essential_shortfall_usd":0,"lifespan_months":600,"goal_funded_usd":[1000],"goal_scores":[1]}})).collect::<Vec<_>>()}
            })).collect();
            case["candidates"] = json!(rows);
        }
        e
    }
    fn fresh_holdout(e: &mut Evidence) {
        e.holdout = e.cases.clone();
        e.holdout_request_json = Some(e.request_json.clone());
        for c in &mut e.holdout {
            c["receipt"]["seed_start"] = json!(1_000_042);
            c["receipt"]["seed_digest"] = json!("independent");
            for row in c["candidates"].as_array_mut().unwrap() {
                for (i, p) in row["household_resources"]["paths"]
                    .as_array_mut()
                    .unwrap()
                    .iter_mut()
                    .enumerate()
                {
                    p["seed"] = json!(1_000_042 + i);
                }
            }
        }
    }
    #[test]
    fn resource_improvement_requires_fresh_holdout_and_preserves_guards() {
        let mut e = resource_fixture();
        let out = decide(&e).unwrap();
        assert_eq!(out["search"]["holdout_required"], true);
        assert_eq!(out["selected_candidate"]["id"], "baseline");
        fresh_holdout(&mut e);
        let out = decide(&e).unwrap();
        assert_eq!(out["authority"], "merrillfront-trade-recommend-v3");
        assert_eq!(out["selected_candidate"]["id"], "reference");
        e.holdout[1]["candidates"][1]["household_resources"]["paths"][0]["observation"]["goal_funded_usd"] =
            json!([999]);
        assert_eq!(decide(&e).unwrap()["selected_candidate"]["id"], "baseline");
    }
    #[test]
    fn resource_receipts_preferences_and_futures_are_bound() {
        let mut e = resource_fixture();
        e.cases[1]["candidates"][1]["opening_trade"]["request_sha256"] = json!("wrong");
        assert!(decide(&e).is_err());
        let mut e = resource_fixture();
        e.cases[1]["candidates"][1]["household_resources"]["gamma"] = json!(1.0);
        assert!(decide(&e).is_err());
        let mut e = resource_fixture();
        fresh_holdout(&mut e);
        e.holdout[0]["candidates"][1]["household_resources"]["paths"][0]["seed"] = json!(42);
        assert!(decide(&e).is_err());
    }
    #[test]
    fn resource_value_does_not_bypass_company_calibration() {
        let mut e = resource_fixture();
        let mut r: Value = serde_json::from_str(&e.request_json).unwrap();
        r["candidates"][1]["sales"] = json!([{"lot":0,"fraction":0.01}]);
        e.request_json = r.to_string();
        e.mandate
            .allocation_tolerances
            .get_mut("reference")
            .unwrap()
            .insert("US".into(), 100.0);
        for c in &mut e.cases {
            c["receipt"]["request_sha256"] = json!(digest(e.request_json.as_bytes()));
            for row in c["candidates"].as_array_mut().unwrap() {
                row["opening_trade"]["request_sha256"] = json!(digest(e.request_json.as_bytes()));
            }
        }
        let out = decide(&e).unwrap();
        assert_eq!(
            out["search"]["eligibility"]["reference"]["same_security_book"],
            false
        );
        assert_eq!(out["selected_candidate"]["id"], "baseline");
        assert_eq!(out["search"]["holdout_required"], false);
    }
    #[test]
    fn exploratory_screen_is_explicitly_not_publishable() {
        let mut e = resource_fixture();
        e.cases = vec![e.cases[1].clone()];
        let out = screen(&e).unwrap();
        assert_eq!(out["refine_id"], "reference");
        assert_eq!(out["publishable"], false);
        assert!(decide(&e).is_err());
    }
    #[test]
    fn numerically_equal_json_preferences_match() {
        let mut e = resource_fixture();
        for c in &mut e.cases {
            c["params"]["gamma"] = json!(1);
            for row in c["candidates"].as_array_mut().unwrap() {
                row["household_resources"]["gamma"] = json!(1.0);
            }
        }
        assert!(decide(&e).is_ok());
    }
    #[test]
    fn robust_improvement_does_not_require_identical_rank_at_every_sensitivity() {
        let mut e = resource_fixture();
        let mut r: Value = serde_json::from_str(&e.request_json).unwrap();
        let mut extra = r["candidates"][1].clone();
        extra["id"] = json!("other");
        r["candidates"].as_array_mut().unwrap().push(extra);
        e.request_json = r.to_string();
        e.mandate
            .allocation_tolerances
            .insert("other".into(), BTreeMap::new());
        e.proposals["candidates"]
            .as_array_mut()
            .unwrap()
            .push(json!({"id":"other"}));
        for (i, c) in e.cases.iter_mut().enumerate() {
            c["ranking"]["candidates"]
                .as_array_mut()
                .unwrap()
                .push(json!({"label":"other"}));
            let mut row = c["candidates"][1].clone();
            row["opening_trade"]["id"] = json!("other");
            for p in row["household_resources"]["paths"].as_array_mut().unwrap() {
                p["observation"]["resources_usd"] =
                    json!(if i == 1 { 1_000_800.0 } else { 1_001_200.0 });
            }
            c["candidates"].as_array_mut().unwrap().push(row);
            c["receipt"]["request_sha256"] = json!(digest(e.request_json.as_bytes()));
            for row in c["candidates"].as_array_mut().unwrap() {
                row["opening_trade"]["request_sha256"] = json!(digest(e.request_json.as_bytes()));
            }
        }
        let out = decide(&e).unwrap();
        assert_eq!(out["search"]["provisional_id"], "reference");
        assert_eq!(out["search"]["holdout_required"], true);
    }
}
