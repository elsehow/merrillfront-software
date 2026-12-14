//! Executable-basket validation for the joint household search. Each exact
//! basket is checked against its own allocation mandate before any world runs.
//! Nothing here compares outcomes or recommends a basket.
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
    /// Check the exact executable baskets before spending time on simulations.
    #[arg(long, required = true)]
    validate_only: bool,
    /// Validate each exact joint basket against its own allocation mandate.
    #[arg(long, required = true)]
    joint_inputs: bool,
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

pub fn run(args: Args) -> Result<()> {
    ensure!(
        args.validate_only && args.joint_inputs,
        "only --validate-only --joint-inputs is supported"
    );
    let result = validate_joint(&serde_json::from_slice(&std::fs::read(args.input)?)?)?;
    println!("{}", serde_json::to_string(&result)?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn request() -> Value {
        json!({"schema_version":2,"account":"broker","as_of":"2026-10-05",
            "source_revision":"a".repeat(64),"cash_usd":2100,"cad_per_usd":1.3,
            "lots":[{"symbol":"VTI","quantity":100,"value_usd":10000,"basis_usd":12000,"basis_cad":15000,"acquired":"2020-01-01"}],
            "candidates":[{"id":"baseline","sales":[],"buys":[],"fees_usd":1},
                {"id":"reference","sales":[],"buys":[],"fees_usd":2}]})
    }
    fn mandate() -> Mandate {
        serde_json::from_value(json!({"cash_minimum_usd":2000,"bond_floor_usd":0,
            "restricted_loss_lots":[],"blocked_buy_symbols":[],
            "symbol_exposures":{"VTI":{"US":1}},"allocation_anchor":{"US":10000},
            "allocation_tolerances":{"baseline":{},"reference":{}}}))
        .unwrap()
    }
    fn checked(request: &Value, m: &Mandate) -> Result<BTreeMap<String, Value>> {
        validate_request(&serde_json::from_value(request.clone()).unwrap(), m)
    }

    fn joint_inputs() -> Value {
        let mut request = request();
        request["candidates"][1] = json!({"id":"root_1_reference", "sales":[{"lot":0,"fraction":0.1}],
            "buys":[{"symbol":"VGSH","quantity":20,"value_usd":1000}],"fees_usd":2});
        let mut original = serde_json::to_value(mandate()).unwrap();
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
    fn no_trade_diagnostic_can_be_infeasible_when_rebalance_is_feasible() {
        let mut m = mandate();
        let mut r: Request = serde_json::from_value(request()).unwrap();
        m.bond_floor_usd = 1000.;
        m.symbol_exposures
            .insert("VGSH".into(), BTreeMap::from([("Bonds".into(), 1.)]));
        m.allocation_anchor = BTreeMap::from([("US".into(), 9000.), ("Bonds".into(), 1000.)]);
        let hold: crate::score::opening_trades::Candidate =
            serde_json::from_value(serde_json::to_value(&r.candidates[0]).unwrap()).unwrap();
        r.candidates[0] = serde_json::from_value(json!({"id":"baseline","sales":[{"lot":0,"fraction":0.1}],"buys":[{"symbol":"VGSH","quantity":20,"value_usd":1000}],"fees_usd":1})).unwrap();
        assert_eq!(
            feasibility(&r, &m, &r.candidates[0], &BTreeMap::new()).unwrap()["feasible"],
            true
        );
        let diagnostic = feasibility(&r, &m, &hold, &BTreeMap::new()).unwrap();
        assert_eq!(diagnostic["feasible"], false);
        assert_eq!(diagnostic["bond_shortfall_usd"], 1000.);
    }
    #[test]
    fn cash_bonds_allocation_and_hypothetical_cash_are_hard_gates() {
        assert!(checked(&request(), &mandate()).is_ok());
        let mut m = mandate();
        m.cash_minimum_usd = 2200.;
        assert!(checked(&request(), &m).is_err());
        let mut m = mandate();
        m.bond_floor_usd = 1.;
        assert!(checked(&request(), &m).is_err());
        let mut m = mandate();
        m.allocation_anchor.insert("US".into(), 9000.);
        assert!(checked(&request(), &m).is_err());
        let mut r = request();
        r["candidates"][0]["cash_topup_usd"] = json!(1000);
        assert!(checked(&r, &mandate()).is_err());
    }
    #[test]
    fn restricted_sales_and_repurchases_are_rejected() {
        let mut r = request();
        r["candidates"][0]["sales"] = json!([{"lot":0,"fraction":0.5}]);
        r["candidates"][0]["buys"] = json!([{"symbol":"VTI","quantity":50,"value_usd":5000}]);
        assert!(
            checked(&r, &mandate())
                .unwrap_err()
                .to_string()
                .contains("repurchases")
        );
        let mut m = mandate();
        m.restricted_loss_lots.insert(0);
        let mut r = request();
        r["candidates"][0]["sales"] = json!([{"lot":0,"fraction":0.5}]);
        assert!(
            checked(&r, &m)
                .unwrap_err()
                .to_string()
                .contains("restricted loss lot")
        );
    }
}
