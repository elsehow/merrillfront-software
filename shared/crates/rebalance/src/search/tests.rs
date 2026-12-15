use super::*;

#[test]
#[ignore = "requires the installed mf-milp executable with HiGHS"]
fn native_sale_quantities_allow_a_fraction_only_on_a_full_exit() {
    let trim = json!({
        "idx":0,"symbol":"FUND","mv":105,"pnl":0,"long":true,"restricted":false,
        "exposure":{},"ca":0,"fee":0
    });
    for (retained, limit, expected) in [(true, 2.75, 2.0), (false, 10.5, 10.5), (true, 10.5, 10.0)]
    {
        let sources = if retained {
            json!({"0":["FUND",10.5],"1":["FUND",3]})
        } else {
            json!({"0":["FUND",10.5]})
        };
        let search: Search = serde_json::from_value(json!({
            "etf":[],"stock":[],"trims":[trim.clone()],"consolidations":[],"buys":[],
            "sources":sources,"classes":[],"wealth":135,"cash":0,"band":0,"floor":0,
            "simplification":0,"minimum_fee":0,"buy_rate":0,"buffer":0,"cash_drag":0,
            "rates":{"rate_st":0,"rate_lt":0,"cv_st":0,"cv_lt":0,
            "free_room":0,"gain_deferral_credit":0,"blended_gain_rate":0},"factors":[],"seconds":2
        }))
        .unwrap();
        let mut model = Model::default();
        let fraction = model.var(0.0, 1.0, false);
        let trades = Trades {
            fractions: BTreeMap::from([(0, fraction.clone())]),
            ..Trades::default()
        };
        trades.quantities(&mut model, &search).unwrap();
        let quantity = fraction.scaled(10.5);
        model.constrain(&quantity, None, Some(limit));
        let solution = model.solve(&quantity.scaled(-1.0), 2.0, 0.0).unwrap();
        assert_eq!(solution.verification, "verified");
        assert!((quantity.eval(&solution.values) - expected).abs() < 1e-8);
    }
}

fn lots(n: usize) -> Value {
    // All shares have a $10 mark and a distinct positive gain. Each lot
    // contains ten shares. The target forces half a share beyond whole lots.
    let trims: Vec<_> = (0..n)
        .map(|i| {
            json!({
                "idx":i,"symbol":format!("S{i}"),"mv":100,"pnl":1.+80.*i as f64/n as f64,
                "long":true,"restricted":false,"exposure":{"Equity":1},"ca":0,"fee":0
            })
        })
        .collect();
    let sources: BTreeMap<_, _> = (0..n).map(|i| (i, (format!("S{i}"), 10))).collect();
    let nav = 100 * n;
    json!({
        "etf":[],"stock":[],"trims":trims,"consolidations":[],"buys":[],
        "sources":sources,"classes":[{"name":"Equity","held":nav,"target":0.5,"forward":0.5}],
        "wealth":nav,"cash":0,"band":0.5,"floor":0,"equity_range":[0,nav-100*(n/3)-5],
        "simplification":0,"minimum_fee":0,"buy_rate":0,"buffer":0,"cash_drag":0,
        "rates":{"rate_st":0.3,"rate_lt":0.2,"cv_st":0,"cv_lt":0,
        "free_room":0,"gain_deferral_credit":0,"blended_gain_rate":0},"factors":[],"seconds":15
    })
}

fn run(value: Value) -> Value {
    serde_json::from_value::<Search>(value)
        .unwrap()
        .run()
        .unwrap()
}

#[test]
#[ignore = "requires installed HiGHS"]
fn native_closing_bound_covers_even_the_lots_excluded_by_a_trial_interval() {
    let mut request = lots(3);
    request["realization_range_usd"] = json!([36, 100]);
    let mut best = f64::INFINITY;
    for a in 0..=10 {
        for b in 0..=10 {
            for c in 0..=10 {
                if a + b + c >= 11 {
                    best = best.min(
                        0.02 * (a as f64
                            + (1. + 80. / 3.) * b as f64
                            + (1. + 160. / 3.) * c as f64),
                    );
                }
            }
        }
    }
    let trial = run(request.clone());
    assert!(trial["cost"].as_f64().unwrap() > best);
    request["fixed"] = json!({"sell_shares":{"0":10,"2":8},"buy_dollars":{},"consolidations":[]});
    let priced = run(request);
    let lower = priced["diagnostics"]["eligible_lower_bound"]
        .as_f64()
        .unwrap();
    let emitted = priced["cost"].as_f64().unwrap();
    assert!(lower <= best + 1e-6 && best - lower <= 0.2 + 1e-6);
    assert!((emitted - 0.02 * (10. + 8. * (1. + 160. / 3.))).abs() < 1e-6);
    assert!(emitted - best <= emitted - lower + 1e-6);
}

#[test]
#[ignore = "requires installed HiGHS"]
fn native_share_relaxation_can_be_tightened_at_violated_columns() {
    let mut m = Model::default();
    let shares = [m.var(0., 10., false), m.var(0., 10., false)];
    let mut total = shares[0].clone();
    total.add(&shares[1], 1.);
    m.constrain(&total, Some(12.5), None);
    let mut cost = total.clone();
    cost.add(&shares[1], 1.);
    let relaxed = m.solve(&cost, 2., 0.).unwrap();
    assert_eq!(relaxed.bound, Some(15.));
    // Restoring one share constraint moves the fractional remainder
    // to the other lot. Recheck all columns after each solve.
    let mut exact = relaxed;
    for expected in [15.5, 16.] {
        let mut restored = 0;
        for column in &shares {
            let q = column.eval(&exact.values);
            if (q - q.round()).abs() > 1e-6 {
                let integer = m.var(0., 10., true);
                m.equal(column, &integer);
                restored += 1;
            }
        }
        assert_eq!(restored, 1);
        exact = m.solve(&cost, 2., 0.).unwrap();
        assert_eq!(exact.cost, expected);
    }
    assert_eq!(exact.cost, 16.);
    assert_eq!(&exact.values[..2], &[10., 3.]);
}

#[test]
#[ignore = "explicit large invented lot measurement"]
fn large_invented_full_lot_bound() {
    let n = 5000;
    let result = run(lots(n));
    let diagnostics = &result["diagnostics"];
    let exact = (0..n / 3)
        .map(|i| 0.2 * (1. + 80. * i as f64 / n as f64))
        .sum::<f64>()
        + 0.02 * (1. + 80. * (n / 3) as f64 / n as f64);
    let bound = diagnostics["lower_bound"].as_f64().unwrap();
    assert_eq!(diagnostics["trim_lots"], n);
    assert!(bound <= exact + 1e-6);
    assert!((result["cost"].as_f64().unwrap() - exact).abs() < 0.20001);
    eprintln!("lots={n} optimum={exact} lower_bound={bound}");
}
