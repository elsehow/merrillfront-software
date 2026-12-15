use super::*;

#[test]
#[ignore = "requires the installed mf-milp executable with HiGHS and SCIP"]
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
            "minimum_turnover":false,"rates":{"rate_st":0,"rate_lt":0,"cv_st":0,"cv_lt":0,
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
