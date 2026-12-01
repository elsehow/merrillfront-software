# Household check-in

The check-in combines cash-flow review and the adopted household allocation policy in a single screen. Its private adapter provides observed holdings, a dated cash budget, an exchange rate, funding and allocation rules, and a retirement-withdrawal rule. The same assessment powers the browser and the private CLI. The separate saved broker proposal remains available at `/rebalance/`.

Open the check-in with take-home earnings and household spending for the year to date or the trailing twelve months. The windows end at the last completed month. Compare either window or both. Report spending net of refunds and exclude transfers, investment purchases and the separately modeled tax bill. Exclude investment payouts from earnings.

For monthly CSV import use one total per month and currency. A zero reports a completed month with no activity. An absent month is unknown. The optional USD-per-unit column supplies the observed exchange rate. A complete window replaces its manual entries. The server saves only the resulting totals when the user explicitly saves a check-in.

```csv
month,currency,net_income,spending,usd_per_unit
2030-01,USD,4600,3200,1
2030-01,CAD,1100,400,0.74
```

A budget change records a difference from the adopted budget. One-time items use a payment date, recurring adjustments use inclusive start and end months, and a blank end month continues the adjustment. A payment entered for today is treated as unposted. It changes cash and household assets before the allocation review. A sale of bonds for cash is an internal transfer. When current spending also requires selling equities, the review flags the remaining funding need for taxable-lot analysis before sizing sheltered exchanges.

The forecast covers the rest of this month and twelve full months. Later funding needs are dated estimates. Scheduled reviews remain due until explicitly marked complete. Fresh balances are required for a sheltered switch, and the user can request an earlier review after a material change. Saved assumptions are private. Actual totals expire when their window changes, and an early-review request applies only on its stated date.

A private adapter may also declare the columns of a family cash-flow spreadsheet. Upload its unmodified CSV using the same form. The importer reconciles individual and shared spending to household outflow, skips partial or future months, and retains the source digest and component totals. Contributor income columns can have different tax bases and stay labeled individually. A dated receipt appears separately from work income and investment payouts.

For a source that records spending on the first of the following month, set `cash_sheet.spending_recorded_months_later` to 1. Income columns retain their labeled month. The default is 0.

## Comparing lifetime policies

A household adapter can pass a `policy_comparison` callback to the review application. The check-in then links to **Compare lifetime policies** at `/policies/`. The page compares fixed 90/10, fixed 80/20 and adaptive TPAW against one dated budget on paired paths. Controls change risk aversion, the bond-return assumption, the tax assumption and whether TPAW spends surplus. The URL preserves the choices. Check the study date after importing a new workbook.

The shared command is `finplan tpaw-preview compare-policies --request FILE`. The request contains real opening wealth, monthly income, core spending, flexible spending, gifts, previously scheduled taxes, paired real monthly total returns, annual per-sleeve distribution charges, an optional common annual return charge, risk aversion, path count, block length and seed. The boolean `planned_spending` caps TPAW spending at the scheduled budget. Results include the input digest and per-policy funding counts, spending shortfalls, surplus consumption, taxes on distributions and ending wealth. The private adapter owns the input files and cache. Fixed policies use monthly target weights. All arms share a pooled balance with scheduled bills, core spending and gifts paid in that order before flexible spending.
