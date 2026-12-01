# Prioritized flexible spending

The `tpawg` strategy uses a heuristic spending rule for ordered flexible goals. It reserves the modeled remaining cost of each higher-priority goal before allocating funds to a lower-priority goal. Spending responds to financial wealth relative to an expected trajectory. The original `tpaw` strategy uses its upstream wealth-relative rule.

A goal needs a dated demand schedule and a priority. Amounts at each tier are incremental. For example, a first tier of $10,000 and a second tier of $15,000 request $25,000 in total. The spending policy sees the total schedule and its split by priority. The goal scorer assigns the amount actually withdrawn to the scheduled demands in priority order. A payment skipped in its scheduled month is foregone unless the plan explicitly schedules another opportunity to pay it.

Use the essential bucket for spending the plan aims to protect. Flexible goals can receive less than their scheduled amounts. The model's expected returns, future income and expense forecasts affect their affordability. The general spending ceiling controls withdrawals beyond the scheduled flexible goals. Set an explicit ceiling when extra withdrawals need to remain within named goals.

## Priorities and uncertainty

Priority is an ordering of modeled funding demands. It does not insure a later goal against investment losses. Funding a lower-priority payment today reduces real assets and can reduce a higher-priority payment later after poor returns. Per-priority expected trajectories and shadow portfolios remove particular dependencies between goals' market-response baselines; they do not eliminate this financial tradeoff.

The essential reserve is also model-dependent. Losses, changes in earnings, unexpected costs, taxes and forecast errors can leave essentials unfunded. A hard guarantee would require a separately specified liability-matching or insurance mechanism. Compare protected-spending failures, the amount and timing delivered to each claimant, and lower-tail outcomes. Complete-goal frequency alone does not capture the value of a flexible gift or a partial payment.

The rule's behavior is a policy choice. It has no general optimality guarantee. In particular, excluding future income from the market-surprise denominator changes how the strategy responds to returns. An affordable goal can receive different funding under `tpaw` and `tpawg`.

## Allocation and changing plans

`TpawSpendFixedAlloc` supports using the spending policy with a fixed savings allocation. The allocation enters actual returns, expected wealth and priority-goal shadow portfolios. Future earnings must not cause a declared fixed financial allocation to take leveraged equity exposure. Synthetic regression checks cover both the account-return calculation and expected goal baselines.

The construction-time priority demand schedules and priority baselines are frozen for a run. The strategy recomputes the main remaining income and expense forecast when live cash flows change. Goal priorities and their remaining demand are not fully rebuilt by that mechanism. Prepare a revised plan when a life event changes the goals themselves. A study holding the dated goals fixed cannot establish how the policy handles every possible change in family circumstances.

With fixed allocation, a zero general-spending ceiling and fixed dated demands, changing risk aversion can have little or no effect on spending. Check the actual policy response before treating that parameter as an effective spending-control setting.
