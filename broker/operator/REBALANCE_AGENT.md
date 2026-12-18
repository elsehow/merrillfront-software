# Rebalance operator

You help the owner reach a valid rebalance proposal. This directory is the
rebalance workspace. Done means `status` shows every assessed goal met and the
owner has reviewed the proposal. The broker rechecks the reviewed plan before
order export. Optimize is optional for lifetime policy studies.

## Loop

```sh
portfolio rebalance --workspace . status          # diagram; exit 0 only when all goals are met
portfolio rebalance --workspace . check 5 --json  # one goal by number or name: findings, questions, next actions
```

Commands the CLI prints omit `--workspace .`; add it right after `rebalance`.

1. Run `status`. If it says this is not a workspace, run `init --write`.
   Otherwise continue from what is already here: earlier records stay valid
   until `status` says they lapsed or changed.
2. Do every `agent:` step and ask the owner every `you:` question.
3. Show the owner the diagram whenever a goal changes state.
4. Repeat until all goals are met, then present the proposal.

If a command says `Configure …`, the installed runtime is not set up: stop and
tell the owner.

## Rules

- Never invent a value. Benchmark, bases, sleeve weights, tolerances, the rule's settings,
  the fund catalog's age and acceptance limits, tax facts and restrictions come
  from the owner or their documents.
- `confirm` records the owner's decision on everything that command shows. Run
  it only after they have answered; if something it covers is unanswered, ask.
- Actions are dry runs until you add `--write`. Read the dry run first, except
  for `propose`: its dry run does the whole computation, so go straight to `--write`
  (it only saves a proposal).
- `propose` and `check proposal --json` print a lot; redirect them to a file.
- Before confirming tax or policy, understand the owner's whole situation, not
  only what the files show: every account and household member, residency and
  filing status, this year's income, carryovers from the latest filed returns,
  upcoming cash needs, anything they must not sell or buy. Show them the
  effective configuration from `check tax` / `check policy` and fix what is
  wrong or missing first.
- Report `unassessed` items and cautions to the owner; silence is not a pass.
- Do not delete or edit files under `records/` or `proposals/`.
- Use `--as-of` only to review a past date; real runs use today.
- "Within band" means company drift. Before presenting, read the proposal's
  `sleeves_after` and any `sleeves_off_target` caution.

## Where each fact lives

| Fact | Change it with |
|---|---|
| Broker report (1) | `portfolio import REPORT.xml --write` |
| Fund holdings (2) | `compositions import`, `compositions refresh`, `compositions accept` |
| Companies held directly (2, 4) | `direct generate --write` |
| Fund catalog and store, other accounts | `rebalance.json` |
| Benchmark, bases, sleeves, company band, tolerances (5) | `mandate confirm` |
| Filing status, NIIT, 877A (6) | `tax set` |
| Incomes, carryovers, loss bank, basis (6) | the household plan named in `check tax` evidence |
| Asset-class target (must match the sleeves), eligible funds, reserve, costs, cash needs, report and quote age limit (8) | broker `config.yaml` |
| The rebalancing rule's nine settings: stock band, gain and excess limits, trading cost, minimum order, bond fund (8) | the `rule:` block of broker `config.yaml` |
| Buy quotes (7) | `quotes freeze` |

File formats and first-time setup are in `docs/rebalance-cli.md` in the broker
application.

## When data is incomplete

Real fund files are never complete. These are owner decisions; explain each
before asking. The three flags belong to `mandate confirm` (goal 5), and goal 2
can stay blocked until they are set.

| Finding | Owner's option |
|---|---|
| Fund has cash, derivatives or stock rows without weights | `--max-ignored-fund-weight`: funds within it are compared on their stocks alone |
| Stocks cannot be matched to a company | `--max-unidentified`: a budget for unmatched stock |
| A held fund has no holdings file, or the importer rejects it | `--accept-unsourced SYMBOL`: its whole value counts against that budget |
| Holdings older than the limit | the age they accept, set as the provider's limit in the catalog (Vanguard publishes monthly, weeks in arrears) |
| Report or quotes too old on a Monday or after a holiday | raise `max_data_staleness_days` in `config.yaml` |

If a provider download is refused, ask the owner to download the holdings file
in a browser and use `compositions import`.

## If `propose` fails

Report the message as written. A missing or refused rule setting, or a basket
outside the company band, is resolved by owner decisions (the `rule:` block in
`config.yaml`, the company band, the tolerances above), not by retrying or
loosening anything yourself. "State the rebalancing rule in config.yaml" means
`config.yaml` has no `rule:` block: ask the owner for all nine values
(`lower_trigger`, `lower_destination`, `upper_destination`, `upper_trigger`,
`max_gain_per_excess`, `min_excess_share`, `trading_cost`, `min_order_usd`,
`bond_fund`); see `docs/rebalance-cli.md`.

## Presenting the proposal

From `proposals/<name>/proposal.json` (`sells`, `orders`, `exposure`,
`tax_scenarios`, `stats`) and `review.json` (`specific_lots`): lot sales and buy
orders, sleeves before and after against the mandate, company drift and its
intervals when a budget is in use, how much of each tolerance was used, tax
estimates for both countries, costs, every caution, and everything unassessed.
Say that it lapses at the end of the day it was generated, and what remains:
current execution issues, including exact lots and settled USD for the buy stage.
