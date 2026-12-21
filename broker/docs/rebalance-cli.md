# `portfolio rebalance`

Goal-oriented commands that lead from collected inputs to a valid rebalance
proposal. They add no accounting, tax or exposure logic: each check calls the
loader, composition store or native readiness inspector that
already owns the rule. Nothing here exports or places orders.

The agent-facing instructions are in `operator/REBALANCE_AGENT.md`; `init`
copies them into each workspace as `AGENTS.md`.

## Starting

Set `IBKR_TRANSITION_CONFIG` and the applicable `MERRILLFRONT_*` locations
from the [runtime settings](../README.md#installed-runtime), then build the
native binaries before initializing a rebalance workspace.

```sh
portfolio rebalance --workspace /path/outside/the/software init --write
cd /path/outside/the/software && claude      # then say: start
```

Make a first pass with `status` and `check` only: it shows how far the real
data gets before anything is written. A stored fund file stays usable for as
long as the reader in use reads its retained download into the same holdings;
when it reads the download differently, `status` asks for the file to be
imported again.

## Goals

There are nine goals.

| # | Goal (`check` name) | Satisfied when |
|---|---|---|
| 1 | `portfolio` | Selected report loads, passes source evidence, and is within `max_data_staleness_days` |
| 2 | `compositions` | Every held or eligible equity fund and the benchmark has an accepted, fresh composition; every other equity holding is a listed direct company or an explicitly accepted unsourced fund |
| 3 | `bundle` | A frozen bundle of those funds is pinned, still fresh, and not behind the store |
| 4 | `identity` | `identifiers_only_v1`: every direct company has a CUSIP or SEDOL (unmatched stock is measured in goal 8) |
| 5 | `mandate` | Owner confirmed benchmark, target and identity basis, four sleeves, company band and any tolerances |
| 6 | `tax` | Tax profile and joint US/Canadian model load; owner confirmed the effective configuration |
| 7 | `market` | Frozen dated quotes exist for every eligible purchase |
| 8 | `readiness` | Native readiness accepts the assembled inputs with no blockers |
| 9 | `proposal` | A saved in-band, whole-share proposal from the rebalancing rule matches today's inputs exactly |

The trading settings in `config.yaml`, the rebalancing rule's among them, need no separate
confirmation: a proposal records them, and changing one makes the saved proposal
stale.

A goal whose dependencies are unmet is `waiting`. A satisfied goal expires with
its inputs (`expires_on`). Confirmations (5, 6) bind a fingerprint of what
was confirmed; any later change asks for a new confirmation. The tax
confirmation covers the stated tax facts. Year-to-date activity and the incomes
converted at a report's exchange rate are shown beside it and change with each
report without asking again. A proposal is bound to its evaluation date and to
every input fingerprint.

## Commands

All take `portfolio [--config-dir DIR] rebalance [--workspace DIR] [--as-of DATE]`,
and `--json` anywhere. The workspace may also come from `IBKR_REBALANCE_WORKSPACE`.
If `portfolio` is not on PATH, run `"$IBKR_TRANSITION_PYTHON" -m src.planner`
from `$IBKR_TRANSITION_APP_ROOT`.

| Command | Effect |
|---|---|
| `init` | Create the workspace |
| `status` | Check every goal; print the diagram or the full JSON |
| `check GOAL [--replay]` | One goal, by name or number; `--replay` runs the rule again on a proposal's pinned inputs and compares trades |
| `portfolio import REPORT.xml` | Validate a Flex XML; `--write` activates it via the shared importer |
| `compositions refresh \| import \| accept` | Maintain the composition store (network refresh: private runtime only) |
| `direct generate` | Write the direct-securities file from the report's own CUSIP/ISIN fields |
| `bundle freeze` | Freeze and pin the required funds |
| `mandate confirm`, `tax confirm` | Record an owner decision |
| `tax set` | Edit `tax_profile.yaml` after proving the planner loads it |
| `quotes freeze --from FILE` | Pin buy quotes from a file |
| `propose` | Readiness, the rule's basket, whole-share orders, emitted-trade review |

Every mutating command is a dry run without `--write`.
Trading-policy confirmations recorded by earlier versions stay in the workspace
and are no longer read.

Exit codes: `0` satisfied or done, `1` goal not satisfied, `2` could not run
(with `--json`, `{"error": …}`).

## Tolerances

All are optional flags of `mandate confirm`, absent unless the owner sets them,
enforced by the native engine and reported on every readiness check and proposal.

| Flag | Effect | Reported as |
|---|---|---|
| `--max-ignored-fund-weight W` | A fund whose share outside its published, weighted stocks (reserves, derivatives, weightless rows) is at most `W` is compared on its stocks alone. Above `W`, or with negative (financing) rows, it is not; a provider's cash, money-market and collateral rows count as one net amount. | `fund_normalized`, one per fund, with the share and dollars ignored |
| `--max-unidentified W` | Stock that cannot be matched to a company may total `W` of the portfolio. Each company's drift becomes an interval that must fit the band. | `uncertainty` intervals in the proposal |
| `--accept-unsourced SYMBOL` | A held fund with no usable holdings file counts wholly as unmatched stock (needs `--max-unidentified`). | `unsourced_accepted` |

`--target-basis` accepts `published_stock_only_v1`, which compares against the
benchmark's published stocks normalized to 100%. `--identity-basis` accepts
`identifiers_only_v1`, which matches by shared CUSIP issuer or SEDOL.

Public iShares CSV files carry no CUSIP or SEDOL, so under identifier matching
those funds count wholly as unmatched stock unless an identifier-bearing file
is imported.

Observed on public provider files (2026-09 to 2026-11): the share outside
weighted stocks was 0.3% to 2.1% for broad developed-market funds and 4.3% for
an emerging-markets fund. Those are observations, not recommended limits.

## Result shape

`check --json` returns one object; `status --json` returns `goals` (a list of
them), `complete`, `met`, `assessed` and `next_actions`.

| Field | Meaning |
|---|---|
| `status` | `satisfied`, `blocked`, `needs_user` or `waiting` |
| `findings[]` | `code`, `severity` (`information`/`caution`/`blocker`), `scope`, `message`, `evidence`, `next_action {actor, instruction, command?}` |
| `questions[]` | What only the owner can answer, with the command that records it |
| `unassessed[]` | Domains this check did not cover |
| `expires_on`, `fingerprint`, `depends_on`, `waiting_on`, `evidence`, `summary` | As named |

## Workspace

A directory outside both applications:

```
rebalance.json     manifest (below)
current.json       which record of each kind is selected
records/KIND/      immutable mandate, tax, bundle, quotes, proposal records
proposals/NAME/    proposal.json, review.json, readiness.json, composition-policy.json, configuration.json
AGENTS.md          operator instructions
```

```json
{"schema_version": 1, "kind": "rebalance_workspace",
 "composition": {"catalog": "…/catalog.json", "store": "…/store",
                 "direct_securities": "…/direct.json"},
 "additional_holdings": [{"symbol": "VTI", "asset_class": "Equity", "value_usd": "1000"},
                         {"symbol": "USD", "asset_class": "Cash", "value_usd": "500"}]}
```

Paths are absolute or relative to the workspace.

- `catalog`: registered fund sources and the owner's limits. Every field shown
  is required (background in `shared/docs/composition-maintenance.md`):

  ```json
  {"schema_version": 1,
   "sources": {"VT": {"provider": "vanguard", "page": "https://…", "url": "https://…",
                      "min_published_weight": 0.95, "max_turnover": 0.1}},
   "policy": {"max_checked_age_days": 7, "retry_after_days": 1,
              "max_holdings_age_days": {"vanguard": 40}}}
  ```

  Providers: `vanguard`, `ishares`, `schwab`. `page` is the provider page the
  file comes from. Use `"acquisition": "manual_file"` without `url` for a fund
  imported only from downloaded files. `min_published_weight` rejects a file
  whose weighted stocks total less; `max_turnover` quarantines a larger change
  between files; the `policy` ages decide when holdings lapse. All are owner
  decisions; the numbers above are placeholders, not recommendations.
- `store`: any directory; the first `compositions import --write` creates it.
- `direct_securities`: `[{"ticker": "…", "name": "…", "cusip": "…"}]` for companies
  held directly; `direct generate --write` creates it from the broker report.
- `additional_holdings`: other accounts included in exposure but never traded.
  `asset_class` is `Equity`, `Reit`, `Bond` or `Cash`; funds listed here need a composition too.
- Quote file for `quotes freeze --from`: `{"VTI": {"price": "100", "as_of": "2026-10-02"}}`.

New proposal directories use the evaluation date and full `run_id`. The run hash
covers the proposal and its evidence, including the effective configuration,
confirmations, frozen buy quotes, and software fingerprints. Older saved
directories keep their original names. A software change requires a fresh
proposal for the current-input check. `stats` reports the gains realized, losses
harvested and transaction cost of the booked orders.

The stable identity for comparing trades across runs is `trades_id`. `plan_id` is the existing review
identifier. Restoring a selected proposal preserves that identifier across processes. Goal 9 certifies the
company band only; sleeves left off target raise a `sleeves_off_target` caution.

## The rebalancing rule

`propose` takes its basket from a rule that Rust decides (`finplan-rebalance
propose`). The broker states every figure once, in one request: all the lots,
the lots the rule may sell, the quotes, the `rebalancing_rule` section, the cash,
the recent losses, the company evidence and the
tax context. Rust runs the rule, books the basket it chose on the shared books,
checks it and prices its tax, and replies with the basket and the receipt of that
booking. The plan's sales, orders, cost and allocation come from that reply.
Every company has one target: its
weight in the benchmark fund times the household's stock. The rule sells what is
held above a target, starting with the lots closest to their cost, and buys
only the benchmark fund and the bond fund, in whole shares. It sells whole
shares too, but for a full exit: a sale that leaves a security only parts of a
share sells every lot of it in full, parts of a share and lots under one share
included, and a walk closest to cost reaches a security held only in lots
under one share last and exits it. A security with a lot that is not offered,
that the wash-sale gate holds back or that waits for the long-term rate is
never exited. It runs three steps:

1. Band. When stock is outside its band the household trades to the nearer
   destination: above the band it sells stock and buys the bond fund, below it
   sells bonds and buys the benchmark fund.
2. Company limit. A company further from its policy target than the mandate's
   company band, above or below, is brought back to the band whatever the gain:
   a company above is sold, and a company below is raised by selling what holds
   least of it for the benchmark fund. This is the company review's measure.
3. Excess. More of a holding above target is sold, and the benchmark fund
   bought, only while each dollar of excess removed carries a gain or loss of at
   most `max_gain_per_excess`.

A directly held stock waits for the long-term rate: a gain lot that is not yet
long-term is not sold, and none is sold while the stock's last gain lot turns
long-term by December 31. Funds do not wait. Held-back stocks appear in
`deferred_consolidations`. The planner sends every lot with what it read, and
the rule, in Rust, offers no lot that cannot be sold: a non-tradable position,
a lot the caller blocked, a lot with no price, a symbol the policy's
`security_classes` does not class as stock, REIT or bond, and a lot
indistinguishable from an identical twin that has no broker lot reference (or
one shared by the lots split from one order). A lot of less than one share is
offered; the rule sells it only in a full exit. The rule also holds back a lot at a loss in either country whose
symbol, an equivalent or (for a Canadian loss) Canadian pool was acquired inside
the replacement window or is about to be bought. A loss realized in the last 30
days on the benchmark or bond fund, or on a security that lists one as a
replacement, stops the proposal with the fund and the first day it may be bought.

Cash. The household keeps `min_cash_reserve` and whatever the request says it
needs on hand beyond that (`cash_needed_usd`: bills due and the month's spending
less the income expected). Together they are the cash to keep, and no purchase
is paid out of it. The request also says whether the run is a review of the mix
(`review`). `propose` sends no cash needed and a review.

- More cash than that is spare. It stays where it is unless `invest_cash` is
  true. Then, below the band, it buys the benchmark fund before any bond lot is
  sold; what is left buys the benchmark fund until stock reaches the target, and
  the rest buys the bond fund. The purchases are sized at their limit prices, so
  about `limit_buffer` of the spare cash stays uninvested.
- With less cash than that, the basket raises the difference and does not
  reinvest it. This holds with nothing needed too: cash below
  `min_cash_reserve` is raised to the reserve, so a proposal can sell only to
  restore it. Above the band the stock the band sells for bonds counts first,
  so only the bond purchase is smaller and stock still ends at its destination.
  Nothing else the three steps sell counts: below the band the raise is added to
  the band's bond sale, and stock sold for the company limit or the excess still
  buys the benchmark fund, so that purchase is not made smaller. For what is still missing the rule sells
  bond lots, closest to their cost first, and then stock lots, closest to their
  cost first, in the least whole shares that cover it after the sales' own
  fees. When the bond lots run out, the cash comes before the purchase of
  stock, and `measures.band_shortfall_usd` says how far stock ends from its
  destination. Sales made only for cash have the reason `cash`. A lot held back
  for a loss or for the long-term rate is not sold. If the offered lots cannot
  raise it all, the basket sells what it can and `measures.cash_short_usd` says
  how much is missing; the proposal is not refused for that.
- A run that is not a review skips the three steps: it sells only to raise
  cash, and buys only with spare cash when `invest_cash` is true. When it can
  buy nothing (not a review, and no spare cash to invest), a recent loss on a
  fund does not stop it, and a lot at a loss is held back only for an
  acquisition already made inside the replacement window, not for a purchase
  that will not happen.

`measures.cash_raised_usd` is how far the cash rises from the opening to the
close at the limit prices when the account opens short. `measures.cash_to_stock_usd`
and `measures.cash_to_bond_usd` are the spare cash set out for each fund.

The owner states the settings in the `rebalancing_rule:` section of `config.yaml`.
The Rust parser (`finplan-rebalance`, operation `rebalancing_rule`) reads it, refuses
an unknown or missing key, and returns it with its SHA-256; Python keeps that mapping
and sends it unchanged, so the broker holds no copy of a setting. There are no
defaults. The mandate must state the same `target` and benchmark fund as the section.
The two `sheltered` orders name the accounts that exchange stock and bonds before
the taxable account trades; this command gives the rule no sheltered accounts, so
leave both orders empty here. `invest_cash: true` needs a `target` that is a whole number of
millionths.

```yaml
rebalancing_rule:
  schema_version: 1
  target: 0.80               # stock share of the household the policy aims at
  band:
    lower_trigger: 0.75      # stock share below which the band trades
    lower_destination: 0.78  # ... and the share it trades to
    upper_destination: 0.82  # share it trades to from above
    upper_trigger: 0.85      # stock share above which the band trades
  review_months: [6, 12]
  min_cash_reserve: 50       # USD cash the household keeps; cash below it is raised
  stock_fund: VTI            # the benchmark fund the rule buys
  bond_fund: VGSH            # the bond fund the rule buys
  fees:
    commission_per_share: 0.0035
    min_commission: 0.35
    spread_rate: 0.0001
    limit_buffer: 0.03
  max_gain_per_excess: 0.05  # most gain or loss per dollar of excess removed
  min_excess_share: 0.5      # least share of each dollar sold that must be excess
  trading_cost: 0.002        # allowance per dollar sold for spread and commission
  min_order_usd: 100         # smallest sale worth an order, per symbol
  invest_cash: false         # true: cash beyond the cash to keep buys the two funds
  sheltered: {buy_stock_order: [], sell_stock_order: []}
  cash_order: [taxable]      # the accounts that give the cash to keep, in turn
  replacements: {}           # securities the wash-sale checks treat as one, e.g. {VTI: [ITOT]}
```

`stock_fund` must be classified as stock and `bond_fund` as bonds. Both
need a frozen quote and are added to the purchase candidates. The planner
states no sheltered account, so `cash_order` names the taxable account alone:
`[taxable]`. The proposal's
`rule` field records the rule's measures, the companies it could not bring to
the limit and those below the minimum order. The company review still decides
whether the whole-share basket is inside the band. The receipt rejects a basket
outside it, and the command refuses with the receipt's message, which names the
companies.

## Not covered

- Tax-document intake.
- Why a basket misses the company band: the receipt's message is passed through unchanged.
- Funds whose stock weights sum above 100% (financing) are rejected by the
  parser; hold-and-accept them with `--accept-unsourced`.
- Balanced or target-date funds, a separate REIT sleeve, and providers other
  than Vanguard, iShares and Schwab.
- Other accounts can be included only by symbol and value (`additional_holdings`).
- The required-fund set is derived (equity funds held or eligible, plus the
  benchmark); native readiness remains the authority on sufficiency.
- Tests use invented inputs only. Passing them is not model validation.
