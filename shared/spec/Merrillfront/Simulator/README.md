# Simulator: a household, month by month

What happens to the household and its books, and how a policy is run a month
at a time. The simulator layer may import every other layer. Its centre is the
step (`Step/Spec.lean`): one month of the household, which a run repeats.
There is no scoring in the spec: each month's report carries what a consumer
needs to summarize a path without working out tax or cash again, and
summaries are outside the spec.

| File | What it is |
| --- | --- |
| `Register/Spec.lean`, `Register/Examples.lean` | Matching losses on the household's books, taxpayer by taxpayer: settling, trades and booking a dated history, with each member's record tied to what the books report and every deferral tied to its sale. Every official wash-sale example, Canada's rules on invented trades with each spouse's loss their own, and what each country taxes of each member's record. |
| `Death/Spec.lean`, `Death/Examples.lean` | What a death does to the household: each country's rule on the books, the shares and the holdings passing, never refused. Births and marriages in the examples. |
| `Life/Spec.lean` | A life event on the household: a death on the books, then everyone's facts as the event leaves them. |
| `Funding/Spec.lean`, `Funding/Examples.lean` | Paying a need out of a list of accounts, in order, on the books. |
| `Funding/Proportional.lean` | Paying a need in proportion to the listed cash balances, with exact residual cents and a proved withdrawal history. |
| `Funding/CashOrder.lean`, `Funding/CashOrderExample.lean` | What the household's rule takes from the sheltered accounts toward the cash to keep: in order, the smallest gross whose net covers what is missing, from cash, then bonds, then stock; the translated Rust gives it. |
| `Funding/HouseholdRule.lean`, `Funding/HouseholdRuleProof.lean`, `Funding/HouseholdRuleDecides.lean`, `Funding/HouseholdRuleExample.lean` | The household's whole rule, in words and as conditions on a basket: one request has one right basket, and the translated Rust gives it (`one_basket`), or says why it gives none; an invented household is worked through it. |
| `Funding/HouseholdAnswer.lean` | Which lots the rule is asked about: those that could only be sold at a loss the wash-sale rules bar are held back. Proves that the translated Rust gives the one right basket of the first asking when no sale of it could be at such a loss, and otherwise that of a second with more held back, of which none could be (`one_answer`). |
| `Funding/HouseholdExits.lean` | Proves that a right basket sells no more of a lot than is left, and part of a share only of a security whose lots are all offered and sold in full (`sold_whole`). It takes every offered lot to have a price above zero. |
| `Funding/Sales.lean` | Selling priced lots from eligible accounts until their cash can pay the need, booking the dated realizations and funding from the resulting cash. |
| `Run/Spec.lean`, `Run/Examples.lean` | A run: a policy choosing each month's actions from what is known, and the step under the law of the month's tax year; paired runs of several policies. |
| `Run/Monthly.lean`, `Run/MonthlyProof.lean` | The translated production monthly driver and scheduled callbacks, with the shared proof of phase order, state threading, refusal and early stopping. |
| `Run/Scheduled.lean` | The scheduled production callbacks agree with the specified phases. The run replays journal entries under the ledger operation contracts. |
| `Run/HoldingsJournal.lean` | Journal correspondence for individual integer lot book postings, including the translated sale and sweep. |
| `Run/ShardedHoldings.lean` | The translated scheduled sale step clips the requested shares and posts a sale and sweep in the routed book. The translated refresh reads that book's Canadian pool entry and preserves the indexed totals. |
| `Run/Liquidation.lean` | The translated liquidation loop visits active tickets in order, threads the sale postings and receipt observer, and conserves a limited share request under the operation contracts. |
| `Run/IndexedLiquidation.lean` | The translated ticket reads its stored lot address. The proof routes each sale and preserves the shard and slot index through the whole liquidation. |
| `Run/LiveLiquidation.lean` | Each sale changes the share quantity at its selected slot. With live and distinct opening tickets, a full sale exhausts the prefix and a limited sale leaves every retained slot live. |
| `Step/Parts.lean` | The actions and reports of the month, and how each part moves the books. |
| `Step/Rebalance.lean` | Sell permitted lots, move cash, pay the basket fee and buy permitted securities. A refusal discards the whole basket. |
| `Step/Spec.lean`, `Step/Examples.lean` | The step: what comes from outside in a month, what a household chooses, what the step reports, and a month of the household, each country's tax paid by instalments and a balance on its law's days; its books balancing, month by month and over a run. |
| `Tax/Spec.lean`, `Tax/Examples.lean` | The tax engine the step pays by, for a household the US and Canada both tax: the year's returns read from what the household keeps (`Household.assess`), and from the year's reports alone. A worked year, every figure checked by hand. |
| `Tax/SaleExamples.lean` | Each sale paired, read from what the household keeps: a short-term gain taxed as one, and a gain and a loss on two sales each sourced on its own, against the record read alone. |
| `Tax/Wages.lean` | Each person’s gross wages in a year from dated payments. A branch keeps earlier earnings and adds only its own subsequent pay. |

## The production monthly driver

The [shared Rust driver](../../../crates/sim/src/runner/monthly.rs) passes
state through decision, draw, the month on the books and close in that order.
[`MonthlyProof.lean`](Run/MonthlyProof.lean) proves this sequence against the
Aeneas translation. If a phase returns a refusal, the driver keeps the
state left by that phase and returns without calling another phase.
The horizon loop visits the half-open range of absolute month indices,
starts each callback from the previous callback's state and counts a
completed month once even when its observer stops the run.

The [scheduled account adapter](../../../crates/sim/src/runner/accounts.rs)
uses the shared driver to budget against the opening book, draw returns,
review the opening allocation given the month's spending, pay spending, apply
growth and close the month.
Aeneas translates the [scheduled callback and its phases](../../../crates/sim/src/runner/accounts/turn.rs)
along with the shared driver. [`Scheduled.lean`](Run/Scheduled.lean) proves
that the callback passes the opening book to allocation and budget, samples
the market after budget, gives the review the budget's spending and nothing
else of the draw, and observes the closed receipt and the closed book. Settlement records wages and income before payment and grows the
book after successful payment. Close applies death postings before assessment
and updates the terminal mark after assessment.

`Monthly.Scheduled.advance_books_balance` requires journal correspondence
for each mutable ledger operation. Under those contracts it proves that the
run, including an observer stop or a refusal, replays the accepted entries
and reconciles cash plus basis in each country. The contract is
assumed. A month that ran is proved to leave a ledger that holds a state with
the invariants ([`FinishMonth.lean`](Ledger/FinishMonth.lean), `month_called`);
that a month the ledger refuses keeps them is **not proved**. Nothing uses the
ledger afterwards: a refusal ends the run with an error, and with it the
comparison the run is part of. The [holdings proofs](Run/HoldingsJournal.lean)
show that an individual represented book accepts the given acquisition, sale
and sweep, cost rebase, transfer at death and retitling as journal entries
under their input bounds. The [sharded holdings proof](Run/ShardedHoldings.lean)
uses the production sale step in [the lot index](../../rust/src/lots.rs).
Given a selected lot, it proves quantity clipping, an unchanged book vector
for a zero take, and a sale and sweep in exactly the routed shard for a
positive take. The closing book supplies the replacement Canadian pool
entry and the refresh preserves the sum of pool shares and basis when the
opening index agrees with the books and the new totals fit.

The [liquidation proof](Run/Liquidation.lean) checks that the loop visits
tickets from the end of the active list, removes exhausted tickets by
advancing its prefix boundary, and retains the ticket after a partial
sale. In limited mode the sold shares plus the remaining request equal
the opening request. In full mode each accepted sale exhausts its ticket
and leaves the request unchanged. The [indexed liquidation proof](Run/IndexedLiquidation.lean)
derives each sale's route and the remaining prefix's readiness from the
opening index. The index requires represented shards with zero book cash
and active tickets pointing to allocated slots. A sale and sweep preserve
the number of accounts and slots, so the closing index holds for later
sales, including when a partial sale leaves its ticket in place.

The receipt observer contract starts from an invariant on its state and
the active prefix. It covers calls with the selected ticket, the exact
receipt and changed books returned by a successful sale, and the matching
journal posting. The observer restores its state invariant for the
retained prefix. The concrete cache and receipt processing still need to
establish that invariant and contract. The rounded price callback supplies
its integer result under a separate contract.

The [live liquidation proof](Run/LiveLiquidation.lean) adds one opening
condition. The active tickets must address distinct physical slots, each
holding positive shares. Full mode then sells each ticket's opening
quantity in descending ticket order and leaves no active tickets. Limited
mode ends when the integer share request is filled or the tickets run out. If a partial
sale leaves a ticket in place, it still holds positive shares.

Maintaining the ticket ordering by basis, establishing the whole-ledger
contracts and the opening index after acquisitions and inheritance, and
converting the market's floating-point figures to the integer postings
remain proof obligations.

The scheduled Rust tests check the adapter's actual ledger and receipts
against invented balances and lots. They cover carrying the spent and marked
lots into the next month, reporting an unpaid assessment once as it carries
forward, and the ledger left by review and observer refusals.

From the repository root, regenerate the translation with the Charon and
Aeneas bundle pinned in the Lean manifest. Set `AENEAS_HOME` if the bundle
is installed outside `~/.local/aeneas`.

```sh
sh shared/spec/Merrillfront/Simulator/Run/extract.sh
cd shared/spec
LEAN_NUM_THREADS=2 lake build Merrillfront.Simulator.Run.Scheduled Merrillfront.Simulator.Run.LiveLiquidation
```

Rust tests check the recorded hashes of the driver, the scheduled account
phases, the adapter wiring and their translations.

## The household

The household (`../Household/README.md`) is the simulator's state: each
person's facts and heirs, the books (the holdings, with each account's
wrapper and holding, and each country's record of each person) and the
register beside them. Everything a theorem needs to stay true is in its type:
nothing held is negative, no block is empty, every record agrees with the
holdings, no acquisition has used more shares than it acquired, no loss has
more shares matched than it sold, and no one is their own heir or spouse.

Every event is a history of the books' own operations (`../Core/README.md`,
"The books"), booked with the register beside it, so what is proved of the
books holds of every event and of a month: trades and their matches, the
spending's withdrawals, and a death's step-ups, deemed sales, passing shares
and retitled accounts. Only a death changes how an account is held
(`Books.Op.retitle`), only a life event changes a person's facts, and nothing
changes a wrapper or anyone's heirs (`Books.wrapper_run`,
`Books.holding_run`, `step_household`).

## Time

How time enters the spec. Each choice is made in Lean only as far as a
theorem uses it; the rest says what later items will add, and how.

**A date is a calendar date and a day count, proved to agree**
(`../Core/README.md`, "Dates"). The day count makes adding days and windows
arithmetic, and the calendar names a year or a month. It costs the proof of
the correspondence, about a hundred lines. Rejected: a day count alone,
which needs the calendar anyway to name a year or a month; a calendar date
alone, which would make every window proof a case analysis on month lengths;
times of day and time zones, which nothing reads.

**The simulator steps a month at a time.** A scenario is
what comes from outside in each month (`Scenario`), generated outside the
spec; a path is the household's life over it, month by month (`Path`): the
household, the actions, what came from outside and the report, as in a Monte
Carlo path. A scenario's months are the plan's: one drawn from history runs in the
plan's own months, under the law of the plan's years. Within a month, events
are a history in the order they happen: the actions chosen at its start, then
what comes from outside, by date, and events on one date in the order they were
made, which the list records: Treas. Reg. §1.1091-1(b) takes losses in the
order of their sales, those of one day included. The books' histories are
already ordered lists, so every theorem about them holds of a month's. Dates
come on trades: the register beside the books runs a dated history of
trades, in date order, and the history it runs on the books is of the books'
own operations, undated, so `run_balances` holds of it (`Register/Spec.lean`).
Rejected: steps a day long, which production does not take and nothing
needs; and a date on every operation of the books, which would change the
core for what only the register reads.

**A date's tax year is its calendar year**, and a month lies in one tax
year, so a step runs under one year's law (`../Law/README.md`, "Which year's
law").

**The step is told the law of its month's tax year, by its type**: `Step`
takes `Law month.taxYear`, and a `TaxTreatment 2027` is not a `TaxTreatment
2026`. So no event can take another year's law.

**The law in force is in the past.** A run starts from the law of every tax
year as it stands at the opening: the law of the year the run opens in (the
opening's `tax_year`), later years assumed from it. A month's
outside events may carry enactments (`Enactment`: a country, a tax year and
its treatment, rates and all), in force from the next month on
(`Outside.enact`): the law in force for a year is the latest enactment for it
announced before the month (`Enactment.amend_self`), or else the opening's
(`Enactment.amend_other`). It is part of what has happened so far
(`SoFar.law`), so a policy knows the law it acts under and never a later
change, and it depends on the opening and the scenario alone, so paired runs
share one law path on each seed (`Run.soFar_law`). Every theorem about a run
holds for any law path. Rejected: the law of every year fixed for the run,
which can say nothing of a change announced along the way; and law in the
scenario's month, which a step would read before a policy could. A rule that reaches across
the end of a year says which year's law decides it: a loss is decided under
the law of its sale's tax year, which its record carries, so a December sale
matched in January takes December's law, and the step of January need be
told only January's (`Register/Spec.lean`).

**A policy is a function of what the household could know** at the start of
a month (`SoFar`): which month it is, the household as it is, and every month
before as it went, with the actions taken, what came from outside and what was
reported.
It is given nothing else, so look-ahead cannot be written down, and a theorem
says a run hands it no future and all of the past. A strategy that remembers
needs no memory of its own: what it would remember is a function of that past.
The price is a rule for the household: it holds only what the household knows,
and anything it cannot know yet comes from outside in a later month. A
policy sees none of its own month: anything it needs at the start of a month
comes from earlier months or the plan. Rejected: a policy given the whole scenario, with a condition that
it not look ahead, which every policy would have to be proved to meet; and a
policy with a memory of its own, which adds a type and proves nothing more.

**Facts that change over time are state, changed by life events.** Each
person's facts stand in the household as they are now: whether they are a
member, whom they married, and what each country's law reads of them
(`Facts`, `../Law/Life.lean`). A life event (`LifeEvent`: a person, a day and
a birth, death, marriage or change of status) is the scenario's, among what comes from
outside in its month, and only a life event changes the facts: at the end of
a month they are the facts at its start, changed by each of its events in turn
(`step_household`). A rule that reads a fact "as it stood immediately before"
a death reads the household before the death, as each country's rule at a
death does. Looking up the facts on an earlier date means looking back through
the past. The scenario supplies the status in force from
a move, naturalization or election. The US and Canada each read the new
facts (`../Law/Residence.lean`). This updates the facts used at a subsequent
death. A part-year return and a deemed sale on departure remain separate.
Rejected: facts as a function of the
date inside the household, which would let a policy read a change the
household could not yet know; and a spouse given once for the run, which a
marriage or a death would leave wrong.

**An action carries the day it is taken** (`Action.date`), and the step
refuses a basket, the contributions and the withdrawals of an action dated
outside its month, and reports each refused. Its spending is dated on its
day too, so what its withdrawals deposit that day pays for it, or on the
first of the month if the action is dated outside it.

## A run, a month at a time

`Run/Spec.lean` runs a policy over a scenario, and the run gives a path
(`Run.path`). At the start of each month the policy (`Policy`) chooses the
household's actions from everything that has happened so far (`SoFar`). The
step (`Step`), which is trusted, takes the month, the law of its tax year,
the household at its start, the actions and what came from outside, and
gives the household at its end and a report. The month as it went (`Lived`:
the household at its start, the actions, what came from outside and the
report) is added to the path so far, and the next month begins
(`Run.soFar`). The step is never refused: an action it cannot carry out is
for it to report, as funding reports what it cannot pay.

Policies are compared in paired runs (`Paired`): the step, how a month's
events enact law, the law of every tax year at the opening, the first month,
the opening household and a scenario for each seed are fixed once, so every
candidate runs over each seed's one scenario from one opening, under one law
path.

| Claim | Where |
| --- | --- |
| A policy sees only the past. Two scenarios that agree before month `t` give the same knowledge at the start of month `t`: the same household, and every month before it gone the same way. So every policy takes the same actions in month `t` and in every month before it. | `Run.soFar_agree`, `Run.nonAnticipating` |
| It sees all of the past. At the start of month `t` it knows it is month `t` of the plan, and what came from outside in every month before, in order. | `Run.soFar_month`, `Run.soFar_outside` |
| What has happened so far is the path so far: the first `t` months of the path, in order. | `Run.soFar_past` |
| Each month of a run is a step from the household the run is in at its start, so what every step does, a run does month by month. | `Run.path_step` |
| Paired runs are fair: each candidate's path depends only on its own policy and the shared opening and scenario. Two candidates that choose by the same policy give the same path on every seed. | `Paired.path_fair` |
| The law in force at the start of month `t` is the opening's, amended by the outside events of the months before `t`, in order, whatever the policy; each month's step runs under it. So no step reads law announced in its own month or later, and every candidate runs under the same law. | `Run.soFar_law`, `Run.path_step` |

The second gives the first its meaning: a policy told nothing would not look
ahead either.

`Run/Examples.lean` runs an invented household with one account from November
2026, spending at the start of each month what the last month paid. November
and December run under 2026's law, as enacted, and January under 2027's,
assumed. Two scenarios that agree until a raise in January give the same
knowledge at the start of January, so the same spending, $3,000, and differ in
February. Spending in January what January will pay looks ahead: claiming it
does not fails.

## A death

`Death/Spec.lean` says what a death does. A death (`Death`) names who died,
the spouse who survives them if one does, and the heirs. The household's
facts say both (`Household.death`): the spouse is the person the dead person
married, if they are a member (`Household.survivor`); the heirs are those of
the household's heirs who are members, in their shares, or the heirs as named
if none is (`Household.heirsOf`). Neither the spouse nor an heir can be the
person who died.

The dead person's share of every account passes as the account is held
(`Death.successorsOf`). Held jointly with right of survivorship, it passes to
the surviving joint owners, by survivorship, each taking an equal part: that
is the nature of joint tenancy, and no will or beneficiary designation
changes it. The default for an account held alone or in common is the
surviving spouse, then the named heirs in their shares (`Death.pass`).
Either way the share passes as `Ownership.passTo` passes it, with nothing
rounded, and a joint holding stays joint while two owners or more are left
(`Death.passHolding`).

`Death.toRecipients` and `Household.dieWith` accept an externally resolved
bequest for property held alone or in common. A recipient outside the
household can hold their specified share and basis in the books. The
worked case transfers six of eight shares to an outside co-heir, along
with their $120.00 basis in both countries. The decedent's Canadian deemed
gain remains on the decedent's dated record. Joint property still uses
survivorship, and this calculation leaves the interpretation of a will or
beneficiary designation to the caller. [ITA s. 70(5)(a), (b)](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-70.html).
[IRC §1014(a), (b)(1)](https://www.govinfo.gov/link/uscode/26/1014?link-type=html).

A death is one history on the books (`Household.die`), in three parts:

1. **Each country's rule on the shares that stay** (`TaxTreatment.atDeathOn`,
   `../Law/README.md`), at its legal moment of the death: it reads the facts
   as they stood immediately before the death, or as the death leaves them
   (`Household.factsAt`). Every country applies its rule, whether or not it
   taxes the person who died. In every account the country does not shelter,
   each survivor's shares it counts as the dead person's (`TaxTreatment.counts`:
   the US counts a married couple's joint account as half each whatever each
   furnished, so a survivor who furnished more has some of theirs counted)
   are given their value at the day's quote, counted in the country's own
   currency (the value in cents, counted at the country's rate of the day, as
   a trade's proceeds are: `Outside.counted`), by a step-up or a deemed sale,
   each amount worked out once for the key and set on whole records (a deemed
   sale's value on the dead person's record under the key; a step-up's by the
   law's one formula on the whole lot, `Passing.stepped`, by the fraction of it
   the law counts and not a number of whole shares (`Passing.sum_countedParts`), divided among the
   members whose shares are counted), unless its rule carries the share over (`TaxTreatment.atDeath`). The rule
   is told the status of the person who died and of their spouse for its
   purposes, if that spouse survives them and the share passes to them alone
   (`TaxTreatment.passing`): a share that passes by survivorship to another
   joint owner does not pass to the spouse, even when one survives. A
   member's counted shares under one key are given their value at once, so
   under a pool the gain is the shares' value less their cost as s. 47(1)
   averages it.
2. **The shares pass, in this order** (`Household.dieWith`): first the blocks no
   country deems sold, which leave the dead person's pool at its average cost
   before the death (s. 70(6)(d)(ii)); then each country's deemed sales
   (`TaxTreatment.atDeathOn`), on what is left of the dead person's record
   under the key, which they now reach whole; then the blocks deemed sold,
   which carry the cost just set (ITA s. 70(5)(b)); then each country's
   step-ups (`TaxTreatment.steppedOn`), on the whole records of those who
   acquired the shares, each lot's cost by the law's one formula
   (`Passing.stepped`). The passing (`Books.pass`) values nothing: shares leave
   the dead person's record with their cost and enter each successor's at it.
   A deemed sale's gain is recorded on the day of the death in the account it
   is realized in. Taken out of a pool, shares take its average cost (T4037:
   "Dispositions of identical properties do not affect the ACB"). The order is
   consistent where each block is deemed sold by every country that reaches it
   or by none (`SoleDeemer`).
3. **The blocks stepped up whole are held from the death, and the holdings
   pass.** A block some country steps up whole (`TaxTreatment.stepsWhole`:
   all of it counted as the dead person's) is held from the inherited
   start, the day before the death's date a year earlier, if that is before
   its date (`Household.holds`, `Books.Op.hold`; IRC §1223(9)), so a sale of
   it from the death on is long-term; a block stepped up in part, as the
   joint block a spouse survives, keeps its date for all its shares, as the
   ledger does, which `../Law/README.md` lists among what is left out. Then
   every account comes to be held as its holding passes
   (`Books.Op.retitle`).

| Claim | Where |
| --- | --- |
| After a death the dead person owns nothing. They are no owner of any account, so no part of any income is divided to them. | `Death.pass_died`, `Death.passHolding_died` |
| Their share of an account passes as the account is held. Every other member's share is what it was, plus their share of whoever takes it times the dead person's share: the surviving joint owners alike, by survivorship, of a joint account, and the successors of one held alone or in common. | `Death.pass_share`, `Death.passHolding_share`, `Death.ownership_passHolding` |
| No owner is counted more shares of a block than they hold, so a country's rule at a death is never refused. | `Passing.counted_le`, `TaxTreatment.atDeathOn_setsCost` |
| The dead person's shares of a block pass at what they carry: in each country, the value its rule gives those it counts as theirs, and for the rest their part of the cost their record held them at, in proportion; passing realizes nothing for anyone else. | `Books.pass_entered`, `Household.run_passing` |
| A death is never refused. Its history runs on the books from the household before it; it deposits, withdraws and receives nothing, so each country's books balance by what it stepped up and realized (`Books.run_balances`); each person's record grows by exactly the gains it reports them realizing; each account is held as its holding passes; and the heirs, every wrapper and the losses and acquisitions to be matched stay as they were. | `Household.rules_setsCost`, `Household.die_spec`, `Household.die_isSome` |
| The same accounting statement holds for an explicitly resolved bequest, including a recipient outside the household. | `Household.dieWith_spec` |
| A life event, for every treatment: at a death every country applies its own rule to the shares it counts as the dead person's, reading the facts at its legal moment, and then the shares and holdings pass; any other event runs nothing on the books. Nothing else changes: the facts are as the event leaves them (only its own people's), and the heirs, every wrapper and the losses and acquisitions to be matched are as they were; the register records exactly the gains reported. | `Household.live_spec`, `LifeEvent.apply_other`, `LifeEvent.apply_status` |

An estate that holds property after death needs its own owner and return
identity. The decedent's final return accounts for the deemed disposition.
The estate's return accounts for income and disposals during administration.
In Canada, s. 104(1) includes estates in the trust rules and s. 104(2)
assesses the trust's property separately from the legal representative's
own income tax. The estate's later distribution and the beneficiary's
receipt are a second event with their own basis rule. [ITA s. 104(1), (2)](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-104.html).
[ITA s. 107(2)](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-107.html).
[IRS Publication 559 (2025), Property Distributed in Kind](https://www.irs.gov/publications/p559).

A Canadian testamentary spouse trust requires an account recipient of its
own and eligibility for each property. The trust must meet the residence,
vesting and exclusive-benefit conditions of s. 70(6)(b), and the legal
representative may elect out by property under s. 70(6.2). The explicit
bequest path supplies ownership for a common set of recipients. Routing
different properties through an estate or trust and assessing their
separate returns require a property-specific transition. [ITA ss. 70(6), (6.2)](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-70.html).
[CRA Income Tax Folio S6-F4-C1, effective March 17, 2023](https://www.canada.ca/en/revenue-agency/services/tax/technical-information/income-tax/income-tax-folios-index/series-6-trusts/folio-4-testamentary-trusts/income-tax-folio-s6-f4-c1-testamentary-spouse-common-law-partner-trusts.html).

Some choices:

* **Key by key for the shares that stay, block by block for those that pass.**
  A pool holds every block of a security in the accounts a country pools.
  Giving each block's shares their value in the pool in turn would put one
  block's value into the pool's cost before the next block's shares take
  theirs, and misstate the gain (`Death/Examples.lean`, "Two blocks of one
  fund"); so a survivor's counted shares, which stay in their pool, are
  rebased once under each key. The dead person's leave their pool as each
  block passes, at its average, which taking does not change, and go to the
  successors at their value or their cost, so no value enters the pool and
  each successor takes what the law gives them (`Death/Examples.lean`, "A
  pool reached in part").
* **A survivor's pooled gain in one account.** A deemed sale of a survivor's
  counted shares under a pool is recorded in the first account, in the
  household's order, that holds some of them. It is one the country does not
  shelter, so what the country taxes is the same whichever it is.
* **Every account is visited.** A death's history visits every account of
  the household (`FinEnum`), so none can be missed.
* **Each country its own view.** The weights that divide an account's income
  say who owns it after a death. Each country counts the account's blocks
  from each owner's shares by its own rule, and of its count only the shares
  it treats as the dead person's are given their value.
* **Survivors alike.** Joint tenants hold equal undivided interests, so a
  dead joint owner's share is divided equally among the surviving joint
  owners, whatever each furnished. Their own weights, what each furnished,
  are kept.

`Death/Examples.lean` runs the invented household of
`../Household/Examples.lean` through its deaths, on its books: two blocks in
the brokerage, of 10 and 20 shares, Ada holding 2.5 and 5 of them (her quarter), an RRSP and a TFSA. At Ada's death the US counts the
brokerage as half each, a qualified joint interest (§2040(b)), and steps up
half of each block, $150 and $250; Canada rolls her shares over to Ben and
changes nothing. Ben's basis of the first block is then his $300 of its $600
plus her $450 of its $900. Were Ben not a US citizen, the US would step up only
the shares she furnished (§2040(a), §2056(d)), $60 and $125; were Ben, or Ada,
resident in the US, or had her legal representative elected out, Canada would
deem her shares sold (70(5)), $20 and $50. Held jointly by Ada and Cy, her half
passes to Cy and Canada deems it sold, $50 and $100. Were checking instead
held jointly by Ada and Cy, with index fund shares beside the brokerage's,
Canada would reach her pool of 7 shares, $700 at $100 each, only in part: Cy
takes her 5 in checking at their $450 value, she realizing a $50 loss, and
Ben her 2 in the brokerage at their $200 cost to her, the pool's average, not
$464.28 and $185.72, the average of the two. The RRSP keeps its basis
in both, though the account passes; under a treatment that sheltered nothing,
the US would step it up too. At Ben's death, with no spouse surviving,
everything passes to the children: the US steps up every block it does not
shelter, the TFSA's among them, and Canada deems the brokerage's blocks sold,
$100 and $200, recorded on the day he died, and leaves the TFSA alone. Two
blocks of one fund in Canada give the pool's $200 loss, not the $150 that
rebasing block by block within the pool would. Life events change who survives and who
inherits: once Ada has died Ben has no surviving spouse; Cy's sister Eve takes
nothing of his share until she is born, and half after; and were Ada and Ben
unmarried, their marriage would make Ben her survivor. The examples also show
survivorship and counting on their own, and false claims failing.

## Funding

`Funding/Spec.lean` pays a household need out of its accounts, on the books:
spending, a tax bill, a premium. A funding order (`FundingOrder`) lists the
accounts that may pay for the need, in the order they pay. An account it does
not list is reserved. Which accounts it lists, and in what order, is given,
as a receipt's cost is. `Books.fund` pays from the listed accounts in turn,
each giving all its cash or what is still due, whichever is less. It gives
the withdrawals, a history the books run, and what is left unpaid. An order
carries a proof that it lists no account twice, so one that would draw on the
same cash twice cannot be written down.

The month's tax, net, and then its spending are paid first out of the month's income (`Books.fundAbove`, `Household.spendFrom`): each account the income was deposited into, in the order it was paid, gives what it holds above its cash before the income, and the order pays the rest; what is left of the income stays where it was paid.

| Claim | Where |
| --- | --- |
| A reserved account is never touched: it keeps its cash, and no share and no record moves. | `Books.fund_reserved` |
| No account gives more than it holds: the books accept every withdrawal. | `Books.fund_accepted` |
| What is paid and what is left unpaid add up to what was due. | `Books.fund_paid` |
| What is left unpaid is what was due less what the listed accounts hold. So the need is paid in full whenever they hold enough, and otherwise they give all they hold. | `Books.fund_unpaid` |
| If an account was drawn on, every account before it in the order is left with no cash. | `Books.fund_in_order` |
| A need the accounts cannot pay is spent less. Funding is never refused: the household's cash falls by what was due less what is left unpaid, and what is left unpaid is reported and never more than what was due. | `Books.fund_consumed` |

The fourth row matters as much as the others. A funding that never paid
anything would touch no account, and would report every need as unpaid.

`Books.fundProportional` pays the lesser of the need and the cash in the
eligible accounts. It rounds each balance's share of that payment down to
whole cents, then uses `Books.fund` for the residual. The largest opening
balance pays the residual first, with ties going to the last listed
account. If that account exhausts its cash, the rest pay in their listed
order. `run_fundProportional` proves that both sets of withdrawals are
accepted. The household's cash falls by exactly the amount paid, the
unpaid amount is reported, and reserved accounts keep their balances.

With three two-cent balances and five cents due, each account gives one cent in the
first pass. The last account gives one residual cent, exhausting its
cash, and the first account gives the other. The monthly action selects
`ordered` or `proportional` for spending. Both policies draw the same
total from the eligible accounts and leave every reserved balance alone
(`Books.run_fundBy`). Taxes still use the funding order; a basket's fee does not.

`Books.fundWithSales` accepts a list of priced lot slices for the funding
date. It makes each offered sale through `Books.make` until the eligible
accounts hold enough cash or it exhausts the list. An attempted sale from
a reserved account or a sale the books refuse makes the operation fail.
The cash step uses `Books.fund`. `fundWithSales_spec` proves that the
result pays up to opening cash and available sale proceeds, reports any
shortfall, preserves reserved cash, and records the gains the combined
history realizes. The register keeps losses for later matching.

The specification takes the choice of lots and their proceeds from the
caller. A supplied sale that raises more cash than needed leaves the excess
in its account.

The step pays from an order without the plans it names
(`FundingOrder.skip`, `FundingOrder.mem_skip`; "The step").

`Funding/Examples.lean` has the household pay for its spending from checking
and then the brokerage, with the RRSP reserved: a need they cover, one they
cannot, a tax bill that may also draw on the RRSP, and a different order
changing who pays. It shows false claims failing, and why an account is
listed once: listed twice, checking is asked for its cash twice, and the books
refuse the second withdrawal.

## Rebalancing

The ledger-era rebalancing spec (a basket's feasibility on one country's
ledger) is gone: no theorem kept needs it. A basket is now the step's, run
on the books through the register, and the step says exactly when it is
refused (`step_refused`, "The step"). Still to state on the books: that the
order of a basket's trades does not matter, moving cash between accounts
within a rebalance, and a fee on a basket as a whole.

## Matching losses on the books

`Register/Spec.lean` matches each loss to the shares that replace it: a wash
sale (IRC §1091) or a superficial loss (ITA s. 54), taxpayer by taxpayer.
Each country's register (`Books.Register`, `../Household/Register.lean`)
lists each taxpayer's part of every acquisition, in the order made, with how
many of its shares have replaced a loss; each taxpayer's sale at a loss, with
how many of its shares are matched; each member's gains realized, where
and when; and each member's part of every sale, with the gain each country
realized on it and whether its shares were held long-term by the US holding
period from the block's date (`Books.Sold`, `Books.heldLong`,
`Law.US.classifyHoldingPeriod`), from which a year's returns take the US's
short-term net and pair each sale (`Household.returns`). A dated history of trades (`Books.Trade`), in date order, drives it.
Before each trade every country settles on its date (`settleAll`): each loss
is matched to what may replace it (`matchAll`, `../Law/README.md`), and each
match runs on the books, a deferral into the acquirer's cost or a denial,
realized back by the seller (`matchOp`). Then the trade is made on the books,
in every country at once (`make`), under the law of its tax year. A sale out
of a joint account gives each owner their part of the loss, matched on its
own; whose acquisitions count is said of taxpayers and their spouses
(`Matching.ofSpouses`), so
a spouse's purchase in any account replaces it, and a superficial loss goes
into the cost of whoever acquired the substituted property (s. 53(1)(f)).

| Claim | Where |
| --- | --- |
| Settling is never refused, and moves no cash and no shares. Each match names a loss and an acquisition of the register, takes some of its free shares, may replace the loss, and is denied exactly when the loss's country shelters the replacement's account. | `settle_spec`, `matched_spec`, `settleAll_isSome` |
| A loss is left unmatched only when nothing can replace it. | `settle_full` |
| A trade is accepted exactly when the books accept it. | `make_isSome` |
| Each member's record is the gain the books report for them: a sale's gain on its date in its account, each owner their own; a matched loss realized back by its seller on its sale's date in its sale's account. Over any history each member's record grows by gains that add up to exactly what the books report them realizing. | `Recorded`, `settle_recorded`, `make_recorded`, `runTrades_recorded`, `book_spec` |
| Every deferral is tied to the sale it came from: over any history some log of matches accounts for each country's register, each match within its sale's period and denied exactly when the sale's country shelters the replacement. | `Register.AccountedFor`, `runTrades_accountedFor` |
| So no deferral exceeds its sale's loss, each sold share is matched at most once, and each acquired share replaces at most one loss. | `Register.AccountedFor.bounded` |
| A history of trades runs only its trades and its matches. | `runTrades_ops` |

The second row gives the others their meaning: a register that matched
nothing would keep every other claim.

Some choices:

* **When a match is decided.** The US decides as soon as both trades are
  past: at the next settling after the later of them. Canada decides once
  the period has ended: at the first settling after its last day, from the
  shares held then. Both read only dates already past, so no policy sees a
  match before it is made.
* **The law of the sale's year.** A loss carries the rules of the tax year it
  was sold in, so it is decided under that year's law however late its
  period ends.
* **One block, one cost.** A match adds its loss to the acquirer's whole
  entry under the replacement's key. When it matches fewer shares than the
  block holds, the law adds the loss to the matched shares only (§1091(d);
  53(1)(f)), and the US gives them the sold shares' holding period
  (§1223(3)). The totals agree. The books can now split the matched shares
  off, a split leaving every pool as it was (`Books.split_pooled`); the
  register does not split yet (roadmap item 9).
* **A block that has replaced a loss, and then sold shares.** The shares it
  sold are taken to be ones that replaced nothing, so what it has free is
  what the taxpayer holds less what they have used.
* **A gain of nothing is not recorded** (`gained`): a member's record holds
  only the gains that change what a country taxes.

`Register/Examples.lean` runs every numeric official example on the books
under the US's rules: Treas. Reg. §1.1091-1(h) Examples 1 to 3, §1.1091-2(a)
Examples 1 and 2, Pub. 550's examples, and Rev. Rul. 2008-5; each loss
disallowed and allowed, each replacement's basis and the IRA's denial come out
as the official numbers. It then runs an invented household under both
countries, each spouse's loss their own, and an invented taxpayer, a US
citizen resident in Canada, reading what each country taxes of the record:
a gain in a TFSA is taxed by the US and not Canada, in an RRSP by neither, in
a 529 plan by Canada only; a loss of December 21, 2026 replaced in January is
realized back in December's year.

## The step

`Step/Spec.lean` is the trusted step of a run: one month of the household. It
takes the month, the law of the month's tax year (each country's
`TaxTreatment` for that year, by its type: `Laws`), the household at the
month's start, its actions and what came from outside, and gives the
household at the month's end and a report. A policy, and any optimizer that
searches for one, stays outside what is proved.

* **What comes from outside** (`Outside`): the quote of each security on each
  day, in hundred-millionths of a cent a share, and shares are counted in
  hundred-millionths of a share (`Share.unit`), so a share is divisible and a
  price exact; the rate of each country's currency to the household's cash on each
  day (`exchange`), at which a country counts a purchase's cost and a sale's
  proceeds, rounded once (`nearest`), the cash itself never converted, so a
  country's tax on the currency gain of cash held is outside the step; the life events, in date order (`LifeEvent`); the
  enactments announced (`Enactment`), in force from the next month; the
  income paid to each person from outside, such as wages, pensions and
  benefits, each into an account, what the person defers out of it before
  tax into a plan of the employer that pays it, a 401(k) or 403(b) or a
  governmental §457(b) plan, if anything (`Pay`, `Deferral`), and what its
  payer withholds toward each country's tax (`Pay.withheld`), given as the
  amount is, payers figuring it by tables the spec does not encode; and what
  each security pays on each share held,
  such as interest and dividends (`Payout`). What each payment is (an `Item`:
  for the US and Canada, `Law.Item`) comes with it, as a quote does. Every
  price the step uses is a quote, so a policy cannot invent one. A trade, a
  value or a payout rounds once to the nearest cent, half to the even one
  (`nearest`, `Share.value`): what an account is worth, for each security;
  what a payout pays an account, divided among its holders as an income is; and
  what a sale pays, divided among the sells of one security from one account in
  the basket's order, each paid what all sold through it are worth less what
  those before it were, less its part of the order's charge (the broker's
  commission and the spread), divided the same way by what the shares are
  worth (`Household.borne`), so the parts add up to the value of the whole
  less the charge (`Household.proceeds_sum`, `Household.order_paid`).
* **What the household chooses** (`Action`): a basket traded on one day, its
  sales by slot (`Sell`), the charge on each order of them, cash transfers
  (`CashMove`), one fee and purchases by security (`Buy`), each with its
  charge. An order's charge, what its fill costs against the price (the
  broker's commission and the spread), is part of the trade: a sale is paid
  what the broker pays, and a purchase costs it too, in both countries. It
  also chooses its contributions to its plans (`Contribution`); its
  withdrawals from them (`Withdrawal`), each with the amounts the payer is to withhold toward each
  country's tax, given as the household elects them (Form W-4R, or what it
  asks an RRSP's issuer to withhold), the spec not encoding the payers'
  rates; its flexible spending, with the funding order that pays it and
  the month's essentials; and its elections on the returns of the year the
  month assesses (`Action.elections`): for the US and Canada, what it
  chooses of each person's gifts in Canada (`Law.Canada.GiftClaim`), by
  default each claiming their own, all of them. The essentials are the household's plan's
  (`Plan.essentials`), not the action's. Which wrappers are plans is given
  to the step once for the run (`Plans`), as which securities are identical
  is, with the least each country requires withheld from a withdrawal from
  each (`Plans.minimum`; for the US and Canada, `Plans.usCanada`,
  `../Law/README.md`, "Withholding from plans"): a plan pays out only by a
  withdrawal the household orders.
* **What it reports** (`Reported`): for each country and member, what the
  month did to their record (`Change`: the gain realized, the cost stepped
  up, the loss denied, the cost in and out) and each gain realized, where and
  when; essentials and flexible spending, each paid and left unpaid
  (`Spent`); what of the action was refused (`Refused`): the basket, as a
  whole, and each contribution and each withdrawal; and each payment to or from each
  person (`Payment`, `Law/Taxed.lean`): income from outside, what an account
  earned on their shares, and each withdrawal, divided among the account's
  owners and told what the account was worth just before, each with its date
  and account; the month's dues toward each country's tax (`TaxDue`): each
  instalment or year's balance demanded; the month's tax, net, what was paid
  of it and left unpaid (`Spent`), and the refund deposited; and each amount
  withheld at source toward each country's tax (`Withheld`). A payment is the
  same in every country, so it is reported
  once, and each country reads it through its own law, as it reads a gain
  through its shelters. That is enough to summarize a path without working
  out tax or cash again.

Within a month, in order:

1. **The basket** (`Household.executeBasket`) must be dated in the month.
   Sales run at the day's quotes. The proceeds can fund transfers and
   purchases. One fee is paid before the purchases, from the account the
   action names for it (`Action.feeFrom`, the taxable account, where the
   orders are placed), not as spending in the funding order; a plan named
   there pays nothing. Transfers require the same holding
   on both accounts. Ordinary routes and direct plan-to-plan cash rollovers
   need separate permissions. The caller must establish that an approved
   rollover is neutral in both countries. A plan cannot transfer directly
   to ordinary cash or vice versa. A fee its account's cash does not cover, a denied permission or a
   refusal by the books discards the entire basket. The report shows the
   fee actually paid, zero on refusal.
2. **The contributions** the action orders (`Contribution`,
   `Household.contribute`), on the basket's day, if it is in the month, and
   otherwise each is refused and reported (`Action.contributionsIn`): each moves as much of its
   amount as its source holds into its plan, an RRSP or an IRA, reported to
   the plan's owners as a contribution (`Flow.contributed`), and the total in
   `Reported.contributed`. A year's returns read them: the RRSP claim within
   the person's RRSP deduction limit, the IRA deduction within the year's
   limits.
3. **The withdrawals** the action orders from the household's own plans, an
   RRSP, an IRA, a 401(k) or a governmental §457(b) plan (`Withdrawal`,
   `Household.withdraw`), on the basket's day: each is refused and reported
   if the action is dated outside the month, the account is not a plan, or
   it withholds toward a country less than that country requires
   (`Household.makes`, `Household.makes_iff`); each whose plan holds its
   gross in cash is paid out of it whole, reported as a withdrawal to the
   plan's owners, gross, as one the funding order makes is, and in all in
   `Reported.withdrawn`; what it withholds toward each country is paid on
   account of the owners' tax in that country for the year of its date,
   each owner's part reported (`Withheld`), as a pay's is; and the rest is
   deposited in its account (`Withdrawal.net`). One its plan cannot pay in
   full is not made: a payer pays a gross or nothing. The year's returns read
   the gross, as they read any withdrawal from a plan, and the withholding as
   tax paid on account: the US's toward its instalments on the day withheld
   (§6654(g)(1)), Canada's toward the balance (s. 156.1(4)(a)).
4. **The spending**, essentials and flexible together, from the funding
   order without the plans it names (`Household.funding`,
   `Household.spend`), on the action's day, after the contributions and
   withdrawals of that day, the income dated by it and the tax carried or due
   by it, or on the first of the month if the action is
   dated outside it (`Action.day`): what the accounts
   pay goes to essentials first, so a shortfall falls on flexible spending
   first.
5. **The income** (`Household.receive`): each payment from outside deposited
   in its account, but for what is deferred out of it into a plan, deposited
   in the plan, and what is withheld from it, paid on account of the
   person's tax in each country for the year of its date (`Pay.deposits`),
   the payment reported whole with its deferral and each amount withheld
   reported (`Withheld`); and each security's payout on the shares held
   then, each owner's part in the block's account. What is dated on or
   before the spending's day comes before the spending, so it pays for it;
   the rest comes after, so it pays for the next month's.
6. **Each life event**, in date order (`Household.liveAll`): a death on the
   books, each block valued at its security's quote on the day; then the
   facts as the event leaves them.
7. **The settling** of every match whose period has closed, on the first day
   of the next month (`Household.settle`).
8. **The year's assessment**, once every loss of the year before is decided:
   the step is told the law of its month's tax year and of the year before
   (`Step`), and in the month whose start is the first by which every
   loss of that year is decided under that year's law (`Laws.assessing`:
   after the end of the longest period, from the year's last day, any
   country gives a loss to be replaced in), the tax engine, given for the run
   (`Assess`; for the US and Canada, `Household.assess`, `Tax/Spec.lean`),
   assesses that year under its own law on the household as the month begins:
   each country's tax for the year, and the tax of the year before it
   refunds by what the year's unused foreign tax carries back
   (`Assessment`; `Returns.refund`). For the US and Canada, whose periods
   are 30 days, that is the start of February. The assessment comes first in
   the month, before anything in it is done, so the month's tax payments are
   read with it. The household
   keeps each country's tax for each year (`Household.assessed`), and each
   person carries out of the year what the engine says. Nothing is paid at
   the assessment: it is final, and what was paid before it was on account.
9. **The month's tax**, one net amount (`Household.payTax`): what was carried
   unpaid from the months before (`Household.owed`) and the month's fresh
   dues (`Laws.dues`), both countries', a refund counted negative, added up.
   A household refunded and owing in the same month uses the one toward the
   other. A net amount owed is paid before the spending, whatever the dues'
   days (the forecast resolves time to the month), from the action's funding
   order on its day, without the plans it names, as the spending is, each
   withdrawal reported as a payment of its day; what the accounts cannot pay
   is reported unpaid and carried, as one amount, into the next month's tax.
   A net refund is deposited whole in the account the action names
   (`Action.refundTo`), as each pay names its own.
   The dues are first each country's instalments whose
   days are in the month (`Laws.instalments`), for the year before under its
   law and for the month's year under its own, each the shares of the base
   assessed for the year before its own scheduled up to its day (nothing if
   that year was not assessed), or the household's estimate of its year's
   tax if that is less (`Household.estimates`), less what was demanded on
   account of its year before the month, paid or still owed, and, if its law counts it,
   what was withheld toward
   the year so far, the whole month's included (`Paying.owing`). The estimate
   is the tax the year's engine assesses on the household as the month
   begins, its books to the end of the month before, less what it refunds
   and, toward Canada, whose law does not count withholding toward the
   instalments as paid, less what was withheld toward the year; for the
   closed year in January, the same of its close. It is the household's
   behaviour, not the law's: under progressive rates the tax on the records
   to date is less than a fair share of the year's, so the household pays
   later than an estimate of the whole year would, and the interest of s. 161
   and the addition of §6654(a) on what it pays late are not modelled
   (`../Law/README.md`). Nothing of the month's own records, pays, payouts or
   quotes is an argument of the estimate, so it cannot read them; then each country's balance for the year before
   (`Laws.balances`), in the month of its due day once the year is assessed,
   or in the month of the assessment if that is later: the year's tax less
   what it refunds and what was demanded and withheld on account of it,
   every instalment demanded and every amount withheld toward it
   (`paidOnAccount`, `TaxDue.onAccount`), negative if they paid too much.
   Each treatment says its days (`TaxTreatment.paying`,
   `../Law/README.md`, "A tax treatment"): the US's on April 15, June 15 and
   September 15 and January 15 after, the balance on April 15 after;
   Canada's on March 15, June 15, September 15 and December 15, the balance
   on April 30 after. The household keeps every due demanded
   (`Household.demanded`); the month reports its dues (`Reported.taxes`), its
   net tax paid and left unpaid (`Reported.tax`) and the refund deposited
   (`Reported.refunded`).

| Claim | Where |
| --- | --- |
| A pay's gross is what it deposits and what is withheld from it: what is deferred, in the plan, the rest but what is withheld, in its account, and each amount withheld, toward its country. | `Pay.gross` |
| A withdrawal's gross is what it deposits and what is withheld from it: of each withdrawal from a plan, the rest but what is withheld, in its account, and each amount withheld, toward its country, from each of the plan's owners their part. The withdrawals the household orders withdraw from its plans exactly the gross reported paid to the owners, and deposit it less what was withheld; they realize nothing and pay nothing in. | `Withdrawal.gross`, `Household.withdraw_moved` |
| The books move by one history, as reported. In a month the books run one history of their own operations, which counts in each country what its purchases and sales are beyond the cash they moved (`translated`), deposits the income reported paid in, the tax refunded, the contributions and the withdrawals from plans, less what was withheld at source, withdraws the spending, the tax paid, the contributions and the withdrawals from plans, less what was withheld, which left the household with its payer, and reports, for each country and member, what the step reports; each member's record grows by exactly the gains reported. | `step_books` |
| The books balance. Each country's cash plus every member's cost there moves by exactly what the step reports: what it stepped up and realized and the income, gross, and tax refunded paid in, less what it denied and the spending and the tax paid, what was withheld included, and what it counted of its purchases and sales beyond their cash (`translated`). | `step_balances` |
| Over a whole run, for any policy and any scenario, each country's cash plus cost at the start of a month is the opening's, moved by what every month before it reported; and each person's record is the opening's, followed by every month's reported gains. So what a country taxes of each person for a year is what it taxes of the opening's record, plus what it taxes of each month's reported gains, and nothing if it does not tax them (`TaxTreatment.taxedOf`). | `Run.balances`, `Run.recorded`, `Run.taxed` |
| Every refused action is reported. The basket is reported refused exactly when its date, permissions, transfers, fee or trades fail the feasibility test. Each contribution exactly when the action is dated outside its month; and each withdrawal exactly when the action is dated outside its month, or the withdrawal is from an account that is neither a plan nor a payout withholding nothing, or withholds toward a country less than it requires. | `step_refused`, `Household.rebalance_iff`, `Household.makes_iff` |
| Every withdrawal the step makes meets its minimum: it withholds toward each country at least what that country requires of its gross from its plan. | `step_minimum`, `minimumWithheld_le` |
| A forbidden security never enters. A month leaves the household forbidding what it did and holding no more shares of a forbidden security than before; so, for any policy and any scenario, if the opening holds none, no month does. Only an acquisition brings a security in: a sale, a split, a death's passing and every rule that sets cost bring none (`Books.sharesOf_run`). | `step_forbidden`, `Run.forbidden` |
| A refused action changes nothing. The month goes as it would with no basket, when the basket is refused, and as it would without the contributions and withdrawals refused: the same household at its end, and the same report of every record, of the spending, of every payment and of the tax. | `step_refused_unchanged` |
| Spending is dated on the action's day, in the month, after the contributions and withdrawals of that day: each payment the spending reports carries it, and what they deposited that day pays for it. | `step_spending_day`, `Action.day_toMonth` |
| Plans stay out of funding orders. The spending and the tax are paid from the action's funding order without the plans it names, the rest in their order, so every plan keeps its cash through them, unless the action names it to receive a refund: a plan pays out only by the withdrawals the household orders. | `step_plans` |
| The household changes only as its parts change it. Facts change only by life events: at the month's end they are its events applied in turn to the facts at its start. No heirs change, and no account's wrapper; a month with no death leaves every holding as it was, and a death passes each as `die_spec` says. | `step_household` |
| What is due is paid or reported unpaid, essentials first: of each kind, what was paid and what was left unpaid add up to what was due, the essentials the plan sets and the flexible spending the action sets out; and nothing flexible is paid while an essential is unpaid. | `step_paid` |
| No loss of a year is decided after the year is assessed: by the month's start, when the assessment is made, every acquisition that could replace any of the year's losses, in any country, was made, and every period it had to be held to has ended. | `Laws.closedBy_decided`, `step_assessed_decided` |
| The month's tax is one net amount, paid or reported unpaid, as the law schedules it: what was carried unpaid, plus each country's instalments whose days are in the month, each no more than the household's estimate of its year's tax as the month began, and each balance due in it, each read with what was demanded on account before it and, as its law says, withheld, the whole month's withholding included; a net amount owed is paid before the spending, what was paid and what was left unpaid adding up to it, and a net refund is deposited whole. Each country's tax for a year, and what each person carries, change only in the month that assesses the year, as the engine says. | `step_tax` |
| A year's withholding, instalments and balance make its tax, less what it refunds: in the month that pays a country's balance for a year, what was withheld toward the year, plus what was demanded on account of it, paid or still owed, plus the balance, is the year's tax as assessed less the tax of the year before it refunds. | `step_balance` |
| What is still owed is carried, as one amount: what the household owes after the month is what the month left unpaid of its net tax. | `step_owed` |
| The end of a horizon reports what is left owing, and changes nothing: at the end everything owed is owed. After a run's last month, each year not yet assessed (that month's, and the year before it if it was not either) is assessed early as if it ended there, and each country's balance for it, and for the year before if that was assessed but its balance is due after the last month, net of what was paid or withheld on account and of the instalments carried, is dated the first day after: a run ending in March 2028 owes the balance of 2027, assessed in February and due in April. What is left unpaid is what the balances, net, exceed what the household holds, plans net of what each country requires withheld, once it has paid what it carried; what it carried was reported unpaid when first left so, and is not counted again. It is at most the balances, and nothing if what was carried and the balances are within what is held. | `ending`, `Run.ending`, `ending_unpaid_le`, `ending_covered`, `ending_owes_the_balance_not_yet_due` |
| A year's tax changes no record: whatever the engine assesses, and so whatever the household elects for its returns, each country's records, the register, each account's shares and how it is held end the month the same; paying the tax only withdraws cash. | `step_records` |
| The household keeps every payment reported: at the start of month `t` they are the opening's, followed by each month's as reported. So the year's returns, at the start of any month, read the opening's records and every month's reports, and only what is dated in the year; and what was demanded on account of a year's tax is what the opening and every month demanded of its instalments, and what was withheld toward it. | `step_kept`, `step_taxKept`, `Run.paid`, `Run.demanded`, `Run.returns` |
| No policy can change the essentials due: for any policy and any scenario, the essentials due in each month are what the opening's plan sets for it, and the plan stays the opening's. | `Run.essentials`, `Run.plan` |

By the type of `Step`, a month runs under the law of its own tax year, and a
basket dated in its month does too (`Date.taxYear_toMonth`), so each loss a
sale records carries its own year's rules.

Some choices:

* **One basket a month, on one day.** Baskets on several days would be a list of them, each made or
  refused as a whole, in date order; nothing proved would change.
* **A basket is refused as a whole.** A sale may pay for a purchase, so
  making part of a basket could leave a purchase unpaid for. Spending, a
  death and a settling are never refused.
* **Essentials from the plan, first, by the step.** The household's plan
  sets the essentials due each month, a schedule it carries, and an action
  sets out only its flexible spending and the funding order. The step pays
  essentials first, so a policy can neither set the essentials low nor leave
  one unpaid while paying for something it could forgo. A schedule rather than
  bills from outside: the policy sees it before it chooses, as it sees the
  household, while a month's outside events arrive after its actions.
  Inflation, once it comes from outside, would scale it.
* **A plan named in a funding order is skipped, not refused.** Paid from a
  funding order, a plan would pay out with nothing withheld, and a year's
  returns would read the withdrawal as one the household ordered. Skipping
  it is the smaller rule: the rest of the order pays as it would, and
  spending and tax are never refused. What is skipped is a function of the
  order and the plans, so it is not reported.
* **What each country is told.** Which securities each takes as identical,
  and which wrappers are plans, are given to the step once for the run; whose acquisitions count against whose
  losses is read from the facts as they stand when a loss is matched: a
  taxpayer's own, and their spouse's (`Household.matching`). A marriage in the
  month counts from the settling at its end.
* **Dates come from the scenario.** A life event's day is the scenario's,
  and the step does not check that it lies in the month: a scenario dates
  each event in its own month.
* **No scoring.** What a path scores is a summary of its reports, and is
  outside the spec.

What adding the rest would take:

* **A year's returns** are read from what the step reports
  (`../Law/README.md`, "A year's returns"): each payment to or from each
  person, and each country's record of their gains.
* **Inflation** would be a field of `Outside` that scales what a policy plans.
* **Cash gifts** are the first part of flexible spending after essentials.
  `Household.cashGifts_amount` bounds receipts by what the accounts paid.
  Each receipt follows the ownership of the paying account. The return
  reads the gift and applies its own limits. It creates no cash inflow.
* **Other actions** still include gifts in kind and employment decisions.
  The effective facts of a move can change through a status event.
* **Changes in tax law**, amended filing and additional
  native-currency payment evidence remain open.

`Step/Examples.lean` runs the invented household of
`../Household/Examples.lean` for five months from November 2026, its books
kept by the US and by Canada. In November Ada and Ben buy 20 shares of an index
fund at $100 in the brokerage, Ada 5 and Ben 15; in December they sell 10 at
$80, Ada 2 and Ben 8, for losses of $40 and $160 recorded on December 14; in
January Ben buys 10 back in his TFSA at $85. Settled on February 1, each
spouse's loss is realized back on December 14 in the brokerage in both
countries; the US defers both into Ben's TFSA shares, $1,050, and Canada,
which shelters the TFSA, denies them. In February checking pays the $3,000 of
essentials and leaves the $500 of flexible spending unpaid; Ada dies on
February 10 at $120 a share, the US steps up her 3 shares and 2 of Ben's to
$1,100 in all, Canada rolls hers over, and Ben holds every account alone.
In March the brokerage pays $100 of flexible spending, reported as a
withdrawal to Ben from an account worth $3,000, and his $4,000 of wages and a
dividend of 50 cents a share, $5 in the brokerage and $5 in his TFSA, are
deposited and reported paid to him.
Each month moves the US books by what it reported, from $10,000 to $4,100,
and Canada's lose the denied losses as well, to $3,800. What each country
taxes for 2026 is each spouse's loss at the start of January, and nil once it
is matched. An order to sell 30 shares out of a block of 20, a basket
dated in another month, and one buying the growth fund, which the household
forbids, are refused, and the month goes on without them; so no month holds
the growth fund. Last,
two policies run paired on two scenarios: paying from checking alone leaves
February's $500 of flexible spending unpaid on either, and from checking then
the brokerage pays it. And when the US enacts its 2027 law in December 2026,
with invented rates, the household knows it from January and not before, and
every candidate knows the same.

`Tax/Examples.lean` runs the same household through its 2026 tax year from
November, filing jointly: Ada's $90,000 of wages for work in Canada, $17,000
withheld from them toward Canada; a $10,000 withdrawal she orders from her
RRSP, of which she has the issuer withhold $2,000 toward Canada, reported
whole and deposited $8,000 in checking, which pays November's $10,000 of
essentials; a US company's qualified dividend of $500 to her and $1,500 to
Ben, and short-term gains of $500 and $1,500, the shares bought in November.
The joint US return's regular tax is $7,880.00, the gains taxed at ordinary
rates; Canada credits $37.88 of the US tax on Ada's
dividend, under the treaty's 15%, and Ben has no Canadian tax to credit; the
US credits $7,624.23 of Ada's Canadian tax, its limits taking $6,819.23 of
the $17,033.99 on her wages, $757.69 of the passive tax and all $47.31 on her
re-sourced gain, and the treaty's own credit is nil, the US tax on the
dividends being under the non-citizen tax. Ada owes Canada $24,800.25 with
her contributions, Ben nothing, and the US $255.77, assessed on February 1,
2027, after January's settling has decided every 2026 loss. Ada carries
$10,214.76 of general and $1,191.72 of passive tax into 2027, and Ben's room
absorbs her $9.43 over her part of the re-sourced gains' limit, leaving him
$104.22. The 2026 tax was paid on account by the withholding and by
instalments, each a quarter of the base from 2025 the opening gives: the
US's 2025 tax, $200, and Ada's net tax owing to Canada, $8,000 of its $26,000
once what was withheld in 2025 is taken off, each no more than the
household's estimate of the year's tax so far. Three of each were paid before
November; Canada's fourth, on December 15, is nothing, the tax on the year's
records through November, less the $19,000 withheld in November, being under
the $6,000 already paid; the US's, $50, on January 15. So on April 15, 2027
the US's balance is $55.77, and on April 30 Canada refunds $199.75, its
$24,800.25 less the $6,000 of instalments and the $19,000 withheld. The 2027
bases are the US's 2026 tax, $255.77, and Ada's 2026 net tax owing, her
federal and BC tax less the $19,000, $30.73: under $3,000, but her 2025
net tax owing was over it, so Canada still asks for instalments. The first
2027 instalments, a quarter of each base, $7.68 to Canada on March 15 and
$63.94 to the US on April 15, are nothing, 2027 having no tax so far, and
checking ends April with $69,093.98. A withdrawal of $40,000 from the RRSP, which holds $30,000, is
not made, and nothing is withheld from it. A funding order that names the
RRSP first skips it, so checking pays November's essentials and the RRSP
gives only the withdrawal ordered; a withdrawal from checking, not a plan,
is refused and reported, and changes nothing. So is the RRSP withdrawal
with only $1,000 withheld, under the $1,300 (13%) Canada requires. A payout
of $1.00 from Ben's TFSA, which is not a plan, into the brokerage he holds
with Ada is made, with nothing withheld and no income to either country,
while the same move as a basket's transfer is refused, the two accounts not
being held alike. November's
action dated in December has its basket, its withdrawal and a contribution
refused and reported, and checking pays half the essentials, on November 1.
November's spending is dated the action's day, November 2, after the
withdrawal it draws on; it was dated November 1 before, with checking's worth
already counting the withdrawal of the 2nd.

The same file runs a June of a second household, with Ben's 401(k) and
Ada's governmental §457(b) plan: Ben's $160,000 of US wages, $40,000 deferred
into the 401(k), and Ada's $100,000, $30,000 deferred into the §457(b) plan,
are each reported whole with the deferral, with $6,000 and $4,000 withheld
toward the US on June 12, and deposited $114,000 and $66,000 in checking and
$40,000 and $30,000 in the plans. A $10,000 withdrawal from Ben's 401(k) is
made with $2,000 withheld toward the US, 20%, and refused with $1,000. The
US's June 15 instalment, on a 2026 base
of $44,000, 110% of their $40,000 2025 tax, would be half of it, $22,000, less
the $11,000 paid in April and the $10,000 withheld by then (§6654(g)(1)):
$1,000; but the household's estimate of its 2026 tax as June began, with no
2026 record in its books, is nothing, so it pays nothing. With an estimate
as large as the base, and the pays on June 30, after the instalment's day,
their withholding would still count toward June's $1,000: the forecast
resolves time to the month; an estimate of $21,500 holds it to $500, one of
$15,000 to nothing. The 2026 joint
return excludes $32,500 of Ben's deferral, the $24,500 limit and the $8,000
catch-up at 58, his employer having paid him $140,000 in 2025, and $24,500 of
Ada's, a §457(b) plan's limit; Ben carries the $160,000 his employer paid him
into 2027, when the same deferral is excluded only to $24,500, his catch-up
having to be Roth.

The worked example's totals are the earlier, ledger-based example's: $1,050,
$850, $1,100, $4,100 and $3,800, and $500 unpaid. What changed is what is
reported. The $200 loss is now each spouse's, $40 and $160, because each
owner's part of a block is a whole number of shares (Ada's quarter of 10 sold
shares is 2); February's $3,500 is now $3,000 of essentials and $500 of
flexible spending, so the $500 unpaid is flexible; and the step-up is Ada's 3
shares and 2 of Ben's, as §2040(b) counts half of the 10 shares left.

## How production compares

Production runs a household on the account ledger
([`account_ledger.rs`](../../../crates/sim/src/account_ledger.rs)), which the
shared driver steps a month at a time ("The production monthly driver",
above). The specification's worked examples run on that ledger in
[`lean_examples.rs`](../../../crates/sim/src/account_ledger/tests/lean_examples.rs).
Each test names the Lean file it takes its numbers from. Run them with
`cargo test -p sim --lib lean_examples` from `shared/`. Every household is
invented: the spec's Ada and Ben.

What the ledger is:

* Cash, the unpaid bill and every posting are whole nominal cents. A quote is
  the price of one share in 1e-8 of a cent, and rates and exchange levels are
  integers over 1e12. The ledger converts the market's floating-point figures
  and the callers' real dollars to these integers once per phase.
* Every product and quotient rounds to the nearest unit, ties to even, by the
  proved `books::rounding::nearest`, except the units sold to raise a given
  amount, which round up.
* A sale is one trade: its cash is the worth of the units sold, rounded once,
  and the worth of the taxable lots is that of all the units held. The proved
  lot index divides the cash among the lots sold, in order: each is paid what
  the units sold through it are worth less what those sold before it were, so
  the proceeds the lots report for tax add up to the cash.
* The year's figures (gains, sale rows, payouts, pay and benefits, the bill
  and the carried losses, and the step-up and deemed sale at a death) are
  integers in [`year.rs`](../../rust/src/year.rs). The proved tax engine is fed exact cents.
* [`postings.rs`](../../rust/src/postings.rs) and
  [`year.rs`](../../rust/src/year.rs) contain no floating point. They are
  modules of the proved crate `books` (`shared/spec/rust`), and every public
  function in them is translated in the build (Charon and Aeneas, by
  `rust/extract.sh`) into `Core/Extracted/Books.lean`. The simulator's month
  is one of its functions, [`month`](../../rust/src/month.rs): `begin_month`,
  the household's rule asked the household's own request (`Ledger/Request.lean`),
  and `finish_month` told the rule's one right basket as an order and
  withdrawals (`Ledger/RuledMonth.lean`, `month_ruled`). A month whose books
  recorded a loss the wash-sale rules bar is refused. What a lot's smallest
  sale needs not to be at a loss, which decides the lots held back, is not
  specified. The ledger's month is
  tied to the specification's step (`Ledger/TieAny.lean`) in any month:
  with tax due, February's assessment of the year before, December's close,
  the run's last month, and no life event or deaths, each passed in turn;
  the run's last month may end with the last death, its close tied in
  everything but the lots, which pass to heirs the ledger does not name. A run of months ties
  by induction from the state the proved `ledger::open` returns for a request
  that states the household in cents, units and ticks, in any month
  (`Ledger/LedgerOpen.lean`, `open_returns`; `Tied`, `opening_tied`; for
  the simulator's tax engine and the forecast's, `Ledger/RealPair.lean`,
  `real_tied`, their agreement proved, and that the ledger's taxes fit a
  close proved from bounds on the year and its tax,
  `Ledger/RealClose.lean`, `real_assesses`; everything this takes of a
  year, the bound on the tax among it, is met by one invented household's
  year, filed through the real tax calculation from a ledger state,
  `Ledger/RealYearExample.lean`, and a run from October to March, whose gain
  was realized before it, is worked with this pair in
  `Ledger/RealWinterExample.lean`), its
  tax owing what the proved `ledger::opening_owing` makes of the year
  before the opening states (`TieDues.OpeningIn`): the year closed, assessed
  from March, its balance falling in April; openings in January, February
  and April with tax the year before are worked in
  `Ledger/TieOpeningExamples.lean`.
  The worked months (`Ledger/TieExamples.lean`) are a quiet May, a July
  that trades in an RRSP and a December that closes the year, each from an
  opening, and a February that assesses a balance left to pay, from a state
  built to stand for the household. From an opening whose taxable account
  holds a lot (`Ledger/TieGainExamples.lean`), a July sells half of it at a
  gain in each country and buys in the taxable account, on the real lots
  (`Ledger/TieGainJuly.lean`). A run chains December, January and
  February from the opening, each month from the state the month before
  left (`Ledger/TieChain.lean`). A loss carried across December's close is
  the carry into the open year through January and February and the
  household's after February's assessment, read as the forecast's engine
  reads the ledger's carry (`Ledger/TieCarryChain.lean`). A first death in March and the last in
  August, the run ending in August, are worked on the specification's
  household and the ledger's death formulas
  (`Ledger/LastDeathExample.lean`): Canada deems the survivor's block sold,
  a gain of $40,000.00 taxed on his last return, the US steps the heirs'
  basis up to the value, and both deaths in one month give the same; no
  ledger month with a death is yet worked through the tie.
* Floating point remains in the market figures and their conversion, in the
  band decision of the rebalance review, in the real-dollar views a caller
  reads (`total`, `available`, `resources`, `stock_share`,
  `planning_resources`, `deferred_gain_tax` and the six report totals). A
  sale takes the lot with the highest US cost of a share first: the price it
  was bought at, or stepped up to at a death, or for a lot held at the start
  its cost divided by its units, rounded to 1e-8 of a cent. At an equal cost
  it takes the lot acquired later, then the one entered later
  (`sells_before` in [`postings.rs`](../../rust/src/postings.rs)). No floating point; no Lean statement of
  the rule exists yet.
* `Ledger::pay` reports a payment made in full as the amount asked.

The ledger differs from the specification in these ways, each visible in
those tests or in the ledger's own comment:

* One taxable account holds stock and bond lots, each with a US cost and a
  share of a Canadian identical-property cost pool. Pretax and Roth accounts
  hold balances by asset class, not lots.
* Only the first death moves property, to the spouse. The last death is an
  estate figure: the tax after Canada's deemed disposition, with the US basis
  stepped up. A request that states it (`OwnerOpening.last_death`, in the
  month of the first death or after it) ends the run with its month: the
  death phase passes the survivor's lots as each country's rule for a death
  with no spouse says (Canada's deemed disposition, the US step-up of every
  holding), that month's close assesses the year as the survivor's last
  return, which the bill takes, and the estate is what is available less the
  bill, what the heirs receive on that date. No month after it is modeled or
  measured. Without one, a second return quotes the estate at the horizon's
  end as if every survivor died then. The
  estate counts each pretax account less one flat rate, a stated planning
  assumption for what the heirs keep (`Rules::assumed_pretax_tax_rate`), not
  the withholding of a withdrawal; the law of a plan at the last death
  is not encoded (`Law/README.md`, "What is left out, on purpose").
* No account can be reserved from spending.
* There are no wash sales or superficial losses.
* The ledger reckons a year's tax at its December close, at the year's
  price level, and assesses it in February, when the specification assesses
  it under the law it is told; the two agree under the indexed-law
  assumption below. Both demand the instalments and each country's balance
  on the law's days.

What the simulator assumes:

* **Time resolves to the month.** A month has one action. Every due the
  law dates in the month, whatever its day, is demanded and paid before
  the month's spending, and the withholding recorded in the month counts
  toward the month's instalments. So a due is paid in the month the law
  dates it, never later, and possibly some days early. The law's days
  stay as the statutes give them (`Paying`); only the step reads them at
  the month (`step`, `Laws.instalments`).
* **Future tax law is today's law, indexed.** This is the forecast's
  assumption, not a statute. Today's law is the law of the year the run
  opens in (the opening's `tax_year`, which must have vendored tables), not
  the newest year written down: a run never reads a later year's tables. The
  specification assesses each year under the law it is told for that year.
  The simulator tells it that the law of tax year `y` is that law indexed by
  `L_y`, the price level of the year's first month, with the changes it
  enacts for later years (the deduction for seniors ends after 2028, CPP's
  base rate falls in 2027): the year's amounts are deflated by `L_y`, assessed
  under the opening year's law, and indexed back by `L_y` with the ledger's
  rounding.
  It is exact by construction, since that is how the simulator assesses a
  later year; it says what law the forecast runs under, not what law will
  be enacted (`Ledger/IndexedLaw.lean`, `TodaysLawIndexed`).
* **One price level a tax year.** A year's amounts are deflated once by
  the level at its first month, and its tax is indexed back once by it. A
  demanded amount is fixed in nominal cents when it is demanded.
* **The month's tax is one net amount.** The month's fresh dues, balances
  and refunds and what was carried are one bill; a net refund is received
  whole in the account the action names (`refundTo`), the taxable account
  in the tie.
* **The basket's fee is paid from the trading account.** The fee the
  trades do not bear is paid from the account the action names
  (`feeFrom`), the taxable account in the tie, and the basket is refused
  when that account's cash does not cover it, as the ledger refuses.

Two more are the simulator's, not the tie's:

* **Withholding by plan kind.** Each withdrawal from a pretax account is
  withheld at its plan's highest percent the law requires, toward its
  plan's one country (`books::withholding`, proved in
  `Ledger/Withholding.lean`).
* **Resources count the year so far.** What the household's rule reads as
  pending tax is the bill, the closed years' balances not yet demanded and
  the engine's tax on the open year so far, less what was withheld and
  demanded; a refund not yet demanded counts only once its cash arrives.

* **Accounts every country shelters.** Every account other than the taxable
  one is sheltered by every country's law: a household with an account that
  only one country shelters is not reached, and the simulator cannot be told
  one. The ledger keeps no basis outside the taxable account and records no
  gain or loss there. An account of the ledger's third treatment, neither
  taxable nor pretax, is read as a Roth IRA (`TieExamples.roth_reading`),
  on three facts about the household: its owner's election under Art.
  XVIII(7) of the treaty is in force, nothing is contributed to it while
  they are resident in Canada (the ledger has no contributions), and every
  payout from it is a qualified distribution (§408A(d)(2)). The tax and
  additional tax on an early distribution of earnings, and the ordering of
  contributions before earnings, are not modelled.

* **The wash-sale register is matched by assumption.** That a trading month's
  basket leaves nothing to match in the specification's register is assumed
  (`TieTradeMonth.Unmatched`). The simulator's month is proved to record no
  loss that is barred beside what it bought or had acquired nearby
  (`RuledMonth.month_ruled`), read from the ledger's own lots and loss days.
  That those are the register's acquisitions and losses is assumed, and the
  step from the one to the other is not proved.

Still owed:

* an opening in January or February;
* a month with a life event other than a death.

### The step

The ledger's own run of the half-share example is
`fractional_shares_allocate_the_december_sale_in_quarters`. After November's
purchase of $2,000 of the index fund, held a quarter by Ada and three quarters
by Ben, and December's fall to $80.00, the rebalance toward half sells half.
Ada sells 2½ shares and Ben 7½, realizing losses of $50 and $150 in both
countries, as the specification does. The ledger's share is a
dollar of cost, so Ada keeps 2.5 shares costing $250 and Ben 7.5 costing $750.

### A death

The ledger divides a gain as `Core/Shares` does and runs the death examples
of `Death/Examples.lean` and `Core/Books/Examples.lean` (`lean_examples.rs`):

* `a_split_account_divides_its_gain_by_the_shares` and
  `a_joint_account_divides_its_gain_equally`: a $9,000 gain from an account
  held a quarter and three quarters is divided $2,250 and $6,750, and from a
  jointly held account $4,500 each.
* `after_a_death_no_income_is_divided_to_the_dead_person`: before Ada's death
  her part of $90.00 of income is $22.50 and Ben's $67.50. After it, all of the
  income and every later gain is Ben's, and the death month's income stays as
  it was divided.
* `a_spousal_death_steps_up_the_us_basis_and_carries_the_canadian_cost_over`:
  Ada's lots take their value as US basis, a gain of 300 on one and a loss of
  600 on the other, and Canada carries her cost into Ben's pool, which holds
  3,800: his own 800 and her 3,000. Nothing is realized.
* `ada_dies_and_ben_takes_half_the_us_basis_up_and_ada_s_canadian_cost_over`:
  with a quarter and three quarters, the US steps up half of each block's gain
  and Ben's pools hold 800 and 1,300.
* `a_rollover_elected_out_deems_ada_s_shares_sold_at_their_value`: Canada deems
  her shares sold: 2.5 of 10 for a gain of 25, in the spec and the ledger.
* `a_last_death_realizes_value_less_canadian_cost`: the estate is the figure
  after Canada deems each block sold, realizing 100 on the index pool and 200
  on the bond pool, with the US basis stepped up and nothing realized in the
  US. A block worth less than its cost realizes a loss, and nothing is owed.
* `opening_cash_beside_a_lot_stays_cash_with_its_amount_as_basis`: cash held
  beside a lot is no lot, and realizes nothing at the last death.

The ledger's owners are two US-citizen spouses resident in Canada
(`account_ledger/owners.rs`). It moves property only at the first death, to
the spouse, and gives the last death as an estate, at the end of the run,
which a stated last death brings to its month.

### Funding

The examples of `Funding/Examples.lean` run in
`the_split_spending_the_accounts_cannot_pay_is_spent_less`,
`spending_exactly_what_the_household_holds_leaves_nothing_unpaid` and
`with_pay_the_accounts_pay_the_rest_in_order`. $3,000 due from two accounts
holding $1,000 each leaves $1,000 unpaid. Checking $600, a brokerage $3,000 and
an RRSP $1,000 against a $5,000 bill are all emptied and leave $400 unpaid. The
example that reserves the RRSP has no counterpart, since the ledger cannot
reserve an account. `what_is_unpaid_comes_off_flexible_before_essential` runs
`spend` (`Step/Spec.lean`): of $1,500 essential and $1,500 flexible with $2,000
held, $1,500 and $500 are paid. The ledger also pays an extra category last.

### The tax year of a date

`a_gain_counts_in_the_tax_year_of_its_date` runs `Register/Examples.lean`'s
two sales. Sold on December 31, 2026, a $400 gain counts in 2026 in both
countries and not in 2027; sold on January 1, 2027, in 2027 and not in 2026.
The ledger's unit is the month, so December 2026 is month 11 and January 2027
month 12. A gain of $400 owes no tax, so the test runs the amounts at 1 and at
1,000 times the spec's.

### What each country taxes as it arises

The ledger taxes investment payouts in its taxable account only.

## What is left out, on purpose

* **Where a funding policy's list comes from.** The step skips plan accounts
  in the supplied funding order. Where that order comes from is outside the
  spec; the ledger reads it from the rebalancing section's `cash_order`, by
  account name, and pays from cash only, skipping its pretax accounts
  (`TiePayCash.payOrder_of_funding`: the two orders agree when the action's
  funding order is the ledger's and the plans are its pretax accounts).
* **Funding sales.** The monthly step can pay spending in order or
  proportionally. `Books.fundWithSales` is proved separately. The step
  still relies on the action to include sales in the basket.
* **Whether a basket is a good one.** Nothing says it moves the household
  toward a target, or what it costs in tax. Accepted is not optimal.
* **Trade costs and routes.** Commissions and spreads are part of the
  trades; the step accepts one cash fee for a sale's charge beyond what its
  order is worth. Account fees remain separate. The cash-route permissions are given. Transfers that
  change beneficial ownership need their own legal treatment.
* **Settlement.** A sale's proceeds can pay for a purchase at once. Nothing
  waits for cash to settle.
* **Future commitments.** Income enters as dated payments. The step
  does not model a general debt ledger or the decision to work. A policy
  may choose flexible spending and one basket per month. Essentials come
  from the plan and prices from the scenario.
* **The register over a run.** Each history of trades keeps each country's
  register accounted for (`runTrades_accountedFor`), but the step does not
  report its matches, so the claim is not carried over a whole run.
* **Holding periods in the generic monthly step.** The
  generic monthly step still sells accounting slots and has no field
  for the per-owner sublots.
* **Losses before the plan, options, short sales and straddles.** A register
  opens with no loss; a sale is of shares held.
* **What the account ledger does not model.** TFSA, 529 and HSA wrappers with
  country-specific treatment, more than one taxable account, wash sales and
  superficial losses, accounts reserved from spending, order-level baskets and
  their refusals, and a spouse who is not a US citizen resident in Canada.
