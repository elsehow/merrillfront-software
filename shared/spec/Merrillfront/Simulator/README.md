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
| `Register/HoldingPeriod.lean` | Attach actual and adjusted US holding dates to a member's realization on a dated trade. The sum of both character nets equals the member's gain or loss on the books. |
| `Death/Spec.lean`, `Death/Examples.lean` | What a death does to the household: each country's rule on the books, the shares and the holdings passing, never refused. Births and marriages in the examples. |
| `Life/Spec.lean` | A life event on the household: a death on the books, then everyone's facts as the event leaves them. |
| `Funding/Spec.lean`, `Funding/Examples.lean` | Paying a need out of a list of accounts, in order, on the books. |
| `Funding/Proportional.lean` | Paying a need in proportion to the listed cash balances, with exact residual cents and a proved withdrawal history. |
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
| `Tax/Wages.lean` | Each person’s gross wages in a year from dated payments. A branch keeps earlier earnings and adds only its own subsequent pay. |

## The production monthly driver

The [shared Rust driver](../../../crates/sim/src/runner/monthly.rs) passes
state through decision, trade, draw, settlement and close in that order.
[`MonthlyProof.lean`](Run/MonthlyProof.lean) proves this sequence against the
Aeneas translation. If a phase returns a refusal, the driver keeps the
state left by that phase and returns without calling another phase.
The horizon loop visits the half-open range of absolute month indices,
starts each callback from the previous callback's state and counts a
completed month once even when its observer stops the run.

The [scheduled account adapter](../../../crates/sim/src/runner/accounts.rs)
uses the shared driver to review the opening allocation, budget against the
reviewed book, draw returns, pay spending, apply growth and close the month.
Aeneas translates the [scheduled callback and its phases](../../../crates/sim/src/runner/accounts/turn.rs)
along with the shared driver. [`Scheduled.lean`](Run/Scheduled.lean) proves
that the callback passes the opening and reviewed books to allocation and
budget respectively, samples the market after budget, and observes the closed
receipt. Settlement records wages and income before payment and grows the
book after successful payment. Close applies death postings before assessment
and updates the terminal mark after assessment.

`Monthly.Scheduled.advance_books_balance` requires journal correspondence
for each mutable ledger operation. Under those contracts it proves that the
run, including an observer stop or a refusal, replays the accepted entries
and reconciles cash plus basis in each country. The [holdings proofs](Run/HoldingsJournal.lean)
show that an individual represented book accepts the given acquisition, sale
and sweep, cost rebase, transfer at death and retitling as journal entries
under their input bounds. The [sharded holdings proof](Run/ShardedHoldings.lean)
uses the production sale step in [the lot index](../../../crates/sim/src/account_ledger/lot_index.rs).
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
connecting floating-point budgets and rounding to the integer postings
remain proof obligations.

The scheduled Rust tests check the adapter's actual ledger and receipts
against invented balances and lots. They cover carrying lots into the next
month, partial spending, reporting an unpaid assessment once as it carries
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

**The simulator steps a month at a time**, as production does. A scenario is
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
year as it stands at the opening: today's law, later years assumed. A month's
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
comes from earlier months or the plan, and production's runner will be held
to that. Rejected: a policy given the whole scenario, with a condition that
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
first of the month if the action is dated outside it. Production dates an
action the first of the month unless it says otherwise, and reports that assumption, because it
decides whether a sale and a repurchase fall within the same 30-day window.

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
   are given their value at the day's quote, by a step-up or a deemed sale,
   unless its rule carries the share over (`TaxTreatment.atDeath`). The rule
   is told the status of the person who died and of their spouse for its
   purposes, if that spouse survives them and the share passes to them alone
   (`TaxTreatment.passing`): a share that passes by survivorship to another
   joint owner does not pass to the spouse, even when one survives. A
   member's counted shares under one key are given their value at once, so
   under a pool the gain is the shares' value less their cost as s. 47(1)
   averages it.
2. **The shares pass.** The dead person's shares of every block leave their
   record with their cost and enter each successor's (`Books.pass`): in each
   country, those its rule counts as the dead person's at the value it gives
   them (`TaxTreatment.valued`), the difference stepped up or realized, and
   the rest at that cost. A deemed sale's gain is recorded on the day of the
   death in the block's account. Taken out of a pool, shares take its
   average cost, which taking them does not change (T4037: "Dispositions of
   identical properties do not affect the ACB"), so where a rule reaches a
   pool only in part, whoever acquires the shares it reaches takes them at
   their value (ITA s. 70(5)(b)) and whoever acquires the others takes them
   at their cost to the dead person immediately before the death, the pool's
   average (s. 70(6)(d)(ii)), not the average of the two.
3. **The holdings pass.** Every account comes to be held as its holding
   passes (`Books.Op.retitle`).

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
the brokerage, of 10 and 20 shares, Ada holding 2 and 5 of them (her quarter,
in whole shares), an RRSP and a TFSA. At Ada's death the US counts the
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

The simulator's Rust `account_routing::proportional_by_balance_excluding`
weights current eligible account values in the common currency and assigns
the residual from Decimal arithmetic to the largest. The Lean policy
applies that priority to cash balances in whole cents. With three
two-cent balances and five cents due, each account gives one cent in the
first pass. The last account gives one residual cent, exhausting its
cash, and the first account gives the other. The monthly action selects
`ordered` or `proportional` for spending. Both policies draw the same
total from the eligible accounts and leave every reserved balance alone
(`Books.run_fundBy`). Taxes and basket fees still use the funding order.

`Books.fundWithSales` accepts a list of priced lot slices for the funding
date. It makes each offered sale through `Books.make` until the eligible
accounts hold enough cash or it exhausts the list. An attempted sale from
a reserved account or a sale the books refuse makes the operation fail.
The cash step uses `Books.fund`. `fundWithSales_spec` proves that the
result pays up to opening cash and available sale proceeds, reports any
shortfall, preserves reserved cash, and records the gains the combined
history realizes. The register keeps losses for later matching.

Production chooses lot slices and values them at the day's prices when it
plans the withdrawal (`plan_account_withdrawal_using` and
`proved::Chooser`). The specification takes those choices and proceeds
from the caller. A supplied sale that raises more cash than needed leaves
the excess in its account.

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
how many of its shares are matched; and each member's gains realized, where
and when. A dated history of trades (`Books.Trade`), in date order, drives it.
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
  day, in cents a share; the life events, in date order (`LifeEvent`); the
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
  price the step uses is a quote, so a policy cannot invent one.
* **What the household chooses** (`Action`): a basket traded on one day, its
  sales by slot (`Sell`), cash transfers (`CashMove`), one fee and
  purchases by security (`Buy`). It also chooses its
  contributions to its plans (`Contribution`); its withdrawals from them
  (`Withdrawal`), each with the amounts the payer is to withhold toward each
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
  and account; each payment toward each country's tax (`TaxPaid`): an
  instalment or a year's balance, what was due, paid, left unpaid and
  refunded; and each amount withheld at source toward each country's tax
  (`Withheld`). A payment is the
  same in every country, so it is reported
  once, and each country reads it through its own law, as it reads a gain
  through its shelters. That is enough to summarize a path without working
  out tax or cash again.

Within a month, in order:

1. **The basket** (`Household.executeBasket`) must be dated in the month.
   Sales run at the day's quotes. The proceeds can fund transfers and
   purchases. The funding order pays one fee before the purchases. The step
   excludes plans from fee funding. Transfers require the same holding
   on both accounts. Ordinary routes and direct plan-to-plan cash rollovers
   need separate permissions. The caller must establish that an approved
   rollover is neutral in both countries. A plan cannot transfer directly
   to ordinary cash or vice versa. An unpaid fee, a denied permission or a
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
   withdrawals of that day, or on the first of the month if the action is
   dated outside it (`Action.day`): what the accounts
   pay goes to essentials first, so a shortfall falls on flexible spending
   first.
5. **The income** (`Household.receive`): each payment from outside deposited
   in its account, but for what is deferred out of it into a plan, deposited
   in the plan, and what is withheld from it, paid on account of the
   person's tax in each country for the year of its date (`Pay.deposits`),
   the payment reported whole with its deferral and each amount withheld
   reported (`Withheld`); and each security's payout on the shares held
   then, each owner's part in the block's account. It comes after the
   spending, whatever their days: a policy chooses its actions at the start
   of the month, before any of its income is known, so a month's income pays
   the next month's spending.
6. **Each life event**, in date order (`Household.liveAll`): a death on the
   books, each block valued at its security's quote on the day; then the
   facts as the event leaves them.
7. **The settling** of every match whose period has closed, on the first day
   of the next month (`Household.settle`).
8. **The year's assessment**, once every loss of the year before is decided:
   the step is told the law of its month's tax year and of the year before
   (`Step`), and in the month whose settling is the first by which every
   loss of that year is decided under that year's law (`Laws.assessing`:
   after the end of the longest period, from the year's last day, any
   country gives a loss to be replaced in), the tax engine, given for the run
   (`Assess`; for the US and Canada, `Household.assess`, `Tax/Spec.lean`),
   assesses that year under its own law on the household as it then stands:
   each country's tax for the year, and the tax of the year before it
   refunds by what the year's unused foreign tax carries back
   (`Assessment`; `Returns.refund`). For the US and Canada, whose periods
   are 30 days, that is January's settling, on February 1. The household
   keeps each country's tax for each year (`Household.assessed`), and each
   person carries out of the year what the engine says. Nothing is paid at
   the assessment: it is final, and what was paid before it was on account.
9. **The month's tax payments**, each from the action's funding order on its
   day, without the plans it names, as the spending is, what the accounts cannot pay reported unpaid, each withdrawal
   reported as a payment of its day: first each country's instalments whose
   days are in the month (`Laws.instalments`), for the year before under its
   law and for the month's year under its own, each the shares of the base
   assessed for the year before its own scheduled up to its day (nothing if
   that year was not assessed), less what was paid on account of its year
   before the month and, if its law counts it, withheld by the day
   (`Paying.owing`); then each country's balance for the year before
   (`Laws.balances`), in the month of its due day once the year is assessed,
   or in the month of the assessment if that is later: the year's tax less
   what it refunds and what was paid on account of it, every instalment and
   every amount withheld toward it (`paidOnAccount`), negative if they paid
   too much, which the country refunds into the funding order's first
   account.
   Each treatment says its days (`TaxTreatment.paying`,
   `../Law/README.md`, "A tax treatment"): the US's on April 15, June 15 and
   September 15 and January 15 after, the balance on April 15 after;
   Canada's on March 15, June 15, September 15 and December 15, the balance
   on April 30 after. The household keeps every payment (`Household.taxPaid`).

| Claim | Where |
| --- | --- |
| A pay's gross is what it deposits and what is withheld from it: what is deferred, in the plan, the rest but what is withheld, in its account, and each amount withheld, toward its country. | `Pay.gross` |
| A withdrawal's gross is what it deposits and what is withheld from it: of each withdrawal from a plan, the rest but what is withheld, in its account, and each amount withheld, toward its country, from each of the plan's owners their part. The withdrawals the household orders withdraw from its plans exactly the gross reported paid to the owners, and deposit it less what was withheld; they realize nothing and pay nothing in. | `Withdrawal.gross`, `Household.withdraw_moved` |
| The books move by one history, as reported. In a month the books run one history of their own operations, which receives nothing, deposits the income reported paid in, the tax refunded, the contributions and the withdrawals from plans, less what was withheld at source, withdraws the spending, the tax paid, the contributions and the withdrawals from plans, less what was withheld, which left the household with its payer, and reports, for each country and member, what the step reports; each member's record grows by exactly the gains reported. | `step_books` |
| The books balance. Each country's cash plus every member's cost there moves by exactly what the step reports: what it stepped up and realized and the income, gross, and tax refunded paid in, less what it denied and the spending and the tax paid, what was withheld included. | `step_balances` |
| Over a whole run, for any policy and any scenario, each country's cash plus cost at the start of a month is the opening's, moved by what every month before it reported; and each person's record is the opening's, followed by every month's reported gains. So what a country taxes of each person for a year is what it taxes of the opening's record, plus what it taxes of each month's reported gains, and nothing if it does not tax them (`TaxTreatment.taxedOf`). | `Run.balances`, `Run.recorded`, `Run.taxed` |
| Every refused action is reported. The basket is reported refused exactly when its date, permissions, transfers, fee or trades fail the feasibility test. Each contribution exactly when the action is dated outside its month; and each withdrawal exactly when the action is dated outside its month, or the withdrawal is from an account that is not a plan or withholds toward a country less than it requires. | `step_refused`, `Household.rebalance_iff`, `Household.makes_iff` |
| Every withdrawal the step makes meets its minimum: it withholds toward each country at least what that country requires of its gross from its plan. | `step_minimum`, `minimumWithheld_le` |
| A forbidden security never enters. A month leaves the household forbidding what it did and holding no more shares of a forbidden security than before; so, for any policy and any scenario, if the opening holds none, no month does. Only an acquisition brings a security in: a sale, a split, a death's passing and every rule that sets cost bring none (`Books.sharesOf_run`). | `step_forbidden`, `Run.forbidden` |
| A refused action changes nothing. The month goes as it would with no basket, when the basket is refused, and as it would without the contributions and withdrawals refused: the same household at its end, and the same report of every record, of the spending, of every payment and of the tax. | `step_refused_unchanged` |
| Spending is dated on the action's day, in the month, after the contributions and withdrawals of that day: each payment the spending reports carries it, and what they deposited that day pays for it. | `step_spending_day`, `Action.day_toMonth` |
| Plans stay out of funding orders. The spending and the tax are paid from the action's funding order without the plans it names, the rest in their order, so every plan keeps its cash through them, a refund included: a plan pays out only by the withdrawals the household orders. | `step_plans` |
| The household changes only as its parts change it. Facts change only by life events: at the month's end they are its events applied in turn to the facts at its start. No heirs change, and no account's wrapper; a month with no death leaves every holding as it was, and a death passes each as `die_spec` says. | `step_household` |
| What is due is paid or reported unpaid, essentials first: of each kind, what was paid and what was left unpaid add up to what was due, the essentials the plan sets and the flexible spending the action sets out; and nothing flexible is paid while an essential is unpaid. | `step_paid` |
| No loss of a year is decided after the year is assessed: by the settling the assessment follows, every acquisition that could replace any of the year's losses, in any country, was made, and every period it had to be held to has ended. | `Laws.closedBy_decided`, `step_assessed_decided` |
| Each tax payment is paid or reported unpaid, as the law schedules it: a month's tax payments are each country's instalments whose days are in it, then each balance due in it, each read with what was paid on account before it and, as its law says, withheld; of each, what was paid and what was left unpaid add up to what was due, and a balance refunded is deposited whole. Each country's tax for a year, and what each person carries, change only in the month that assesses the year, as the engine says. | `step_tax` |
| A year's withholding, instalments and balance make its tax, less what it refunds: in the month that pays a country's balance for a year, what was withheld toward the year, plus what the household has paid on account of it, plus the balance, is the year's tax as assessed less the tax of the year before it refunds. | `step_balance` |
| A year's tax changes no record: whatever the engine assesses, and so whatever the household elects for its returns, each country's records, the register, each account's shares and how it is held end the month the same; paying the tax only withdraws cash. | `step_records` |
| The household keeps every payment reported: at the start of month `t` they are the opening's, followed by each month's as reported. So the year's returns, at the start of any month, read the opening's records and every month's reports, and only what is dated in the year; and what was paid on account of a year's tax is what the opening and every month reported paid of its instalments and withheld toward it. | `step_kept`, `step_taxKept`, `Run.paid`, `Run.taxPaid`, `Run.returns` |
| No policy can change the essentials due: for any policy and any scenario, the essentials due in each month are what the opening's plan sets for it, and the plan stays the opening's. | `Run.essentials`, `Run.plan` |

By the type of `Step`, a month runs under the law of its own tax year, and a
basket dated in its month does too (`Date.taxYear_toMonth`), so each loss a
sale records carries its own year's rules.

Some choices:

* **One basket a month, on one day**, as production trades on the first of the
  month. Baskets on several days would be a list of them, each made or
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
  outside the spec. Production no longer scores goals either.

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
  The effective facts of a move can change through a status event. The
  property election for a qualifying spouse trust is separate from the
  household's ordinary per-person succession choice.
* **Retrospective amendments** use the year of the law and the month of
  announcement separately. `Run/Retrospective.lean` recomputes the worked
  return with the same income and an invented change to the prior year's
  rates. The nominal Rust runner accepts explicit amendments to annual
  table indices. The effective index changes the month after announcement.
  It replays the affected assessed year and later carryover through the
  annual engine, settles the cash difference, and binds the announcement
  dates and indices to the continuation archive. The report reconciles the
  original payments and the dated revision. Other changes to tax law,
  amended filing and additional native-currency payment evidence remain
  open.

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
Ben, and gains of $500 and $1,500. The joint US return's
regular tax is $7,640.00; Canada credits $36.73 of the US tax on Ada's
dividend, under the treaty's 15%, and Ben has no Canadian tax to credit; the
US credits $7,393.45 of Ada's Canadian tax, its limits taking $6,611.53 of
the $17,033.99 on her wages, $734.61 of the passive tax and all $47.31 on her
re-sourced gain, and the treaty's own credit is nil, the US tax on the
dividends being under the non-citizen tax. Ada owes Canada $24,801.40 with
her contributions, Ben nothing, and the US $246.55, assessed on February 1,
2027, after January's settling has decided every 2026 loss. Ada carries
$10,422.46 of general and $1,215.95 of passive tax into 2027, and Ben's room
absorbs her $10.58 over her part of the re-sourced gains' limit, leaving him
$99.61. The 2026 tax was paid on account by the withholding and by
instalments, each a quarter of the base from 2025 the opening gives: the
US's 2025 tax, $200, and Ada's net tax owing to Canada, $8,000 of its $26,000
once what was withheld in 2025 is taken off. Three of each were paid before
November, Canada's fourth, $2,000, on December 15, which the November
withholding does not lower, and the US's, $50, on January 15. So on April 15,
2027 the US's balance is $46.55, and on April 30 Canada refunds $2,198.60, its
$24,801.40 less the $8,000 of instalments and the $19,000 withheld. The 2027
bases are the US's 2026 tax, $246.55, and Ada's 2026 net tax owing, her
federal and BC tax less the $19,000, $31.88: under $3,000, but her 2025
net tax owing was over it, so Canada still asks for instalments. The first
2027 instalments are $7.97 to Canada on March 15, where they were $507.97
with nothing withheld from the withdrawal and $6,200.35 before withholding
was read, and $61.63 to the US on April 15, and checking ends April with
$69,032.45. A withdrawal of $40,000 from the RRSP, which holds $30,000, is
not made, and nothing is withheld from it. A funding order that names the
RRSP first skips it, so checking pays November's essentials and the RRSP
gives only the withdrawal ordered; a withdrawal from checking, not a plan,
is refused and reported, and changes nothing. So is the RRSP withdrawal
with only $1,000 withheld, under the $1,300 (13%) Canada requires. November's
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
of $44,000, 110% of their $40,000 2025 tax, is half of it, $22,000, less the
$11,000 paid in April and the $10,000 withheld by then (§6654(g)(1)):
$1,000. Paid on June 30, after the instalment's day, the withholding would
count toward September's instead. The 2026 joint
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

### A run

Live sampling and replay use a single monthly loop, `MCRunner::step_turn`.
Its three phases follow the order in the specification.

1. **The month opens** (`SamplerChain::opening`): what is known before it is
   decided, and nothing else. The market emits the levels a month opens at
   (`block_bootstrap::OPENING_LEVELS`: the CAD/USD rate and the government rate
   a mortgage is struck at), each the level the month before closed at, a
   function of earlier rows only (the first month opens at the latest
   historical level; an anchored rate compounds the earlier rows' changes from
   its observed opening). The runners refuse a month that opens with
   anything else (`runner::assert_opening`): a death or an income event
   there would be known to the decision.
2. **The month is decided** (`decide_actions`): the tax projection, the
   strategy's actions, the rewriter's attribution (`ActionRewriter::rewrite`)
   and the charitable tag, from the live states as they stand. It returns the
   turn's `Decided`, which only the decision steps make. Its basket is
   traded at once, at the opening (`trade_basket_at_opening`): the decided
   component trades, then the rebalance to the decided allocation.
3. **The month is drawn and stepped**, only with the turn's `Decided` in
   hand (`SamplerChain::fire`): the household's events (disability,
   unemployment, a forced move, deaths), then the market's row (returns,
   rates, inflation). A death changes the facts and the streams now (a joint
   annuity passes to the survivor, `reregister_annuities_at_deaths`). The
   step then asks what the month's events bring under the household's
   contracts (`Strategy::events_bring`): a life policy's proceeds at the
   insured's death, a disability benefit starting or stopping with the
   claim, a housing hedge following a forced move's rent, a home's position
   marked at the close. These may only be payments, streams and that mark
   (`ActionKind::is_brought_by_events`), never a trade, an allocation or
   spending. Then the fold: the spending at the opening, then the returns;
   its sales are reported (`report_month_sales`). Then each death's books
   (`pass_books_at_deaths`), at the values the fold leaves; then what tax the
   month settles (`ActionRewriter::settle`, a last death settling the
   terminal year), from the books as the month leaves them and the opening
   its decision captured; then the credits and the tax payment.

So no decision can read its month's returns, rates, inflation, exchange-rate
move, deaths or income events: they do not exist when it is made. The price
level a decision reads is realized through the month before (the expected
tail starts there), and the strategy's fold reads the same. A month's FX
level is the one it opens at, for its decision, its flows, its settlement and
its score. The native conditional plan's housing choice reads the house's
latest move (the month before's) and the government rate the month opens at;
its month's quote is marked at its close with what the month brought
(`housing_accounting::Month::with_outcome`), with nominal accounting or
without. TPAW and SPAW no longer pass the month's returns to their decision.

A decision is carried out as made. What a month's events change is the pay it
brings, which the fold credits, not what was decided: TPAW's, SPAW's and
Kaplan's folds carry out the decision from what `act` read at the opening
(`tpaw::strategy::Decided`), and the flex sleeve pays the flexible plan it
was decided on, rather than working the month out again from the household
after its events. A death month's decided spending is paid from what the
household, or the estate, holds: the native conditional plan's estate pays
it without growing (`consumption_accounting::settle`). A life policy's
premium for the month of the insured's death is charged, being due as the
month opens; a disability's premium waiver follows the claim as it stood at
the opening.

`shared/crates/strategy/tests/decided_before_draws.rs` runs 24 of the 33
registered strategies, every family, the conditional plan included (with and
without its projected tax), over two worlds that agree before a month and
differ in its draws: its returns, rates and inflation; a member's death; or a
disability that cuts the earning member's salary. Their decisions, and what
they are made on, agree up to and including that month, and what later months
are decided on differs after it. A chain that opens a month with a death is
refused.

Not yet held to the spec:

* **A death is valued at the month's close.** The spec values each lot at
  a death at its quote on the day, after the basket and the spending.
  Production books it after the month's fold, at the values the fold leaves:
  the month's returns included, except for the native conditional plan's
  estate, which does not grow in its last death's month. A death's facts
  reach the month's fold (who is alive), though not its books.
* **The native residence history** (`native_residence`) learns of a
  spouse's death when the next month is decided, so the survivor inherits the
  dead spouse's half at that month's opening value, the death month's close.

Held since, each with its test:

* **The month's basket is traded at its opening, with its decision.** Its
  component trades (a down payment, an annuity premium) and then the
  rebalance of each account to the decided allocation run before the month
  is drawn, its spending paid or its returns earned
  (`runner::rebalance_at_opening`), at the opening's
  values. So the month grows at the allocation decided for it, where it used
  to grow at the one the last month's close left, and the turnover is sold
  at the opening's prices; Estrada's gate reads the trailing year to the
  month before; a trade in the last death's month comes before the death and
  is realized, the deemed disposition covering what is left. The fold then
  draws the spending at the opening and grows the accounts, and its sales are
  reported after it (`runner::emit_consumption_receipts`). No golden moved:
  the score goldens run one account without tax, where the balance is the
  strategy's own arithmetic. Three test expectations moved, each by the
  mechanism: in `estrada_twist_through_runner.rs` a rising market rebalances
  29 of 30 months, not 30 (the first month opens at target, and the last
  month's drift is not traded back), and the arms end apart by the last
  month's draw ($400 more equity sold by equity-first sourcing in a flat
  market) where they ended at one split; in `pre_fold_trade_terminal.rs` the
  last death's month realizes its sale (one sale, not none). On the
  integration fixture (two accounts, proportional tax, TPAW, 256 seeds),
  essential shortfall moved on 252 seeds by a median of +$2,882 (mean +$1,398
  on a mean of $229,378, from -$26,054 to +$38,500), flexible spending paid
  by a median of -$231, and terminal wealth on 9 seeds: a depleting plan,
  where a different month's growth and tax reach later spending.
* **A month's deaths come after its basket and spending.** A death drawn
  with the month changes the household's facts and streams at once, and its
  books after the fold (`runner::pass_books_at_deaths`): the
  basket and the spending are the owners' at the opening, sold before the
  death, and the death passes, steps up or deems sold what is left. So a
  last death's month sells as if alive, and its sales are realized and
  settled with the deemed disposition, where 9zk.70 and zk8k suppressed them
  while the death came first. The month's tax is then settled after the
  deaths, from the books as the month leaves them, with no preview of the
  spending, which is already paid; a nominal ledger keeps the opening its
  decision captured (`Ledger::capture_opening`). No golden moved. Three
  test expectations moved, each by this order: `spec_basis_rules.rs` deems
  only the shares left after the death month's sale, at their value at the
  close (it deemed all 100 at $90); `spec_death_rules.rs` counts as the
  survivor's only the sales of the months after the death (the death
  month's is the couple's); and `spousal_rollover_through_runner.rs`'s last
  death's month now realizes the sale it would have made alive (it realized
  none).
* **A cost a month's own event creates is due from the next month.** A
  disability's care starts, and a forced move's new rent applies, the month
  after the event; care stops the month after a recovery, the recovery
  month's care having been due at its opening. So the scorer no longer counts
  an onset month's care as unpaid: the month was decided, and paid, before it
  (`hazard_pipeline.rs`, `p1_disability_care_is_due_from_the_month_after_onset`;
  before, each of the 8 onset seeds of 128 left that month's $1,000 unpaid).
  A month's events still change the pay it brings, which its fold credits.
* **The housing overlay** (`WithHousingPlan`) marks an owned home at the
  month's close with the month's own move, as native housing does: bought at
  the purchase month's opening at its price, marked at each close, and sold
  at a month's opening at the value the month before closed at
  (`housing_cash_mechanics.rs`, `the_home_is_marked_at_each_months_close`).
  A position marked at the close is what a month's draws may bring
  (`ActionKind::is_brought_by_events`).
* **A disability's salary cut is kept** when the salary has a scheduled raise
  after it. A stream's changes apply in date order
  (`cashflow::projection::modify_stream`): one dated before a later step
  applies from its date, and each later step applies to what it left, so a
  recovery restores the wage and later raises apply on top. A plan writes
  each year's raise ahead, so the cut used to be dropped. The disability test
  of `decided_before_draws.rs` now gives the salary a raise.

Measured before the change, on 1,024 seeds of invented plans, with a
prototype that decided each month at its opening: only the FX level carried
information a decision could use. TPAW on one account with CAD spending,
seeing the level of the historical month whose returns came after, held a
little less stock in the months whose stock return fell (a median of -5.5%
below bonds, where its allocation differed by more than 0.001). That raised
its median terminal wealth by $30 to $3,676 (0.002% to 0.16%; every expense in
CAD, the most), paying in 789 of the 806 seeds that moved, over more than
2,000 separate runs of months worth over $100 each, and a travel goal's
funded fraction by a median 0.0004.
Hiding the month's returns, rates and inflation changed no seed of any plan:
no default strategy read them.

### The step

[The comparison](../../../crates/sim/tests/spec_step.rs) runs
[the four months](Step/Examples.lean) through
[`MCRunner::run_dated_path`](../../../crates/sim/src/runner/dated.rs) and
replays the resulting log on `HoldingsProjection`. An earlier transcription
still checks the step's reports and annual totals. The runner comparison
checks trades, matching, spending and inheritance.

1. The policy receives opening holdings and past receipts. In January it
   sees December's $80 closing price. It cannot learn from the runner that
   the next purchase will cost $85. The sampler draws after the decision.
2. On the basket day, sell permitted lots, transfer cash between ordinary
   accounts with identical ownership, pay the fee, then buy. All four
   stages share a single commit. A sale outside its month, an oversale,
   a prohibited purchase or a shortfall of one cent in the fee leaves no
   trade, transfer or fee in the log. Spending still follows.
3. Fund the two needs together, in account order or proportionally.
   Skip restricted accounts and pay essentials first. In February the household pays $3,000 of
   essentials and leaves $500 of flexible spending unpaid.
4. Settle the register before each trade and when the month closes. A
   second sale on the same day can dispose of shares that replaced a loss
   from the first sale. Its cost includes that adjustment. In the worked
   example, the December loss is $200. After the
   January replacement the TFSA's US basis is $1,050 and its Canadian cost
   is $850. Canada denies the loss. Neither country has a net realized
   gain or loss for 2026 in this example.
5. The ordinary death handler values the inherited shares at $120 on
   February 10. The extra $125 closing quote is there to catch a valuation
   at month end. Ben's US basis becomes $1,100. Replaying the retitling
   and inheritance leaves cash plus basis of $4,100 in the US and $3,800
   in Canada. A March decision sees the $125 close.

The unit of a share matters to individual taxpayers. In the whole-share
example, Ada sells two shares and Ben eight. They lose $40 and $160.
The same example in half-share units lets Ada sell 2½ shares and Ben 7½,
for losses of $50 and $150. The Rust books permit fractional shares.
The comparison checks the two owners' remaining quantities and costs in
December against that second example. The household totals agree in both.

The dated path takes one decision a month, explicit quotes, USD accounts
and parity between the two tax currencies. It supports a single death
with a Canadian spousal rollover. Its receipts do not assess annual tax.
The runner refuses sampled cash flows, other custody activity and
unsupported succession. The ordinary monthly loop uses sleeve prices
and values a death at the close, whether sampling live or replaying draws.

[The cash comparison](../../../crates/strategy/tests/spec_funding.rs)
passes [seven rows](Step/fixtures/Spending.jsonl) through the dated path
and the monthly loop with both live and replayed draws. [Lean](Step/Examples.lean) checks each row
against `step` by decision and checks that the file contains those rows.
Rust reads the file directly. It checks each closing account, including
a tie where three
accounts hold a cent each. To pay two cents, the last account gives its
cent, then the first. The middle account keeps its cent. The test also
covers depleted accounts, essential shortfalls and both strategy folds.
It assumes USD cash, no market movement and no income. Fractional
valuations, income offsets, exchange and explicit sequencing still need
their own comparisons.

### Bounded measurement

[The tax-settlement comparison](../../../crates/tax-optimize/tests/kernel_tax_parity.rs)
runs an invented two-member household for up to 24 months on five seeds.
For each seed the same opening portfolio and strategy run with live
sampling and with captured draws. The test compares the score, wealth,
each ending account and lot, and every retained event including its ID.
Compact logging omits the simulated per-lot sale envelopes and reserves
their IDs. The live books, realizations, tax journals and cash flows are
the same. An independent comparison with Lean is still needed to catch
an accounting error shared by all modes.

The earlier separate loop read captured draws, updated fewer projections
and usually skipped sale envelopes. The table separates those choices
from two accounting optimizations shared by every mode. Replacement
matching now prices only purchases inside the inclusive date window.
Single-slot lots borrow their slot, and reads of ownership and pricing
units avoid temporary storage and repeated sums.

| Execution | Median ms per path |
| --- | ---: |
| Original live sampling, full log | 7.05 |
| Original separate loop, compact replay, draws prepared | 5.70 |
| Separate loop after accounting changes, draws prepared | 4.60 |
| Single loop, live sampling, full log | 5.86 |
| Single loop, live sampling, compact log | 4.82 |
| Single loop, compact replay, draws prepared | 4.60 |
| Preparing draws once | 1.11 |

These are medians of 20 five-seed means on one pinned CPU, rotating the
optimized test binaries on a shared machine. Each path ran first with
the full log, then with prepared draws. The single-loop test also ran
live with compact logging. The timing covers path execution with tax
settlement and excludes score calculation and assertions. Each compact
run checked 2,526 tax events.

With the same accounting and prepared draws the two loops took the same
time to the precision shown. Compact logging saved about 1 ms per path.
Reusing draws saved another 0.22 ms per path after preparation. Including
preparation, a first replay took 5.71 ms per path. These figures describe
only the bounded fixture. They do not measure throughput for a long batch.

Run `kernel_full_fidelity_matches_oracle_tax_settlement` with
`--nocapture` to see live, compact, replay and capture times. The
historical test name remains for compatibility. Single, batch and
serve modes all generate draws from the same seeded sampler. Paired
trials must agree on seeds, tail probability and opening currency.
Capture and replay remain available to test the runner against fixed
event streams. The scoring CLI no longer builds a replay cache.

A separate CLI timing used the short [batch fixture](../../../crates/plan-loader/tests/fixtures/batch_transport.yaml)
with five seeds, the tax-aware sequencer and per-path JSON. Each trial
increased TPAW's gamma by 0.01 starting at 4. Both binaries included the
accounting changes above. The old CLI reused captured draws. The new
one initializes a sampler for each trial. The JSON matched on all trials.
With one worker pinned to one CPU, the median elapsed times over eight
alternating runs after warmup were as follows.

| Trials | Separate loop with cached draws | Single loop with live draws |
| ---: | ---: | ---: |
| 1 | 16 ms | 17 ms |
| 10 | 122 ms | 130 ms |
| 30 | 312 ms | 357 ms |

The short batch pays for repeated sampler setup and drawing. Reusing the
immutable market and hazard inputs is a possible further optimization.
Each trial still needs its own path state.

The three-month, 5,000-lot comparison in
[`pre_fold_trade_site.rs`](../../../crates/sim/tests/pre_fold_trade_site.rs)
retained 5,022 events with the full log and 22 with the compact log. The
test compares holdings and every retained event, including its identity,
then checks checkpoint replay. On seven consecutive runs of the optimized
synthetic test binary the median elapsed times were 18.1 ms full and
11.1 ms compact. The full log ran first each time on a shared machine.
These timings cover this fixture alone. Compact logs omit sale details and
cannot replace the full log for a forensic replay.

### Earlier measurements

Measured, before committing to item 12. An opt-in prototype
(`sim::portfolio_state::proved`, `finplan score --proved_books`, hidden, off
by default) keeps each path's lots on two proved ledgers, US and Canada, in
whole cents and hundred-millionths of a share, beside the `f64` book. Each lot
sold is sold on both ledgers, its proceeds rounded to a cent, and its gain,
taxed and recorded for wash sales, is the ledgers'. What the ledgers could
not do is taken from the `f64` book when they sync, three times a turn and
counted: a lot split by a matched loss or merged, a deferral, a step-up. The
ledger crate now splits a lot (`split`), so the prototype can make that split
on the ledgers instead; nothing in production calls it yet. With
it off, the goldens and every other output are unchanged. On three invented
plans the CLI tests use, 1,024 seeds each (the two-member dual filer with
short lives under the tax-aware sequencer, the integration fixture, and the
86-year-old of `score_resource_bounds.rs`), no seed failed, and:

| Plan, 1,024 seeds | Time on 8 threads: now; books watching; books taxing | Shift in terminal wealth: median; 95th percentile of its size; worst | Shift in tax, US; Canada: median (worst) |
| --- | --- | --- | --- |
| Dual filer, mean $204,069 | 6.2 to 8.9 s; 6.4 s; 5.0 to 7.2 s | -$0.32; $4.18; -$18.28 | +$0.36 (+$23.64); $0.00 (+$10.64) |
| Integration, mean $923 | 16.9 to 22.9 s; 17.1 s; 18.4 s | $0.00; $0.00; -$0.14 | $0.00 (+$0.03); $0.00 (+$0.25) |
| 86-year-old, mean $1,157,280 | 322 to 354 s; 353 s; 332 s | -$6.38; $59.79; -$237.80 | +$0.06 (+$30.28); +$5.45 (+$207.10) |

Two runs of the same arm differ by as much as 40% in time. Watching, the
books change no result and cost no time beyond that; on the heaviest path alone (82,889
lots in one account) they add 7% to its time and 20 MB to its 2.45 GB. No
funded fraction moves by more than 0.00015, and no essential shortfall by more
than $0.49.

On every seed the tax difference is at most 0.21 times the summed difference
of each sale's gain, itself under two cents a lot sold: every shift is
rounding.
It has one sign: a sale takes its share of a lot's basis rounded down, so
gains come early. Over a lot's life that nets to nothing, but proportional
relief never sells a lot out, and a death's deemed sale is still worked out in
`f64`, so here it does not come back. Rounding down also turns some losses of
a cent or two into none, so fewer replacements are split: the `f64` book holds
fewer lots (the 86-year-old's median, 1,204 to 1,032).

Lot relief, on the same seeds (`--lot_relief highest-basis`, hidden): selling
the highest US basis first within each security, as native TPAW does, instead
of a slice of every lot, keeps the 86-year-old's lots in one account to a
median of 25 (95th percentile 87, most 223) from 1,204 (18,073, 82,889), and
1,024 paths take 2 s and 30 MB instead of 322 s and 5.3 GB. US tax falls (a
median $501), every funded fraction of the 86-year-old's that moves rises
(travel by a median 0.0005, at most 0.040), and Canadian tax rises (a median $25,950, more the
longer the life): gains left unrealized are deemed realized at the death, in
one year. Without a pooled cost book the simulator keeps a Canadian cost per
lot, so which lots are sold changes Canada's gain; averaged as identical
properties it would not. Its lots open at their part of their owner's pool
(the holdings projection keys Canada's records by pool,
`../Core/README.md`, "The holdings projection"), so at the opening each
share of a security costs the same, but purchases during the run are kept
per lot.

Since, the prototype keeps the books as production would: each account
opened with its owners, Canada's records by pool in every account it does not
shelter (the holdings projection's rule), each pooled lot's Canadian cost per
share in the floating-point book its owners' pools' average once synced, a
part a matched loss splits off a lot split off it on the books (`split`) and
the loss deferred into it, and at a death each country's rule taken from the
dead owners' entries, their shares passed to the new owners (`pass`) and the
account retitled, the books synced before and after each death, and Canada's
deemed sale of the value less the cost the books hold. Measured on 1,024 seeds
of three invented plans (the dual filer under `fixed-plan-h`, the integration
fixture and the joint household of `joint_household.yaml` with proportional
tax, both under TPAW), each arm alone through the limiter, books taxing
against the floating-point book:

| Plan, 1,024 seeds | Wall time, 8 threads | Peak memory | Terminal wealth: median; 95th percentile of its size; worst | Tax, US; Canada: median (worst) | Flexible spending paid: worst |
| --- | --- | --- | --- | --- | --- |
| Dual filer, mean $196,601 | 4.3 s; 3.4 s | 0.14; 0.11 GB | $0.00; $24.39; -$261.32 | +$0.33 (+$26.80); -$0.10 (+$259.63) | none moved |
| Integration, mean $940 | 15.1 s; 15.2 s | 0.15; 0.12 GB | $0.00; $0.00; +$3.73 | $0.00 (+$0.02); $0.00 (-$3.73) | -$0.13 |
| Joint household, mean $762,681 | 56.3 s; 36.3 s | 0.62; 0.30 GB | $0.00; $243.08; +$1,237.57 | +$5.62 (+$53.17); -$8.32 (-$1,262.62) | +$3.32 |

The shift is not rounding alone, so the default is not switched. In the
joint household each spouse holds a fund in two accounts Canada does not
shelter, so each pool averages lots the floating-point book costs apart:
Canada's tax falls on 973 seeds of 1,024, the law's average cost (ITA
s. 47(1)) rather than a per-lot cost. Everywhere, each sale gives up its cost
rounded down, per owner, so gains come early and the US's tax rises on
almost every seed, by cents a sale; over 17,000 sales that reaches dollars.
Some single sales still differ by more than rounding (at most $85.66 of US
gain on one lot of the dual filer): the floating-point book changes a lot's
basis between syncs, and the books take it only at the next one. The books
cost 1.7 to 6.4 times the time while each record was a list searched entry
by entry (13.0, 28.0 and 377.6 s); now that a record finds an entry by its
lot's account and slot, a run on the books takes no longer than one without
them. Two take less: on the books the joint household holds a third fewer
lots at its peak (1,366 against 2,025 on average), likely because lots that
share their owners' pool's Canadian cost per share can merge in the
floating-point book. The wall
times are the second measurement's; the shifts are the first's. A run on the
books is not repeatable to the cent: two runs of one build differ by cents on
about a tenth of the dual filer's seeds, likely because the lots the
floating-point book dropped are retired in a hash map's order. Without the
books a run is repeatable. Since, they are retired in the order of their
accounts and slots, and two runs of one build match exactly.

Since, a match is taken on the books as it is made, and each trade is
priced at a whole-cent quote. The replacement journal works out each
matched loss in cents from the books' sale (the loss the books reported,
its matched part rounded down, the rounding carried) and the books split the
matched shares off their lot and defer the loss into them, each owner their
part, at once, before any later trade (`ProvedBooks::matched`), rather than
taking the floating-point book's change of basis at the next sync. A sale is
priced at the quote the month's level gives a share, rounded to the nearest
cent, its proceeds rounded to a cent and Canada's converted at the sale's
rate; a purchase the books take in is paid the same way. On the same plans
and seeds, against the same floating-point arms:

| Plan, 1,024 seeds | Wall time, 8 threads: books | Terminal wealth: median; 95th percentile of its size; worst | Tax, US; Canada: median (worst) | Largest shift of one sale's gain, US; Canada |
| --- | --- | --- | --- | --- |
| Dual filer | 3.5 s | $0.00; $7.13; -$19.99 | +$0.33 (+$13.22); -$0.49 (-$21.66) | $9.84; $12.80 |
| Integration | 17.5 s | $0.00; $0.00; +$3.59 | $0.00 (+$0.04); $0.00 (-$3.59) | under $0.05 |
| Joint household | 42.5 s | $0.00; $236.07; +$1,237.53 | +$5.75 (+$53.85); -$8.14 (-$1,258.77) | $39.64; $34.92 |

No deferral or split is now taken from the floating-point book at a sync.
Matching at once removes the single-sale shifts beyond rounding: with the
matches alone, before the quotes, no sale's US gain moved by more than five
cents on the dual filer (it moved by up to $85.66 before), and its worst
path by $16.61 rather than $261.32. The whole-cent quote then moves each
sale by up to half a cent a share: a synthetic sleeve's share is worth a
dollar or a few, so a large sale moves by dollars ($39.64 at most), of
either sign, and over a path they nearly cancel. The joint household's
Canadian shift is still the law's average cost over two accounts (ITA
s. 47(1)), as before.

The proved books are now the default in `MCRunner`. Each sale is taxed
on the gain they report. The option `--proved_books off` (`without_proved_books`)
keeps none, for comparison. A custody opening keeps them too (below).
The books keep nominal cents: under nominal
accounting the floating-point book re-expresses each lot's cost in each
month's purchasing power, and each amount crossing to the books is now
multiplied by the price level it is in (a spending sale's at its sale
point's), so no re-expression reaches them as a change of cost. A synthetic
sleeve's share is priced at $100, so a whole-cent quote moves a sale by
what it moves a real fund's. At a death, where Canada pools, the shares a
rule deems sold leave the dead owner's pool at its cost as they pass and
the successors take them at their value (ITA s. 70(5)); the shares rolled
over pass at the pool's cost (70(6)). On the same plans and seeds, books
against `--proved_books off`, each arm alone through the limiter:

| Plan, 1,024 seeds | Wall time, 8 threads: off; books | Peak memory | Terminal wealth: median; 95th percentile of its size; worst | Tax, US; Canada: median (worst) | Largest shift of one sale's gain, US; Canada |
| --- | --- | --- | --- | --- | --- |
| Dual filer, mean $196,601 | 4.3 s; 3.3 s | 0.15; 0.10 GB | $0.00; $3.26; +$16.51 | +$0.38 (+$15.99); -$0.30 (-$18.92) | $0.20; $2.19 |
| Integration, mean $940 | 16.2 s; 18.2 s | 0.15; 0.12 GB | $0.00; $0.00; +$3.68 | $0.00 (+$0.02); $0.00 (-$3.68) | $0.93; $0.38 |
| Joint household, mean $762,681 | 53.5 s; 41.7 s | 0.63; 0.33 GB | $0.00; $246.97; +$1,286.61 | +$6.14 (+$71.81); -$9.27 (-$1,311.64) | $0.77; $22.80 |

No seed failed, no essential shortfall moved by more than $0.74 and no
flexible spending paid by more than $3.32. What is left is the decided
arithmetic: each sale's cost rounded down per owner (the US's tax rises by
cents a sale), each quote and proceeds to a cent, and Canada's average cost
over an owner's accounts, the joint household's whole Canadian shift.
Changed test expectations, each by its mechanism: an in-kind gift then a
sale of a third of each sleeve's shares realizes $30.01 and C$30.02, not
$30; a death's step-up, deemed sale and Canadian costs agree to a cent a
lot; where a survivor holds a security in two accounts, Canada's cost is
the two accounts' together, the survivor's pool averaging them; two lots a
death gives one value a share coalesce in the floating-point book, a no-op
on the books; a coalesced run's gains and score agree with an uncoalesced
one's to two cents a sale; nominal_funds' liquidation sells at the quote
$42.53 for $42.526; an HSA's bonds realize a Canadian cent, the half of a
cost converted and rounded to a cent rounded down. No score golden moved:
they run without tax.

Still taken from the floating-point book at each sync, and so not yet the
books' own: which lots a sale takes and how much of each, a lot it moved
or regrew, and changes of cost it made (counted as rebases: 4,678, 149 and
23,654 at most on a path of the three plans). Since, a custody opening runs on the books by default, and Canada's
pooled cost book (`tax::ca::acb_book`), the pooled realization and the
evidence policy's Canadian finalization are gone. The opening's sales are
made on the books (`portfolio::Books::sell`): proceeds in whole cents, each
owner's cost rounded down per sale, and a pool a sale took from restated,
lot by lot, at the books' cost after it. Its losses are matched as any
path's are, the US's at once and Canada's at the end of the period after
the sale (ITA s. 54), from the purchases the opening's history and the path
make, a spouse's included, and purchases an affiliate made outside the
household's accounts as the household declares them (`affiliate_purchases`
in the opening's evidence, each with the shares the affiliate still held at
the end of the period after the loss, `held_at_period_end`, which are all
Canada counts, ITA s. 54; a loss one replaces is denied, its cost the
affiliate's, outside the books), and deferred on the books: an opening loss
replaced in the window is denied and deferred into the pool (it stood under
the evidence policy without a legal-scope declaration). Each opening sale's receipt is recomputed at seeding from the sale
the books made, which the executed custody keeps (`BookedSale`: its shares,
its proceeds in each currency and each country's cost, in cents) and binds
into its identity: a receipt whose shares, proceeds or gain in either
country differ, one naming no such sale, and a sale with no receipt are
refused, and a lot the sale left holding shares must have given up its US
basis as the books do (restoring the checks receipts had against the pooled
source book; Canada's pool after the sale is not yet checked this way).
The custody record
(`tax::custody::Custody`) keeps who owns each account and what property
each lot is; one property is one security, and an opening that declares two
securities one property is refused. A run still refuses to publish what it
cannot know: a loss sold in the 30 days after the opening whose window
reaches before it, where an account's history neither reports its purchases
of the property then nor declares that it made none, is reported unresolved
(`incomplete_replacement_evidence`, with the history's gaps), and the
publication check blocks the run. On the three plans and seeds above,
which have no custody opening, against the lean-spec default binary, every
seed's row is identical (terminal wealth, each country's tax, spending,
lots), in 3.2, 15.7 and 46.5 s against 3.2, 15.9 and 43.3 s.

Still taken from the floating-point book at each sync, measured on the same
runs: lots that shrank without a sale through the books, sold there at
their US basis (a median 276, 331 and 49,620 a path; at most 1,221, 486
and 212,816), and changes of cost (at most 4,678, 149 and 23,654 rebases).
The shrinking is the floating-point book taking shares out of a lot
outside `ProvedBooks::sell`; moving those withdrawals and the choice of
lots onto the books is what is left of item 12.

Since, every share withdrawal goes through the books as it is made. A sale
in an account both countries shelter (the rebalance's turnover in an RRSP
or IRA, spending and tax paid from one) is sold on the books though no one
taxes it; the last death's tax payment, whose gains the deemed sale has
already realized, is sold on them without reporting a gain again; a gift in
kind leaves them with its cost and no proceeds (`ProvedBooks::give`,
realizing nothing: IRC §170(e), ITA s. 38(a.1)); and a premium or a cash
value draw, which drained a slice of every lot without a sale, now sells it
(`PortfolioState::debit_selling`), its gains taxed where they arise as any
withdrawal's, so no sale goes untaxed. A premium drawn from a plan is now
reported as the plan's distribution, as any withdrawal from it is (ITA
s. 146(8), IRC §408(d)(1); `a_premium_paid_from_a_plan_is_its_distribution`). On eight seeds of each of the
three plans, the syncs that sold 234,722, 3,623 and 0 lots at their US basis
and retired 107, 0 and 8 sell and retire none; what grew there was a
remainder below a hundred-millionth of a share of a lot the books sold in
full (129 on the integration fixture), which is now the same lot. The
changes of cost the books take at a sync are now only each death's
step-ups and deemed sales (19,198 rebases on the joint household's eight
seeds).

Since, the books choose the lots a sale takes (`ProvedBooks::choose`,
through a `Chooser` each sale's planner is handed): the same part of every
lot of a security, its whole hundred-millionths of a share spread over the
lots by what each holds on the books, rounded down and carried; or, under
`--lot_relief highest-basis`, its lots of the highest US cost a share on the
books first, then the oldest holding, the oldest purchase, the book's
order. A lot the books have not seen is taken in first. The floating-point
book prices the sale and keeps what it leaves of each lot; a lot sold in
full is named at its whole quantity, so nothing is left of it. The rebalance,
spending, tax payments and a premium's sale are chosen this way; a gift in
kind then still took the lots of the highest gain the floating-point book
read, and gave them on the books (since, the books choose those too). The sync's fallback is gone: a lot it finds
shrunk, grown, moved or gone outside the books refuses the path. What the
books still take at a sync is a purchase, a part a matched loss split off a
lot that stands for lots merged into it, and each death's change of cost.
An account an overlay manages (a hedge's cash bucket) holds cash, not shares,
and is not on the books. A strategy whose scalar balance spends an account to
nothing before its shares are sold clears them; they leave the books at
their cost, realizing nothing, and are counted (`cleared`). A match on a lot
that stands for lots merged into it is taken on the books as it is made, the
part split off each merged slot by its shares.

Measured on the three plans and seeds above, against the lean-spec default
binary, each arm alone through the limiter:

| Plan, 1,024 seeds | Wall time, 8 threads: lean-spec; now | Peak memory | Terminal wealth: median; 95th percentile of its size; worst | Tax, US; Canada: 95th percentile of its size (worst) |
| --- | --- | --- | --- | --- |
| Dual filer | 3.2 s; 3.5 s | 0.11; 0.09 GB | $0.00; $0.13; -$4.19 | $0.10 (-$0.59); $0.15 (+$4.19) |
| Integration | 15.7 s; 17.2 s | 0.12; 0.13 GB | $0.00; $0.00; +$0.06 | $0.00 (+$0.00); $0.02 (-$0.04) |
| Joint household | 46.0 s; 47.3 s | 0.38; 0.29 GB | $0.00; $6.92; -$151.06 | $2.84 (-$36.99); $11.56 (+$151.06) |

No seed failed or was refused, and no sync sold, retired or took in again a
lot (on the lean-spec binary a joint path's syncs sold up to 212,816 lots).
No essential shortfall moved by more than $0.09 and no flexible spending
paid by more than $0.51. The wall times are within the run-to-run noise
measured before (up to 40%). Sending every withdrawal through the books
alone moves the joint household's worst seed (511) by $0.004; the books'
choice of lots moves it by $151.06, all of it Canadian tax at the last
death (its balances and monthly tax agree to the cent until then). Traced
since, it is a defect of the lean-spec arm, which the books' choice
removes. There, a rebalance that sold all of the cash account's bonds took
the same fraction of each lot in floating point and left 2.3e-13 of a share
worth 1.5e-11 dollars, and the sleeve's quote became their ratio, $63.38 a
share rather than the bond's $100. When the account bought bonds again,
before the first death, it bought at that quote, 41.32 shares for $2,618.62
rather than 26.19, and every later bond purchase there followed.
Canada pools a person's bonds across their accounts (ITA s. 47(1)), so the
pool's average cost a share mixed shares worth $63.38 with shares worth
$100, and moved cost between the cash account and the two joint accounts,
which the deaths count in different shares (one-half, three-quarters and
one-quarter at the first). The deemed gains moved by -$141.35 at the first
death, a loss carried forward that absorbs the gains between, and by
+$2,060.29 at the last, where the tax lands. On the books a sale of a
whole sleeve names every lot whole, nothing is left of it, and the bonds
are bought again at the quote the sleeve kept, $100, as in every other
account. The dual filer's seed 79, which the first measurement
refused (a match on a merged lot the books left to the sync), runs.

Since, each death is the books' own (`ProvedBooks::die`), as
`Household.die` runs it: in every account a country neither shelters nor
carries over, a survivor's shares of each block it counts as the dead
owner's (`Passing.counted`, §2040(b)'s one-half counting the owners alike)
are added up under the key their record keeps them under, and given their
value in one step-up or deemed sale; then each block passes to whoever
takes the dead owner's share of its account (`pass`), the dead owner's
shares leaving their record at their cost, a pool's average where Canada
pools, and going at the value the country's rule gives them, the rest at
that cost; and the account is retitled. The day's whole-cent quote for each security
values every block of it, converted to Canadian dollars at the day's rate
for Canada. The floating-point book takes the books' costs, and a sync takes no
change of cost at a death.

Since, every purchase reaches the books as it is made (`ProvedBooks::buy`):
the replacement journal hands each lot it captures to the books as the
purchase is settled, with the matches it made, at the day's whole-cent
quote, so a sale later in the month reads a pool that holds it; a purchase
a sync finds refuses the path. The month's fold reports its spending sales
to the books only once it is done, so the purchases it makes after them (an
income credit, a reinvested distribution) wait until those sales have
reached the books, and reach them then. A gift in kind's lots are the books' choice
too (`ProvedBooks::gift`): those whose US cost on the books is the least a
dollar of their value first, the gain the gift avoids being the most (IRC
§170(e), ITA s. 38(a.1)), each lot valued at its whole-cent quote, whole
lots while their value fits and whole hundred-millionths of a share of the
next. An overlay's credit back to an account
(`credit_usd_to_account`) is now captured as an exogenous credit is, a
purchase that may replace a loss. One symbol priced differently in two
accounts was then still one security on the books: a cash account's
synthetic units at a constant $100 and a taxable account's index shares at
$400 were pooled by Canada as identical property, so a cash account's
purchase earlier in a month lowered the taxable account's average cost
(`december_loss_replaced_in_january_is_settled_in_its_sales_year` priced
its shares at $100, as the cash account did, until each security had one
price, below).

Measured on the three plans and seeds above, against the lean-spec default
binary, each arm alone through the limiter:

| Plan, 1,024 seeds | Wall time, 8 threads: lean-spec; now | Peak memory | Terminal wealth: median; 95th percentile of its size; worst | Tax, US; Canada: 95th percentile of its size (worst) |
| --- | --- | --- | --- | --- |
| Dual filer | 3.4 s; 3.9 s | 0.09; 0.10 GB | $0.00; $0.38; +$2.00 | $0.20 (+$2.48); $0.43 (-$2.25) |
| Integration | 19.3 s; 16.2 s | 0.12; 0.12 GB | $0.00; $0.00; +$0.45 | $0.00 (+$0.00); $0.00 (-$0.45) |
| Joint household | 63.2 s; 44.9 s | 0.30; 0.39 GB | $0.00; $5.94; -$133.52 | $1.66 (+$3.53); $6.04 (+$134.79) |

No seed failed or was refused; no sync took a change of cost (the lean-spec
syncs rebased up to 4,651, 149 and 46,232 entries a path at deaths) or a
purchase (every purchase, 1,309,237 on the joint household, reached the
books as it was made). No essential shortfall moved by more than $0.04 and
no flexible spending paid by more than $2.30; the times are within the
run-to-run noise. All of the shift is the deaths': taking purchases as made
moved no seed by more than $0.23, and the premiums and gifts in kind moved
none (the plans pay no premium from a plan and give nothing in kind). Two
causes:

* A deemed sale is valued at whole-cent quotes and costed per pool, rounded
  down: on the dual filer's seed 509, C$14,727.67 of deemed gain where
  `f64` worked out C$14,724.97, on thousands of shares a quote half a cent
  at most from their price.
* Canada's deemed gain is now the dead owner's shares' value less their own
  pool's cost. The lean-spec arm took each account's counted share of its
  value less that share of the cost all its owners' pools held there, which
  differs where the owners' pools average differently: the joint
  household's accounts are held one-half, one-quarter and three-quarters by
  each spouse. On seed 530 the first death's deemed gain is C$44,567.13 on
  the books against C$42,520.11 (+C$2,047.02, $134.79 of Canadian tax); the
  last death's moves by C$0.59.

Since, two changes. A death passes the dead owner's shares at their value
or their cost as each block passes, as the spec now says (`Household.die`,
`Books.pass`): where a rule reaches a pool only in part, whoever acquires
the shares it reaches takes them at their value (ITA s. 70(5)(b)) and
whoever acquires the others takes them at their cost to the dead owner, the
pool's average (s. 70(6)(d)(ii)). Before, the books gave the reached shares
their value in the pool and then corrected each successor's cost
afterwards. Each block's shares leave the pool at its average, so each
block's deemed gain is its own and is recorded in its account: a pool held
in two accounts reports two lines where it reported one, the same in all to
a cent a block. The dead owner's share passes to whoever takes it
(`TaxAttribution::takers`), as `Death.successorsOf` says, at the death
itself, not to the account's owners after at the next sync. An account no
one takes (a last death with no heirs, whose estate is not modeled) stays
with the dead owner, and their shares there are given their value where
they are.

And a cash account's units are a security of their own. Its synthetic
units keep a constant $100 a share while the market's grow, and they shared
a name, `SYNTH_STOCKS` or `SYNTH_BONDS`, with a taxable account's index
shares at $400, so Canada pooled the two as identical property. Units that
keep a constant price, a cash account's and a life-insurance cash value's,
are now named apart (`SYNTH_CASH_STOCKS`, `SYNTH_CASH_BONDS`), so a cash
account's purchase no longer moves a taxable account's average cost
(`december_loss_replaced_in_january_is_settled_in_its_sales_year` prices
its shares at $400 again).

Each synthetic index has one price in its quoting currency.
`PortfolioState::bind_index_quotes` checks the opening marks and supplies
that quote to every account that can buy it. A sleeve that has yet to buy
follows the same returns, residual shocks and distributions as one that
holds the fund. Its first purchase uses the current price. The $40,000
safe balance beside named holdings in `from_holdings_round_trips_per_account`
is now 400 shares at $100 each, with the same $40,000 basis. Broker
cash and residual cash from opening trades enter the log as one unit per
dollar. For an unpooled opening, the simulator converts those cash proxies
to $100 units, keeping the lot identity and both total costs. The source log
and bound custody keep their original units. A legacy balance with no
priced custody stays balance-only on a rebalance, as on
other credits. Otherwise a small purchase could absorb the entire old
balance into its price. A premium sale of a whole sleeve closes it even
if the conversion to units fell a few floating-point steps short.

A routed fund or credited contract is a separate security from the index
under the replacement rule (`ReplacementJournal::security`). The books now
use that identity for prices and Canadian pools too. A $185.28 credited
unit and a $100 market bond can share a sleeve label while belonging to
different securities. The opening reserves their identities even for
future purchases and checkpoints retain them.

### A death

Each country's treatment is one value in production, `tax::treatment::US`
and `tax::treatment::CANADA` (`shared/crates/tax/src/treatment.rs`): the
account types it shelters, how it counts the dead person's share, and what
a death does to the share that passes, as `Law/` encodes them. Deaths
(`sim::runner::pass_at_death`), loss replacements, and the gains and income
an account realizes (`tax::treatment::as_it_arises`, "What each country taxes
as it arises", below) ask them; nothing else decides by country.
Production's account types map onto the spec's wrappers: taxable, Canadian
non-registered and cash accounts are ordinary;
a 401(k), a 457(b) and the UC plan are read as an IRA is, sheltered in both;
so is a life-insurance cash value, which holds no lots.

A plan file states what the household needs: per member `us_citizen`,
`resident_in_canada` (true unless said otherwise),
`elects_out_of_rollover` and their own `heirs:` in shares; per account
`owner:` (held alone) or `owners:` with what each contributed and
`holding:` alone, in common or joint. A member who names no heirs takes the
plan's top-level `heirs:`, or else the children in `descendants:` equally,
less the member either way; if no one is left, they have none. The loader
refuses what the spec cannot write down: an owner or heir who is not a
member or is listed twice, weights below zero or all zero, a joint holding
with one owner, a member who is their own heir. Plans with one `owner` per
account load as before. Facts are events
(`PersonEvent::DeathTaxFactsDeclared`, US citizenship from `Birthed`);
each member's heirs are a `HouseholdEvent::HeirsNamed`; a joint holding is
`TaxAttribution::Joint`. At a death an heir who has already died takes
nothing, and the rest take the share in their shares: who is alive is not
in the spec yet.

`shared/crates/sim/tests/spec_death_rules.rs` runs the household of the
death examples through the simulator, and `ownership.rs`'s tests in `sim`
run the pooled book. Where they agree:

* Ownership passes as the holding says (`Death.passHolding`): a joint
  account's share to the surviving joint owners alike, by survivorship, the
  account staying joint while two are left; one held alone or in common to
  the spouse, or else to the heirs in their shares. The dead person owns
  nothing afterwards, and every gain realized after the death is divided
  among the new owners.
* Ada and Ben, US citizens resident in Canada, hold the brokerage jointly,
  a quarter and three quarters. At her death the US steps up half of each
  lot ($750.00 and $1,250.00), Canada rolls her share over, nothing is
  realized, and Ben owns every account alone. Were Ben not a US citizen,
  the US would step up her quarter ($675.00 and $1,125.00).
* Were Ben resident in the US, Ada resident in the US, or her
  representative to elect out, Canada would deem her quarter sold: it
  realizes a quarter of each lot's value less its cost, and its books move
  by exactly that.
* A share that passes by survivorship to someone other than the spouse is
  not rolled over: an account Ada holds jointly with Cy passes to Cy and
  Canada deems her half sold ($50.00 and $100.00); one held by Ada, Ben and
  Cy passes to Ben and Cy, three eighths and five, and Canada deems her
  quarter sold. Unmarried, her joint share passes to Ben and her heirs take
  none of it.
* At Ben's death with no spouse, the children inherit everything. The US
  steps up every lot it does not shelter, the TFSA's among them; Canada
  deems every lot it does not shelter sold, leaving the TFSA; neither
  touches the RRSP. Canada deems them sold wherever Ben lived.
* Named heirs take a share held in common in their shares, and each
  member's heirs are their own: Ada's share passes to Cy and Di, three to
  one, and Ben's to Di alone, or, if he names none, to the children
  equally.
* In the pooled book, a rollover steps up only what the US does not
  shelter, and a death with one living heir passes the pools and the USD to
  that heir at their value.

Production was changed for each of these. Before, only accounts the dead
person owned alone were touched; the US stepped up every such account,
RRSP, TFSA, IRA and Roth IRA included; Canada always rolled over to a
spouse; a death with no spouse left the accounts with the dead person, and
stopped the path if they held currency in a pooled book; the plan file
had one owner per account and no facts or heirs; and, once it had heirs,
they were the household's, the same for every member who died.

Where they do not:

| Production | The spec | Test |
| --- | --- | --- |
| The simulator works per share in `f64`: the dead owner's part of a lot moves its basis by that share of its value less its basis. | The dead owner's part of basis and value are each divided to the cent, with carried rounding. Below a cent a lot. | `spec_death_rules.rs`, to a hundredth of a cent |
| A pooled cost book holds each account for one owner, so a joint account cannot be in it, and it passes each account whole to one successor. Several heirs are refused while anyone is alive; at the last death the book's accounts stay with the dead person. Native continuation (`plan_loader::retirement`) also binds each account to one owner. | Any holding, any heirs. Read from s. 47, each owner's part of a jointly held lot enters that owner's pool (`../Law/README.md`, "ACB averaging"): to follow it, the pooled book would take a joint account and divide each lot among its owners' pools. | `a_pooled_book_cannot_pass_an_account_to_several_heirs` |
| With no spouse and no heirs, an account held alone or in common stays with the dead person; if anyone is alive and the dead person held currency in a pooled book, the path stops. | A death names heirs; such a death cannot be written down. | `continuing_nonspousal_estate_is_not_silently_treated_as_the_decedent` (`tax-optimize`) |
| A lot keeps one holding period: one stepped up in whole takes the inherited start (§1223(9)), one stepped up in part keeps its own. | No dates. | |
| Residence and citizenship are read only at a death; the household's income tax is still worked out as resident in Canada. | A country taxes the gains realized in the accounts it does not shelter, as they arise (`TaxTreatment.taxed`): the US a TFSA's, as production now does. "What each country taxes as it arises", below. | |

A loss replaced in another account: the household US matcher (with a
pooled book) matches across a member's and their spouse's accounts, and
the US treatment says what happens. A loss replaced in an RRSP is denied,
as in an IRA; one replaced in a TFSA is added to the replacement's US basis
with the sold shares' holding period
(`household_us_defers_a_loss_into_a_tfsa_and_denies_it_into_an_rrsp`).
Before, RRSP and TFSA purchases were not matched. Without a pooled book,
the matcher (`wash_sale/unbound.rs`) does the same in both countries: it
matches across the seller's own accounts and a spouse's, and each
country's treatment says what happens, so a loss replaced in an RRSP is
denied in both, and one replaced in a TFSA is added to the replacement's
US basis and denied in Canada
(`a_sheltered_replacement_is_denied_where_its_country_shelters_it`,
`a_sleeve_bought_in_a_cad_account_replaces_what_its_shares_are_worth`).
With a pooled book, Canada's superficial-loss window looks only at the
same account, where both countries defer; so there Canada never meets a
TFSA or RRSP replacement of another account's sale and keeps the loss,
where the spec, given the match, denies it. Which sale is matched to which
replacement is now the spec's too: "Wash sales and superficial losses",
below.

### Funding

Production decides which accounts may pay with a `FundingPolicy`. Under the
legacy policy every account may. Under `UnrestrictedOnly` only cash and
taxable accounts may; retirement accounts, TFSAs and 529 plans are reserved
(`PortfolioState::can_fund`). The tax-aware code then draws by a tier for
each account type (`tax_drain_tier`: cash, taxable, TFSA, tax-deferred, Roth;
a 529 plan is skipped), and within a tier by `AccountId`. That is the list
the spec is given. For spending, the month's pay comes first in the list.

`shared/crates/strategy/tests/spec_funding.rs` writes down the list each
production path says it uses, gives it to a transcription of `fund`, and
compares, on invented households of one to five accounts holding only cash.
Run it with `cargo test -p strategy --test spec_funding` from `shared/`.

Two folds pay a month's spending: the shared consumption fold, which the
fixed plan and the conditional plan use, and `PortfolioState::fold_accounts`,
which TPAW, SPAW, Kaplan and DasDP call with their own total. Both spend the
month's pay first, netting it against each account's amount in proportion.
Then each account the withdrawal names gives what it is asked or all it
holds, and what it names no account for is unpaid.

Where they agree:

* Paying a tax bill. The runner draws on the accounts the bill proposed
  first, then the others, each group by tier and id, and carries what it
  cannot pay as unpaid tax. On every household tried, under both policies, it
  takes what `fund` takes from each account and nothing from a reserved one,
  and the unpaid tax is the spec's shortfall. That code is private to the
  runner, so the test runs it for one month through `MCRunner`.
* Spending through the tax-aware sequencer (`TaxAwareSequencer`), through
  either fold. The pay covers what it can, and the accounts the sequencer
  ranks pay the rest in order. On every household tried, with and without
  pay, each account gives what `fund` takes from it over the pay and then the
  sequencer's list, and the same amount is reported unpaid. With $2,000 in
  cash, $5,000 in a Roth IRA, $3,000 due and $1,500 of pay, cash gives $1,500
  and the Roth IRA nothing (`with_pay_the_sequencer_pays_the_rest_in_order`).
  It used to rank the whole $3,000, and the fold netted the pay against both
  accounts, so cash gave $1,000 and the Roth IRA $500. A sequencer that ranks
  none of the accounts it is offered pays nothing from them: under the legacy
  policy a 529 plan alone keeps its $10,000, and the $3,000 due is unpaid,
  less what the pay covers
  (`a_sequencer_that_ranks_no_account_pays_nothing_from_them`). It used to
  keep the strategy's split, which drew all of it from the 529 plan.
* Spending through the proportional split most strategies use
  (`proportional_by_balance`: TPAW, SPAW, Kaplan, the fixed plan and the
  conditional plan). It draws on every account that may pay, in proportion to
  its balance. Covered whole-cent USD requests use the same floors
  and residual order as `Books.fundProportional`. It never names a
  reserved account, and when the accounts hold enough it takes no more than
  each holds and pays the whole amount. Asked for more than they hold, it
  still splits the whole amount: $3,000 across two accounts of $1,000 asks
  each for $1,500
  (`the_proportional_split_asks_for_more_than_the_accounts_hold`). That is
  only the request: the fold gives each account's $1,000 and reports the
  other $1,000 unpaid
  (`the_split_spending_the_accounts_cannot_pay_is_spent_less`).
* A need the accounts cannot pay is spent less (`fund_consumed`). Through
  either fold, the pay and the accounts give what they have, and the rest is
  reported (`PortfolioState::unpaid_spending_usd`). The run goes on, and a
  reserved account keeps all it holds
  (`spending_the_accounts_cannot_pay_is_spent_less`). The consumption fold
  used to stop the run, and TPAW's fold dropped the rest unreported. The
  figure is whole cents, as every other amount is: a household that spends
  exactly what it holds leaves nothing unpaid, though netting and splitting
  in floating point leave a fraction of a cent over
  (`spending_exactly_what_the_household_holds_leaves_nothing_unpaid`). Both
  runners log it after the fold (`Funding::SpendingUnpaid`), with no receipt
  for less than half a cent.
* What scoring reads. It reads each month's withdrawal less what was left
  unpaid (`SimView::collect_withdrawals_by_month`,
  `WithdrawalDecision::less_unpaid`). The household pays essential spending
  first, so what is unpaid comes off discretionary spending first, then
  flexible, then essential: unpaid essentials are an essential shortfall,
  and unpaid flexible spending is flexible budget left unpaid, not consumption
  (`what_is_unpaid_comes_off_flexible_before_essential`). The fixed plan and
  TPAW, sequenced, on a retiree who needs $3,000 and whose 529 plan the
  sequencer never ranks, spend the $2,000 the other accounts hold, and scoring
  finds a $1,000 essential shortfall
  (`the_fixed_plan_spends_less_when_its_ranked_accounts_run_out`,
  `tpaw_spends_less_when_its_ranked_accounts_run_out`).
* A housing month. A housing receipt counts its cash costs as paid out of the
  month's essential spending. When the accounts cannot pay all of it,
  scoring reads the month as what was paid: the cash costs take what was
  paid, the shelter is still valued, and the rest is an essential shortfall.
  A conditional plan built by hand, given dated access to a 529 plan the
  sequencer never ranks, buys a home it cannot pay the down payment on
  (`a_short_housing_month_is_read_as_what_was_paid`). Scoring used to refuse
  such a month. No household a plan file describes is short there: only the
  conditional plan settles housing, it decides its spending within its pay
  and the accounts it may draw on, and the sequencer ranks every account type
  a plan file declares
  (`every_account_a_plan_declares_is_one_the_sequencer_ranks`).
* Which account pays a premium, an annuity purchase or a home's down payment.
  `premium_funding_account` picks only an account the funding policy lets fund
  (`PortfolioState::can_pay_premium`), so under `UnrestrictedOnly`, with the
  taxable account empty, a $105 disability premium leaves a traditional IRA
  alone (`a_premium_is_never_drawn_on_an_account_the_policy_reserves`). It
  used to pick without asking the policy, and drew that premium on the IRA.
  The flex sleeve's refill picked the same way and now asks too. A home sale's
  proceeds, credited to the same picked account, go to the account a death
  benefit would when no account the policy lets fund holds anything.
* Paying a life or disability premium. The runner draws it on the picked
  account and then on every other account that may pay a premium, by tier
  and id, as for a tax bill, and reports what they cannot pay
  (`PortfolioState::unpaid_premiums_usd`); the policy counts that month's
  premium unpaid. On every household tried, under both policies, it takes
  what `fund` takes from each account and nothing from a reserved one, and
  reports the spec's shortfall. A $500 premium against a taxable account
  holding $100, with $5,000 in cash beside it, takes $100 and then $400
  (`a_premium_larger_than_the_chosen_account_is_paid_from_the_next`). It used
  to debit the picked account down to zero and drop the rest, and the policy
  counted the month as paid unless the household held nothing at all.

Where they do not, with the test that pins what production does:

| Production | The spec | Test |
| --- | --- | --- |
| The sequencer keeps whatever amount the strategy gave an account it was not told about, even more than that account holds: $1,600 from an account holding $1,000. Such an account is an overlay's own cash; the one overlay that routes spending to it today caps the amount at what it holds. | Draw only on listed accounts, and never more than one holds. | `the_sequencer_keeps_an_unranked_accounts_amount_whatever_it_holds` |
| A home is bought even when the accounts cannot pay its down payment. The housing book settles the month's cash costs before the fold pays the spending, as if all of it were paid: the hand-built plan above pays $6,000 of $22,100 and still owns the home. No household a plan file describes is short there. | A need the accounts cannot pay is spent less. | `a_short_housing_month_is_read_as_what_was_paid` |

### Rebalancing

[The rebalance tests](../../../crates/sim/tests/spec_rebalance.rs)
run the planner's turnover on the proved books. In this case permissions
are unrestricted and there are no transfers or fees. A $100 contribution
with $800 of stocks and $50 of bonds used to trigger a $150 bond sale
at a 100% stock target. It now buys $100 of stocks with the contribution
and $50 with the bond sale. The ordinary runner passes zero net flow at
the opening. The [dated tests](../../../crates/sim/tests/spec_step.rs)
exercise the other stages of [the basket](Step/Rebalance.lean), including
rollback after a one-cent fee shortfall.

### Wash sales and superficial losses

Compared by test: `shared/crates/sim/tests/spec_wash_sales.rs` runs every
official example of `Register/Examples.lean` and its invented household through
production on the proved books, and the unit tests of
`sim::portfolio_state::wash_sale::unbound` run the regulation's examples, the
revenue ruling's IRA and the household's rules through the simulator. Every
match, every amount realized and every replacement's basis is the official
number.

One matcher. `portfolio::replacement` transcribes `matchAll`: losses in the
order of their sales, each to the acquisitions in the order made, each share
at most once, the loss on matched shares rounded down to a cent with the
rounding carried (`Loss.lossOn`), and a match whose loss rounds to nothing
kept. Each treatment says how its country matches (`tax::treatment`,
`replacing`: 30 days, and whether the replacement must be held at the end of
the period) and which accounts it shelters, so whether a match is deferred or
denied.

On the proved books. `portfolio::HoldingsProjection` keeps every sale beside
its ledgers, with its date and so its tax year, and how many of each lot's
shares have replaced a loss in each country. A `TradeEvent::LossMatched`
names its sale (the `Sell` envelope) and its lot; the projection checks it
against them, as `Register.AccountedFor` ties a match (the loss stated is the
sale's, the shares fit both the sale and the lot, the amount is the carried
share of the loss), and runs it on that country's records as `defer`, into
the lot's owners' entries under its key (in Canada, where it pools, their
pools, as s. 53(1)(f) adds a superficial loss to the acquirer's cost), or
records it denied. A sale's Canadian cost is what it took from the owner's
pool. `tax::wash_sale::settle` is the spec's settling (`settle`) on those books:
it reads the sales and lots, matches under each country's treatment, and
gives the matches as events. A `Sell` does not carry Canadian proceeds, so
the caller gives them.

In the simulator, without a pooled cost book (`wash_sale/unbound.rs`). The
journal records every loss, with the sale's whole loss in cents of its own
currency, and every acquisition, by purchase, reinvestment, rebalance in any
account, or opening execution. After every sale and acquisition the US
settles with `match_all` across the household's accounts; Canada settles at
the start of the first turn after a loss's period has ended, from the shares
held then, and what is unmatched is allowed. A match splits its replacement
lot so the loss goes to the matched shares only, deferred into their basis
with the US holding period carried over, or denied where the country shelters
the account, and is realized back dated to its sale. A sale in an account a
country shelters records no loss there.

With a pooled cost book, the household runner uses the same replacement
journal. The proved books take each replacement as it is made. For the US,
they split the acquisition into its matched and unmatched intervals. Each
matched interval receives the source lot's holding duration and the exact
nominal loss cents allocated by the matcher. Reversals carry the match-time
valuation and original sale date. Canada settles once the window ends,
using the quantities held before the new turn, and posts each deferral to
its acquirer's pool. A 529 plan or HSA can share its owner's Canadian pool
with ordinary accounts. A purchase in a Canadian sheltered account denies
the matched loss without a pool posting.

[Replacement lots at settlement](Register/Replacement.lean) specifies a
joint purchase that replaces two losses. Each taxpayer gets US parts with
independent bases and holding starts, while the Canadian deferrals enter
the ordinary pools. The proofs account for the original shares and every
cent of basis and reversal. A later sale can select a US part and use its
basis and holding period. The Rust comparison
`monthly_joint_replacements_tack_both_us_lots_and_preserve_the_canadian_pool`
checks the same monthly sales and buyback, dated reversal amounts by owner,
Canadian pooled basis, and the gain and character of a later sale. It also
runs with a changing price level and verifies the same nominal deferrals.

The [custody projection](../../../crates/portfolio/src/projection/owned_replacement.rs)
used by the dated runner tracks matching capacity separately for each
owner. In [the asymmetric joint example](../../../crates/sim/tests/spec_wash_sales.rs),
only Ada has a loss. A later joint sale realizes a $10 long-term loss for
Ada and a $10 short-term gain for Ben. Their combined gain is zero.
Comparing only the household total would miss both classifications.
The tests also check the next replacement's adjusted date and both
Canadian pools. Old aggregate matches still replay, but they supply no
remaining owner capacity. An inheritance does not count as a new
purchase. Open windows crossing succession need a separate comparison.

Every loss belongs to its sale's tax year. The default annual settlement
(`TaxSettlementRewriter`) reads a year only once each of its losses is
decided (`PortfolioState::losses_decided`): at the January turn, a year with
a loss whose period is still open waits for the first turn after the period
ends (`december_loss_replaced_in_january_is_settled_in_its_sales_year`). With
monthly turns on one day of the month every period of a year has ended by
the January turn. The nominal settlement reassesses a year instead.

Where it agrees, as far as the tests and the code show:

* The period is 30 calendar days before and after, both ends included, for
  both countries; the US decides as soon as both trades are past, Canada at
  the first turn after the period ends.
* Losses in the order of their sales, acquisitions in the order made, each
  share once, never more than the sale's loss, to the cent with the rounding
  carried, and a match of shares stands even if its loss rounds to nothing.
* Whose acquisitions count: the taxpayer's own accounts and a spouse's (the
  plan's marriages); a child's do not. A replacement in an account the
  country shelters is denied: an IRA in both countries, a TFSA in Canada,
  with or without a pooled book
  (`observed_retirement_purchase_reaches_assessor_without_inventing_taxable_basis`).
* Every loss is realized back in its sale's tax year, and a year is settled
  once its losses are decided, or, in the nominal settlement, reassessed.
* Canada, with or without a pooled book: share by share, each acquired share
  once, as far as its own lot is still held when the period ends. With a
  pooled book, each match's loss goes to the pool of whoever acquired its
  shares, the seller or a spouse, and older holdings take none
  (`a_loss_replaced_by_the_seller_and_a_spouse_goes_to_each_owners_pool`).
  The loss is recorded rounded to the cent, as without a pooled book
  (`a_recorded_loss_is_rounded_to_the_cent`); the loss denied is the loss on
  all the matched shares rounded down to a cent once, and each match takes
  its loss to the cent with the rounding carried, so the matches add up to
  it (`each_match_takes_its_loss_in_cents_with_the_rounding_carried`).
* The holding period carried over starts as many days before the purchase as
  the sold shares were held: `US.heldDays`.

Where it does not:

| Production | The spec |
| --- | --- |
| A US match splits the replacement lot, and each part carries its own basis and holding period. | `settleWithReplacementLots` computes the sublots. The generic monthly step still books and sells whole slots using average basis within each slot. |
| In the ordinary sleeve runner a sale or purchase in joint custody matches at account level, and the basis and reversal are attributed to the respective owners. Cross-account matching requires each selling owner to own the replacement account or be affiliated with one of its owners. | Each taxpayer independently matches their share. The comparison covers proportionate joint ownership across the loss sales and the replacement. |
| A lot that has been split sells whichever parts its lot selection chooses. | Shares sold are taken to be the ones not yet used. |
| Without a pooled book, shares are `f64`, and a cut a lot cannot represent exactly rounds to the nearest representable share. A loss is rounded to the cent of the sale's own currency when recorded, and one that rounds to no cent is no loss. | Whole shares and cents. |
| A synthetic sleeve (`SYNTH_STOCKS`, `SYNTH_BONDS`) is one security in all of the household's accounts: it stands for one index fund the household might hold in several of them. This is a conservative realism assumption: it credits no harvesting of losses between accounts. Each account buys at the common quote. When a CAD account uses native units, matching converts them at the exchange rate on the day of sale. A sleeve that stands for its account's own fund, one the account's market routes it to or a credited contract, is identical only to itself in that account, as before; the plan's routes are bound at the opening, before its trades are matched. Named securities match by the actual fund; with a pooled book, every lot by its declared property. | Which securities are identical is given. |
| A lot merged with other shares (the simulator merges long-term lots outside the 30 days after their purchase) is no longer any acquisition's own, so its shares replace nothing; without a pooled book, Canada, deciding once the period has ended, can meet one. With a pooled book, a purchase a broker reported before the book opened is bound to its security's opening lot, which may hold older shares too; the shares that lot holds at the end go to its reported purchases in the order made. | One slot per acquisition, never merged. Which shares are an acquisition's own under pooling (s. 47) is open (`../Law/README.md`). |
| Trades in the model are dated the first of a month, so a sale and a purchase a month apart are in the period only if the month has 30 days or fewer. | Dates as traded; production reports the first of the month as an assumption ("Settled for what follows", above). |
| The ordinary runner keeps market sleeves alongside the proved books. The dated runner replays owner matches through `OwnedLossMatched`. | Every match runs on the books. |

### What each country taxes as it arises

`shared/crates/sim/tests/spec_shelter_income.rs` transcribes `taxed` and runs
the invented taxpayer of `Register/Examples.lean` through the simulator, and one
household of an ordinary account, a TFSA, a 529 plan and an HSA through both
runners, without a pooled cost book and with one. Run it with
`cargo test -p sim --test spec_shelter_income` from `shared/`.

Production asks `tax::treatment::as_it_arises`, which reads each country's
`shelters`, for every gain and every payment of interest or dividends an
account realizes: each goes on the return of each country that does not
shelter the account, and on no other. A sale's gain is already each
country's own, measured from its own books (`RealizedLTCGUS` and
`RealizedSTCGUS` the US's, `RealizedGainCA` Canada's), so a country that
shelters the account is simply not told it.

Where they agree:

* A sale or a rebalance in a TFSA, a 529 plan or an HSA realizes its gain as
  one in an ordinary account does, and like one emits its `Sell` on its trade
  date in its account (`sim::runner::sale_gains_posted`). Ten shares bought for
  $1,000 and sold for $1,400 on June 1, 2026: the TFSA's $400 is on the US
  return and not Canada's, the 529 plan's on Canada's and not the US's, the
  ordinary account's on both, the RRSP's on neither. A sale an account makes
  to pay a withdrawal, a tax bill or the cash buffer is taxed the same way as
  a rebalance. An HSA's or a 529 plan's withdrawal is still no income in
  either country; the sale that pays it realizes Canada's gain.
* With a pooled cost book too: both runners tax the household's $800 on the
  US return and $1,200 on Canada's, whether its accounts sell to pay a
  withdrawal or to rebalance
  (`the_pooled_book_runner_taxes_each_accounts_gain_as_the_other_runner_does`,
  `the_pooled_book_runner_taxes_each_accounts_rebalance_as_the_other_runner_does`).
  The book keeps a 529 plan's or an HSA's Canadian cost in its owner's pool
  (`tax::ca::acb_book::pools_canadian_cost`), from its opening lots, and
  measures its gain from that pool, a death's deemed sale's too
  (`a_deemed_sale_at_death_measures_an_hsas_gain_from_its_owners_pool`); it
  keeps a TFSA's owner, whose sales realize their US gain from US basis, and
  no Canadian cost. A pooled
  opening that leaves out a TFSA, a 529 plan or an HSA is refused, and the
  scoring command refuses a plan whose custody evidence does not declare
  one, naming it, so no account sells with its gains taxed nowhere
  (`a_pooled_book_that_leaves_out_a_taxed_account_is_refused`,
  `an_undeclared_tfsa_or_hsa_refuses_the_plan`).
* Each gain is in the tax year of its date: sold on December 31, 2026, the
  ordinary account's $400 is 2026's in both countries; on January 1, 2027,
  2027's.
* Each owner's part of a gain, as the account's holding divides it
  (`TaxAttribution::divide`), goes on that owner's return, as in an ordinary
  account.
* A loss in a TFSA is a loss in the US only, and a matched loss is realized
  back in its sale's account and tax year, however late it is matched; one
  replaced in a TFSA is deferred into it in the US and denied in Canada
  ("Wash sales and superficial losses", above). The wash-sale tests compare
  these (`a_sheltered_replacement_is_denied_where_its_country_shelters_it`,
  `a_loss_inside_a_sheltered_account_is_no_loss_there`,
  `december_loss_replaced_in_january_is_settled_in_its_sales_year`), not
  `spec_shelter_income.rs`, whose sales are all at a gain.
* A year's gains are read once each of its losses is decided: the default
  settlement waits, and the nominal settlement reassesses ("Wash sales and
  superficial losses", above).

Beyond the spec, which states gains only (`../Law/README.md`, "What a
country taxes as it arises"): production taxes interest and dividends paid
into an account on the same shelters. A fund paying them into a TFSA, a 529
plan or an HSA is no longer refused (`sim::foreign_dividend::account_tax`,
`OneCountry`). Their cash stays in the account. A TFSA's go on the US return
alone, a 529 plan's or an HSA's on Canada's alone, each with its own
character (`TaxFacet::InvestmentIncomeUS` and `InvestmentIncomeCA`): a
qualified dividend on line 3a, interest on line 2b, and so on; the foreign tax
withheld from them is a credit's base on that return alone. A $14 dividend
paid into each account comes out so
(`a_dividend_is_taxed_in_the_accounts_its_country_does_not_shelter`).

Production was changed for each of these. Before, the runner realized no
gain in a TFSA, a 529 plan or an HSA, as in an RRSP; a fund paying income
into one of them was refused; and a sale made before the fold to buy an
annuity or a home posted both countries' gains in every account, an IRA's
and an RRSP's included. With a pooled cost book, a TFSA, a 529 plan or an
HSA was custody only, with no tax owner, and its sales posted nothing.

Where they do not:

| Production | The spec |
| --- | --- |
| With a pooled cost book, a 529 plan's or an HSA's shares join its owner's pool of the property, with an ordinary account's: the gain on a sale is measured from the pool's average cost (s. 47). | The same in the books (`../Core/README.md`, "The books"; `../Law/README.md`, "ACB averaging"). The spec's step runs on the books too, so a 529 plan's or an HSA's shares join their owner's Canadian pool; each member's gain is recorded in the account it is realized in. |
| A sale in an account both countries shelter (an RRSP, an IRA, a Roth IRA, a 401(k), a 457(b), the UC plan) logs no `Sell` and posts nothing; a cash account's turnover realizes nothing. | The record holds it; neither country taxes a sheltered account's. What is taxed is the same. |
| A TFSA's gain is on Schedule D as an ordinary account's is, by holding period. The `TfsaGrowth` facet (Form 1040, line 8z) is not emitted. | The amount only (`../Law/README.md`, open points). |
| A US citizen's Canadian fund, in a TFSA or an ordinary account, may be stock of a PFIC. The US would then tax its gain and its dividends otherwise, and perhaps each year. | The household never holds one: it names the funds it forbids, and the step never buys one (`Run.forbidden`). Production should refuse such a purchase the same way. |

### Scoring

The spec does not score: a path's reports are complete enough to summarize
(`Reported`: each member's record changes and realized gains per country, and
each kind of spending paid and left unpaid), and any summary of them is outside
the spec. Production no longer scores goals at all: the goal scorecard, its
units, the funding waterfall and the commands that ranked or priced candidates
by goal scores are gone. Each path reports what happened on it, as the spec's
`Reported` does: essential spending left unpaid, flexible spending paid
against its budget (each month, what was paid or the month's budget,
whichever is less), and wealth at the end (`scoring::trade_value::observe`,
`finplan score --emit_path_outcomes`). `finplan trade-compare` compares a
candidate basket with the baseline on paired paths (the same opening, the
same scenarios): each path's difference in those three, and their spread
(paths better, worse and equal; median, 5th and 95th percentiles, the worst
path). A candidate is a supported improvement only if no path's essential
shortfall rises, no measure is worse at the median, and something is better;
anything else is reported as unclear, with the numbers, for a person to weigh.
`shared/crates/scoring/tests/path_record.rs` tests what a path reports
against the order the step pays a withdrawal's parts in: what its funding
leaves unpaid comes off discretionary spending, then flexible, then
essential, and every unpaid dollar shows as essential shortfall or flexible
budget unpaid. Run it with `cargo test -p scoring --test path_record` from
`shared/`.

## What is left out, on purpose

* **Where a funding policy's list comes from.** Funding policies, drain tiers
  and the accounts proposed for each tax bill come from production.
  The step skips plan accounts in the supplied funding order.
* **Funding sales.** The monthly step can pay spending in order or
  proportionally. `Books.fundWithSales` is proved separately. The step
  still relies on the action to include sales in the basket.
* **Whether a basket is a good one.** Nothing says it moves the household
  toward a target, or what it costs in tax. Accepted is not optimal.
* **Trade costs and routes.** The step accepts a single cash fee.
  Account fees, spreads and the tax treatment of trade-specific commissions
  remain separate. The cash-route permissions are given. Transfers that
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
* **Holding periods in the generic monthly step.** The settlement in
  `Register/Replacement.lean` gives each US part its adjusted start, and a
  selected sale uses that start and passes its evidence to another match.
  The generic monthly step still sells accounting slots and has no field
  for the per-owner sublots.
* **Losses before the plan, options, short sales and straddles.** A register
  opens with no loss; a sale is of shares held.
