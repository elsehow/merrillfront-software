# Lean specification

Lean states how Merrillfront should behave. The examples use invented
households. A definition belongs here if a theorem needs it, production
uses it through a proved implementation, or a statute or official example
calls for it.

Start with [four months in one household](Merrillfront/Simulator/Step/Examples.lean).
A December sale realizes a loss. A January purchase changes its tax
treatment. In February one spouse dies.
The [roadmap](#roadmap) lists what the examples cover and what remains open.

For the foreign tax credit on a portfolio sale, start with
[StockSales](Merrillfront/Law/US/StockSales.lean). It separates payment
evidence for gains from the hypothetical tax rate for losses.
[Law](Merrillfront/Law/README.md) records the estimates used for future
sales and the boundary between the proved rules and the tested adapter.

## Four layers

| Layer | Question it answers |
| --- | --- |
| [Core](Merrillfront/Core/README.md) | How do cash, shares and cost balance when each country keeps its own records of one holding? |
| [Law](Merrillfront/Law/README.md) | Which transactions and life events affect each return, and how do the two countries give credit for tax paid abroad? |
| [Household](Merrillfront/Household/README.md) | Who owns and inherits the assets, what does the plan require, and which purchases and losses are still relevant? |
| [Simulator](Merrillfront/Simulator/README.md) | What can a policy know each month, which actions succeed and what does the household report afterward? |

Dependencies run one way only. Core imports nothing from the other layers.
Law may import Core. Household may import Core and Law's types. Simulator may
import all of them. `tools/workspace-check/src/spec_layers.rs` reads the import lines at the
head of every file under `Merrillfront/`, and fails if a file is in no layer
or imports from a layer above its own. The development gate runs it with the
other tools' tests. It also checks that the default build reaches every
module, including worked examples.

## Build

```sh
cd shared/spec
lake exe cache get   # once: download prebuilt Mathlib instead of compiling it
lake build
```

`elan` installs the Lean version pinned in `lean-toolchain` on first use.
`lake-manifest.json` pins Mathlib and Aeneas, the Lean model of Rust used
for the translated code. The [Core notes](Merrillfront/Core/README.md)
explain how to regenerate the translations.

The development gate (`python3 tools/check.py`) checks for the pinned Lean
version, runs the layer tests, and builds the specification with
`lake --wfail build`. Install elan and fetch the Mathlib cache once before
running the gate.

Each file starts with `module` and `@[expose] public section`, boilerplate
this version of Mathlib expects.

## What is checked

A theorem about a Lean operation applies to production Rust when there
is a proof connecting them. The generated translations in this tree
support such proofs for the books (`BooksImpl`) and the common-unit annual
engine (`TaxImpl`). For example, an assessment includes the year's returns,
refunds, instalment bases and carry to the next year. The theorem assumes
the input contract, including bounds on amounts and indices.

The [Canadian claims](Merrillfront/Law/Engine/Proof/CanadaClaims.lean)
have proofs for specific calculations. Whether the evidence establishes
eligibility for a claim is a separate question.

The account ledger, the input adapters and the tax optimizer have comparison
tests. A test can expose a disagreement in how a caller uses the books or
assembles a return. Agreement on examples leaves other inputs unchecked.
The proofs establish consequences of the definitions. They do not establish
the legal interpretation, model validity or investment suitability.

### Which production calls are covered?

[Coverage.lean](Coverage.lean) is a small index of translated Rust operations
and their proofs. The default Lean build checks that each named theorem
actually mentions the specified operation in its **statement**. Read that
statement for the conditions and the exact result. The index is deliberately
partial. Its row count is not a percentage of application behavior proved.

| Operation | Production route | Boundary |
|---|---|---|
| Lot acquisition and sale | [rebalance verification](../crates/rebalance/src/verify/ledger.rs) and [scheduled holdings](../crates/sim/src/account_ledger/holdings.rs) use [Rust books](rust/src/lib.rs). | The proofs require represented books and bounds. Selection, rounding and synchronization are separate. Scheduled accounts hold cash in whole cents and shares in integer units; the market's floating-point quotes are converted to integers once per phase. They use the book for lot and pool costs, record each sale in cents, and read changed Canadian pools back into an index. The [shard proof](Merrillfront/Simulator/Run/ShardedHoldings.lean) covers the selected lot and the incremental update of cached totals. The [indexed liquidation proof](Merrillfront/Simulator/Run/IndexedLiquidation.lean) derives routing and preserves valid slot addresses from an opening index. The [live liquidation proof](Merrillfront/Simulator/Run/LiveLiquidation.lean) assumes distinct slots with positive opening shares. A full sale empties the active prefix. A limited sale fills the integer request or exhausts the prefix, keeping every remaining slot live. A month's order and death run on the state and the lots the ledger holds ([proof](Merrillfront/Simulator/Ledger/LotsHeld.lean)). Opening the index after purchases and inheritance, ticket priority, prices, the observer and the conversion of the market's floating-point figures still need separate checks. |
| Annual returns with sales | [Annual assessment](../crates/tax/src/engine.rs) and [the ledger's year](taxes/src/account.rs) use [returns::assess and returns::assemble](taxes/src/returns.rs). | The [assembly proof](Merrillfront/Law/Engine/Proof/SalesAssembly.lean) shows the one assembly is the specification's `Returns.of`, from the sourced dispositions through regular and minimum tax, the Canadian return and carry, for a valid, small input. See the conditions below. The [account proof](Merrillfront/Law/Engine/Proof/Account.lean) shows the ledger's year reaches it as `AccountYear.toInput`, for a year within its arithmetic's bounds. |
| Monthly path | [Scheduled accounts](../crates/sim/src/runner/accounts.rs) use [the shared driver](../crates/sim/src/runner/monthly.rs). | [The driver proof](Merrillfront/Simulator/Run/MonthlyProof.lean) checks phase order, early refusal, completed months and state passed between callbacks. Under the phase contracts the returned book replays the journal and reconciles cash plus basis, including on refusal. The [scheduled account proof](Merrillfront/Simulator/Run/Scheduled.lean) applies this to the scheduled accounts, whose month is one operation of their book. That month is one call of the ledger, which asks the household's rule for the household itself and trades its one right basket ([proof](Merrillfront/Simulator/Ledger/RuledMonth.lean)); what it does before and after asking is proved to be the phases the tie to the specification reads ([proof](Merrillfront/Simulator/Ledger/FinishMonth.lean)). The conversion of its inputs from floating point, and that a refused month leaves whole books, are assumed. The translated scheduled callback agrees with the policy phases. [Holdings journals](Merrillfront/Simulator/Run/HoldingsJournal.lean) cover receipts, sales and sweeps, rebasing, transfers at cost and retitling. Whole-ledger correspondence remains conditional. |
| Rounded rebalance | The [rule](../crates/rebalance/src/rule.rs) sizes its purchases from the [whole-cent rows](../crates/rebalance/src/cash_rows.rs) the books post. The [rule's operation](../crates/rebalance/src/proposal.rs) books the basket it chose: the caller supplies every lot, the lots the rule may sell, the two funds' marks and classes, the fees, cash, recent losses, company evidence and tax context once, and the same request gives the rule's view and the books' view. The [verifier](../crates/rebalance/src/verify/ledger.rs) posts the trades to the shared books and checks closing cash at marks and limits, and the operation returns the basket with that receipt. The broker reads fees and allocation from the receipt. The verifier sends sale receipts to [annual pricing](../crates/rebalance/src/verify/reprice.rs). | [Cash reconciliation](Merrillfront/Household/BrokerCashProof.lean) derives the closing book from a successful sequence of translated book operations with valid bounds and rounded inputs. The reserve theorem relates the closing limit balance to the cost of the basket plus protected cash. The [order proof](Merrillfront/Household/BrokerOrders.lean) derives both cash changes from individual order rows. The [posting proof](Merrillfront/Household/BrokerPostingProof.lean) derives the postings and totals from the translated Rust loops. The [execution proof](Merrillfront/Household/BrokerExecution.lean) connects a successful Rust interpreter run to that sequence and checks the sale reports against each modeled change. [Scaling and rounding](Merrillfront/Household/BrokerRounding.lean) begin with decimal magnitude and scale. [Sale rows](Merrillfront/Household/BrokerSaleRows.lean) assign one symbol commission and preserve the original offers when the priced groups are joined. [Purchase sizing](Merrillfront/Household/BrokerPurchases.lean) shows that purchases sized one after another from the buying power leave the protected cash at marks and at limits. The [basket check proof](Merrillfront/Household/BrokerBasketCheck.lean) covers the purchase check the rule asks of each fund, and [the loss check's](Merrillfront/Household/BrokerLossCheck.lean) the one the review runs on the booked cents: when the purchase check accepts, no purchase is barred, follows a loss in the replacement window, or repeats a security; when the loss check accepts, no sale at a loss stands beside a purchase of its security (or of its Canadian pool, for a Canadian loss) or a lot acquired in the replacement window that is of its security, of a related one or, for a Canadian loss, of its pool. That no more is sold of a lot than it holds, and a part of a share only where the whole position is, is [proved of the rule's basket](Merrillfront/Simulator/Funding/HouseholdExits.lean). The [band measure proof](Merrillfront/Household/BrokerBandMeasure.lean) proves the exact distance stock ends outside its band, which the rule reports as its band shortfall. The grouping of source rows by symbol, their original evidence, the reserve thresholds, the share counts the rule wants and the other constraints require separate checks. The budget does not reserve projected annual tax. |
| Canadian cost of imported rows | The [tax program](../crates/cli/src/bin/finplan_tax/opening_cost.rs) apportions each identical-property pool's cost over its rows with [rounding::split](rust/src/rounding.rs). | The proof covers the apportionment: the parts sum to the pool's cost and each is within a cent of its share. Reading the rows and forming the pools are outside it. |
| Refund, instalment bases and carry | The assessment calls [returns::settle](taxes/src/returns.rs). | [settle_spec](Merrillfront/Law/Engine/Proof/Year.lean) takes already assembled returns satisfying the representation and size conditions. It leaves the construction of those returns to the caller. Scheduled accounts need only net tax and losses and read them directly. |

The [book interface test](../crates/portfolio/tests/spec_books_agreement.rs)
compares the public functions of the book, rounding and order modules with
the links here. All have a theorem. For example, selling requires a valid
account and a represented book with room for the proceeds. The theorem
does not choose the lot. The [scheduled receipt tests](../crates/sim/src/account_ledger/tests/receipts.rs)
check what the caller does with the sale.

### What must be true for a return with sales?

Start with the [gain and loss rules](Merrillfront/Law/US/StockSales.lean).
A gain uses tax paid on that sale. A loss uses whether a gain would have
been taxable abroad and the applicable highest rate. A forecast only
estimates tax on a sale. The [common-unit input check](../crates/tax/src/engine.rs)
bounds amounts and rates and rejects claims of actual tax paid..

The proof follows the calculation in order.

1. For each person, [classify the linked sales and residual](Merrillfront/Law/Engine/Proof/SalesPreparationRows.lean).
   The [Canadian pool](Merrillfront/Law/Engine/Proof/SalesPreparationPool.lean)
   comes from the preliminary return. An unmatched residual has no payment evidence.
2. Within each filing group, [allocate the allowed losses](Merrillfront/Law/Engine/Proof/SalesAllocator.lean).
   Remove gross gains, restore the remaining gains proportionally, then
   reduce the remaining source balances in order. The proof checks where
   the final cent goes.
3. [File the adjusted returns](Merrillfront/Law/Engine/Proof/SalesAssembly.lean).
   The [first pass](Merrillfront/Law/Engine/Proof/SalesFirstPass.lean)
   finishes on a valid, small input and its rows are the specification's.
   Each group's allocation runs on the baskets the groups before it leave,
   and the last baskets are the specification's weights. The conditions are
   the input's: validity, each amount under 2⁵⁰, fewer than 2³² people and
   fewer than 2³¹ dispositions a person. The proof does not show that an
   estimate establishes tax actually paid.

The [workspace client check](../crates/sim/tests/spec_routes.rs) reports changes
to direct Cargo dependencies on either translated crate, including test-only
uses. It cannot detect a second calculation written without those dependencies
or certify the control flow inside a client. When extending coverage, identify
the caller first. Prefer moving a duplicated operation behind the proved
entry point to proving a second implementation. Retain independent worked
examples for mistakes shared by the model and the implementation.

## Roadmap

The numbers are stable references for the layer notes. Each entry describes
the current result and where its coverage ends. The layer READMEs retain
the underlying statutes, worked examples and production comparisons.

### Next steps

Use the [production coverage table](#which-production-calls-are-covered)
to choose the next caller to check.

- Connect the grouping of source lots and the assembly of broker receipts
  to the original evidence. Check the portfolio constraints on those receipts.
- Connect the ordered ticket list, quotes and scheduled cash budget to the
  integer postings and indexed pool balances.
- Retire duplicate calculations in adapters as their callers move to the
  shared Rust operations. Keep independent worked examples at the boundary.

### Accounting and the monthly step

1. **Conservation.** [The books](Merrillfront/Core/Books/Spec.lean) keep one
   holding and separate records by country and owner. Every operation and
   history balances cash, shares and cost.
2. **Basis.** A split preserves total cost and leaves a pool intact.
   A death can pass some shares at value and others at cost. A replacement
   adjustment points back to the original sale. See also 9 and 14.
3. **Tax bounds.** Schedules, divisions of income and foreign credits have
   bounds. Carryovers cannot be used twice. These are claims about the
   credits and adjustments named in the [law](Merrillfront/Law/README.md).
4. **Funding.** The step draws once for both needs, in order or
   proportionally, protecting reserved balances. It assigns payment to
   essentials first. For proportional spending, the last largest balance
   pays residual cents first. The original order covers any remainder. [Funding with sales](Merrillfront/Simulator/Funding/Sales.lean)
   can sell specified lots until cash suffices. The monthly policy still
   has to supply the sales in its basket.
5. **Rebalancing.** [Execution](Merrillfront/Simulator/Step/Rebalance.lean)
   checks the date, permissions, sales, transfers, fee and purchases. The
   basket succeeds as a whole or leaves the opening unchanged. Feasibility
   depends on order.
6. **Shelters and death.** The step uses the country's treatment of each
   wrapper. Separate Canadian calculations cover
   [an RRSP death benefit](Merrillfront/Law/Canada/RRSPDeath.lean) and
   [allocation of terminal losses](Merrillfront/Law/Canada/TerminalLoss.lean).
   The 2026 BC final-return assessment accepts explicit RRSP and loss
   claims. Following the assets through the household, taxing recipients
   and reassessing the preceding return still need integration.
7. **Statutory examples.** The law layer checks official death, wash-sale
   and superficial-loss examples. The shelter mapping and some ordering
   choices remain interpretations. Options, short sales, straddles and
   PFIC calculations are outside the model.
8. **Time.** Policies see only the past. Births, deaths, marriages and status
   changes are dated. Changes in law and additional native
   payments remain open. A status change supplies the effective facts
   for residence, naturalization and elections. Part-year income and
   departure sales still need to run at the event.
9. **Replaced losses and holding periods.** The register matches losses
   by taxpayer and sale year. [US holding periods](Merrillfront/Law/US/HoldingPeriod.lean)
   cover the calendar boundary, inheritance and tacking.
   Canada retains its
   pool. The generic Lean step
   still uses aggregate slots. Matching
   across succession remains open.
10. **Currencies.** Conversion rounds proceeds down and a reciprocal
    exchange cannot create cash. Statutory withholding and a proof of the complete
    Rust share trade remain open.
11. **Policies and reports.** [The step](Merrillfront/Simulator/Step/Spec.lean)
    runs the basket, contributions, withdrawals, spending, income, life
    events, matching and tax payments. Cash gifts are limited by paid
    flexible spending. Direct cash rollovers require outside evidence and
    identical ownership. Open work includes changes of owner, gifts in
    kind, work decisions, inflation, multiple baskets and the register's
    accounting across the entire run.
12. **Production accounting.** The account ledger runs the specification's
    worked examples in [`lean_examples.rs`](../crates/sim/src/account_ledger/tests/lean_examples.rs):
    attribution of income and gains, the first death and the last, the tax
    year of a date, funding in a declared order and a half-share sale. The
    ledger keeps cash, the unpaid bill, every posting and the year's tax
    figures in whole nominal cents, and shares in units of 1e-8 of a share,
    rounding to the nearest unit with ties to even (units sold to raise an
    amount round up). The postings and the year's figures
    ([`postings.rs`](rust/src/postings.rs), [`year.rs`](rust/src/year.rs)) contain no
    floating point. They are modules of the proved crate `books` and are
    translated in the build by `rust/extract.sh`. The ledger's month is tied
    to the specification's step
    ([`TieAny.lean`](Merrillfront/Simulator/Ledger/TieAny.lean)) in any
    month, with tax due, February's assessment, December's close, the run's
    last month and a death (each year's law taken as today's, indexed). It
    assumes one price level a tax year, the month as the resolution, the
    month's tax as one net amount and the basket's fee paid from the
    trading account; withholding by plan kind and resources that count the
    year so far are the simulator's. At
    the end the ledger's bill is what was carried and the ending's
    balances. A month's life events are tied when they are none or deaths,
    each passed in turn; a run's last month may end with the last death,
    after which the close is tied in cash, bill, figures and tax owing but
    not in lots, which pass to heirs the ledger does not name. Life events
    other than deaths remain. Floating point
    remains in the market figures and their conversion, the rebalance band and
    the real-dollar views callers read.
    The ledger has fractional share units where the spec has whole shares,
    one taxable account, no wash sales and no account reserved from spending.
    A trading month takes of its order only that its every part fits, and
    of its gate what the rule's proved loss and purchase checks accepted;
    it takes every account but the taxable one to be sheltered by every
    country's law, so an account only one country shelters (a TFSA or RESP
    of a US person) is not reached, and the simulator cannot be told one.
    An account neither taxable nor pretax is read as a Roth IRA whose
    owner's treaty election is in force, nothing contributed while resident
    in Canada, every payout a qualified distribution: so both laws shelter
    it and neither taxes its payouts.
    Every opening states the household's tax position for the year before,
    which the ledger opens by a proved rule in any month, and the opening
    year's own figures before the opening, which stand for the household's
    records of those months. Still owed: other life events.
    See ["How production compares"](Merrillfront/Simulator/README.md#how-production-compares).

### Returns and decisions

13. **One annual engine.** The Rust engine nets gains by character before
    taxation, including joint returns. The production account ledger
    supplies the split. The generic Lean step still needs to retain each
    lot's adjusted holding date. The optimizer searches an approximation.
    Final candidate assessments and the annual estimate use engine trials.

**13b. Cross-border tax.** The engine applies the treaty order, credits,
minimum tax, net investment income tax, loss and credit carryovers,
withholding and instalments. The [2026 evidence operations](Merrillfront/Law/README.md#canadian-assessments-with-explicit-evidence)
apply the Canadian self-employed CPP, foreign interest credit by country,
and US itemization and §911 calculations in defined cases.
The [regular US credit limit](Merrillfront/Law/US/CreditLimit.lean)
reclassifies high-tax groups and applies §904(b) to vetted taxable amounts
and foreign taxes, with the election out of the rate differential
adjustment derived from the return (`US.electsOut`); `US.regularCredit`
and the minimum tax's own limit (`US.amtCredit`, §59(a), without the
simplified limitation election) apply it to the household's return. Expense and loss allocation, disallowed credits, third-country US treatment,
mixed payroll and US self-employment are still open. No program calls
the evidence operations: nothing supplied the evidence they take, and the
adapter that read it was removed.
Repricing a prior year's tax after a death claim remains open.

**13c. Reports.** Per-member changes and gains, amounts paid and unpaid,
taxes, refusals and fees are in the monthly report. Policy summaries and
statistics across scenarios stay outside the spec.

14. **Pooling.** Canada pools by owner and security in accounts it taxes.
    The US keeps lots. Splitting one holding reaches all records. A
    departure's deemed sale is specified on the books in
    [Canada/Departure](Merrillfront/Law/Canada/Departure.lean).
15. **Other taxpayers.** Resolved succession can include outside heirs.
    The [estate](Merrillfront/Law/Canada/Estate.lean)
    has its own retained investment income, federal tax before credits and
    filing date. Nothing calls it.
    General trust and estate returns, distributions, provincial
    tax and annual household routing remain open.

**15a. Monthly execution.** The [Rust runner](../crates/sim/src/runner/monthly.rs)
orders the decision, the draw, the month on the books and its close. A refusal
ends the turn. A terminal month counts once. [Scheduled accounts](../crates/sim/src/runner/accounts.rs)
use this order. A scheduled policy reads the opening book, sets a target,
then budgets against the same book, before the month's trades and before the
return is drawn; the month is given that spending. A branch
keeps the original calendar and the pending tax bill.

The [two-month comparison](../crates/sim/tests/monthly_account_routes.rs)
checks spending and marked holdings. A [two-year comparison](../crates/sim/src/account_ledger/tests/reconciliation.rs)
tracks US lots, Canadian cost, realized gains, carried losses and the sale
to pay January tax. The scheduled book uses asset-class returns and a
single taxable account. A named opening can attribute taxable lots,
purchases, cash interest, wages and losses separately. The two filers are
US citizens resident in Canada. At a first death the taxable account
passes to the survivor after the month's trades and growth. Each country
applies its own share and basis rules. Income through the death month
remains with its recipient. The following year only the survivor files.
A stated last death ends the run with its month: the survivor's lots pass
as a death with no spouse, the month's close is the survivor's last return,
and the estate is what the heirs receive on that date. Without one the
estate is quoted at the horizon's end.

**Annual settlement.** The [annual specification](Merrillfront/Simulator/Tax/Annual.lean)
starts with the opening records and the monthly reports. The return receives
gross pay, investment payouts and gross distributions. Cash receives the
deposits after withholding. The annual balance is the US and Canadian tax
after credits and refunds, less the prepayments. A negative balance adds cash.
The difference made by sales is a diagnostic already included in the tax.

In [scheduled accounts](../crates/sim/src/account_ledger/income.rs) the
ledger opens with a governmental plan owner for every pretax account and takes
each filer's gross pay, external withholding and gross benefits every month.
The model supports fully taxable US governmental distributions, Canadian
CPP and OAS, and US Social Security. Monthly payout and withdrawal rates
determine withholding. One flat rate is a
stated planning assumption for what the heirs keep of a pretax account
(`Rules::assumed_pretax_tax_rate`); the plan values pretax balances with it in
life too. It is not the specification's withholding, which is each plan's. Sales and income use the same return engine.
The December balance falls due with the next payment. Unpaid charges retain their nominal value. The final mark
reserves the closing bill and reports any additional shortfall once.

Lean proves the relation between reports and the bounded common-unit
Rust assessment given a faithful encoding, and the balance identities
for any return. The [translated assignment](Merrillfront/Law/Engine/Proof/Basis.lean)
preserves every field outside the foreign credit weights. Choosing those
weights, the complete sale-adjusted assembly, the floating-point calendar
and its conversion to cents remain outside this proof. The
[ledger tests](../crates/sim/src/account_ledger/tests/annual.rs) compare
the actual cash, refunds, remaining debt and owner records with annual
assessments on invented inputs.

The [examples](../crates/sim/src/account_ledger/tests/lean_examples.rs)
cover unequal contributions, a rollover and an election out. These are
comparison tests. General estates, tax residence changes,
replacement matching and exact event-by-event settlement remain outside
the scheduled model.

**15b. Performance.** The zero-wage payroll shortcut follows from `Schedule.tax_zero` in the
[proof of the Canadian return](Merrillfront/Law/Engine/Proof/Canada.lean).
A full-lifetime performance study is separate work.

**16. Integration.** The development gate builds Lean with warnings as
errors and runs the synthetic checks for both components. Landing requires
review of a clean export against current public main, including every
outgoing path and commit.
