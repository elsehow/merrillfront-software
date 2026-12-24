# Lean specification

The program is one function, applied a month at a time.

> what you own + what happens this month + what you decide → what you own next month

[`Simulator/Run/Spec.lean`](Merrillfront/Simulator/Run/Spec.lean) states it. A
policy decides from what is known at the start of the month. A scenario says
what happens. [`step`](Merrillfront/Simulator/Step/Spec.lean) gives the
household at the month's end and a report of what the month did. A forecast
repeats it over many scenarios. Read
[four months in one household](Merrillfront/Simulator/Step/Examples.lean) first.

A definition is here because it is part of that function, is law the function
applies, is needed by a proof about the Rust that runs, or is a worked example
of a main result.

| Layer | What it holds |
| --- | --- |
| [Core](Merrillfront/Core/README.md) | Cash, shares and cost, in each country's records |
| [Law](Merrillfront/Law/README.md) | What the US and Canada tax, and when it is paid |
| [Program](Merrillfront/Program/Domain.lean) | The pages the rest is being rebuilt to: [a household and its month](Merrillfront/Program/Domain.lean), [the forecast](Merrillfront/Program/Forecast.lean), [the law plugged in](Merrillfront/Program/Tax.lean) and [the rebalancing rule](Merrillfront/Program/Rule.lean) |
| [Household](Merrillfront/Household/README.md) | What a household is, and the parts of its rebalancing rule |
| [Simulator](Merrillfront/Simulator/README.md) | The month, the run, the whole rule, and their ties to the Rust |

A layer imports only those above it in the table.

## Assumptions

* Prices, returns, rates, pay and life events come from outside.
* The law of a year not yet enacted is an earlier year's, indexed.
* The readings of the law are listed in the [Law notes](Merrillfront/Law/README.md).
* A lot's cost already holds any past wash-sale or superficial-loss adjustment.
  The month refuses a basket that would bar a loss, so it makes no new one.
* The ledger opens knowing of no sale at a loss, and no purchase in a sheltered
  account, in the 30 days before.
* The translation of the Rust to Lean (Charon and Aeneas) is faithful.

## What is proved

* A policy cannot see the future (`Run.nonAnticipating`), and knows all of the
  past (`Run.soFar_past`).
* Each country's books balance over every run (`Run.balances`).
* What is due is paid or reported unpaid, essentials first (`step_paid`).
* A year's withholding, instalments and balance make its tax (`step_balance`),
  and its returns are read from that year's reports alone (`Run.returns`).
* The Rust computes the year's returns (`RustTaxes.assess_spec`), the month
  (`TieAny.opening_tied`, `RealPair.real_tied`), the household's basket
  (`OneBasket.one_answer`) and a month that trades it
  (`RuledMonth.month_ruled`) as stated here, under each theorem's conditions.

[Coverage.lean](Coverage.lean) lists the Rust operations with a proof. The
build fails if a row's theorem does not mention its operation, or assumes
anything beyond Lean's three standard axioms. It is not a measure of how much
of the program is proved.

## What is not proved

* That a reading of the law is right, that the market model is, or that a
  policy is wise.
* The adapters around the proved Rust: reading inputs, converting the market's
  floating-point figures to whole cents and units, grouping source rows, and
  writing reports. Tests cover these.
* That a month the ledger refuses leaves whole books. A refusal ends the run.

## Build

```sh
cd shared/spec
lake exe cache get   # once
lake build
```

`elan` installs the Lean version in `lean-toolchain`. `sh rust/extract.sh`
translates the proved Rust again and records its hashes. Tests fail if the Rust
or the translation changed without it. `python3 tools/check.py` builds this
with warnings as errors.
