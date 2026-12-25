# Lean specification

The program is four things, each saying one thing.

* A **household** is everything that has happened to it.
* The **world** says what happens to it next.
* The **law** says what is due.
* Its **policy** says what it does.

[`Program/Domain.lean`](Merrillfront/Program/Domain.lean) says what a month does
with them. Read it first, and then the others beside it:
[the forecast](Merrillfront/Program/Forecast.lean), a function of the world, the
law, the policy, the household and which lives to live;
[the law plugged in](Merrillfront/Program/Tax.lean), with
[each year's figures](Merrillfront/Program/Figures.lean); and
[the rebalancing rule](Merrillfront/Program/Rule.lean). Two worked examples run
them: [a couple's year](Merrillfront/Program/TaxExample.lean) and
[a household that rebalances](Merrillfront/Program/RuleExample.lean).

A definition is here because it is part of those pages, is law they apply, is
needed by a proof about the Rust that runs, or is a worked example of a main
result.

| Layer | What it holds |
| --- | --- |
| [Core](Merrillfront/Core/README.md) | Cash, shares and cost, in each country's records |
| [Law](Merrillfront/Law/README.md) | What the US and Canada tax, and when it is paid |
| [Program](Merrillfront/Program/Domain.lean) | The pages above, and proofs that the Rust forecast follows them |
| [Household](Merrillfront/Household/README.md) | The basket the rebalancer trades, and proofs about its Rust |

A layer imports only those above it in the table.

## Assumptions

* Prices, returns, rates, pay and life events come from outside.
* The law of a year not yet enacted is an earlier year's, indexed.
* The readings of the law are listed in the [Law notes](Merrillfront/Law/README.md).
* An account has one owner.
* The translation of the Rust to Lean (Charon and Aeneas) is faithful.

## What is proved

* A policy cannot see the future (`Domain.no_foresight`).
* Nothing is overdrawn (`never_overdrawn`), and a tax is paid once, or stays
  owed (`paid_once`).
* A month changes what a household is worth by its taxes, its spending and what
  its trades cost, and nothing else (`accounted`).
* Whatever a month of the household's Rust returns is what the pages say, the
  bills of the law of the US and Canada among it (`Proof.month_lived`), and so
  are its rebalancing rule's trades (`Rules.trades_is`), if the world and the
  policy it asks are theirs too.
* So are each year's figures (`Proof.Figures.figures_is`): 2026's, 2027's, and
  after that 2027's grown with prices (`indexed`).
* Whatever the tax engine's Rust returns is the year's returns
  (`RustTaxes.Returned.assess_`).
* The rebalancer's Rust gives the household's one basket
  (`OneBasket.one_answer`), under that theorem's conditions.

[Coverage.lean](Coverage.lean) lists the Rust operations with a proof. The
build fails if a row's theorem does not mention its operation, or assumes
anything beyond Lean's three standard axioms. It is not a measure of how much
of the program is proved.

## What is not proved

* That a reading of the law is right, that the market model is, or that a
  policy is wise.
* That the forecast's world and policy are the pages'. Tests compare its months
  with the pages' examples.
* That the household's Rust and the tax engine always answer: they may refuse.
  A test lives ordinary and extreme years, and none is refused.
* The adapters around the proved Rust: reading inputs, converting the market's
  figures to whole cents and units, grouping source rows, and writing reports.
  Tests cover these.

## Build

```sh
cd shared/spec
lake exe cache get   # once
lake build
```

`elan` installs the Lean version in `lean-toolchain`. `sh rust/extract.sh`, and
then `sh household/extract.sh`, translate the proved Rust again and record its
hashes. Tests fail if the Rust or the translation changed without it.
`python3 tools/check.py` builds this with warnings as errors.
