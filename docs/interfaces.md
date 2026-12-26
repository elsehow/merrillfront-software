# Interfaces

This repository is one program. A caller keeps everything about a particular
household and broker in its own private package and reaches the program only
through the interface on this page. Nothing here knows its caller.

## `finplan-forecast`

It reads a JSON request on standard input and prints a JSON result: what the
policy does today, its trades, the bills, and the tax before and after; and how
each of many numbered lives goes, given a world, a policy and a household: what
each line of spending asked and got, the months it was short, wealth, taxes, what
changed and when, and what is left after the last death.

`shared/crates/forecast/src/input.rs` states the request field by field, and
`shared/crates/forecast/tests/example.json` is a whole one, invented. Every field
is required, `null` says nothing, and anything else is refused.

- **Lives** are numbered. A life's luck follows from its number, the month and what
  the throw is for, so there is no seed. Studies are fresh to each other if their
  lives do not overlap.
- **The world** is a history, read just as it is given, how long its blocks are on
  average, what follows which column and pays out which, and what else may happen.
  Without blocks it is a forecast by date: every life reads it in its order. What
  living costs in each country is an asset nobody owns, and inflation is its column.
- **States** are what is true of the household: each person lives, or something the
  caller names. The world changes them by chance and the policy by the household's
  wealth. Money comes, goes and is spent while its states hold.
- **The policy** is told of the household and of nothing the world will bring. In a
  month it first decides what changes, and then spends and trades. Its share in
  stocks is the first listed whose states hold.
- **`policy.first`** is what is done once, today, before the rule decides: events as
  the history writes them, in order, or none. The lives begin with them done, and a
  case can replace them.
- **`today`** is what the policy does this month, before any luck; ask for no lives
  to get it alone. Its `trades` are the rule's, after `policy.first`.
- **`today.tax`** is this calendar year's, without today's trades and with them,
  `policy.first` among them, if the year goes on as expected. Prices and states stay
  as they are today. From next month to December comes the money the world lists for
  those states, and each asset held before the trades pays what it did on average over
  the world's history. Both figures count that same income, so they differ only by
  what the trades realize. Nothing else is traded or spent. As in a life, what this
  month brought is the history's to say.
- **Cases** are the same household and lives in another world or under another
  policy: each names places in the request and what stands there instead.
- **Fitting** is the caller's: run some lives with the numbers to choose from as
  cases, and say in `fitted_on` which lives those were. They are then refused.
- **Tax figures** are those enacted for 2026 and 2027
  (`shared/spec/taxes/src/enacted.rs`). After that, an amount its statute indexes
  grows with that country's living costs, and an amount fixed in dollars stays.
- **A Roth IRA** gives nothing before its owner is 59½, whatever the rule says.
- **Money may be put into** an ordinary account or an RRSP, and into no other plan.
- **What is held back** from pay, in the household's history as in the world, names
  the country and the person. It counts toward the year of its month.
- **Everyone** is a US citizen who lives in Canada.
- **Refused**: an account with two owners. Nothing is held back from a withdrawal.
- **The answer** is in today's money. The caller summarizes it.

The settings a request carries are the caller's. The repository holds invented
examples only, in tests.

## What is not an interface

- **The Rust crates.** Their boundaries move with the proofs. A caller that links
  a crate depends on internals and breaks without notice.
- **Anything that reads one broker's reports, formats its orders or prepares
  fund data.** That is a caller's business and lives in the caller's repository,
  which calls this program.

## Rules for what may live here

1. **No household workflow.** Check-ins, budgets, reviews of one household's
   cash or accounts and report wording belong to the caller.
2. **No broker formats.** Reading a broker's reports and writing its order
   tickets belong to the caller.
3. **No real settings.** Targets, limits, reserves, fees and fund choices arrive
   in the request.
4. **One rule.** What to trade today and what a forecast trades are the same rule,
   that of `shared/spec/Merrillfront/Program/Rule.lean`, under the same law.
5. **Proofs are about what a program does.** Every statement proved under
   `shared/spec` is about code the program runs. Code that only a
   caller would run is not proved here, because a proof here could not follow it.
