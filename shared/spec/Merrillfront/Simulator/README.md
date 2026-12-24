# Simulator: the month, the run and the rule

> what you own + what happens this month + what you decide → what you own next month

| Folder | What it states |
| --- | --- |
| [`Run`](Run/Spec.lean) | A policy, a scenario, what is known so far, and the path the function repeated gives |
| [`Step`](Step/Spec.lean) | The month: its inputs, order and report ([examples](Step/Examples.lean)) |
| [`Register`](Register/Spec.lean) | What each member's sales realized in each country |
| [`Death`](Death/Spec.lean) | Who takes what at a death, and what each country makes of it |
| [`Funding`](Funding/HouseholdRule.lean) | Paying what is due in order, and the household's whole rule: one basket for one book |
| [`Tax`](Tax/Spec.lean) | A year's returns, instalments and balance from the months' reports ([a worked year](Tax/Examples.lean)) |
| [`Ledger`](Ledger/TieAny.lean) | The Rust account ledger does what the step says |

## Assumptions

* **The month is the resolution.** A month has one decision. Every amount the
  law dates in a month is paid before that month's spending.
* **Prices, returns, pay and life events are given.** A sale's cash can pay for
  a purchase at once. Trade costs are inside each trade's cash, but for one fee.
* **Future tax law is today's, indexed,** at one price level a tax year. It is
  given once for the run.
* **No contributions, gifts to charity or transfers** between accounts. A
  withdrawal is the one way cash moves between them.
* **The ledger holds less than the step can.** It has one taxable account. Every
  other account is taken as sheltered in both countries. A Roth IRA is taken to
  have its treaty election, no contributions, and only qualified payouts.
* **No loss is barred.** The step refuses a basket that would bar one, whoever
  in the household bought (`Household.barred`); the ledger refuses the month. The
  tie takes it as given that the ledger's records of losses and purchases are the
  household's (`TieTradeMonth.Unbarred`).
* **The opening has no memory of losses.** The ledger opens knowing of no sale at
  a loss, and no sheltered purchase, in the 30 days before.
* **What the heirs keep of a plan** is its balance less one flat planning rate.
  What a run leaves unpaid counts each plan less what its payer withholds
  (`Ledger::terminal_shortfall`).

## Output

The household at the month's end, and `Reported`: what changed in each
country's records, what each account sold, what was spent and what could not be
paid, tax paid and refunded, withdrawals, and anything refused.
A run is the list of them.

## What is proved

* A policy cannot see the future (`Run.nonAnticipating`) and sees all of the
  past (`Run.soFar_past`).
* Books balance over a run (`Run.balances`). What is due is paid or reported
  unpaid, essentials first (`step_paid`). A year's payments make its tax
  (`step_balance`), read from that year's reports alone (`Run.returns`).
* The rule gives one basket, and it is the one stated
  (`OneBasket.one_basket`). The Rust finds it, or says which limit
  the request does not fit (`OneBasket.one_answer`).
* The simulated month trades the rule's one right basket for the household
  itself, and records no barred loss (`RuledMonth.month_ruled`).
* The ledger's month is the step's, in any month: quiet, drawing or trading,
  with tax due, a year's close and deaths (`TieAny.opening_tied`), and with the
  real tax engine (`RealPair.real_tied`).

## What is not proved

* A month with a life event other than a death.
* What a lot's smallest sale needs so as not to be at a loss, which decides the
  lots the rule holds back.
* The lots after the last death, which pass to heirs the ledger does not name.
* Market figures before they are rounded to cents and units, and the views in
  real dollars. Tests cover these.
* That a basket is a good one.
