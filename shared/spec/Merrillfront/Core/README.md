# Core: exact accounting, proved

The accounting every other layer stands on, exact and proved: whole cents and
whole units of a share, with no law. It has a calendar but no clock: dates and
the days between them, and nothing that happens at a date. It imports nothing
from the other layers. A rule of law reaches it only as an amount or a choice
it is told: a receipt's cost, a value at a step-up or a deemed sale, a loss
deferred or denied, and which accounts a country pools.

What the household holds is kept once (the holdings), and what each country's
law keeps about each member's shares is that member's record in that country
(the books). Every other layer runs on the books, and so does production's
proved Rust ("The Rust that meets it", below).

| File | What it is |
| --- | --- |
| `Holdings/Spec.lean` | The household's holdings: each account's wrapper, owners and cash, and its blocks of shares, each owner's part of each (`Block`, `Holdings`). |
| `Records/Spec.lean` | A taxpayer's record in one country: cost by key, a lot or a pool (`Key`, `Record`). |
| `Books/Spec.lean`, `Books/Examples.lean` | The holdings and each country's record of each member, agreeing by construction (`Books`); their operations, histories and balances; pooling. An invented household kept by a country keyed by lot and one that pools. |
| `Books/Contract.lean` | What any implementation of the books must supply and prove (`BooksImpl`), and opening an account on books that hold nothing in it yet (`Books.open`). |
| `Books/Proof.lean`, `Books/Proof/*.lean` | The proof that the translated Rust is a `BooksImpl`. |
| `Extracted/Books.lean`, `Extracted/Books.sha256.toml` | `rust/src/lib.rs` translated to Lean by Charon and Aeneas, and the SHA-256 of both. Generated. |
| `Shares/Spec.lean`, `Shares/Examples.lean` | An account's income divided among its owners by weights. |
| `Ownership/Spec.lean` | Who owns an account and in what shares (`Ownership`), how it is held (`Holding`), how a dead owner's share passes to successors (`passTo`), and shares divided among owners. |
| `Cast.lean` | The invented people every example tells of, in one type (`Cast.Person`): Ada and Ben, spouses, their children Cy and Di, and Eve, a child not yet born when a plan begins. Official examples keep the people their publications name. |
| `Time/Spec.lean`, `Time/Examples.lean` | Calendar dates and their day counts, with the proof that they agree; adding days, windows of days around a date, and months. |
| `Money/Spec.lean` | Money tagged by its currency (`Money c`), a quote for exchanging one currency for another (`Quote c d`), exchange proceeds rounded down, and a day's quotes (`Quotes`) translating an amount into any currency. |
| `Cash/Spec.lean`, `Cash/Examples.lean` | Cash per account and currency, each owner's part of it (`Purse`, `Cash`), and each country's record of each member's currencies other than its own, agreeing by construction (`CashBooks`); deposits, withdrawals, transfers and exchanges, histories and balances per currency and per country in its own currency. An invented household with US and Canadian dollars, kept by a country that measures in each. |

## The holdings

`Holdings/Spec.lean` is what the household holds, once: each account's wrapper
(how it is registered for tax), how it is held (`Holding`: its owners, what
each furnished, and whether jointly), its cash, and its blocks of shares. A
block (`Block`) is some shares of one security acquired together on one date,
and each owner's part of them, an `Ownership` whose weights are numbers of
shares. So a block always has shares, and a joint account's block says how
many are each owner's. Each account has one slot per block
it took in, and a sale names the slot.

Shares come in divided among the account's owners by its weights
(`Ownership.apportion`); they go out with each owner giving their part, in
proportion to what each holds (`Ownership.less`), so no owner gives more than
they hold (`Ownership.partOf_le`); at a death the dead owner's shares are
divided among the successors (`Ownership.passShares`). Each is `divide`, so
none is lost to rounding.

| Claim | Where |
| --- | --- |
| Cash changes only by what is deposited, withdrawn, paid or received; a transfer between accounts changes no total. | `totalCash_deposit`, `_withdraw`, `_transfer`, `_acquire`, `_sell`, `cash_split`, `cash_passBlock` |
| An acquisition adds exactly its shares, a sale removes exactly the shares sold, and a split or a death's passing changes no total. | `totalShares_acquire`, `_sell`, `_split`, `_passBlock` |
| Each owner's shares taken and left add up to what they held; at a death the dead owner holds none and each successor gains their part. | `Block.weightOf_less`, `Ownership.weightOf_passShares` |
| An operation is accepted exactly when the cash or the shares are there. | `withdraw_isSome`, `transfer_isSome`, `acquire_isSome`, `takeOut_isSome`, `sell_isSome`, `split_isSome` |

Every total is a sum over the blocks (`Holdings.sum`), and its theorems are
proved once for every amount a block gives: its shares, or a member's shares
under a record's key.

## A taxpayer's record

`Records/Spec.lean` is what one country's law keeps about one taxpayer's
shares: for each key, the shares held under it and their cost, as a `Lot`,
which always has shares. A
key (`Key`) is a lot of the holdings (an account and a slot) or a security's
pool. A take gives up its proportion of an entry's cost, rounded down, the
entry keeping the rest, as `Lot.basisOf` and `Lot.less` do; a put adds shares
with their cost, which under a pool key is ITA s. 47(1)'s average; a deferral
adds to an entry's cost; a rebase gives some shares a value as their cost.

| Claim | Where |
| --- | --- |
| A take removes exactly the cost it reports, a put adds exactly its cost, a deferral its amount, and a rebase the value less the cost the shares had. | `basis_take`, `basis_put`, `basis_defer`, `basis_rebase` |
| A take removes its shares from its key and a put adds them there; a deferral or a rebase changes no key's shares. | `sharesAt_take`, `sharesAt_put`, `sharesAt_defer`, `sharesAt_rebase` |
| Each is accepted exactly when the shares are there. | `take_isSome`, `defer_isSome`, `rebase_isSome` |
| Shares taken out and put back under the same key with their cost leave every entry as it was. | `take_put` |

## The books

`Books/Spec.lean` puts the two together: the holdings, and for each country
and each member a record (`records j member`), grouped by country first. Each
owner's part of a block enters that owner's records in every country, so a
joint account's block gives each owner their part. A country keys a block's
shares by the block, or by its security in the accounts it pools (`pools`,
`Key.of`): one record type, keyed per lot for the US and per pool for Canada.
Which country pools where is the law's (`../Law/README.md`).

**The records agree with the holdings, by construction** (`Books.agrees`): for
each country, member and key, the record holds under the key exactly the
member's shares of the blocks whose shares fall under it
(`Holdings.sharesUnder`). It is a field, so every operation proves it again,
and books whose records disagree with the holdings cannot be written down.

| Operation | Holdings | Each country's records |
| --- | --- | --- |
| `deposit`, `withdraw`, `transfer` | cash, in and out or between accounts | none |
| `acquire` | a block, paid for from cash or not | each owner's part enters their record at that country's cost, divided by the shares each takes |
| `sell` | shares out of a block, each owner their part; proceeds to cash | each owner's part leaves with its cost; each realizes their part of the proceeds, divided by the shares each sold, less that cost |
| `split` | shares out of a block into the next slot | each owner's part moves from the old key to the new with its cost |
| `pass` | at a death, the dead owner's shares of a block to the successors | they leave the dead owner's record with their cost, and each successor's part enters theirs with its part of what they carry: that cost, or where the country's rule gives some their value (`Valued`), that value for those, the dead owner stepping up or realizing the difference |
| `defer`, `deny` | none | a loss added to an entry's cost, or denied |
| `stepUp`, `deemSale` | none | some of a member's shares given their value as their cost |
| `retitle` | each account held another way, at a death | none |

A death is each country's rule on a survivor's shares it counts as the dead
owner's (a `stepUp`, a `deemSale`, or nothing for a carryover), then `pass`
for each block, each country valuing the dead owner's shares as they pass,
then a `retitle` of every account. Each
operation reports, for each country and member, a `Change`: the gain realized,
the cost stepped up, the loss denied, the cost of the shares that entered the
record and what those that left it fetched.

| Claim | Where |
| --- | --- |
| The records agree with the holdings after every operation. | `agrees`, `agrees_acquire`, `agrees_sell`, `agrees_split`, `agrees_pass` |
| An operation on the holdings is accepted exactly when the holdings accept it: the records never refuse it. A deferral or a rebase exactly when the record holds the shares. | `withdraw_isSome`, `transfer_isSome`, `acquire_isSome`, `sell_isSome`, `split_isSome`, `defer_isSome`, `rebase_isSome` |
| **Each record balances.** Its cost, plus what the shares that left it fetched, is its cost before, plus the cost of the shares that entered it, plus what was stepped up and realized, less what was denied. | `step_record`, `run_record` |
| **Each country's books balance.** The household's cash plus every member's cost in a country moves by what is deposited, less what is withdrawn, plus the cost the country takes in without the household paying for it, plus what it stepped up and realized, less what it denied. A purchase, a sale and a death's carryover appear nowhere in it. | `step_balances`, `run_balances` |
| **Under a pool, which block a sale takes does not change the gain.** A member's gain is their part of the proceeds less the cost their record gives up under the block's key; two blocks of a security in pooled accounts share the key. | `sell_gain`, `Key.of_pooled`, `sell_pooled` |
| **A split leaves a pool as it was**, so a split a lot-keyed country makes changes nothing a pooling country keeps. | `split_pooled` |
| Rules that only set cost (a denial, a deferral into shares the acquirer holds, a step-up or deemed sale of shares the member holds) are accepted in turn, and move no share. | `run_setsCost` |
| **A dead owner's shares pass at their value or at their cost.** What the successors' records take in is, for the shares a country's rule gives their value, that value, and for the others their part of the cost the dead owner's record held them at, in proportion. | `pass_entered` |
| No operation changes a wrapper, and only a retitling changes how an account is held. Two histories run one after the other add up. | `wrapper_run`, `holding_run`, `run_append` |
| Only an acquisition brings in shares of a security: a history that acquires none of some securities leaves no more shares of them (`Holdings.sharesOf`). | `sharesOf_step`, `sharesOf_run` |

The fourth row is what replaces each country's "cash plus basis": the cash is
the household's, one copy, and the basis each member's.

* **Each owner's part.** Shares are whole units (production's are
  hundred-millionths of a share), so a joint block's shares are divided among
  its owners as income is, and each owner's part is a number of shares that
  enters their pool. A sale takes each owner's part in proportion to what
  each holds, so the parts never run out; dividing a sale by the account's
  weights instead could ask an owner for a share they no longer hold.
* **Records for every person in every country**, whether or not the country
  taxes them. The records agree with the holdings by construction, for
  everyone the holdings name; whoever acquires shares at the death of someone
  a country does not tax takes the cost that country's rule gives (ITA
  s. 70(5)(b); IRC §1014(a)); and someone a country starts to tax keeps their
  cost. A country taxes nothing of the record of someone it does not tax
  (`../Law/README.md`, "The US and Canada").
* **Returns.** Records are per taxpayer inside each country. A country's
  filing units, a partition of the members it taxes into returns for a tax
  year (a US joint return of two spouses, or each separately, as the
  household elects; in Canada one per person), are how the tax engine will
  group records: tax is computed per return from its members' records, and
  carryovers (a capital loss, a foreign tax credit) stay in each member's
  record, as Treas. Reg. §1.1212-1(c) and §1.904-3 allocate them by member
  when filing status changes, so a return keeps no state of its own. No
  theorem here reads a return yet.

`Books/Examples.lean` keeps an invented household, a joint account Ada
furnished a quarter of and an account of her own, in a country keyed by lot
and one that pools. Ada's 5 shares of the joint block and 10 of her own are
two lots in one and one pool of 15 at $120.00 in the other. Selling her 5
shares out of her own account or as her part of the joint block realizes the
same $50.00 loss in the pooling country, and a $100.00 loss or a $50.00 gain
in the other. A split leaves the pool as it was. At her death the lot-keyed
country steps her shares up into Ben's lots, and the pooling country rolls her
pool into his at its cost. False claims fail, and oversold, overspent and
unheld operations are refused.

Some choices in the books are worth knowing:

* **Rounding.** Shares taken out of an entry take their proportion of its
  cost, rounded down to a cent, and the entry keeps the rest
  (`Lot.basisOf`, `Lot.less`). Rounding each side on its own would lose a
  cent now and then. Shares, costs and proceeds divided among owners carry
  the rounding from one owner to the next (`Ownership.divide`).
* **A block keeps its slot.** Each account has one slot per block it ever
  took in, in order, holding what is left of it. A sale names the slot, so
  selling one out never renumbers the others.
* **Whether a rule applies is decided outside the books.** A death, a gift,
  a spouse, a 30-day window, a sheltered account: none is in the books. A
  step-up and a deemed sale state the value, and a deferral or a denial
  states the amount; the books prove only each rule's arithmetic. Which rule
  applies is a country's tax treatment's (`../Law/Treatment.lean`), applied
  at a death and to a loss by the simulator, on the books.
* **One holdings for every country.** The holdings are kept once, and each
  country's records of each member agree with them by construction, so no
  theorem keeps two copies in step.

## Cash in each currency

`Money/Spec.lean` tags an amount with its currency: `Money c` is a number of
hundredths of `c`, so amounts of two currencies are of two types and cannot
be added or paid one for the other. A quote (`Quote c d`) is a positive
fraction giving the units of `d` one unit of `c` fetches. Exchange proceeds
(`Quote.proceeds`) round down to whole cents. This prevents a round trip at
reciprocal prices from creating cash. Tax translations (`Quote.convert`)
round to the nearest cent, half a cent up. A day's quotes
(`Quotes`) give one for each two currencies, and translating an amount into
its own currency changes nothing whatever they say (`Quotes.translate`).
Where a quote comes from is not the core's: a bank's price for an exchange,
or the rate the law names for an amount (`../Law/Currency.lean`).

`Cash/Spec.lean` holds the household's cash per account and per currency,
each a purse (`Purse`): none, or each owner's units, an `Ownership` whose
weights are cents, as a block's weights are shares. A deposit is divided
among the account's owners by its weights; a withdrawal takes each owner's
part in proportion to what each holds; a transfer, and an exchange for
another currency, leave each owner's part theirs. Beside the cash, each
country keeps a record of each member (`CashBooks.money`) of the currencies
other than its own, its functional currency (`functional`): to it, they are
property with a cost in its currency. Its key is the account
(`CashKey.held`), or, where the country pools identical properties, the
currency's pool (`CashKey.pool`), by the same `pools` as shares. **The
records agree with the cash, by construction** (`CashBooks.agrees`).

| Operation | Cash | Each country's records of the other currencies |
| --- | --- | --- |
| `deposit` | into a purse, divided among the account's owners | each owner's part enters at their part of its value at the day's quotes |
| `withdraw` | out of a purse, each owner their part | each part leaves with its cost, realizing their part of its value less that cost |
| `transfer` | from one account's purse to another's, each owner's part theirs | each part leaves the one key and enters the other with its cost |
| `exchange` | out of the source purse, and the whole-cent proceeds into the target purse, each owner receiving for their part | a sale of the one and a purchase of the other, for the exchange's worth in the country's currency (`worth`): what was received, if that is its currency; otherwise what was paid, at the day's quotes |
| `pass` | the deceased owner's units pass to the successors | cost follows the units with each country's revaluation recorded as a deemed gain or basis adjustment |

| Claim | Where |
| --- | --- |
| Exchanging the proceeds back at the reciprocal rate cannot increase the original amount. | `Quote.proceeds_round_trip` |
| A conversion is within half a cent of the amount at the quote, a larger amount never converts to less, and an amount translated into its own currency is itself. | `Quote.convert_near`, `convert_mono`, `Quotes.translate_self` |
| An operation is accepted exactly when the cash is there; an exchange also needs two currencies and something received. | `Cash.withdraw_isSome`, `transfer_isSome`, `exchange_isSome` |
| **Each currency is conserved**: the household's units of it move only by what is deposited, withdrawn, and exchanged into and out of it. | `CashBooks.step_units`, `run_units` |
| **Each record balances**: its cost, plus what left it fetched, is its cost before, plus the cost of what entered, plus what was realized. | `CashBooks.step_record`, `run_record` |
| **Each country's books balance in its own currency**: the household's cash in that currency, plus every member's cost of the others, moves by the value of what is deposited, less the value of what is withdrawn, plus what the country realized. An exchange and a transfer appear only by what they realized. | `CashBooks.step_balances`, `run_balances` |

`Cash/Trades.lean` joins cash and shares in `TradeBooks`. Each security
specifies the currency of its settlement. The payers receive the shares
and the sellers receive the proceeds. Each country records both sides at
the same translated value. Spending foreign currency can realize a gain
on a purchase. Selling shares realizes a gain measured against their cost
in each country’s records. The only cash balance is in the purses.

`buy_isSome` and `sell_isSome` give the acceptance conditions.
`buy_balances`, `sell_balances` and `cashStep_balances` account for the
change in cash and basis in every country. `Cash/TradeExamples.lean`
checks an invented purchase and partial sale with different gains in
the two countries. It also checks refusal to pay in the wrong currency.

`Cash/Proof.lean` proves that Rust’s `books::foreign_debit` implements
`Record.take` and `books::exchange_proceeds` computes `Quote.proceeds` for
64-bit quote terms and representable proceeds. Rust’s `books::exchange_currency`
refines the same-owner exchange between two purses. It checks the source
account separately from the owner’s pool, takes basis proportionally with
the remainder left in the source record, and records the received cash at
the actual amount paid. The proof covers both positions, the realized gain,
and refusal, including bounds checks when posting the receiving position.

`PortfolioState::exchange_cash` uses these operations for exactly
representable whole-cent positions, preserving the Canadian USD pool’s
aggregate basis in the cash book and its checkpoint. The adapter checks
account binding, a common owner and the quote’s observation date. Wider FX
quotes use arbitrary-precision proceeds calculation. Fractional or wider
positions use the exact-quantity custody adapter; the finite-width proof
covers the cents path. A fractional CAD update that cannot be represented
exactly in its custody book is refused.

`Law/Engine/Proof/Currency.lean` proves that Rust implements `Quote.convert`
for reporting when the amount fits in 64 bits and both quote terms fit in
32 bits. Wider amounts or rates use the same formula with arbitrary
precision in the adapter.

`Cash/Examples.lean` keeps an invented household with a joint account Ada
furnished a quarter of and an account of her own, kept by a country that
measures in US dollars and keys each account's cash, and one that measures in
Canadian dollars and pools. Ada is paid C$10,000.00, at US$0.7300 a US basis
of US$7,300.00; exchanging half at US$0.7400 realizes US$50.00 in the one and
buys US$3,700.00 at C$5,000.00 in the other; spending half of those at
C$1.4000 realizes C$90.00. Each country's books balance in its own currency,
a transfer moves cost with cash, and overdrawn and empty exchanges are
refused.

## Dividing income

`Shares/Spec.lean` divides an account's income among its owners by weights,
one per owner: what each contributed, or any proportions. The weights carry a
proof that they are not all zero.

| Claim | Where |
| --- | --- |
| The parts of an account's income divided among its owners add up to all of it. | `sum_parts` |
| Each owner's part is their exact share, rounded down or up to a cent. | `parts_near` |

The second row is what gives the first its meaning. Giving all of an
account's income to one owner adds up too.

* **Rounding parts.** Each owner gets the income up to the end of their
  weight, rounded down, less the income up to its start, rounded down. So a
  fraction of a cent one part loses is carried into the next. Rounding each
  share down on its own would lose up to a cent per owner.

`Shares/Examples.lean` divides invented income among invented owners, and
shows false claims failing.

## Ownership

Who owns each account is stated in `Ownership/Spec.lean` and nowhere else. An account's ownership (`Ownership`)
lists each owner once, with a weight, and divides income by those weights as
`Shares` does: only the proportions matter, and the weights cannot all be
zero. The weights are what each owner furnished toward the account. So
ownership that names a member twice, or no one, cannot be written down. A
member's heirs, and their shares, are an `Ownership` too, and so is how a
country counts an account at a death. How an account is held (`Holding`) is
its ownership and its form: alone or in common, each owner's share their own,
or jointly with right of survivorship, which takes at least two owners, so a
joint account with one owner cannot be written down.

| Claim | Where |
| --- | --- |
| Every account's ownership divides the whole: one part per owner, adding up to all of the income, each that owner's share to the cent. It holds of every ownership, so of every account after a death. | `Ownership.divide_whole`, with `sum_parts` and `parts_near` |
| A dead owner's share passes to the successors given. Every other member's share is what it was, plus their share of the successors times the dead owner's share, and the dead owner owns nothing after. | `Ownership.passTo_share`, `Ownership.passTo_died` |

* **Passing a share.** Every other owner's weight is multiplied by the
  successors' total weight, and each successor gains the dead owner's weight
  times theirs (`Ownership.passTo`), so nothing is rounded. Owners counted
  alike, whatever each furnished, have a weight of one each
  (`Ownership.alike`).

Who the successors are at a death, and what a death does to each country's
books, is the simulator's (`../Simulator/README.md`, "A death").

## Dates

`Time/Spec.lean` is a calendar. A date (`Date`) is a year, a month from 1 to
12 and a day from 1 to the days in that month, in the Gregorian calendar, leap
years included. So a date that does not exist, February 29, 2027 or April 31,
cannot be written down. Its day count (`Date.days`) is the number of days to
it from 1 January of year 0. The law speaks both ways: a sale on December 31 is
on that year's return and a holding period is more than a year, in the
calendar; a window runs from 30 days before a sale to 30 days after it, in
days. So a date is both, and a theorem says the two agree. The next day
(`Date.next`) is worked out on the calendar, and `n` days later
(`Date.addDays`) is the next day `n` times. Dates are ordered by their day
counts. A month (`Month`) is counted from January of year 0, so every count is
a month and `t` months after one is a month; `Date.toMonth` is a date's month,
and `Month.first` a month's first day, on which a month's step ends by
settling.

`Time/Calendar.lean` proves that day-count order agrees with comparing
year, month and day in that order. `Date.withYear` changes the year and
clamps February 29 to February 28 when the new year is non-leap.
`Date.subDays` moves backward by days, with the epoch as its lower bound.

| Claim | Where |
| --- | --- |
| The next day is one day later in the day count, so `n` days later is `n` later. | `Date.days_next`, `Date.days_addDays` |
| Every day count is exactly one date. So no date is missed or counted twice, and the order of day counts is the calendar's. | `Date.days_bijective` |
| Adding days is monotone, in the date and in the number of days. | `Date.addDays_mono` |
| A date is within `n` days of another exactly when the other is within `n` days of it: no more than `n` days apart, before or after. | `Date.within_comm`, `Date.within_iff` |
| The window from `n` days before a date to `n` days after it holds `2n + 1` dates: 61 for 30 days, the "61-day period" of Treas. Reg. §1.1091-1(a). | `Date.card_within` |
| A later date is never in an earlier year, and a date's month is in the date's year. | `Date.year_mono`, `Date.year_toMonth` |

The second row is what makes the first mean calendar days. The fifth catches a
window off by one: one that left out its last day would hold 60.

* **Year 0.** Counting starts at 1 January of year 0, in the Gregorian
  calendar run backwards, in which year 0 is a leap year. Every date the law
  or production uses is far later. A window around a date in the first 30
  days of year 0 holds fewer than 61 dates, and `card_within` leaves those
  dates out. 1 January 1970, where Unix time starts, is day 719,528.
* **A day at a time.** `addDays` steps one day at a time: quick for a window,
  slow for decades. Nothing adds decades.
* **Leap years in closed form.** The days before a year are worked out from a
  formula, so a date's day count is quick to compute, and `yearStart_succ`
  proves the formula adds each year's days.

Nothing in the core happens at a date. The books' operations carry none, and
a history is in the order it is run. Time enters in the simulator, a month at
a time (`../Simulator/README.md`, "Time"), and a date's tax year is the law's
(`../Law/TaxYear.lean`).

`Time/Examples.lean` checks leap years (2028 and 2000 are, 2026 and 2100 are
not), dates that cannot be written down, the next day at the end of a month,
of February in a leap year and not, and of a year, 30 days after December 15
and after January 31 in 2026 and 2028, a window on both sides of a sale and
across the end of a year, the 61 dates of a window, and the month after
December. Claiming that 30 days after January 31, 2028 is March 2, that 30
days is a month, or that March 2, 2028 is within 30 days of January 31, 2028
fails.

## The Rust that meets it

`shared/spec/rust/src/lib.rs` is the books in Rust: accounts in a `Vec`,
each with its
cash, its owners and their weights, whether each country pools in it, and its
slots of blocks; and for each country a `Vec` of each person's record. It
follows the specification's definitions list for list where they divide
among owners: `Ownership.divide`, `less` and `passShares` with their carried
rounding. A record is not the specification's list. What it holds under a
lot is found by the lot's account and slot, in a `Vec` of each account's
`Vec` of slots, as the holdings' blocks are, so reading or changing an entry
takes one step however many lots a member holds; only its entries under
pools, one per security, are a list, kept in the specification's order. The
proof relates the two by an abstraction (`RecordRep`): the Rust record and
the specification's hold the same under every key. The specification's
record stays the list it was, and nothing it states changed.
`Extracted/Books.lean` is its translation, with its hashes in
`Extracted/Books.sha256.toml`, checked by
`the_proof_is_about_these_books` in
`shared/crates/portfolio/tests/spec_books_agreement.rs`.

`Books/Contract.lean` states what any implementation must supply and prove
(`BooksImpl`): books with `J` countries
(`Fin J`), people and securities named by numbers, and accounts by the
indices Rust can hold (`Acct`). The implementer says when Rust books stand for
specification books (`Represents`); agreement of the records with the
holdings is the specification's field, so the representation carries it and
Rust never checks it. Each operation, under conditions a caller can check,
finishes without panicking, is accepted exactly when the specification's is,
leaves books that stand for the specification's result, and when refused
leaves the books exactly as they were. A sale reports, for each owner, their
part of the proceeds and, for each country, the cost their record gave up,
which give every member's `Change`. Opening an account (`Books.open`, in the
contract) registers an account that holds nothing yet.

| Rust | Condition |
| --- | --- |
| `Books::new(countries)` | `countries` is `J`; stands for `Books.opening` with no cash, whatever the wrappers, holdings and pools. |
| `open_account(pooled, owners)` | fewer than `usize::MAX` accounts; the owners' weights fit in a `u64` and Rust can count past each person. |
| `retitle(account, owners)` | the same of the new owners. |
| `deposit`, `transfer`, `sell` | the account's cash after money comes in fits in a `u64`. |
| `acquire(account, security, day, shares, paid, costs)` | room for another slot; each record has room for the shares and each country's cost under the block's key (`Record.Room`). |
| `split(account, slot, shares)` | room for another slot; each record has room under the new key for what it holds under the old. |
| `pass(account, slot, died, successors, reached, values)` | the successors' weights fit; each country's valuation is the shares it reaches, none if it gives none, and their value; each record has room under the block's key for what the dead owner's holds there and that value. |
| `defer(country, acquirer, key, amount)`, `rebase(country, member, key, shares, value)` | the entry's cost plus the amount or value fits. |
| `cash`, `slots`, `shares`, `owner_shares`, `entry`, `pooled`, `accounts` | the account is open. |

`Books/Proof.lean` proves the translation is a `BooksImpl` for every `J` and
every wrapper type, from the lemmas under `Books/Proof/`: the owners' loops
compute `Ownership`'s functions (`Owners.lean`), reading and replacing a
record's entry computes `Record`'s, and taking shares out and putting them in
does what `Record.take` and `put` do (`Records.lean`), each person's record
leaving and entering a key in turn computes `Books.leave` and `Books.enter`
(`Books.lean`), and each
operation and reader does what the specification's does (`Accounts.lean`,
`Trades.lean`, `Rules.lean`). It relies on no axiom beyond Lean's standard
three.

Accepted, an operation leaves books that stand for what the spec returns.
Refused, it returns `false` or `None` and leaves the books exactly as they
were: the same Rust value, not merely one that stands for the same spec
books. Everything proved about the spec therefore holds for this Rust, and
the Rust can be rewritten freely: if the proof still goes through, it still
meets the spec.

**The conditions.** Rust's integers are bounded and the spec's are not. Each
condition is about one account or one record, so a caller can check it
before calling, as production does with `cash`, `slots`, `accounts` and
`entry`. The proof is about what Aeneas says the Rust means, and there an
addition past `u64::MAX` panics. A release build of Rust wraps instead
unless it checks for overflow, so `shared/Cargo.toml` turns overflow checks on
for this crate in release builds; debug builds and tests always have them.
Running out of memory is outside what Aeneas models, and so is a list as long
as `usize::MAX`: a record's number of entries is bounded by memory.

**Openings.** Every opening production builds is built from new books
through proved operations: `Books::new`, `open_account` for each account,
`deposit` for its cash, `acquire` paying nothing for each lot at each
country's cost, and `rebase` for a cost the opening restates. So the Rust
books it ends with stand for the spec books those same operations build, and
everything proved about a history from an opening holds from it.

**Keeping the translation current.** The proof is about
`Extracted/Books.lean`, so it is about `lib.rs` only while that file is a
fresh translation of it. After editing `rust/src/lib.rs`, run
`sh rust/extract.sh` from `shared/spec`. It writes the translation, and the
SHA-256 of both files to `Extracted/Books.sha256.toml`;
`the_proof_is_about_these_books` in
`shared/crates/portfolio/tests/spec_books_agreement.rs` fails if either has
changed since. So the workspace tests catch Rust changed without translating
it again, and a translation edited by hand. They do not run Lean: `lake build`
is still what checks the proof. And the proof trusts Charon and Aeneas to
translate faithfully. `extract.sh` needs the `charon` and `aeneas` binaries
built from the pinned Aeneas commit, unpacked at `~/.local/aeneas` or
wherever `AENEAS_HOME` points, plus the Rust nightly named in that bundle's
`rust-toolchain` file. The build does not need them: the translation is
checked in. `rust/tests/examples.rs` runs `Books/Examples.lean`'s household
on the Rust.

## How production compares

### The holdings projection

Production's `HoldingsProjection` does its accounting in the proved books. It
folds the event log into one `books::Books` from `rust/src/lib.rs` with two
countries: the US's records keyed by lot, and Canada's by the security's pool
in every account Canada does not shelter and by lot in the others (ITA
s. 47(1); `../Law/Canada/IdenticalProperties.lean`, `pools`). Which accounts
those are is `portfolio::shelters::canada`, the table `tax::treatment::CANADA`
reads too. The books hold each account's cash, its owners and their weights,
and its blocks, each owner's part of each. Beside them it keeps each lot's
identity, quote and dates, in slot order, a number for each member and
each security (its symbol), and the property the household names each
security (`Books::name_properties`), which keys Canada's pools: the
household names identical properties by one security, so no two securities
are named one property. It reads its `Holdings` off the books: every
account's cash, and every lot's shares, US basis and Canadian cost. A lot's
US basis is its owners' entries under it. Its Canadian cost, where Canada
pools, is its shares' part of each owner's pool: the pool's cost divided
among the lots that hold its shares by their shares, in the order the
accounts were opened and then by slot, the rounding carried from one lot to
the next (`books::divide`), so the lots' costs add up to the pool's exactly
and each is within a cent of its shares at the average. It has no arithmetic
of its own for cash, shares or cost.

What the law fixes is each owner's pool, not a lot's or an account's part of
it, so that is what production checks. `Books::canadian_pools` gives each
owner's shares and Canadian cost of each property across the accounts Canada
does not shelter, and `Books::canadian_pools_stated` what they would be from
the opening's statements alone, each lot at its shares and the Canadian cost
it was last stated at. An opening-trade request is checked against the
owner's pools: its lots, with every other lot as stated, must give the books'
pools (to 0.05 of a dollar, as the per-account check it replaced). So is the
custody evidence, exactly: its declared lots, with every lot it does not
declare as stated. Converting a broker's cash proxy into cash custody may move
a cent of Canadian cost between the other lots of the proxy's pool, so it
checks every other lot's shares, US basis and quote, and that every Canadian
cost the opening states but the proxy's is unchanged. The simulator keeps
Canada's pools during a run on the proved books too: a custody opening's
each lot starts at its part of its owner's pool, its opening sales are made
on the books (`Books::sell`, each owner's cost rounded down to a cent, the
proceeds in whole cents), and a pool a sale took from is restated at the
books' cost after it, lot by lot. The custody record
(`tax::custody::Custody`) keeps only who owns each account and what
property each lot is, one property a security. Without the books
(`--proved_books off`, for comparison) it keeps a Canadian cost per lot,
starting from each lot's part of its pool.

| Event | Proved books |
| --- | --- |
| `Opened` | `open_account`, each owner with their weight |
| `Retitled` | `retitle` |
| `OpeningCash`, `Contributed` | `deposit` |
| `Withdrew` | `withdraw` |
| `Transferred` | `transfer` |
| `OpeningLot` | `acquire`, paying nothing, at its US basis and Canadian cost |
| `OpeningLotBasis` | `rebase` of each owner's entry under the lot's key in each country (in Canada, where it pools, their pool), to its cost less their part of the cost stated before, plus their part of the cost restated |
| `Buy` | `acquire`, paying its cost, at its cost and Canadian cost |
| `Sell` | `sell` |
| `LossMatched` | `defer` into each owner's entry under the lot's key (in Canada, where it pools, their pool), their part of the loss by their shares of the lot; or nothing, denied |

An account's owners are its tax attribution's: a sole owner, owners split by
what each furnished, or joint owners, each with their share as a whole
number, every share scaled by the same power of ten, at most a billion, so a
quarter and three quarters weigh 25 and 75. Each block divides its shares
among them by those weights, and each country's cost by their shares
(`Ownership.apportion`, `partOf`), so a joint account's lot enters each
owner's records. Restating an opening lot's cost moves each owner's entry
by the difference from what was stated before, which for a sole owner's lot
keyed by itself is giving it the cost restated, and keeps a pool at what its
opening lots were last stated at; a restatement that would take an entry
below nothing is refused, and so is restating a lot Canada pools once any
sale of its security has been made from an account Canada pools: the sale
took its part of the pool at the cost then stated, and no history gives the
pool the difference afterwards. A
retitling
changes only who holds the account (`Books.retitle`): the blocks and each
owner's records carry over, and later acquisitions are the new owners'.

Money is whole cents and shares are hundred-millionths of a share, each a
`u64`. An amount converts to those units exactly, or the event is refused:
nothing is rounded in the projection. A reported quantity is rounded to a
hundred-millionth of a share where it is created.

The projection checks each condition the contract puts on a call before
making it, and refuses the event if one fails: an account's cash after money
comes into it must fit in a `u64`, an account must have room for another
slot, and each owner's record must have room for the shares and each
country's cost a lot brings in under its key, or for a deferral or a
restatement. A record's number of entries is bounded by memory, as an
account's slots are. Every event is checked in full before the books change,
and an operation the books refuse leaves them as they were, which the proof
covers, so a refused event changes nothing.

Beyond what the books refuse, the projection refuses an opening once the
account's history has begun: opening cash, an opening lot, or restating an
opening lot's cost after a contribution, withdrawal, transfer, purchase or
sale in that account. A history then starts from an opening, as
`run_balances` does. It refuses a lot id the account has already used, so a
sale names one slot.

`Lot` holds each jurisdiction's total, not a cost per share. A lot all sold
keeps its slot, with no shares and no cost. The simulator works per share, so
it divides each total by the lot's shares when it reads them in.

`shared/crates/portfolio/tests/spec_projection_agreement.rs` tests the
boundary. It drives the books directly with the operations each event is to
mean, and the projection with the events, from openings with cash,
fractional lots and restated costs, in three taxable accounts of one owner,
so one Canadian pool, through random and hand-written sequences that include
amounts and quantities finer than the units. After every step the two must
accept or refuse together, hold the same cash, shares and US basis in every
slot, the same Canadian cost in every slot as its part of the pool and the
same pool, and report the same basis for a sale;
at the end, the projection's cash plus US basis must be the opening's, plus
deposits, less withdrawals, plus realized gains, as `run_balances` says.
Separate tests cover each refusal. Run it with `cargo test -p portfolio
--test spec_projection_agreement` from `shared/`. The test is evidence about
the boundary, not a proof of it.

Moving the projection from two ledgers onto the books changed none of
production's numbers: every test's holdings, sales and matches are as they
were, the score goldens did not change, and the boundary test, now against
the books, passes with the ledger's expectations. A sole owner's records are
the two ledgers' lots, the same slots and the same rounding. What is new is
an account with several owners: each block divides its shares, and each
country's cost, among them, and a lot reports their total, as before. A loss
deferred into a jointly held lot is divided among its owners by their
shares of it.

Keying Canada's records by pool changed production's numbers only where an
owner holds one security in more than one lot in the accounts Canada does not
shelter: every lot there now has the pool's average cost, to within a cent,
and a sale's Canadian cost is the pool's proportion rather than its lot's (each
changed test says why and by how much). The score goldens and every test of
the US did not change. The opening-trade and custody checks compare pools
instead of each account's Canadian cost: with the old check, turning pooling
on made 79 opening-trade and custody tests refuse their invented plans, whose
owner holds one fund in two taxable accounts.

Earlier comparisons of the projection with the ledger found it accepting a
purchase the account could not pay for, a purchase or sale of no shares, and
negative amounts. It was changed to refuse them before it moved onto the
ledger, and the boundary test keeps a test for each.

The projection has no event for a lot received during a history, nor for a
split or a death's passing, so `split` and `pass` are not reached from it.

### The rules that set basis

The projection has no event for any of these rules: `AccountEvent::Retitled`
changes an account's owners and nothing else. The simulator applies them to
its own lots, each of which carries a US basis and a Canadian cost per share.
With a pooled Canadian cost book installed, Canada's cost lives in the book's
pools instead.

`shared/crates/sim/tests/spec_basis_rules.rs` runs invented households
through the simulator, without a pooled book, and reads each jurisdiction's
ledger as every lot's shares times that jurisdiction's basis per share.
`shared/crates/tax/tests/spec_pooled_cost.rs` runs the pooled book as the
Canadian ledger, with a pool as the slot. Run them with `cargo test -p sim
--test spec_basis_rules` and `cargo test -p tax --test spec_pooled_cost`. The
simulator works in `f64`, so its amounts are compared to a hundredth of a cent.

Where they agree:

* At a death with a surviving spouse, the US basis of each lot becomes its
  value, one lot up and one down, and Canada's cost carries over. Compared
  with the same household when nobody dies, the shares and the value are the
  same and nothing is realized in either jurisdiction.
* At the last death, Canada's deemed gain is the value less the cost, summed
  over a lot at a gain and a lot at a loss.
* At any death no spouse survives, the deemed sale then gives each lot its
  value as its Canadian cost, and the US steps each basis to the value, as
  at a spousal death. Canada's books move by exactly the gain reported, and
  nothing is realized in the US. When a child is alive, the path goes on
  spending from the dead owner's account, and each share sold afterwards
  realizes only what its price moved since the death. The pooled book does
  the same to the owner's pools: each realizes its value less its cost, and
  the value becomes its cost.
* Cash an account holds beside its quoted lots at the opening stays cash. It
  is held in the safe sleeve as a lot of $1 units at a $1 basis, the way broker
  cash is, so the books hold its amount as basis. With $9,000 of cash and a
  lot worth its $9,000 basis, the books hold $18,000 of basis, and the
  deemed sale realizes nothing.
* A loss sold and bought back inside the window is deferred in full, or in
  part when fewer shares are bought back. In each jurisdiction the loss
  realized back is exactly the basis added to the replacement lots, and each
  jurisdiction's books balance over the run as `run_balances` says. Bought
  back after the window, nothing is deferred.
* In the pooled book, a superficial loss added to the pool adds exactly its
  amount to the pool's cost, and random histories of purchases, sales and
  deferrals balance.

Production was corrected for the third and fourth after this comparison found
them. Before, a deemed sale left every lot's cost where it was, with no US
step-up, so a later sale realized the deemed gain again; and cash beside lots
became lot value with no basis, so a deemed sale reported it as gain. Their
tests are `a_deemed_sale_gives_each_lot_its_value_as_its_cost_and_basis`,
`a_later_sale_realizes_only_what_the_price_moved_after_a_deemed_sale` and
`opening_cash_beside_a_lot_stays_cash_with_its_amount_as_basis` in `sim`, and
`a_deemed_sale_realizes_value_less_the_pool_cost_and_makes_the_value_its_cost`
in `tax`.

Where they do not, each with its own test that pins what production does.

| Production | The spec | Test |
| --- | --- | --- |
| The pooled book keeps a cost per share. A sale's cost and the cost left are each rounded on their own at `Decimal` precision, and can miss the pool's total by 10^-25 of a dollar. | Only the sale's share is rounded; the lot keeps the rest, so none is lost. | `a_sale_and_what_it_leaves_are_rounded_separately` |

This is far below a cent.

A loss denied outright used to be a row here: production takes it off the
books and no rule in the spec did. The spec now has the rule (`Op.denyLoss`).
Production's existing tests show the behaviour it states: a US replacement
bought in an IRA is realized back with no basis added anywhere
(`ira_denial_uses_capacity_without_basis_or_holding_period_transfer` and
`ira_denial_posts_only_exact_custody_partition_and_preserves_all_costs` in
`sim`), and Canada's finalization can leave a denied loss uncapitalized
(`permanent_denial_must_be_explicit_and_changed_finalization_cannot_repost` in
`tax`). No comparison test yet runs a denial through production and checks
that its books fall short by exactly the amount denied, as `run_balances`
says.

Three differences are not compared. A spousal rollover with a pooled book
merges the decedent's pool into the survivor's: the pool's total carries over
but each lot's cost changes. The books do the same, member by member: the
dead owner's shares leave their pool at its cost and enter the survivor's
(`Books.pass`); production is not compared with them yet. And when
fewer shares are matched than a replacement lot holds, the simulator splits
the lot so only the matched shares carry the deferral, where the spec's
register adds it to the acquirer's whole entry under the replacement's key:
the books can split a block (`split`), but the register does not use it yet
(`../Simulator/README.md`, "Matching losses on the books"). The totals agree; a later sale of part of the lot can report a
different basis. Last, lots held at the opening with no quote are
still worth the account's cash, with no basis for it. Many tests build an
embedded gain that way, by buying shares at no cost beside cash; no plan
the loader compiles does.

### Dividing income

`shared/crates/sim/tests/spec_attribution.rs` compares dividing income.
The simulation divides every realized gain, dividend, interest payment,
distribution, gift of shares and wash-sale reversal of an account among its
owners with `TaxAttribution::divide`, the specification's division. A sole
owner takes all of it. An account split by contribution is divided by its
shares: a $9,000 gain from an account split a quarter and three quarters is
$2,250 and $6,750, as the specification gives. A jointly held account with
nothing else stated is divided equally. On whole cents, production's parts
are the specification's, owner by owner; on any amount, including a loss or
a fraction of a cent, they add up to exactly the whole and each is within a
cent of its share. Shares are fractions that must add up to one, give or take
a millionth, and income is divided by each share over all of them, so three
shares of 0.333333 divide a million dollars into three parts that add up to
a million. The shares are well formed by construction: shares that do not add
up to one, or none, are refused when built or read, and so is a joint account
with no owner. Each of these has its own test.

Accounts with more than one owner are simulated on the account-local path
only. The pooled cost book, currency cash custody and the opening trade and
custody adapters refuse them, as they did. A death retitles or deems sold
only a sole owner's accounts, so an account held with the decedent keeps
dividing income to them.

Run it from `shared/` with `cargo test -p sim --test spec_attribution`.

## What is left out, on purpose

* **Which properties are identical.** A pool is one security's. Two
  securities a country takes as identical are pooled apart; a household names
  identical properties by one security.
* **Which sale a deferred or denied loss came from, and where and when a
  gain is realized.** A deferral or a denial states its amount, a history's
  report adds up the gain of the whole household, and an operation carries no
  date. The register and each member's record beside the books tie each
  deferral or denial to its sale, bound it by that sale's loss, and say in
  which account and on what date each gain is realized, adding up to what
  the books report (`../Simulator/README.md`, "Matching losses on the
  books"). A denial names no account: it changes no cost, and no theorem
  needs one.
* **Lots leaving the household.** A gift out of the household or a bequest
  to someone outside it would move a lot out without a sale. Nor do shares
  move between members other than at a death: a gift between spouses, and
  Canada's attribution of its gains back to the giver (ITA s. 74.1 to 74.2),
  would decide whose record a holding enters.
* **Dates.** An operation carries no date, and a history records neither
  when nor why its operations happened. Trades carry their dates in the
  register's dated history beside the books, and the simulator's step knows
  which month it runs (`../Simulator/README.md`, "Time"). The holding period
  a wash sale carries over is the law's, counted in days and applied to the
  replacement's purchase date (`../Law/US/HoldingPeriod.lean`).
* **Prices.** A purchase and a sale are told the cash amount; the spec does
  not know where it came from.
* **Moving lots between accounts.** Only cash moves, and only in and out. A
  lot can arrive from outside the household, but not move within it.
* **A basis that depends on the outcome.** A lot has one basis. A US gift whose
  basis for a loss differs from its basis for a gain cannot be recorded.
* **Closing accounts.** An account can be opened, but the books never lose
  one.
* **Currency settlement in production.** `TradeBooks` joins cash and
  shares in Lean. In the Rust simulator, separate currency accounts
  hold nominal balances. The simulator still supplies the Canadian proceeds
  of a share sale to the gain calculation.
* **Which wrappers and countries there are.** The holdings have each
  account's owners and wrapper; which wrappers there are is the law's, and a
  country is its treatment.
* **A second set of weights.** An account has one weight per owner, used for
  its income, for what each furnished (§2040(a)) and for each owner's own
  part (70(5)(a)). A second set would be needed if a country counts ownership
  differently from contribution.
