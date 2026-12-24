# Core: cash, shares and cost

One holding, and a record of it for each country and person.

**Assumptions.** Amounts are whole cents and shares whole units. Prices come
from outside: a purchase or a sale is told its cash. Each country says which
accounts it pools (`pools`); a pool is of one security. A lot has one cost in
each country, and no lot moves between accounts or people except at a death.

**Output.** [`Books/Spec.lean`](Books/Spec.lean): each operation's books after
it, and what it changed in each record (`Change`). An operation the books cannot
carry out is refused. [`Holdings`](Holdings/Spec.lean),
[`Records`](Records/Spec.lean), [`Ownership`](Ownership/Spec.lean),
[`Shares`](Shares/Spec.lean) and [`Time`](Time/Spec.lean) are its parts.

**What is proved.**

* The records always agree with the holdings: it is a field of `Books`.
* Each country's cash plus cost moves by exactly what is reported
  (`Books.step_balances`), over any history (`Books.run_balances`).
* A division among owners adds up to the whole (`Shares.sum_parts`).
* The [Rust books](Books/Proof) do each operation exactly, refusals included,
  within the bounds each theorem states ([Coverage](../../Coverage.lean)).

**What is not proved.** Which lot to sell, at what price, and how a decimal
share count becomes a whole one are the caller's.
