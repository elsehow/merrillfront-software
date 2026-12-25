# Core: cash, shares and cost

The books of the accounts the rebalancer trades: the holdings, and a record of
them for each country and owner.

**Assumptions.** Amounts are whole cents and shares whole units. Prices come
from outside: a purchase or a sale is told its cash. Each country says which
accounts it pools (`pools`); a pool is of one security. A lot has one cost in
each country, and no lot moves between accounts or people.

**Output.** [`Books/Spec.lean`](Books/Spec.lean): each operation's books after
it, and each owner's gain on a sale (`Change`). An operation the books cannot
carry out is refused. [`Holdings`](Holdings/Spec.lean),
[`Records`](Records/Spec.lean), [`Ownership`](Ownership/Spec.lean) and
[`Shares`](Shares/Spec.lean) are its parts. [`Time`](Time/Spec.lean) is the
calendar, which the law reads too.

**What is proved.**

* The records always agree with the holdings: it is a field of `Books`.
* A division among owners adds up to the whole (`Shares.sum_parts`).
* The [Rust books](Books/Proof) do each operation exactly, refusals included,
  within the bounds each theorem states ([Coverage](../../Coverage.lean)).

**What is not proved.** Which lot to sell, at what price, and how a decimal
share count becomes a whole one are the caller's.
