module

public import Merrillfront.Law.WashSale

/-!
# Wash sales, in the US

What makes a sale at a loss a wash sale in the US, encoded from the statute
text: IRC §1091(a) (the period, and what is acquired), (d) (the replacement's
basis), and §1223(3) (its holding period), with Treas. Reg. §1.1091-1 for the
order of matching (`matchAll`, in `Law/WashSale.lean`). Each definition cites
the paragraph it encodes. `Law/README.md` lists the open points and what is
not encoded.

What is given, not worked out: which securities are substantially identical
(`Matching.identical`), and whose acquisitions are the taxpayer's
(`Matching.acquiresFor`): the taxpayer's own, including those of the
taxpayer's IRA or Roth IRA (Rev. Rul. 2008-5), and a spouse's (Pub. 550).

## Examples

The examples here are from the statute text, and name the paragraph they
apply. The official examples, Treas. Reg. §1.1091-1(h) and §1.1091-2(a), Pub.
550's and Rev. Rul. 2008-5, need lots beside the books, and are run in
`Simulator/Register/Examples.lean`; the dates of §1.1091-1(h)'s are checked in
`Law/TaxYear.lean` too.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **How the US matches a loss, from IRC §1091(a).** "within a period
beginning 30 days before the date of such sale or disposition and ending 30
days after such date, the taxpayer has acquired ... substantially identical
stock or securities": 30 days either side. Nothing requires the replacement
to be held when the period ends, so a match is made as soon as both the sale
and the acquisition are past.

A match is made with shares still held then, so an acquisition made before
the sale counts only as far as its shares are still held at the sale.
**Open:** §1091(a) says "has acquired", with no word on holding; the spec
needs a lot held to add a loss to its basis (§1091(d)), and cannot change the
basis of shares already sold. In one tax year the total realized is the same
either way.

**Not encoded:** the exception for a dealer in stock or securities (§1091(a);
Treas. Reg. §1.1091-1(a)), as a household is not one; contracts and options
to acquire (§1091(a), (f); §1.1091-1(f)); short sales and securities futures
contracts (§1091(e); §1.1091-1(g)). -/
def replacing : Replacing := ⟨30, false⟩

/-- **The holding period of shares that replaced a loss, from IRC §1223(3).**
"there shall be included the period for which he held the stock or
securities the loss from the sale or other disposition of which was not
deductible". The days the replacement has been held on `on`: its own days,
from the day after it was `acquired`, plus those of the shares sold, from the
day after they were acquired (`soldFrom`) to the day they were `sold`. Pub.
550 counts a holding period from the day after acquisition, with the day of
disposition in it, which is the difference of the day counts.

`HoldingPeriod.lean` proves that its replacement coordinate gives this
duration and uses the calendar anniversary to classify later sales. -/
def heldDays (soldFrom sold acquired on : Date) : ℕ :=
  (on.days - acquired.days) + (sold.days - soldFrom.days)

/-! ## Examples, from the statute text -/

/-- §1091(a): an acquisition 30 days before the sale, or 30 days after, is in
the period; 31 days either side is not. A sale on March 31, 2026. -/
example : replacing.replaces (Date.mk 2026 3 31) (Date.mk 2026 3 1) (Date.mk 2026 3 31) ∧
    replacing.replaces (Date.mk 2026 3 31) (Date.mk 2026 4 30) (Date.mk 2026 4 30) ∧
    ¬ replacing.replaces (Date.mk 2026 3 31) (Date.mk 2026 2 28) (Date.mk 2026 3 31) ∧
    ¬ replacing.replaces (Date.mk 2026 3 31) (Date.mk 2026 5 1) (Date.mk 2026 5 1) := by
  decide

/-- §1091(a) asks nothing of the end of the period: a match is decided the
day the replacement is bought, before the period ends. -/
example : replacing.replaces (Date.mk 2026 3 31) (Date.mk 2026 4 2) (Date.mk 2026 4 2) := by decide

/-- §1223(3): shares bought on April 2, 2026 that replaced shares held from
January 2, 2025 and sold on March 31, 2026 have, on April 3, 2026, been held
their own day and the 453 days of the shares sold. -/
example : heldDays (Date.mk 2025 1 2) (Date.mk 2026 3 31) (Date.mk 2026 4 2) (Date.mk 2026 4 3)
    = 1 + 453 := by decide

end Merrillfront.Law.US
