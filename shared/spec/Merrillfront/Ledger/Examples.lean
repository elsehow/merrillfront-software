module

public import Merrillfront.Ledger.Spec

/-!
# Worked examples

An invented household, used the way unit tests are used: each `example` is a
small claim that Lean checks when the file builds.
-/

@[expose] public section

namespace Merrillfront.Examples

open Merrillfront

/-- The invented household's accounts. -/
inductive Acct where
  | checking
  | brokerage
  | rrsp
deriving DecidableEq, Repr

/-- Tell Lean these three are all the accounts there are. -/
instance : Fintype Acct where
  elems := {.checking, .brokerage, .rrsp}
  complete account := by cases account <;> decide

/-! ## Cash -/

/-- Pay arrives, most of it is moved to be invested, and some is spent.
Amounts in cents. Each `←` step stops the whole sequence if that operation is
refused. -/
def month : Option (Ledger Acct) := do
  let l := Ledger.empty.deposit .checking 500000
  let l ← l.transfer .checking .brokerage 300000
  let l ← l.transfer .checking .rrsp 100000
  l.withdraw .checking 40000

/-- Where the money ends up. -/
example : month.map (fun l => (l.cash .checking, l.cash .brokerage, l.cash .rrsp))
    = some (60000, 300000, 100000) := by decide

/-- Total cash is what came in minus what went out. Checked here by running
the month; the theorems in `Spec.lean` prove it for every sequence. -/
example : month.map (·.totalCash) = some (500000 - 40000) := by decide

/-- Spending more than checking holds is refused. -/
example : (month.bind (·.withdraw .checking 60001)).isNone := by decide

/-- So is moving money that is not there, even though the household as a whole
has plenty. -/
example : (month.bind (·.transfer .rrsp .checking 100001)).isNone := by decide

/-! ## Lots -/

/-- The brokerage buys two lots of the same fund: 30 shares for $1,000.00 and
20 shares for $900.00. -/
def invested : Option (Ledger Acct) := do
  let l ← month
  let l ← l.buy .brokerage 30 100000
  l.buy .brokerage 20 90000

/-- The cash paid became basis, cent for cent. -/
example : invested.map (fun l => (l.cash .brokerage, l.lots .brokerage))
    = some (110000, [some { shares := 30, basis := 100000 }, some { shares := 20, basis := 90000 }]) := by
  decide

example : invested.map (fun l => l.totalCash + l.totalBasis) = some (500000 - 40000) := by decide

/-- Then it sells 7 of the first lot's 30 shares for $300.00. -/
def afterSale : Option (Ledger Acct × ℕ) := invested.bind (·.sell .brokerage 0 7 30000)

/-- Seven thirtieths of $1,000.00 is $233.33 and a third of a cent. The sale
reports $233.33 and the lot keeps $766.67, so the third of a cent stays in the
lot rather than vanishing. -/
example : afterSale.map (fun (l, basis) => (basis, l.lots .brokerage))
    = some (23333, [some { shares := 23, basis := 76667 }, some { shares := 20, basis := 90000 }]) := by
  decide

/-- Selling the 23 shares left reports all the basis left. Nothing is left of
the first purchase, and the second is still purchase number 1. -/
example : (afterSale.bind fun (l, _) => l.sell .brokerage 0 23 100000).map
      (fun (l, basis) => (basis, l.lots .brokerage))
    = some (76667, [none, some { shares := 20, basis := 90000 }]) := by decide

/-- Selling more shares than the lot holds is refused. So is selling none,
selling from a purchase that was never made, and selling from one that has
already been sold in full. -/
example : (invested.bind (·.sell .brokerage 0 31 1)).isNone := by decide
example : (invested.bind (·.sell .brokerage 0 0 1)).isNone := by decide
example : (invested.bind (·.sell .brokerage 2 1 1)).isNone := by decide
example : ((afterSale.bind fun (l, _) => l.sell .brokerage 0 23 100000).bind
    fun (l, _) => l.sell .brokerage 0 1 1).isNone := by decide

/-! ## Lots that were not bought -/

/-- The brokerage inherits 10 shares. No cash moves. The rule that applies
says their basis is $600.00, and the ledger records that. -/
def inherited : Option (Ledger Acct) := invested.bind (·.receive .brokerage 10 60000)

example : inherited.map (fun l => (l.cash .brokerage, l.lots .brokerage))
    = invested.map (fun l => (l.cash .brokerage,
        l.lots .brokerage ++ [some { shares := 10, basis := 60000 }])) := by
  decide

/-- So cash plus basis is up by exactly the basis received. -/
example : inherited.map (fun l => l.totalCash + l.totalBasis)
    = some (500000 - 40000 + 60000) := by decide

/-- A gift of no shares is not a lot, and is refused. -/
example : (invested.bind (·.receive .brokerage 0 60000)).isNone := by decide

/-- There is no lot of zero shares to hold. -/
example : ¬ ∃ lot : Lot, lot.shares = 0 := by
  rintro ⟨lot, empty⟩
  have := lot.held
  omega

/-- Buying with cash the account does not hold is refused. -/
example : (invested.bind (·.buy .brokerage 1 110001)).isNone := by decide

end Merrillfront.Examples
