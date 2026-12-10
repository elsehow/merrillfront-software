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

/-- Everything starts empty. -/
def empty : Balances Acct := fun _ => 0

/-- Pay arrives, most of it is invested, and some is spent. Amounts in cents.
Each `←` step stops the whole sequence if that operation is refused. -/
def month : Option (Balances Acct) := do
  let b := empty.deposit .checking 500000
  let b ← b.transfer .checking .brokerage 300000
  let b ← b.transfer .checking .rrsp 100000
  b.withdraw .checking 40000

/-- Where the money ends up. -/
example : month.map (fun b => (b .checking, b .brokerage, b .rrsp))
    = some (60000, 300000, 100000) := by decide

/-- Total cash is what came in minus what went out. Checked here by running
the month; the theorems in `Spec.lean` prove it for every sequence. -/
example : month.map (·.total) = some (500000 - 40000) := by decide

/-- Spending more than checking holds is refused. -/
example : (month.bind (·.withdraw .checking 60001)).isNone := by decide

/-- So is moving money that is not there, even though the household as a whole
has plenty. -/
example : (month.bind (·.transfer .rrsp .checking 100001)).isNone := by decide

end Merrillfront.Examples
