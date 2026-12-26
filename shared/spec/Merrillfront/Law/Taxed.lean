module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Merrillfront.Law.TaxYear

/-!
# What a year's returns read

* `Realized`: a gain realized on a date, in an account; negative for a loss. It
  falls in the tax year of its date (`Date.taxYear`): a sale on December 31
  counts in that year, and one on January 1 in the next. Each country has its
  own record: the US's gains are measured from US basis, Canada's from Canadian
  cost.
* `Payment`: what a person is paid, on a date, into or out of an account, an
  amount, and what it is (`Flow`): income from outside, such as wages or a
  benefit; what an account earns on their shares, such as interest or a dividend;
  or a withdrawal from an account, with what the account held just before.
-/

@[expose] public section

namespace Merrillfront

/-- A gain realized on `date`, in `account`, in cents: negative for a loss. -/
structure Realized (Account : Type) where
  date : Date
  account : Account
  gain : ℤ
deriving DecidableEq, Repr

/-- What a payment to or from a person is, of payments described by `Item`. -/
inductive Flow (Item : Type) where
  /-- Paid to the person from outside the household, such as wages or a
  benefit, and deposited in the account. -/
  | income (item : Item)
  /-- Earned in the account on the person's shares, such as interest or a
  dividend, and kept in its cash. -/
  | earned (item : Item)
  /-- Withdrawn from the account to the person, which was worth `worth`, its
  cash and its shares at the day's quotes, just before. -/
  | withdrawn (worth : ℕ)
  /-- Contributed by the person to the account, out of another of the
  household's: a premium to an RRSP. -/
  | contributed
deriving DecidableEq, Repr

/-- A payment to or from `person`: on `date`, into or out of `account`,
`amount` cents, and what it is. -/
structure Payment (Person Account Item : Type) where
  person : Person
  date : Date
  account : Account
  amount : ℕ
  flow : Flow Item
deriving DecidableEq, Repr

end Merrillfront
