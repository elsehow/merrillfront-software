module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Merrillfront.Law.TaxYear

/-!
# What a country taxes as it arises

A country taxes a gain as it is realized only in an account it does not
shelter (`US/Shelters.lean`, `Canada/Shelters.lean`).

* `Realized`: a gain realized on a date, in an account; negative for a loss.
  The record kept beside the books says where and when
  (`Household/Register.lean`).
* `TaxTreatment.taxed`: what a country's law for a tax year taxes of such a
  record: the gains realized on dates in that year, in the accounts it does
  not shelter.

A gain falls in the tax year of the date it is realized (`Date.taxYear`): a
sale on December 31 counts in that year, and one on January 1 in the next.
The treatment's type says which year's law it is, so a year's gains are read
under that year's shelters and no other's.

Each country keeps its own books, so each reads its own record: the US's
gains are measured from US basis, Canada's from Canadian cost.

A trade in a sheltered account can still change what a country taxes, but
only through a loss of an account it does not shelter: a replacement bought
in it makes that loss a wash sale or a superficial loss, realized back in the
sale's own account (Rev. Rul. 2008-5).

Beside the gains, what a person is paid (`Payment`): on a date, into or out
of an account, an amount, and what it is (`Flow`): income from outside, such as
wages or a benefit, with what is deferred out of it into an employer's plan; what an account earns on their shares, such as interest
or a dividend; or a withdrawal from an account, with what the account held
just before. A country reads each through its own law: income from outside
wherever it is deposited, what an account earns where it does not shelter
the account, as it reads a gain, and a withdrawal by the account's wrapper.
-/

@[expose] public section

namespace Merrillfront

/-- A gain realized on `date`, in `account`, in cents: negative for a loss. -/
structure Realized (Account : Type) where
  date : Date
  account : Account
  gain : ℤ
deriving DecidableEq, Repr

/-- Of a payment from outside, what the person defers before tax into a plan
of the employer that pays it: `amount` cents into the account `plan`, a
401(k) or 403(b), or a governmental §457(b) plan. -/
structure Deferral (Account : Type) where
  plan : Account
  amount : ℕ
deriving DecidableEq, Repr

/-- **What a gift is**: cash, or securities in kind, with Canada's capital
gain on them, their fair market value less their adjusted cost base (ITA
s. 69(1)(b)), negative for a loss. The US realizes nothing on a gift. -/
inductive Gift where
  | cash
  | securities (gain : ℤ)
deriving DecidableEq, Repr

/-- What a payment to or from a person is, of payments described by `Item`. -/
inductive Flow (Account Item : Type) where
  /-- Paid to the person from outside the household, such as wages or a
  benefit, and deposited in the account, but for what they defer into a plan
  of the employer that pays it, if anything (`deferral`), deposited there. -/
  | income (item : Item) (deferral : Option (Deferral Account))
  /-- Earned in the account on the person's shares, such as interest or a
  dividend, and kept in its cash. -/
  | earned (item : Item)
  /-- Withdrawn from the account to the person, which was worth `worth`, its
  cash and its shares at the day's quotes, just before. -/
  | withdrawn (worth : ℕ)
  /-- Contributed by the person to the account, out of another of the
  household's: a premium to an RRSP, a contribution to an IRA. -/
  | contributed
  /-- Given by the person out of the account to a charity both countries
  recognize, a qualified donee (ITA s. 118.1(1)) and an organization of
  §170(b)(1)(A): cash, or securities in kind, the payment's amount being their
  fair market value. -/
  | given (gift : Gift)
deriving DecidableEq, Repr

/-- A payment to or from `person`: on `date`, into or out of `account`,
`amount` cents, and what it is. -/
structure Payment (Person Account Item : Type) where
  person : Person
  date : Date
  account : Account
  amount : ℕ
  flow : Flow Account Item
deriving DecidableEq, Repr

/-- What a payment brings into the household's cash: its amount, unless it is
a withdrawal. -/
def Payment.paidIn {Person Account Item : Type} (p : Payment Person Account Item) : ℕ :=
  match p.flow with
  | .withdrawn _ | .contributed | .given _ => 0
  | _ => p.amount

namespace TaxTreatment

variable {year : TaxYear} {Person Wrapper Status Rates Account : Type}

/-- What `t`, a country's law for the tax year `year`, taxes of the gains
`rs` records: those realized on dates in `year`, in the accounts it does not
shelter. -/
def taxed (t : TaxTreatment year Person Wrapper Status Rates) (wrapper : Account → Wrapper)
    (rs : List (Realized Account)) : ℤ :=
  (rs.map fun r => if r.date.taxYear = year ∧ t.shelters (wrapper r.account) = false then r.gain else 0).sum

/-- **What a country taxes in a year reads only the gains of that year**: a
record and its gains dated in the year are taxed the same. -/
theorem taxed_filter (t : TaxTreatment year Person Wrapper Status Rates) (wrapper : Account → Wrapper)
    (rs : List (Realized Account)) : t.taxed wrapper (rs.filter fun r => r.date.taxYear = year) = t.taxed wrapper rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases inYear : r.date.taxYear = year
    · simp [inYear, taxed] at ih ⊢
      exact ih
    · simp [inYear, taxed] at ih ⊢
      exact ih

variable [Fintype Account] [DecidableEq Account]

end TaxTreatment
end Merrillfront
