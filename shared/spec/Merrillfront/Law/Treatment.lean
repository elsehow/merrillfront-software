module

public import Merrillfront.Core.Time.Spec
public import Merrillfront.Law.Schedule

/-!
# A country's law for a tax year, as a return reads it

`TaxTreatment` is whom a country taxes and their spouse for its purposes
(`view`), which accounts it shelters, and the year's rates. The US's is
`Law/US.lean` and Canada's `Law/Canada.lean`. What wrappers there are, what the
law reads of a person besides their membership and marriage (`Status`), and the
shape of a country's rates are parameters.

`Passing` is what a country does at a death to the shares that pass, and
`Paying` when a year's tax is paid: instalments on account, each a share of a
base the year before's returns make, and the balance on a due day, each a day
of the year or of the next (`Payday`).
-/

@[expose] public section

namespace Merrillfront

/-- Which year's law: a tax year. -/
structure TaxYear where
  year : ℕ
deriving DecidableEq, Repr

/-- A tax year written as its number: `2026`. -/
instance (year : ℕ) : OfNat TaxYear year := ⟨⟨year⟩⟩

/-- What a country does at a death to the share of a lot that passes. A share
can keep its basis or be given its value as its basis, and only one given its
value can realize a gain, so a carryover that realizes something cannot be
written down. -/
inductive Passing where
  /-- Its basis becomes its value, and nothing is realized. -/
  | stepUp
  /-- It is treated as sold at its value: the gain is realized, and the value
  is its basis. -/
  | deemSale
  /-- It keeps its basis, and nothing is realized. -/
  | carryOver
deriving DecidableEq, Repr

/-- What a country's law may read of a person. `Status` is what it reads
besides membership and marriage: for the US and Canada, `Law/Facts.lean`. -/
structure Facts (Person Status : Type) where
  /-- A member of the household. -/
  member : Bool
  /-- Whom they married, if anyone, or the partner they live with as married,
  which their status may say (`Law.Status.commonLaw`). -/
  spouse : Option Person
  /-- What each country's law reads of them besides, given. -/
  status : Status

/-- What a country's law reads of a person, from their facts
(`TaxTreatment.view`). -/
structure Legal (Person : Type) where
  /-- Whether the country taxes the person. It taxes nothing of the record of
  someone it does not. -/
  taxes : Bool
  /-- The person's spouse for the country's purposes. -/
  spouse : Option Person

/-- Every year has the days of each month that year 1, not a leap year, has. -/
theorem daysIn_one_le (year month : ℕ) : daysIn 1 month ≤ daysIn year month := by
  have : leap 1 = false := by decide
  unfold daysIn
  rw [this]
  split_ifs <;> simp_all

/-- **A day a year's tax is paid on**, told relative to the year: a month and
a day of it, in the tax year itself or in the next (`next`). The day is one
every year has, so it names a date in every year (`on`), and a day that does
not exist cannot be written down. -/
structure Payday where
  next : Bool
  month : ℕ
  day : ℕ
  month_valid : 1 ≤ month ∧ month ≤ 12 := by decide
  day_valid : 1 ≤ day ∧ day ≤ daysIn 1 month := by decide
deriving DecidableEq, Repr

/-- The date a payday is in tax year `year`'s payments. -/
def Payday.on (p : Payday) (year : TaxYear) : Date :=
  ⟨year.year + if p.next then 1 else 0, p.month, p.day, p.month_valid,
    ⟨p.day_valid.1, p.day_valid.2.trans (daysIn_one_le _ _)⟩⟩

/-- **When a country's tax for a year is paid**: instalments on account, each
on its day and a share of the year's base, what the year before's returns
make it;
and the balance, what the year's tax less its refund leaves after what was paid
on account of it, on its due day. Tax withheld at source is paid on account of
the year; whether it also counts toward the instalments, as paid on the day it
is withheld, is the law's (`countsWithheld`). -/
structure Paying where
  instalments : List (Payday × Rate)
  due : Payday
  countsWithheld : Bool

/-- One country's law for the tax year `year`, as far as a return reads it.
`Person` is everyone it can involve, `Wrapper` whatever kinds of account there
are, `Status` whatever the law reads of a person besides their membership and
marriage, and `Rates` the shape of the country's rates. -/
structure TaxTreatment (year : TaxYear) (Person Wrapper Status Rates : Type) where
  /-- The year's rates, such as a bracket schedule for each filing. -/
  rates : Rates
  /-- What the country reads of a person from their facts: whether it taxes
  them, and their spouse for its purposes. -/
  view : Facts Person Status → Legal Person
  /-- Whether the country shelters an account with this wrapper: it taxes no
  gain in one, nor what one earns. -/
  shelters : Wrapper → Bool

end Merrillfront
