module

public import Merrillfront.Law.Dates
public import Merrillfront.Law.Schedule

/-!
# A country's law for a tax year, as a return reads it

`TaxTreatment` is one country's law for one tax year: what of it changes from
year to year. The US's is `Law/US.lean` and Canada's `Law/Canada.lean`, and the
shape of a country's rates is a parameter.

`Paying` is when a year's tax is paid: instalments on account, each a share of a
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

/-- **One country's law for the tax year `year`**, as far as a return reads it.
`Rates` is the shape of the country's rates. -/
structure TaxTreatment (year : TaxYear) (Rates : Type) where
  /-- The year's rates, such as a bracket schedule for each filing. -/
  rates : Rates

end Merrillfront
