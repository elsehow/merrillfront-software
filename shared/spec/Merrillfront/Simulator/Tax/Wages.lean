module

public import Merrillfront.Simulator.Tax.Spec

/-!
# Wages earned during a year

Work choices and life events determine the gross payments a person receives.
A month without pay contributes nothing. Stopping work does not erase wages
already earned, and returning to work does not fill the intervening months.

Read gross pay from the same dated reports as the returns. The spending
budget receives the take-home amount separately. This tally adds no cash.
-/

@[expose] public section

namespace Merrillfront

open Law

variable {Person Account : Type} [DecidableEq Person]

/-- An employer's gross wage payment, before withholding or deferral. -/
def Payment.wage (p : Payment Person Account Item) : ℕ :=
  match p.flow with
  | .income (.wages _ _) _ => p.amount
  | _ => 0

/-- Gross wages paid to one person in the tax year, in the return's currency. -/
def wages (year : TaxYear) (person : Person) (paid : List (Payment Person Account Item)) : ℕ :=
  ((Returns.paidTo year paid person).map Payment.wage).sum

/-- A projection can carry the total earned so far and add only its own
later payments, even when it branches in the middle of a tax year. -/
theorem wages_append (year : TaxYear) (person : Person)
    (earlier later : List (Payment Person Account Item)) :
    wages year person (earlier ++ later) = wages year person earlier + wages year person later := by
  simp [wages, Returns.paidTo]

/-- Another person's pay or a payment outside the year adds nothing. -/
theorem wages_cons (year : TaxYear) (person : Person) (p : Payment Person Account Item)
    (rest : List (Payment Person Account Item)) :
    wages year person (p :: rest) =
      (if p.person = person ∧ p.date.taxYear = year then p.wage else 0) + wages year person rest := by
  by_cases h : p.person = person ∧ p.date.taxYear = year <;>
    simp [wages, Returns.paidTo, h]

/-- A wage contributes its gross amount once, whatever the deferral and
withholding. For the other members and other years the total is unchanged. -/
theorem wages_pay {Jurisdiction : Type} (year : TaxYear) (person : Person)
    (pay : Pay Jurisdiction Person Account Item) (earlier : List (Payment Person Account Item))
    {abroad covered : Bool} (h : pay.item = .wages abroad covered) :
    wages year person (earlier ++ [pay.payment]) = wages year person earlier +
      if pay.person = person ∧ pay.date.taxYear = year then pay.amount else 0 := by
  rw [wages_append, wages_cons]
  simp [Pay.payment, Payment.wage, h, wages, Returns.paidTo]

end Merrillfront
