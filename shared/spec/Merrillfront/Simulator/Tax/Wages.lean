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

end Merrillfront
