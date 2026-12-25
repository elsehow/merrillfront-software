module

public import Merrillfront.Simulator.Ledger.Amounts
public import Merrillfront.Law.Withholding
public import Merrillfront.Law.US.Shelters
public import Merrillfront.Law.Canada.Shelters

/-! # What the ledger withholds from a plan

The opening states each pretax account's plan (`books.withholding.PlanKind`): its kind and, for an RRSP,
where its payee resides. Each withdrawal from a pretax account is withheld at its plan's highest percent
of a withdrawal the law requires withheld from it (`most_withheld_percent`), toward its plan's one
country (`withheld_toward`). Then every withdrawal withholds at least what the two countries together
require (`Law.US.minimumWithheld`, `Law.Canada.minimumWithheld`), whatever its amount; and no lower
percent would do, since a withdrawal of $20,000 requires exactly that percent.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger

open Aeneas Aeneas.Std

/-- The wrapper of a plan, as the law names it. -/
def planWrapper : books.withholding.PlanKind → Law.Wrapper
  | .Ira => .ira
  | .Elective => .elective
  | .Governmental => .governmental
  | .RrspQuebec | .RrspOtherProvince | .RrspOutside => .rrsp

/-- **Each plan a pretax account may be read as is sheltered by both encoded laws**: an IRA, a 401(k) or
403(b), a governmental 457(b) plan and an RRSP, by the US and by Canada. -/
theorem planWrapper_sheltered (plan : books.withholding.PlanKind) :
    Law.US.shelters (planWrapper plan) = true ∧ Law.Canada.shelters (planWrapper plan) = true := by
  cases plan <;> decide

/-- Where the payee of a withdrawal from a plan resides, as Canada's withholding reads it; for a plan
that is not an RRSP Canada requires nothing, wherever the payee resides. -/
def planResidence : books.withholding.PlanKind → Law.Canada.Residence
  | .RrspQuebec => .quebec
  | .RrspOutside => .outside
  | .Ira | .Elective | .Governmental | .RrspOtherProvince => .otherProvince

/-- What the two countries together require withheld from a withdrawal of `amount` cents from
`plan`. -/
def planMinimum (plan : books.withholding.PlanKind) (amount : ℕ) : ℕ :=
  Law.US.minimumWithheld (planWrapper plan) amount +
    Law.Canada.minimumWithheld (planResidence plan) (planWrapper plan) amount

/-- A percent of an amount grows with the percent. -/
theorem percentOf_mono {r r' : ℕ} (le : r ≤ r') (amount : ℕ) : Law.percentOf r amount ≤ Law.percentOf r' amount :=
  Nat.div_le_div_right (Nat.mul_le_mul_left amount le)

/-- **The highest percent the law requires withheld from a plan**: every withdrawal from `plan`
requires at most that percent of it withheld, the two countries together, and a withdrawal of
$20,000 requires exactly that. No plan requires more than 30 percent. -/
theorem most_withheld_percent_spec (plan : books.withholding.PlanKind) :
    books.withholding.most_withheld_percent plan ⦃ p =>
      (∀ amount, planMinimum plan amount ≤ Law.percentOf p.val amount) ∧
        planMinimum plan 20_000_00 = Law.percentOf p.val 20_000_00 ∧ p.val ≤ 30 ⦄ := by
  unfold books.withholding.most_withheld_percent
  cases plan <;> simp only [WP.spec_ok] <;> refine ⟨fun amount => ?_, by decide, by decide⟩ <;>
    simp only [planMinimum, planWrapper, planResidence, Law.US.minimumWithheld, Law.Canada.minimumWithheld,
      Nat.add_zero, Nat.zero_add] <;>
    first
    | exact le_rfl
    | exact percentOf_mono (by unfold Law.Canada.lumpSumRate; simp only; split_ifs <;> decide) amount

/-- **The country a plan's withholding goes toward**: the one country that requires anything withheld
from it, the US (`books.taxes.paying.US`) from an IRA, a 401(k), a 403(b) or a governmental 457(b) plan and
Canada (`books.taxes.paying.CANADA`) from an RRSP; the other requires nothing of any withdrawal from it. -/
theorem withheld_toward_spec (plan : books.withholding.PlanKind) :
    books.withholding.withheld_toward plan ⦃ c =>
      (c = books.taxes.paying.US → ∀ amount,
        Law.Canada.minimumWithheld (planResidence plan) (planWrapper plan) amount = 0) ∧
      (c = books.taxes.paying.CANADA → ∀ amount, Law.US.minimumWithheld (planWrapper plan) amount = 0) ∧
      (c = books.taxes.paying.US ∨ c = books.taxes.paying.CANADA) ⦄ := by
  unfold books.withholding.withheld_toward
  cases plan <;> simp [planWrapper, planResidence, Law.US.minimumWithheld, Law.Canada.minimumWithheld,
    books.taxes.paying.US, books.taxes.paying.CANADA]

end Merrillfront.Simulator.Ledger
