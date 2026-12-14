module

public import Merrillfront.Law.Canada.IncomeTax

/-!
# An RRSP at the annuitant's death

Income Tax Act ss. 146(1), (8), (8.1), (8.8) and (8.9), for a death in
2026 and a plan that did not mature before June 30, 1978. Source is the
Justice Canada consolidation of November 13, 2026, section 146 of I-3.3.

The deemed benefit belongs to the annuitant immediately before death.
Only a matured plan subtracts the surviving spouse's or common-law
partner's qualifying interest at that point. A refund of premiums on
an unmatured plan can instead support a later deduction. It does not
automatically eliminate the benefit.

The claim is a separate step. Its inputs may become known only after
the year of death. The caller establishes eligibility, including any
joint designation under s. 146(8.1). Recipient income and any s. 60(l)
transfer are separate from the deceased's return. All amounts are CAD
cents. The maximum claim rounds down to a whole cent.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- The fair market value at death and, after maturity only, the portion
receivable by the surviving partner under s. 146(8.8)(b), including the
interest contingent on surviving all guaranteed terms. -/
structure RRSPDeath where
  value : ℕ
  maturedPartnerInterest : Option ℕ := none

namespace RRSPDeath

/-- The benefit deemed received under s. 146(8.8). -/
def benefit (plan : RRSPDeath) : ℕ :=
  plan.value - plan.maturedPartnerInterest.getD 0

/-- The valuation time is the later of the end of the calendar year
following death and the instant after the last refund of premiums. -/
structure Claim where
  /-- A, refunds of premiums plus the qualifying tax-paid amounts
  in paragraphs (b) and (c) of the description of A. -/
  qualifying : ℕ
  /-- B, property still in the plan at the valuation time. -/
  remaining : ℕ
  /-- C, all payouts after death and before that time. -/
  paid : ℕ
  included : qualifying ≤ paid
  requested : ℕ

/-- Section 146(8.9) permits A × D / (B + C), where D is the lesser of
the value at death and B + C. If B + C is zero, A must be zero too. -/
def limit (plan : RRSPDeath) (claim : Claim) : ℕ :=
  share claim.qualifying plan.value (claim.remaining + claim.paid)

/-- The election cannot reduce the benefit below zero. -/
def deduction (plan : RRSPDeath) (claim : Claim) : ℕ :=
  min plan.benefit (min claim.requested (plan.limit claim))

def taxable (plan : RRSPDeath) (claim : Claim) : ℕ :=
  plan.benefit - plan.deduction claim

theorem limit_le (plan : RRSPDeath) (claim : Claim) :
    plan.limit claim ≤ claim.qualifying ∧ plan.limit claim ≤ plan.value := by
  refine ⟨share_le _ _ _, ?_⟩
  let total := claim.remaining + claim.paid
  have within : claim.qualifying ≤ total := le_trans claim.included (Nat.le_add_left _ _)
  change share claim.qualifying plan.value total ≤ plan.value
  rw [share, Nat.mul_comm, ← Nat.min_eq_left within]
  exact le_trans (share_le (min plan.value total) claim.qualifying total) (Nat.min_le_left _ _)

theorem benefit_split (plan : RRSPDeath) (claim : Claim) :
    plan.taxable claim + plan.deduction claim = plan.benefit ∧
    plan.deduction claim ≤ claim.requested ∧ plan.deduction claim ≤ claim.qualifying ∧
    plan.benefit ≤ plan.value := by
  have := (plan.limit_le claim).1
  unfold taxable deduction benefit
  omega

/-- No post-death appreciation means the entire qualifying amount is
available, subject to the amount of the benefit and the claim. -/
theorem limit_of_no_growth (plan : RRSPDeath) (claim : Claim)
    (noGrowth : claim.remaining + claim.paid ≤ plan.value) :
    plan.limit claim = claim.qualifying := by
  have := claim.included
  unfold limit share
  rw [Nat.min_eq_right noGrowth]
  by_cases zero : claim.remaining + claim.paid = 0
  · rw [zero]; simp; omega
  · exact Nat.mul_div_cancel _ (by omega)

end RRSPDeath

/-- Include the remaining benefit once under s. 146(8). This changes
income without withdrawing cash or realizing a securities gain. -/
def Return.includeRRSPDeath (r : Return) (plan : RRSPDeath) (claim : RRSPDeath.Claim) : Return :=
  { r with income := { r.income with rrsp := r.income.rrsp + plan.taxable claim } }

theorem Return.includeRRSPDeath_income (r : Return) (plan : RRSPDeath) (claim : RRSPDeath.Claim) :
    let filed := r.includeRRSPDeath plan claim
    filed.income.received = r.income.received + plan.taxable claim ∧
    filed.income.capital = r.income.capital ∧ filed.pensionIncome = r.pensionIncome := by
  refine ⟨?_, rfl, rfl⟩
  simp only [includeRRSPDeath, Income.received]
  omega

/-- A matured plan worth $100,000 leaves a $35,000 spouse interest. -/
example : (RRSPDeath.mk 100_000_00 (some 35_000_00)).benefit = 65_000_00 := by decide

/-- An unmatured plan worth $100,000 later pays $125,000. Of this,
$50,000 qualifies. Only $40,000 can be deducted on the final return. -/
example :
    let plan : RRSPDeath := { value := 100_000_00 }
    let claim : RRSPDeath.Claim := ⟨50_000_00, 0, 125_000_00, by decide, 50_000_00⟩
    plan.limit claim = 40_000_00 ∧ plan.taxable claim = 60_000_00 := by decide

end Merrillfront.Law.Canada
