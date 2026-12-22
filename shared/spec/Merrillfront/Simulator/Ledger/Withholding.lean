module

public import Merrillfront.Simulator.Ledger.Amounts
public import Merrillfront.Law.Withholding

/-! # What the ledger withholds from a plan

The opening states each pretax account's plan (`books.withholding.PlanKind`): its kind and, for an RRSP,
where its payee resides. The ledger withholds at one rate from every withdrawal from a pretax account,
and opens only if that rate reaches, for each pretax account's plan, the highest percent of a
withdrawal the law requires withheld from it (`withholds_enough`). Then every withdrawal withholds at
least what the two countries together require (`Law.US.minimumWithheld`,
`Law.Canada.minimumWithheld`), whatever its amount; and no lower percent would do, since a withdrawal
of $20,000 requires exactly that percent. Each plan is withheld from by one country only.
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

private theorem rate_val' : books.postings.RATE.val = rate := by
  simp [books.postings.RATE, rate]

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

/-- **Whether a rate withholds enough**: the ledger's test is that the rate, over `rate`, is at least
the plan's highest percent (`most_withheld_percent_spec`). When it is, every withdrawal from the plan
withholds, rounded down, at least what the two countries together require of it. -/
theorem withholds_enough_spec (plan : books.withholding.PlanKind) (withhold : U64) :
    books.withholding.withholds_enough plan withhold ⦃ ok =>
      ∃ p : ℕ, (∀ amount, planMinimum plan amount ≤ Law.percentOf p amount) ∧
        planMinimum plan 20_000_00 = Law.percentOf p 20_000_00 ∧
        (ok = true ↔ p * rate ≤ withhold.val * 100) ∧
        (ok = true → ∀ amount, planMinimum plan amount ≤ amount * withhold.val / rate) ⦄ := by
  unfold books.withholding.withholds_enough
  simp only [lift, bind_ok]
  step as ⟨w100, w100_eq⟩
  step with most_withheld_percent_spec plan as ⟨p, bound, exact, small⟩
  step as ⟨pr, pr_eq⟩
  · simp [rate_val']; unfold rate; scalar_tac
  have iff : decide (w100 ≥ pr) = true ↔ p.val * rate ≤ withhold.val * 100 := by
    rw [decide_eq_true_iff, ge_iff_le, UScalar.le_equiv, pr_eq, w100_eq, rate_val']
    simp
  refine ⟨p.val, bound, exact, iff, fun ok amount => ?_⟩
  have le : p.val * rate ≤ withhold.val * 100 := iff.mp ok
  refine le_trans (bound amount) ?_
  unfold Law.percentOf
  have pos : 0 < rate := by unfold rate; decide
  rw [← Nat.mul_div_mul_right (amount * p.val) 100 pos,
    show amount * withhold.val / rate = amount * withhold.val * 100 / (100 * rate) by
      rw [Nat.mul_comm 100 rate]; exact (Nat.mul_div_mul_right _ _ (by decide)).symm]
  apply Nat.div_le_div_right
  calc amount * p.val * rate = amount * (p.val * rate) := by rw [Nat.mul_assoc]
    _ ≤ amount * (withhold.val * 100) := Nat.mul_le_mul_left _ le
    _ = amount * withhold.val * 100 := by rw [Nat.mul_assoc]

/-- **The country a plan's withholding goes toward**: the one country that requires anything withheld
from it, the US (`books.paying.US`) from an IRA, a 401(k), a 403(b) or a governmental 457(b) plan and
Canada (`books.paying.CANADA`) from an RRSP; the other requires nothing of any withdrawal from it. -/
theorem withheld_toward_spec (plan : books.withholding.PlanKind) :
    books.withholding.withheld_toward plan ⦃ c =>
      (c = books.paying.US → ∀ amount,
        Law.Canada.minimumWithheld (planResidence plan) (planWrapper plan) amount = 0) ∧
      (c = books.paying.CANADA → ∀ amount, Law.US.minimumWithheld (planWrapper plan) amount = 0) ∧
      (c = books.paying.US ∨ c = books.paying.CANADA) ⦄ := by
  unfold books.withholding.withheld_toward
  cases plan <;> simp [planWrapper, planResidence, Law.US.minimumWithheld, Law.Canada.minimumWithheld,
    books.paying.US, books.paying.CANADA]

end Merrillfront.Simulator.Ledger
