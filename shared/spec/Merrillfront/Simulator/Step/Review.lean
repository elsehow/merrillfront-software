module

public import Merrillfront.Simulator.Step.Rebalance
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Reviewing a proposed rebalance

A solver proposes a basket. Run the actual orders on the opening household.
Measure each exposure on the resulting books, including the cost of the
orders. An interval can express a cash reserve, an allocation band, or the
permitted deviation of one issuer from its benchmark. The caller supplies
the measurements and the mandate independently of the proposal.
-/

@[expose] public section

namespace Merrillfront

structure AllocationBand (State : Type) where
  measure : State → ℤ
  lower : ℤ
  upper : ℤ

def AllocationBand.accepts {State : Type} (s : State) (b : AllocationBand State) : Bool :=
  decide (b.lower ≤ b.measure s ∧ b.measure s ≤ b.upper)

namespace Household

variable {J P A S W Status Item Carry : Type} {Rates : J → Type}
  [DecidableEq P] [DecidableEq A] [DecidableEq S] [Fintype A] [DecidableEq J]
  [FinEnum J] {year : TaxYear}
  (h : Household J P A S W Status Item Carry)
  (law : Laws J P W Status Rates year)
  (identical : J → S → S → Bool) (month : Month) (quote : Date → S → ℕ)
  (policy : Permissions A S) (basket : Rebalance A S) (exchange : Date → J → ℕ → ℕ)
  (bands : List (AllocationBand (Household J P A S W Status Item Carry)))

def review := do
  let result ← h.rebalance law identical month quote policy basket exchange
  if bands.all (AllocationBand.accepts result.1) then some result else none

/-- Acceptance requires both the original ledger history and every limit
on the resulting household. A solver's reported balances play no role. -/
theorem review_iff (after : Household J P A S W Status Item Carry)
    (ops : List (Books.Op J P A S)) :
    h.review law identical month quote policy basket exchange bands = some (after, ops) ↔
      h.rebalance law identical month quote policy basket exchange = some (after, ops) ∧
      ∀ b ∈ bands, b.lower ≤ b.measure after ∧ b.measure after ≤ b.upper := by
  cases run : h.rebalance law identical month quote policy basket exchange with
  | none => simp [review, run]
  | some result =>
    obtain ⟨next, history⟩ := result
    simp [review, run, AllocationBand.accepts]
    aesop

end Household

/-- Signed changes in one currency, at one valuation date. Tax includes
the current bill and the change in discounted future liabilities net of
usable loss balances. A negative change is a benefit. -/
structure EconomicCost where
  taxAndDeferral : ℤ
  fees : ℤ
  companyRisk : ℤ
  allocationRisk : ℤ
  positions : ℤ
  idleCash : ℤ

def EconomicCost.total (c : EconomicCost) : ℤ :=
  c.taxAndDeferral + c.fees + c.companyRisk + c.allocationRisk + c.positions + c.idleCash

/-- The extra cost of a trade depends on the surrounding basket.
Successive differences telescope even across tax brackets. -/
def marginalCost (before after : EconomicCost) : ℤ := after.total - before.total

theorem marginalCost_add (a b c : EconomicCost) :
    marginalCost a b + marginalCost b c = marginalCost a c := by
  unfold marginalCost
  omega

/-- A search certificate transfers to executable orders only with both
a bound on the model's overstatement for every feasible alternative
and an assessment of the actual proposal. All errors are in the same
money units. This makes no assumption that a solver proves itself. -/
theorem cost_bound {Basket : Type} (allowed : Basket → Prop)
    (model actual : Basket → EconomicCost) (proposal : Basket)
    (lower gap rounding overstatement : ℤ)
    (feasible : allowed proposal)
    (bound : ∀ b, allowed b → lower ≤ (model b).total)
    (search : (model proposal).total ≤ lower + gap)
    (checked : (actual proposal).total ≤ (model proposal).total + rounding)
    (coverage : ∀ b, allowed b → (model b).total ≤ (actual b).total + overstatement) :
    allowed proposal ∧ ∀ b, allowed b →
      (actual proposal).total ≤ (actual b).total + gap + rounding + overstatement := by
  refine ⟨feasible, ?_⟩
  intro b ok
  have := bound b ok
  have := coverage b ok
  omega

/-- A relaxation gives a lower bound for all allowed baskets if each has a
feasible representation whose objective is no greater than its model cost.
The representation covers the full set of alternatives, even when the search
for an integer incumbent considers only a subset. -/
theorem relaxation_lower_bound {Basket Relaxed : Type}
    (allowed : Basket → Prop) (admissible : Relaxed → Prop)
    (toRelaxed : Basket → Relaxed) (model : Basket → ℚ) (objective : Relaxed → ℚ)
    (lower : ℚ)
    (bound : ∀ r, admissible r → lower ≤ objective r)
    (covers : ∀ b, allowed b → admissible (toRelaxed b) ∧ objective (toRelaxed b) ≤ model b) :
    ∀ b, allowed b → lower ≤ model b := by
  intro b ok
  obtain ⟨admissibleImage, objectiveBound⟩ := covers b ok
  exact (bound (toRelaxed b) admissibleImage).trans objectiveBound

/-- Compare the executable rounded proposal with every allowed alternative.
Use the restricted integer incumbent's evaluated objective for the search gap
and a lower bound over the full model. Check the rounded proposal separately
for feasibility and its executable cost. The rounding allowance bounds the
change from the incumbent's objective to this checked cost. -/
theorem rounded_cost_bound {Basket : Type} (allowed : Basket → Prop)
    (model actual : Basket → ℚ) (proposal : Basket)
    (lower incumbentCost gap rounding overstatement : ℚ)
    (feasible : allowed proposal)
    (bound : ∀ b, allowed b → lower ≤ model b)
    (search : incumbentCost ≤ lower + gap)
    (checked : actual proposal ≤ incumbentCost + rounding)
    (coverage : ∀ b, allowed b → model b ≤ actual b + overstatement) :
    allowed proposal ∧ ∀ b, allowed b →
      actual proposal ≤ actual b + gap + rounding + overstatement := by
  refine ⟨feasible, ?_⟩
  intro b ok
  calc
    actual proposal ≤ incumbentCost + rounding := checked
    _ ≤ lower + gap + rounding := add_le_add_left search rounding
    _ ≤ model b + gap + rounding := add_le_add_left (add_le_add_left (bound b ok) gap) rounding
    _ ≤ actual b + overstatement + gap + rounding :=
      add_le_add_left (add_le_add_left (coverage b ok) gap) rounding
    _ = actual b + gap + rounding + overstatement := by ac_rfl

/-- Rank money only among baskets that pass the applicable protected-spending
checks, included in `allowed`. Declare all costs in the same currency at the
same valuation date. The allowances are upper bounds on the error in the
proposal's cost difference against every allowed alternative. Modeling covers
the change from the economic comparison to the sampled comparison. Sampling
covers the change from the sampled comparison to the declared lifetime comparison. -/
theorem lifetime_cost_bound {Basket : Type} (allowed : Basket → Prop)
    (economic sampled lifetime : Basket → ℚ) (proposal : Basket)
    (gap modelingError samplingError : ℚ)
    (feasible : allowed proposal)
    (search : ∀ b, allowed b → economic proposal - economic b ≤ gap)
    (modeling : ∀ b, allowed b →
      sampled proposal - sampled b ≤ economic proposal - economic b + modelingError)
    (sampling : ∀ b, allowed b →
      lifetime proposal - lifetime b ≤ sampled proposal - sampled b + samplingError) :
    allowed proposal ∧ ∀ b, allowed b →
      lifetime proposal ≤ lifetime b + gap + modelingError + samplingError := by
  refine ⟨feasible, ?_⟩
  intro b ok
  have difference : lifetime proposal - lifetime b ≤ gap + modelingError + samplingError :=
    calc
      lifetime proposal - lifetime b ≤ sampled proposal - sampled b + samplingError := sampling b ok
      _ ≤ economic proposal - economic b + modelingError + samplingError :=
        add_le_add_left (modeling b ok) samplingError
      _ ≤ gap + modelingError + samplingError :=
        add_le_add_left (add_le_add_left (search b ok) modelingError) samplingError
  simpa only [add_assoc, add_comm, add_left_comm] using sub_le_iff_le_add.mp difference

open scoped BigOperators in
/-- A uniform error on paired cost differences also bounds their mean over
the same nonempty finite set of path indices. Each difference compares two
baskets on one path. A bound on the mean over this sample is deterministic. -/
theorem paired_path_average_le {Path : Type} (paths : Finset Path)
    (nonempty : paths.Nonempty) (referenceDifference sampledDifference : Path → ℚ) (error : ℚ)
    (pathwise : ∀ p ∈ paths, referenceDifference p ≤ sampledDifference p + error) :
    (∑ p ∈ paths, referenceDifference p) / (paths.card : ℚ) ≤
      (∑ p ∈ paths, sampledDifference p) / (paths.card : ℚ) + error := by
  have positive : (0 : ℚ) < paths.card := Nat.cast_pos.mpr (Finset.card_pos.mpr nonempty)
  apply (div_le_iff₀ positive).mpr
  calc
    (∑ p ∈ paths, referenceDifference p) ≤ ∑ p ∈ paths, (sampledDifference p + error) :=
      Finset.sum_le_sum pathwise
    _ = ((∑ p ∈ paths, sampledDifference p) / (paths.card : ℚ) + error) * paths.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_mul,
        div_mul_cancel₀ _ (ne_of_gt positive), mul_comm error]

end Merrillfront
