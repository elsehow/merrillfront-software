module

public import Merrillfront.Simulator.Step.Rebalance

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
  (policy : Permissions A S) (basket : Rebalance A S)
  (bands : List (AllocationBand (Household J P A S W Status Item Carry)))

def review := do
  let result ← h.rebalance law identical month quote policy basket
  if bands.all (AllocationBand.accepts result.1) then some result else none

/-- Acceptance requires both the original ledger history and every limit
on the resulting household. A solver's reported balances play no role. -/
theorem review_iff (after : Household J P A S W Status Item Carry)
    (ops : List (Books.Op J P A S)) :
    h.review law identical month quote policy basket bands = some (after, ops) ↔
      h.rebalance law identical month quote policy basket = some (after, ops) ∧
      ∀ b ∈ bands, b.lower ≤ b.measure after ∧ b.measure after ≤ b.upper := by
  cases run : h.rebalance law identical month quote policy basket with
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

end Merrillfront
