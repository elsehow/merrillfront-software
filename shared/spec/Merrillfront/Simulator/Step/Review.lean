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

/-- A bound for the search objective applies to the emitted basket only
after charging every approximation and rounding error. Costs may be
negative. The lower bound is an assumption, not a proof of solver code. -/
theorem cost_bound {Basket : Type} (allowed : Basket → Prop)
    (cost : Basket → ℤ) (proposal : Basket) (lower estimate error budget : ℤ)
    (bound : ∀ b, allowed b → lower ≤ cost b)
    (checked : cost proposal ≤ estimate + error)
    (gap : estimate - lower + error ≤ budget) :
    ∀ b, allowed b → cost proposal ≤ cost b + budget := by
  intro b ok
  have := bound b ok
  omega

end Merrillfront
