module

public import Merrillfront.Law.Engine.Proof.Treaty

/-!
# Credit weights for ordinary portfolio sales

The payment on a gain may be known or estimated. Conversion of an estimate
happens after apportioning the pool. Once losses are allowable, the split of
capital and residual losses needs no exchange rate.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

theorem reported_gain_source (abroad : Bool) (gain paid pool weight total : U128)
    (quote : Option taxes.currency.Quote) (small : paid.val ≤ big) :
    taxes.returns.sales.gain_source abroad gain (some paid) pool weight total quote
      ⦃ r => source r = StockSales.gainSource abroad gain.val paid.val ⦄ :=
  by
    cases abroad
    · simp [taxes.returns.sales.gain_source, source, StockSales.gainSource]
    · simpa [taxes.returns.sales.gain_source, StockSales.gainSource] using stock_gain_spec true gain paid small

theorem estimated_gain_source (abroad : Bool) (gain pool weight total : U128)
    (quote : Option taxes.currency.Quote) (payment : ℕ)
    (fits : pool.val * min weight.val total.val ≤ U128.max)
    (convert : ∀ a : U128, a.val = share pool.val weight.val total.val →
      taxes.returns.credit_amount a quote ⦃ r => r.val = payment ⦄)
    (small : payment ≤ big) :
    taxes.returns.sales.gain_source abroad gain none pool weight total quote
      ⦃ r => source r = StockSales.gainSource abroad gain.val payment ⦄ := by
  cases abroad
  · simp [taxes.returns.sales.gain_source, source, StockSales.gainSource]
  unfold taxes.returns.sales.gain_source
  simp
  step as ⟨a, ha⟩
  step with convert a ha as ⟨p, hp⟩
  rw [← hp]
  exact stock_gain_spec true gain p (hp ▸ small)

/-- Common-unit projections use the allocated cents directly. -/
theorem projection_gain_source (abroad : Bool) (gain pool weight total : U128)
    (small : pool.val ≤ big) (bounded : total.val ≤ big) :
    taxes.returns.sales.gain_source abroad gain none pool weight total none ⦃ r =>
      source r = StockSales.gainSource abroad gain.val (share pool.val weight.val total.val) ⦄ := by
  apply estimated_gain_source
  · exact (Nat.mul_le_mul small ((Nat.min_le_right _ _).trans bounded)).trans
      (by simp [big, U128.max_eq])
  · intro a ha
    simpa using ha
  · exact (share_le _ _ _).trans small

theorem capital_weights_spec (a b f d : U128) (bound : a.val + b.val ≤ big) :
    taxes.returns.sales.capital_weights a b f d ⦃ r =>
      (r.1.val, r.2.1.val, r.2.2.1.val, r.2.2.2.val) =
        StockSales.capitalWeights a.val b.val f.val d.val ⦄ := by
  unfold taxes.returns.sales.capital_weights
  step as ⟨same, hs⟩
  step as ⟨ordinary, ho⟩
  step as ⟨pos, hpos⟩
  · simp only [big] at bound; scalar_tac
  step as ⟨total, ht⟩
  · simp only [big] at bound; scalar_tac
  step as ⟨cut, hc⟩
  unfold StockSales.reduction at hc
  step as ⟨admit, ha⟩
  · omega
  step as ⟨part, hp⟩
  · have le : admit.val * min ordinary.val pos.val ≤ big * big :=
      Nat.mul_le_mul (by omega) (by omega)
    exact le.trans (by simp [big, U128.max_eq])
  have := share_le admit.val ordinary.val pos.val
  step as ⟨rest, hr⟩
  step as ⟨loss, hf⟩
  step as ⟨domestic, hd⟩
  have eq : ordinary.val = a.val - f.val := by omega
  have ef : loss.val = f.val - a.val := by omega
  simp only [StockSales.capitalWeights, StockSales.reduction, StockSales.split,
    hr, hp, ef, hd, ha, hc, hpos, ht, eq]

end Merrillfront.Law.RustTaxes
