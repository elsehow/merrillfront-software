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

structure SaleSummary where
  canadianGain : ℕ
  treatyGain : ℕ
  domesticGain : ℕ
  foreignLoss : ℕ
  domesticLoss : ℕ
  estimated : ℕ

/-- Read the gain and loss categories emitted by the annual preparation,
including carried losses and the count of estimated source decisions. -/
def saleSummary (r : taxes.returns.sales.Sources) : SaleSummary :=
  ⟨r.canadian_gain.val, r.treaty_gain.val, r.domestic_gain.val,
    r.foreign_loss.val, r.domestic_loss.val, r.estimated.val⟩

def disposition (s : taxes.returns.sales.Sale) : StockSales.Disposition where
  us := s.us.val
  canada := s.canada.val
  paidUS := s.paid_us.map (·.val)
  taxableAbroad := s.loss_rule.taxable_abroad
  highestRate := s.loss_rule.highest_rate_ppm.val

def classified (row : taxes.returns.sales.Sources) (weight : U128) : StockSales.Classification where
  canadianGain := row.canadian_gain.val
  treatyGain := row.treaty_gain.val
  domesticGain := row.domestic_gain.val
  foreignLoss := row.foreign_loss.val
  domesticLoss := row.domestic_loss.val
  canadianWeight := weight.val
  estimated := row.estimated.val

/-- A residual disposition carries no reported payment and uses the
ordinary British Columbia projection's assumed loss rule. -/
theorem residual_disposition_spec (us ca : I128) :
    taxes.returns.sales.Sale.projection us ca ⦃ r =>
      disposition r = ⟨us.val, ca.val, none, true, 267500⟩ ⦄ := by
  simp [taxes.returns.sales.Sale.projection, disposition]

/-- Remove the original annual aggregate from the passive basket that
held it before the sales preparation adds disposition-level gains. -/
theorem without_aggregate_spec (passive : taxes.PerSource U128) (atSource : taxes.Source)
    (gain : U128) (present : gain.val ≤ amounts passive (source atSource)) :
    taxes.returns.sales.without_aggregate passive atSource gain ⦃ r =>
      ∀ s, amounts r s = amounts passive s - (if s = source atSource then gain.val else 0) ⦄ := by
  unfold taxes.returns.sales.without_aggregate
  cases atSource <;> simp only [source, amounts, perSource] at present
  all_goals
    step as ⟨remaining, hr⟩
    intro s
    cases s <;> simp [amounts, perSource, source, hr]

private theorem allocation_source (abroad : Bool) (gain pool weight positive : U128)
    (paid : Option U128) (quote : Option taxes.currency.Quote) (convert : ℕ → ℕ)
    (poolSmall : pool.val ≤ big) (positiveSmall : positive.val ≤ big)
    (observed : ∀ a ∈ paid, a.val ≤ big)
    (translation : ∀ a : U128, a.val ≤ pool.val →
      taxes.returns.credit_amount a quote ⦃ r => r.val = convert a.val ⦄)
    (converted : ∀ n ≤ pool.val, convert n ≤ big) :
    taxes.returns.sales.gain_source abroad gain paid pool weight positive quote ⦃ r =>
      source r = StockSales.gainSource abroad gain.val
        ((paid.map (·.val)).getD (convert (share pool.val weight.val positive.val))) ⦄ := by
  cases paid with
  | some a => exact reported_gain_source abroad gain a pool weight positive quote (observed a (by simp))
  | none =>
    apply estimated_gain_source
    · exact (Nat.mul_le_mul poolSmall ((Nat.min_le_right _ _).trans positiveSmall)).trans
        (by simp [big, U128.max_eq])
    · intro a ha
      simpa only [ha, Option.map_none, Option.getD_none] using translation a (ha ▸ share_le _ _ _)
    · exact converted _ (share_le _ _ _)

private theorem sale_magnitude (gain : I128) (nonpos : gain.val ≤ 0) :
    (if gain = 0#i128 then .ok 0#u128 else do
      let a ← gain + 1#i128
      let b ← -. a
      let u ← lift (IScalar.hcast .U128 b)
      u + 1#u128) ⦃ r => r.val = (-gain.val).toNat ⦄ := by
  split
  · rename_i h
    simp [h]
  · have neg : gain.val < 0 := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with IScalar.hcast_inBounds_spec .U128 b (by scalar_tac) as ⟨u, hu⟩
    step as ⟨r, hr⟩
    omega

private theorem count_estimate (abroad : Bool) (paid : Option U128)
    (row : taxes.returns.sales.Sources)
    (fits : row.estimated.val + (if abroad && paid.isNone then 1 else 0) ≤ Usize.max) :
    (if abroad then
      if paid.isNone then do
        let n ← row.estimated + 1#usize
        .ok { row with estimated := n }
      else .ok row
    else .ok row) ⦃ r => ∃ n, r = { row with estimated := n } ∧
      n.val = row.estimated.val + (if abroad && paid.isNone then 1 else 0) ⦄ := by
  cases abroad <;> cases paid <;> simp only [Bool.false_and, Bool.true_and,
    Option.isNone_none, Option.isNone_some, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero, WP.spec_ok] at fits ⊢
  · exact ⟨row.estimated, by cases row; rfl, rfl⟩
  · exact ⟨row.estimated, by cases row; rfl, rfl⟩
  · step as ⟨n, hn⟩
    exact ⟨n, rfl, hn⟩
  · exact ⟨row.estimated, by cases row; rfl, rfl⟩

/-- One iteration of the classification used by both annual projections.
The bounds cover accumulation and the selected payment translation. -/
theorem classify_sale_spec (sale : taxes.returns.sales.Sale) (abroad : Bool)
    (pool positive : U128) (quote : Option taxes.currency.Quote) (convert : ℕ → ℕ)
    (row : taxes.returns.sales.Sources) (weight : U128)
    (amounts : (classified row weight).usTotal + sale.us.val.natAbs ≤ U128.max)
    (estimate : row.estimated.val + (if abroad && sale.paid_us.isNone then 1 else 0) ≤ Usize.max)
    (weightFits : weight.val + sale.canada.val.toNat ≤ U128.max)
    (poolSmall : pool.val ≤ big) (positiveSmall : positive.val ≤ big)
    (observed : ∀ a ∈ sale.paid_us, a.val ≤ big)
    (translation : ∀ a : U128, a.val ≤ pool.val →
      taxes.returns.credit_amount a quote ⦃ r => r.val = convert a.val ⦄)
    (converted : ∀ n ≤ pool.val, convert n ≤ big) :
    taxes.returns.sales.classify_sale sale abroad pool positive quote row weight ⦃ r =>
      classified r.1 r.2 = (classified row weight).add
        (StockSales.classify abroad pool.val positive.val convert (disposition sale)) ⦄ := by
  unfold taxes.returns.sales.classify_sale
  simp only [classified, StockSales.Classification.usTotal] at amounts
  step as ⟨w, hw⟩
  split
  · have nonpos : sale.us.val ≤ 0 := by scalar_tac
    step with sale_magnitude sale.us nonpos as ⟨lost, hlost⟩
    have lostAbs : lost.val = sale.us.val.natAbs := by omega
    step with stock_loss_spec abroad sale.loss_rule.taxable_abroad sale.loss_rule.highest_rate_ppm as ⟨foreign, hf⟩
    split
    · rename_i h
      have small : row.foreign_loss.val + lost.val ≤ U128.max := by omega
      step as ⟨f, hsum⟩
      step as ⟨c, hc⟩
      simp [classified, StockSales.Classification.add, StockSales.classify, disposition, nonpos,
        ← hf, h, hsum, hc, hw, hlost]
    · rename_i h
      have small : row.domestic_loss.val + lost.val ≤ U128.max := by omega
      step as ⟨f, hsum⟩
      step as ⟨c, hc⟩
      simp [classified, StockSales.Classification.add, StockSales.classify, disposition, nonpos,
        ← hf, h, hsum, hc, hw, hlost]
  · have pos : 0 < sale.us.val := by scalar_tac
    step with to_nat_spec sale.us as ⟨gain, hg⟩
    have gainAbs : gain.val = sale.us.val.natAbs := by omega
    refine WP.spec_bind (count_estimate abroad sale.paid_us row estimate) ?_
    rintro adjusted ⟨n, rfl, hn⟩
    step with allocation_source abroad gain pool w positive sale.paid_us quote convert poolSmall positiveSmall
      observed translation converted as ⟨src, hsrc⟩
    have optionIsNone : (sale.paid_us.map (·.val)).isNone = sale.paid_us.isNone := by
      cases sale.paid_us <;> rfl
    have sourceEq : StockSales.gainSource abroad sale.us.val.toNat
        ((sale.paid_us.map (·.val)).getD (convert (share pool.val sale.canada.val.toNat positive.val))) = source src := by
      simpa only [hg, hw] using hsrc.symm
    cases src
    · have small : row.domestic_gain.val + gain.val ≤ U128.max := by omega
      step as ⟨c, hc⟩
      simp [classified, StockSales.Classification.add, StockSales.classify, disposition, not_le.mpr pos,
        sourceEq, source, optionIsNone, hc, hg, hn]
    · have small : row.canadian_gain.val + gain.val ≤ U128.max := by omega
      step as ⟨c, hc⟩
      step as ⟨w', hw'⟩
      simp [classified, StockSales.Classification.add, StockSales.classify, disposition, not_le.mpr pos,
        sourceEq, source, optionIsNone, hc, hg, hw', hw, hn]
    · have small : row.treaty_gain.val + gain.val ≤ U128.max := by omega
      step as ⟨c, hc⟩
      simp [classified, StockSales.Classification.add, StockSales.classify, disposition, not_le.mpr pos,
        sourceEq, source, optionIsNone, hc, hg, hn]

private theorem sum_prefix {α : Type} (xs : List α) (f : α → ℕ) (i : ℕ) :
    ((xs.take i).map f).sum ≤ (xs.map f).sum := by
  exact ((List.take_sublist i xs).map f).sum_le_sum (fun _ _ => Nat.zero_le _)

private theorem signed_sum_bound (xs : List ℤ) : xs.sum.natAbs ≤ (xs.map Int.natAbs).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.sum_cons, List.map_cons] using (Int.natAbs_add_le x xs.sum).trans
      (Nat.add_le_add_left ih x.natAbs)

/-- Sum the linked dispositions in each book to determine how much of the
annual gain still needs a residual row. Absolute amounts bound every
prefix, including lists with large gains and losses that cancel. -/
theorem linked_gain_totals_spec (sales : alloc.vec.Vec taxes.returns.sales.Sale)
    (usFit : (sales.val.map (·.us.val.natAbs)).sum ≤ big)
    (caFit : (sales.val.map (·.canada.val.natAbs)).sum ≤ big) :
    taxes.returns.sales.prepare_loop0_loop0 sales 0#i128 0#i128 0#usize ⦃ r =>
      r.1.val = (sales.val.map (·.us.val)).sum ∧ r.2.val = (sales.val.map (·.canada.val)).sum ⦄ := by
  unfold taxes.returns.sales.prepare_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, i) => sales.length - i.val)
    (inv := fun (us, ca, i) => i.val ≤ sales.length ∧
      us.val = ((sales.val.take i.val).map (·.us.val)).sum ∧ ca.val = ((sales.val.take i.val).map (·.canada.val)).sum)
  · rintro ⟨us, ca, i⟩ ⟨le, hu, hc⟩
    simp only
    unfold taxes.returns.sales.prepare_loop0_loop0.body
    dsimp only
    split
    · have lt : i.val < sales.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec sales i lt as ⟨s, hs⟩
      have hTake : sales.val.take (i.val + 1) = sales.val.take i.val ++ [s] := by
        rw [List.take_succ_eq_append_getElem lt, ← hs]
      have huNext : ((sales.val.take (i.val + 1)).map (·.us.val)).sum = us.val + s.us.val := by
        simp only [hTake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← hu]
      have hcNext : ((sales.val.take (i.val + 1)).map (·.canada.val)).sum = ca.val + s.canada.val := by
        simp only [hTake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← hc]
      have usSmall := (signed_sum_bound ((sales.val.take (i.val + 1)).map (·.us.val))).trans
        (by simpa only [List.map_map, Function.comp_def] using (sum_prefix sales.val (·.us.val.natAbs) _).trans usFit)
      have caSmall := (signed_sum_bound ((sales.val.take (i.val + 1)).map (·.canada.val))).trans
        (by simpa only [List.map_map, Function.comp_def] using (sum_prefix sales.val (·.canada.val.natAbs) _).trans caFit)
      rw [huNext] at usSmall
      rw [hcNext] at caSmall
      have usLower : I128.min ≤ us.val + s.us.val := by simp [big, I128.min_eq] at *; omega
      have usHigher : us.val + s.us.val ≤ I128.max := by simp [big, I128.max_eq] at *; omega
      have caLower : I128.min ≤ ca.val + s.canada.val := by simp [big, I128.min_eq] at *; omega
      have caHigher : ca.val + s.canada.val ≤ I128.max := by simp [big, I128.max_eq] at *; omega
      step with I128.add_spec usLower usHigher as ⟨u, hU⟩
      step with I128.add_spec caLower caHigher as ⟨c, hC⟩
      step as ⟨j, hj⟩
      exact ⟨by omega, by rw [hj, huNext, hU], by rw [hj, hcNext, hC], by omega⟩
    · have done : i.val = sales.length := by scalar_tac
      simpa [done] using And.intro hu hc
  · simp

private theorem positive_sales_spec (sales : alloc.vec.Vec taxes.returns.sales.Sale)
    (fits : (sales.val.map (·.canada.val.toNat)).sum ≤ U128.max) :
    taxes.returns.sales.classify_loop0 sales 0#u128 0#usize ⦃ r =>
      r.val = (sales.val.map (·.canada.val.toNat)).sum ⦄ := by
  unfold taxes.returns.sales.classify_loop0
  apply loop.spec_decr_nat (measure := fun (_, i) => sales.length - i.val)
    (inv := fun (sum, i) => i.val ≤ sales.length ∧
      sum.val = ((sales.val.take i.val).map (·.canada.val.toNat)).sum)
  · rintro ⟨sum, i⟩ ⟨le, previous⟩
    simp only
    unfold taxes.returns.sales.classify_loop0.body
    dsimp only
    split
    · have lt : i.val < sales.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec sales i lt as ⟨s, hs⟩
      have hTake : sales.val.take (i.val + 1) = sales.val.take i.val ++ [s] := by
        rw [List.take_succ_eq_append_getElem lt, ← hs]
      step as ⟨w, hw⟩
      have allowed := (sum_prefix sales.val (·.canada.val.toNat) (i.val + 1)).trans fits
      simp only [hTake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        ← previous, ← hw] at allowed
      step with U128.add_spec allowed as ⟨next, hn⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, ?_, by omega⟩
      simp only [hn, hj, hTake, previous, hw, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    · have done : i.val = sales.length := by scalar_tac
      simpa [done] using previous
  · simp

private theorem classify_loop_spec (sales : alloc.vec.Vec taxes.returns.sales.Sale)
    (abroad : Bool) (pool positive : U128) (quote : Option taxes.currency.Quote) (convert : ℕ → ℕ)
    (fitsUS : (sales.val.map (·.us.val.natAbs)).sum ≤ U128.max)
    (fitsCA : (sales.val.map (·.canada.val.toNat)).sum ≤ U128.max)
    (poolSmall : pool.val ≤ big) (positiveSmall : positive.val ≤ big)
    (observed : ∀ s ∈ sales.val, ∀ a ∈ s.paid_us, a.val ≤ big)
    (translation : ∀ a : U128, a.val ≤ pool.val →
      taxes.returns.credit_amount a quote ⦃ r => r.val = convert a.val ⦄)
    (converted : ∀ n ≤ pool.val, convert n ≤ big) :
    taxes.returns.sales.classify_loop1 sales abroad pool quote positive
      ⟨0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#usize⟩ 0#u128 0#usize ⦃ r =>
      classified r.1 r.2 = StockSales.classifyAll abroad pool.val positive.val convert (sales.val.map disposition) ⦄ := by
  let classify := StockSales.classifyAll abroad pool.val positive.val convert
  unfold taxes.returns.sales.classify_loop1
  apply loop.spec_decr_nat (measure := fun (_, _, i) => sales.length - i.val)
    (inv := fun (row, weight, i) => i.val ≤ sales.length ∧
      classified row weight = classify ((sales.val.take i.val).map disposition))
  · rintro ⟨row, weight, i⟩ ⟨le, previous⟩
    simp only
    unfold taxes.returns.sales.classify_loop1.body
    dsimp only
    split
    · have lt : i.val < sales.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec sales i lt as ⟨s, hs⟩
      have hTake : sales.val.take (i.val + 1) = sales.val.take i.val ++ [s] := by
        rw [List.take_succ_eq_append_getElem lt, ← hs]
      have known := observed s (by rw [hs]; exact List.getElem_mem _)
      have prior := StockSales.classifyAll_bounds abroad pool.val positive.val convert
        ((sales.val.take i.val).map disposition) {}
      change (classify _).usTotal = _ ∧ (classify _).canadianWeight ≤ _ ∧ (classify _).estimated ≤ _ at prior
      rw [← previous] at prior
      have zero : ({} : StockSales.Classification).usTotal = 0 := rfl
      simp only [zero, List.map_map, Function.comp_def, disposition, List.length_map,
        List.length_take, Nat.min_eq_left le, Nat.zero_add] at prior
      have withinUS := (sum_prefix sales.val (·.us.val.natAbs) (i.val + 1)).trans fitsUS
      have withinCA := (sum_prefix sales.val (·.canada.val.toNat) (i.val + 1)).trans fitsCA
      simp only [hTake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at withinUS withinCA
      have amounts : (classified row weight).usTotal + s.us.val.natAbs ≤ U128.max := by omega
      have weightBound : weight.val + s.canada.val.toNat ≤ U128.max := by
        change (classified row weight).canadianWeight + s.canada.val.toNat ≤ _
        omega
      have estimateBound : row.estimated.val + (if abroad && s.paid_us.isNone then 1 else 0) ≤ Usize.max := by
        have size : sales.length ≤ Usize.max := by have := sales.property; scalar_tac
        change (classified row weight).estimated + _ ≤ _
        split <;> omega
      step with classify_sale_spec s abroad pool positive quote convert row weight amounts estimateBound weightBound
        poolSmall positiveSmall known translation converted as ⟨next, w, hnext⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hj, hTake, List.map_append, List.map_singleton, hnext, previous]
      simp [classify, StockSales.classifyAll]
    · have done : i.val = sales.length := by scalar_tac
      simpa [done, classify] using previous
  · simp [classify, StockSales.classifyAll, classified]

/-- Compute the classification and the positive Canadian denominator for
all linked sales and the optional annual residual, in the order used by
the annual preparation stage. -/
theorem classify_sales_spec (sales : alloc.vec.Vec taxes.returns.sales.Sale)
    (residual : Option taxes.returns.sales.Sale) (abroad : Bool) (pool : U128)
    (quote : Option taxes.currency.Quote) (convert : ℕ → ℕ)
    (fitsUS : ((sales.val ++ residual.toList).map (·.us.val.natAbs)).sum ≤ U128.max)
    (fitsCA : ((sales.val ++ residual.toList).map (·.canada.val.toNat)).sum ≤ big)
    (count : (sales.val ++ residual.toList).length ≤ Usize.max)
    (poolSmall : pool.val ≤ big)
    (observed : ∀ s ∈ sales.val ++ residual.toList, ∀ a ∈ s.paid_us, a.val ≤ big)
    (translation : ∀ a : U128, a.val ≤ pool.val →
      taxes.returns.credit_amount a quote ⦃ r => r.val = convert a.val ⦄)
    (converted : ∀ n ≤ pool.val, convert n ≤ big) :
    taxes.returns.sales.classify sales residual abroad pool quote ⦃ r =>
      let all := sales.val ++ residual.toList
      r.2.2.val = (all.map (·.canada.val.toNat)).sum ∧
      classified r.1 r.2.1 = StockSales.classifyAll abroad pool.val r.2.2.val convert (all.map disposition) ⦄ := by
  have fitsBig : big ≤ U128.max := by simp [big, U128.max_eq]
  have actuUS : (sales.val.map (·.us.val.natAbs)).sum ≤ U128.max := by
    simp only [List.map_append, List.sum_append] at fitsUS
    omega
  have actuCA : (sales.val.map (·.canada.val.toNat)).sum ≤ U128.max := by
    simp only [List.map_append, List.sum_append] at fitsCA
    omega
  have known : ∀ s ∈ sales.val, ∀ a ∈ s.paid_us, a.val ≤ big := fun s mem =>
    observed s (List.mem_append_left _ mem)
  unfold taxes.returns.sales.classify
  step with positive_sales_spec sales actuCA as ⟨positive, hpos⟩
  cases residual with
  | none =>
    have small : positive.val ≤ big := by simpa [hpos] using fitsCA
    step with classify_loop_spec sales abroad pool positive quote convert actuUS actuCA poolSmall small known
      translation converted as ⟨row, weight, hrow⟩
    simpa [hpos] using hrow
  | some sale =>
    simp only [Option.toList_some, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at fitsUS fitsCA
    step as ⟨extra, hextra⟩
    have noOverflow : positive.val + extra.val ≤ U128.max := by omega
    step with U128.add_spec noOverflow as ⟨total, htotal⟩
    have ht : total.val = positive.val + sale.canada.val.toNat := by rw [htotal, hextra]
    have small : total.val ≤ big := by omega
    step with classify_loop_spec sales abroad pool total quote convert actuUS actuCA poolSmall small known
      translation converted as ⟨row, weight, hrow⟩
    obtain ⟨usBound, caBound, estimateBound⟩ :=
      StockSales.classifyAll_bounds abroad pool.val total.val convert (sales.val.map disposition) {}
    rw [← hrow] at usBound caBound estimateBound
    simp only [List.map_map, List.length_map, Function.comp_def, disposition, StockSales.Classification.usTotal,
      Nat.zero_add] at usBound caBound estimateBound
    have amounts : (classified row weight).usTotal + sale.us.val.natAbs ≤ U128.max := by
      unfold StockSales.Classification.usTotal
      omega
    have weightBound : weight.val + sale.canada.val.toNat ≤ U128.max := by
      change (classified row weight).canadianWeight + _ ≤ _
      omega
    have estimates : row.estimated.val + (if abroad && sale.paid_us.isNone then 1 else 0) ≤ Usize.max := by
      change (classified row weight).estimated + _ ≤ _
      simp only [Option.toList_some, List.length_append, List.length_singleton] at count
      split <;> omega
    have observedExtra := observed sale (by simp)
    step with classify_sale_spec sale abroad pool total quote convert row weight amounts estimates weightBound
      poolSmall small observedExtra translation converted as ⟨r, w, hr⟩
    simp [hr, hrow, ht, hpos, StockSales.classifyAll]

theorem reduce_balance_spec (cell left total : U128) (part : cell.val ≤ total.val)
    (fits : min left.val total.val * cell.val ≤ U128.max) :
    taxes.returns.sales.reduce cell left total ⦃ r =>
      (r.1.val, r.2.1.val, r.2.2.val) = StockSales.reduceBalance cell.val left.val total.val ⦄ := by
  unfold taxes.returns.sales.reduce
  step as ⟨a, ha⟩
  have mulFits : a.val * min cell.val total.val ≤ U128.max := by
    simpa [ha, Nat.min_eq_left part] using fits
  step with share_spec a cell total mulFits as ⟨take, ht⟩
  have leftFits := share_le a.val cell.val total.val
  have cellFits : take.val ≤ cell.val := by
    rw [ht, share, Nat.min_eq_left part]
    rcases Nat.eq_zero_or_pos total.val with hz | hp
    · simp [hz]
    · calc a.val * cell.val / total.val ≤ total.val * cell.val / total.val :=
            Nat.div_le_div_right (Nat.mul_le_mul_right _ (ha ▸ Nat.min_le_right _ _))
        _ = cell.val := by rw [Nat.mul_comm, Nat.mul_div_cancel _ hp]
  step as ⟨t, htotal⟩
  step as ⟨l, hleft⟩
  step as ⟨c, hcell⟩
  simp [StockSales.reduceBalance, htotal, hleft, hcell, ht, ha]

def saleAt (rows : alloc.vec.Vec taxes.returns.sales.Sources) (p : Usize) : taxes.returns.sales.Sources :=
  rows.val[p.val]?.getD ⟨0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#usize⟩

def salesGains (row : taxes.returns.sales.Sources) : ℕ :=
  row.canadian_gain.val + row.treaty_gain.val + row.domestic_gain.val

private theorem sum_sale_next (members : alloc.vec.Vec Usize) (i : Usize) (p : Usize)
    (lt : i.val < members.length) (atIndex : p = members.val[i.val]) (f : Usize → ℕ) :
    ((members.val.take (i.val + 1)).map f).sum = ((members.val.take i.val).map f).sum + f p := by
  rw [List.take_succ_eq_append_getElem lt, ← atIndex, List.map_append, List.sum_append]
  simp

private theorem mapped_sum_le {α : Type} (xs : List α) (f g : α → ℕ) (pointwise : ∀ a, f a ≤ g a) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add (pointwise a) ih

/-- Read the gross gains and candidate capital losses of a filing group.
The annual loss limitation uses these sums before any category is netted. -/
theorem allocation_totals_spec (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (valid : ∀ p ∈ members.val, p.val < rows.length)
    (foreign : (members.val.map fun p => (saleAt rows p).foreign_loss.val).sum ≤ U128.max)
    (domestic : (members.val.map fun p => (saleAt rows p).domestic_loss.val).sum ≤ U128.max)
    (gains : (members.val.map fun p => salesGains (saleAt rows p)).sum ≤ U128.max) :
    taxes.returns.sales.allocate_loop0 members rows 0#u128 0#u128 0#u128 0#u128 0#usize ⦃ r =>
      r.1.val = (members.val.map fun p => (saleAt rows p).foreign_loss.val).sum ∧
      r.2.1.val = (members.val.map fun p => (saleAt rows p).domestic_loss.val).sum ∧
      r.2.2.1.val = (members.val.map fun p => salesGains (saleAt rows p)).sum ∧
      r.2.2.2.val = (members.val.map fun p => (saleAt rows p).domestic_gain.val).sum ⦄ := by
  let F := fun p => (saleAt rows p).foreign_loss.val
  let D := fun p => (saleAt rows p).domestic_loss.val
  let G := fun p => salesGains (saleAt rows p)
  let U := fun p => (saleAt rows p).domestic_gain.val
  have fU : ∀ p, U p ≤ G p := by intro p; simp [U, G, salesGains]
  unfold taxes.returns.sales.allocate_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, i) => members.length - i.val)
    (inv := fun (f, d, g, u, i) => i.val ≤ members.length ∧
      f.val = ((members.val.take i.val).map F).sum ∧ d.val = ((members.val.take i.val).map D).sum ∧
      g.val = ((members.val.take i.val).map G).sum ∧ u.val = ((members.val.take i.val).map U).sum)
  · rintro ⟨f, d, g, u, i⟩ ⟨le, hf, hd, hg, hu⟩
    simp only
    unfold taxes.returns.sales.allocate_loop0.body
    dsimp only
    split
    · have lt : i.val < members.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec members i lt as ⟨p, hp⟩
      step as ⟨j, hj⟩
      have pOk := valid p (by rw [hp]; exact List.getElem_mem _)
      step with alloc.vec.Vec.index_usize_spec rows p pOk as ⟨s, hs⟩
      have hrow : saleAt rows p = s := by simp [saleAt, List.getElem?_eq_getElem pOk, ← hs]
      have fRow : F p = s.foreign_loss.val := by simp [F, hrow]
      have dRow : D p = s.domestic_loss.val := by simp [D, hrow]
      have gRow : G p = s.canadian_gain.val + s.treaty_gain.val + s.domestic_gain.val := by simp [G, hrow, salesGains]
      have uRow : U p = s.domestic_gain.val := by simp [U, hrow]
      have fNext := sum_sale_next members i p lt hp F
      have dNext := sum_sale_next members i p lt hp D
      have gNext := sum_sale_next members i p lt hp G
      have uNext := sum_sale_next members i p lt hp U
      have fFit := (sum_prefix members.val F (i.val + 1)).trans foreign
      have dFit := (sum_prefix members.val D (i.val + 1)).trans domestic
      have gFit := (sum_prefix members.val G (i.val + 1)).trans gains
      have uFit : ((members.val.take (i.val + 1)).map U).sum ≤ U128.max :=
        (mapped_sum_le (members.val.take (i.val + 1)) U G fU).trans gFit
      rw [fNext, ← hf, fRow] at fFit
      rw [dNext, ← hd, dRow] at dFit
      rw [gNext, ← hg, gRow] at gFit
      rw [uNext, ← hu, uRow] at uFit
      step with U128.add_spec fFit as ⟨f', hf'⟩
      step with U128.add_spec dFit as ⟨d', hd'⟩
      step as ⟨i₃, hi₃⟩
      step as ⟨i₄, hi₄⟩
      have safe : g.val + i₄.val ≤ U128.max := by omega
      step with U128.add_spec safe as ⟨g', hg'⟩
      step with U128.add_spec uFit as ⟨u', hu'⟩
      refine ⟨by omega, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hj, fNext, hf', hf, fRow]
      · rw [hj, dNext, hd', hd, dRow]
      · rw [hj, gNext, hg', hg, gRow, hi₄, hi₃]
      · rw [hj, uNext, hu', hu, uRow]
    · have done : i.val = members.length := by scalar_tac
      simpa [done, F, D, G, U] using And.intro hf (And.intro hd (And.intro hg hu))
  · simp

/-- A group with no allowable-loss candidates keeps each initial basket.
This covers the early return in the actual allocator. -/
theorem allocate_lossless_spec (members : alloc.vec.Vec Usize) (filing : taxes.us.Filing)
    (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (basis : alloc.vec.Vec (taxes.us.PerCategory (taxes.PerSource U128)))
    (valid : ∀ p ∈ members.val, p.val < rows.length)
    (noForeign : (members.val.map fun p => (saleAt rows p).foreign_loss.val).sum = 0)
    (noDomestic : (members.val.map fun p => (saleAt rows p).domestic_loss.val).sum = 0)
    (gains : (members.val.map fun p => salesGains (saleAt rows p)).sum ≤ U128.max) :
    taxes.returns.sales.allocate members filing rows basis ⦃ r => r = basis ⦄ := by
  unfold taxes.returns.sales.allocate
  step with allocation_totals_spec members rows valid (by simp [noForeign]) (by simp [noDomestic]) gains
    as ⟨f, d, g, us, hf, hd, hg, hu⟩
  simp only [noForeign] at hf
  simp only [noDomestic] at hd
  step as ⟨loss, hLoss⟩
  have z : loss = 0#u128 := by scalar_tac
  simp [z]

/-- The native sales entry point rejects misaligned payment or quote rows
before it computes the annual tables or reads any disposition. -/
theorem native_sales_rejects_misaligned (input : taxes.returns.Input)
    (amounts : alloc.vec.Vec taxes.returns.CanadaAmounts)
    (quotes : alloc.vec.Vec taxes.returns.CreditQuotes)
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale))
    (bad : input.paid.length ≠ amounts.length ∨ input.people.length ≠ quotes.length) :
    taxes.returns.sales.native input amounts quotes sales ⦃ r => r = none ⦄ := by
  unfold taxes.returns.sales.native
  dsimp only
  split
  · simp
  · split
    · simp
    · exfalso
      rcases bad with bad | bad <;> scalar_tac

def zeroCreditQuote (q : taxes.returns.CreditQuotes) : Prop :=
  q.usd_to_cad.numerator.val = 0 ∨ q.usd_to_cad.denominator.val = 0 ∨
  q.cad_to_usd.numerator.val = 0 ∨ q.cad_to_usd.denominator.val = 0

/-- A zero numerator or denominator in either quote stops the native
sales projection before the annual tables run. -/
theorem native_sales_rejects_zero_quote (input : taxes.returns.Input)
    (amounts : alloc.vec.Vec taxes.returns.CanadaAmounts)
    (quotes : alloc.vec.Vec taxes.returns.CreditQuotes)
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale))
    (bad : ∃ (j : ℕ) (inside : j < quotes.length), zeroCreditQuote quotes.val[j]) :
    taxes.returns.sales.native input amounts quotes sales ⦃ r => r = none ⦄ := by
  unfold taxes.returns.sales.native
  dsimp only
  split
  · simp
  split
  · simp
  unfold taxes.returns.sales.native_loop0
  apply loop.spec_decr_nat (measure := fun i => quotes.length - i.val)
    (inv := fun i => ∃ (j : ℕ) (inside : j < quotes.length), i.val ≤ j ∧ zeroCreditQuote quotes.val[j])
  · intro i hi
    obtain ⟨j, inside, pending, badRow⟩ := hi
    unfold taxes.returns.sales.native_loop0.body
    dsimp only
    split
    · have lt : i.val < quotes.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec quotes i lt as ⟨q, hq⟩
      split
      · simp
      split
      · simp
      split
      · simp
      split
      · simp
      have here : ¬ zeroCreditQuote q := by
        intro hz
        rcases hz with hz | hz | hz | hz <;> scalar_tac
      have next : i.val < j := by
        by_contra hn
        have eq : j = i.val := by omega
        subst j
        rw [← hq] at badRow
        exact here badRow
      step as ⟨i', hnext⟩
      exact ⟨⟨j, inside, by omega, badRow⟩, by omega⟩
    · exfalso
      have endOfQuotes : quotes.length ≤ i.val := by scalar_tac
      omega
  · obtain ⟨j, lt, h⟩ := bad
    exact ⟨j, lt, by simp, h⟩

end Merrillfront.Law.RustTaxes
