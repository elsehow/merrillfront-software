module

public import Merrillfront.Law.Engine.Proof.SalesLossPhases
public import Merrillfront.Law.Engine.Proof.SalesRestoration

/-! The shared annual allocator refines the filing-group loss projection. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

private theorem split_bounds (first second cut : ℕ) :
    (StockSales.split first second cut).1 ≤ first ∧ (StockSales.split first second cut).2 ≤ second := by
  let total := first + second
  let left := total - cut
  have t : first ≤ total := by dsimp [total]; omega
  have a : left ≤ total := Nat.sub_le _ _
  have low : share left first total ≤ first := by
    rw [share, Nat.min_eq_left t]
    rcases Nat.eq_zero_or_pos total with z | pos
    · simp [z]
    · calc left * first / total ≤ total * first / total := Nat.div_le_div_right (Nat.mul_le_mul_right _ a)
           _ = first := by rw [Nat.mul_comm, Nat.mul_div_cancel _ pos]
  have rest := StockSales.reduceBalance_excess first left total t
  refine ⟨low, ?_⟩
  change left - share left first total ≤ second
  have noExcess : left - share left first total - (total - first) = 0 := by
    simpa only [StockSales.reduceBalance, Nat.min_eq_left a, Nat.sub_eq_zero_of_le a] using rest
  have remaining : total - first = second := by simp [total]
  rw [remaining] at noExcess
  exact Nat.sub_eq_zero_iff_le.mp noExcess

private theorem capital_bounds (c t f d : ℕ) :
    (StockSales.capitalWeights c t f d).1 ≤ c ∧ (StockSales.capitalWeights c t f d).2.1 ≤ t := by
  obtain ⟨hl, hr⟩ := split_bounds (c - f) t (StockSales.reduction (c + t) f d)
  exact ⟨hl.trans (Nat.sub_le _ _), hr⟩

def groupSum (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (f : taxes.returns.sales.Sources → ℕ) : ℕ := total members.val fun p => f (saleAt rows p)

def grossCapital (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources) : Source → ℕ :=
  fun s => groupSum members rows (fun row => capitalGainAt row s)

def foreignCandidates (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources) : ℕ :=
  groupSum members rows (·.foreign_loss.val)

def domesticCandidates (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources) : ℕ :=
  groupSum members rows (·.domestic_loss.val)

def candidateLosses (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources) : ℕ :=
  foreignCandidates members rows + domesticCandidates members rows

def totalCapital (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources) : ℕ :=
  groupSum members rows salesGains

private theorem grossCapital_le (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources) (s : Source) :
    grossCapital members rows s ≤ totalCapital members rows := by
  unfold grossCapital totalCapital groupSum total
  induction members.val with
  | nil => simp
  | cons p members ih =>
    simp only [List.map_cons, List.sum_cons]
    have cell : capitalGainAt (saleAt rows p) s ≤ salesGains (saleAt rows p) := by cases s <;> simp [capitalGainAt, salesGains] <;> omega
    exact Nat.add_le_add cell ih

structure CapitalAfterLimit where
  gain : Source → ℕ
  foreignRemainder : ℕ
  domesticRemainder : ℕ

def capitalAfterLimit (members : alloc.vec.Vec Usize) (f : taxes.us.Filing)
    (rows : alloc.vec.Vec taxes.returns.sales.Sources) : CapitalAfterLimit :=
  let sum := candidateLosses members rows
  let used := min sum (totalCapital members rows + US.lossLimit (filing f))
  let foreign := share used (foreignCandidates members rows) sum
  let domestic := used - foreign
  let gross := grossCapital members rows
  let weights := StockSales.capitalWeights (gross .canada) (gross .resourced) foreign (domestic - gross .us)
  ⟨(fun s => match s with
    | .us => gross .us - domestic
    | .canada => weights.1
    | .resourced => weights.2.1), weights.2.2.1, weights.2.2.2⟩

private theorem limited_gain_le (members : alloc.vec.Vec Usize) (f : taxes.us.Filing)
    (rows : alloc.vec.Vec taxes.returns.sales.Sources) (s : Source) :
    (capitalAfterLimit members f rows).gain s ≤ grossCapital members rows s := by
  unfold capitalAfterLimit
  cases s
  · exact Nat.sub_le _ _
  · exact (capital_bounds _ _ _ _).1
  · exact (capital_bounds _ _ _ _).2

private theorem limited_losses_le (members : alloc.vec.Vec Usize) (f : taxes.us.Filing)
    (rows : alloc.vec.Vec taxes.returns.sales.Sources) :
    (capitalAfterLimit members f rows).foreignRemainder + (capitalAfterLimit members f rows).domesticRemainder ≤
      candidateLosses members rows := by
  let used := min (candidateLosses members rows) (totalCapital members rows + US.lossLimit (filing f))
  let foreign := share used (foreignCandidates members rows) (candidateLosses members rows)
  have h : foreign ≤ used := share_le _ _ _
  have top : used ≤ candidateLosses members rows := Nat.min_le_left _ _
  let g := grossCapital members rows
  let w := StockSales.capitalWeights (g .canada) (g .resourced) foreign (used - foreign - g .us)
  change w.2.2.1 + w.2.2.2 ≤ _
  have wF : w.2.2.1 ≤ foreign := Nat.sub_le _ _
  have wD : w.2.2.2 ≤ used - foreign - g .us := Nat.sub_le _ _
  omega

def basisWithoutCapital (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (basis : alloc.vec.Vec Weights) : List ModelBasket :=
  List.ofFn fun p : Fin basis.length => (beforeRestoringGains members.val rows basis p.val).getD (fun _ _ => 0)

private theorem beforeCapitalRead (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (basis removed : alloc.vec.Vec Weights) (len : removed.length = basis.length)
    (reading : ∀ i, removed.val[i]?.map baskets = beforeRestoringGains members.val rows basis i) :
    removed.val.map baskets = basisWithoutCapital members rows basis := by
  apply List.ext_getElem
  · simpa [basisWithoutCapital] using len
  · intro j lt _
    have jt : j < removed.length := by simpa using lt
    have read := reading j
    rw [List.getElem?_eq_getElem jt, Option.map_some] at read
    simp only [basisWithoutCapital, List.getElem_ofFn, List.getElem_map, ← read, Option.getD_some]

def basisWithAdmitted (members : alloc.vec.Vec Usize) (f : taxes.us.Filing)
    (rows : alloc.vec.Vec taxes.returns.sales.Sources) (basis : alloc.vec.Vec Weights) : List ModelBasket :=
  (restoredPrefix rows members (basisWithoutCapital members rows basis) (capitalAfterLimit members f rows).gain members.length).1

def afterBasisReductions (members : alloc.vec.Vec Usize) (basis : List ModelBasket)
    (foreign domestic : ℕ) : List ModelBasket :=
  let ordinary := reduceModelPrefix members ordinaryColumns basis foreign
    (modeledCapacities members ordinaryColumns basis).sum basis.length
  let other := reduceModelPrefix members otherColumns ordinary.1 ordinary.2.1
    (modeledCapacities members otherColumns ordinary.1).sum ordinary.1.length
  (reduceModelPrefix members domesticColumns other.1 (other.2.1 + domestic)
    (modeledCapacities members domesticColumns other.1).sum other.1.length).1

/-- The allocated basis of the filing group, with capital loss limited first
and the remaining balances reduced in their statutory category order. -/
def allocatedSaleBasis (members : alloc.vec.Vec Usize) (f : taxes.us.Filing)
    (rows : alloc.vec.Vec taxes.returns.sales.Sources) (basis : alloc.vec.Vec Weights) : List ModelBasket :=
  if candidateLosses members rows = 0 then basis.val.map baskets else
    let admitted := capitalAfterLimit members f rows
    afterBasisReductions members (basisWithAdmitted members f rows basis) admitted.foreignRemainder admitted.domesticRemainder

/-- The required bounds on one filing group's supplied amounts. The
admitted and remaining weights use the same integer amounts as the filing
contract. Each of the final three groups of balances fits the product bound. -/
structure SaleAllocationReady (members : alloc.vec.Vec Usize) (f : taxes.us.Filing)
    (rows : alloc.vec.Vec taxes.returns.sales.Sources) (basis : alloc.vec.Vec Weights) : Prop where
  distinct : members.val.Nodup
  membersRead : ∀ p ∈ members.val, p.val < rows.length ∧ p.val < basis.length
  included : ∀ p ∈ members.val, ∀ b r, basis.val[p.val]? = some b → rows.val[p.val]? = some r →
    ∀ s, capitalGainAt r s ≤ baskets b .passive s
  candidates : candidateLosses members rows ≤ big
  gross : totalCapital members rows + US.lossLimit (filing f) ≤ big
  restore : ∀ s, total (basisWithoutCapital members rows basis) (fun b => b .passive s) +
    (capitalAfterLimit members f rows).gain s ≤ U128.max
  capacities : ∀ cols ∈ [ordinaryColumns, otherColumns, domesticColumns],
    (modeledCapacities members cols (basisWithAdmitted members f rows basis)).sum ≤ big

private theorem ordinaryOtherSeparate : ∀ c ∈ otherColumns, c ∉ ordinaryColumns := by
  simp [otherColumns, ordinaryColumns]

private theorem ordinaryDomesticSeparate : ∀ c ∈ domesticColumns, c ∉ ordinaryColumns := by
  simp [domesticColumns, ordinaryColumns]

private theorem otherDomesticSeparate : ∀ c ∈ domesticColumns, c ∉ otherColumns := by
  simp [domesticColumns, otherColumns]

/-- The extracted allocator computes the projected credit basis under the
group's amount and alignment bounds. -/
theorem allocate_spec (members : alloc.vec.Vec Usize) (f : taxes.us.Filing)
    (rows : alloc.vec.Vec taxes.returns.sales.Sources) (basis : alloc.vec.Vec Weights)
    (ready : SaleAllocationReady members f rows basis) :
    taxes.returns.sales.allocate members f rows basis ⦃ r =>
      r.length = basis.length ∧ r.val.map baskets = allocatedSaleBasis members f rows basis ⦄ := by
  unfold taxes.returns.sales.allocate
  have bigFit : big ≤ U128.max := by simp [big, U128.max_eq]
  have fFit : foreignCandidates members rows ≤ U128.max := by
    have := ready.candidates.trans bigFit
    unfold candidateLosses at this
    omega
  have dFit : domesticCandidates members rows ≤ U128.max := by
    have := ready.candidates.trans bigFit
    unfold candidateLosses at this
    omega
  have gFit : totalCapital members rows ≤ big := (Nat.le_add_right _ _).trans ready.gross
  step with allocation_totals_spec members rows (fun p h => (ready.membersRead p h).1) fFit dFit (gFit.trans bigFit)
    as ⟨lf, ld, gains, us, hF, hD, hG, hU⟩
  change lf.val = foreignCandidates members rows at hF
  change ld.val = domesticCandidates members rows at hD
  change gains.val = totalCapital members rows at hG
  change us.val = grossCapital members rows .us at hU
  have both : lf.val + ld.val = candidateLosses members rows := by rw [hF, hD]; rfl
  have lFit : lf.val + ld.val ≤ U128.max := both ▸ ready.candidates.trans bigFit
  step with U128.add_spec lFit as ⟨loss, hLoss⟩
  have lRead := hLoss.trans both
  split
  · have zero : candidateLosses members rows = 0 := by scalar_tac
    simp [allocatedSaleBasis, zero]
  · have nonzero : candidateLosses members rows ≠ 0 := by scalar_tac
    step with loss_limit_spec f as ⟨limit, hLimit⟩
    have bound : gains.val + limit.val ≤ U128.max := by
      rw [hG, hLimit]; exact ready.gross.trans bigFit
    step with U128.add_spec bound as ⟨all, hAll⟩
    step as ⟨used, hu⟩
    have usedBound : used.val ≤ big := by rw [hu]; exact (Nat.min_le_left _ _).trans (lRead ▸ ready.candidates)
    have usedFit : used.val * min lf.val loss.val ≤ U128.max :=
      (Nat.mul_le_mul usedBound ((Nat.min_le_right _ _).trans (lRead ▸ ready.candidates))).trans
        (by simp [big, U128.max_eq])
    step with share_spec used lf loss usedFit as ⟨foreign, hf⟩
    have borrowed : foreign.val ≤ used.val := hf ▸ share_le _ _ _
    step with U128.sub_spec borrowed as ⟨domestic, hd⟩
    have limits := limited_gain_le members f rows
    have caGross : grossCapital members rows .canada ≤ big := (grossCapital_le _ _ _).trans gFit
    have trGross : grossCapital members rows .resourced ≤ big := (grossCapital_le _ _ _).trans gFit
    step with remove_capital_basis_spec members rows basis ready.distinct ready.membersRead ready.included
      (caGross.trans bigFit) (trGross.trans bigFit) as ⟨removed, ca, treaty, remLen, hCa, hTr, remRead⟩
    change ca.val = grossCapital members rows .canada at hCa
    change treaty.val = grossCapital members rows .resourced at hTr
    step as ⟨leftUS, hleftUS⟩
    step as ⟨netDom, hnetDom⟩
    have capBound : ca.val + treaty.val ≤ big := by
      rw [hCa, hTr]
      have part : grossCapital members rows .canada + grossCapital members rows .resourced ≤ totalCapital members rows := by
        unfold grossCapital totalCapital groupSum total
        induction members.val with
        | nil => simp
        | cons p ps ih => simp only [List.map_cons, List.sum_cons, capitalGainAt, salesGains] at *; omega
      exact part.trans gFit
    step with capital_weights_spec ca treaty foreign netDom capBound as ⟨leftCA, leftTr, foreignRest, domesticRest, hw⟩
    let admission := capitalAfterLimit members f rows
    have usedLeft : ∀ s, (sourceAmounts leftUS leftCA leftTr s).val = admission.gain s := by
      rw [hCa, hTr, hnetDom, hU, hd, hf, hu, hAll, hLimit, hG, lRead, hF] at hw
      intro s
      cases s
      · simp only [sourceAmounts, hleftUS, hU, hd, hf, hu, hG, hLimit, hAll, lRead, hF]; rfl
      · exact congrArg Prod.fst hw
      · exact congrArg (·.2.1) hw
    have remForeign : foreignRest.val = admission.foreignRemainder := by
      rw [hCa, hTr, hnetDom, hU, hd, hf, hu, hAll, hLimit, hG, lRead, hF] at hw
      exact congrArg (·.2.2.1) hw
    have remDomestic : domesticRest.val = admission.domesticRemainder := by
      rw [hCa, hTr, hnetDom, hU, hd, hf, hu, hAll, hLimit, hG, lRead, hF] at hw
      exact congrArg (·.2.2.2) hw
    have initial : removed.val.map baskets = basisWithoutCapital members rows basis := beforeCapitalRead _ _ _ _ remLen remRead
    have grossRead : ∀ s, (sourceAmounts us ca treaty s).val = remainingGain rows members 0 s := by
      intro s; cases s <;> simp only [sourceAmounts, remainingGain, List.drop_zero, hU, hCa, hTr] <;> rfl
    have grossBound : ∀ s, (sourceAmounts us ca treaty s).val ≤ big := by
      intro s; cases s
      · exact (hU ▸ grossCapital_le members rows .us).trans gFit
      · exact hCa ▸ caGross
      · exact hTr ▸ trGross
    have admitted : ∀ s, (sourceAmounts leftUS leftCA leftTr s).val ≤ (sourceAmounts us ca treaty s).val := by
      intro s
      rw [usedLeft, grossRead]
      exact limits s
    have restoredFits : ∀ s, passiveSum removed s + (sourceAmounts leftUS leftCA leftTr s).val ≤ U128.max := by
      intro s
      rw [usedLeft]
      have check := ready.restore s
      rw [← initial] at check
      simpa [passiveSum, total, List.map_map, Function.comp_def] using check
    step with restore_capital_basis_spec members rows removed us ca treaty leftUS leftCA leftTr
      (fun p h => ⟨(ready.membersRead p h).1, remLen.symm ▸ (ready.membersRead p h).2⟩)
      grossRead admitted grossBound restoredFits as ⟨restored, restoredLen, cents, restoredRead⟩
    have admittedRows : restored.val.map baskets = basisWithAdmitted members f rows basis := by
      rw [restoredRead, initial]
      have choices := funext usedLeft
      rw [choices]
      rfl
    have capacityBound (cols : List Cell) (seen : cols ∈ [ordinaryColumns, otherColumns, domesticColumns]) :
        (initialCapacities members cols restored).sum ≤ big := by
      rw [initialCapacities_model, admittedRows]
      exact ready.capacities cols seen
    have cO := capacityBound ordinaryColumns (by simp)
    have cF := capacityBound otherColumns (by simp)
    have cD := capacityBound domesticColumns (by simp)
    have localCap := ordinary_capacities_eq members restored
    have otherCap : initialCapacities members otherColumns restored =
        (List.range restored.length).map (otherForeignBalance members restored) := by
      simp [initialCapacities, selectedCapacity, otherColumns, capacity, total, otherForeignBalance,
        Function.comp_def, baskets, perCategory, amounts, perSource, Nat.add_assoc]
    have domesticCap : initialCapacities members domesticColumns restored =
        (List.range restored.length).map (domesticBalance members restored) := by
      simp [initialCapacities, selectedCapacity, domesticColumns, capacity, total, domesticBalance,
        Function.comp_def, baskets, perCategory, amounts, perSource]
    step with reduction_totals_spec members restored (localCap ▸ cO) (otherCap ▸ cF) (domesticCap ▸ cD)
      as ⟨ordinary, other, home, hOrdinary, hForeign, hDomestic⟩
    have hLocal := hOrdinary.trans (congrArg List.sum localCap).symm
    have hOther := hForeign.trans (congrArg List.sum otherCap).symm
    have hHome := hDomestic.trans (congrArg List.sum domesticCap).symm
    step with reduce_ordinary_spec members restored ordinary foreignRest hLocal (hLocal ▸ cO) as ⟨b1, left1, len1, excess1, read1⟩
    have sameOther := capacity_unchanged members ordinaryColumns otherColumns restored b1 _ _ _ len1 (congrArg Prod.fst read1) ordinaryOtherSeparate
    have sameHome1 := capacity_unchanged members ordinaryColumns domesticColumns restored b1 _ _ _ len1 (congrArg Prod.fst read1) ordinaryDomesticSeparate
    have otherRead : other.val = (initialCapacities members otherColumns b1).sum := by rw [sameOther]; exact hOther
    step with reduce_other_spec members b1 other left1 otherRead (hOther ▸ cF) as ⟨b2, left2, len2, excess2, read2⟩
    have sameHome2 := capacity_unchanged members otherColumns domesticColumns b1 b2 _ _ _ len2 (congrArg Prod.fst read2) otherDomesticSeparate
    have homeRead : home.val = (initialCapacities members domesticColumns b2).sum := by rw [sameHome2, sameHome1]; exact hHome
    have lossFits : left2.val + domesticRest.val ≤ U128.max := by
      rw [excess2, excess1, remForeign, remDomestic]
      exact ((Nat.add_le_add (Nat.sub_le _ _) (Nat.le_refl _)).trans
        ((Nat.add_le_add (Nat.sub_le _ _) (Nat.le_refl _)).trans
          ((limited_losses_le members f rows).trans ready.candidates))).trans bigFit
    step with U128.add_spec lossFits as ⟨left, hLeft⟩
    step with reduce_domestic_spec members b2 home left homeRead (hHome ▸ cD) as ⟨result, len3, read3⟩
    refine ⟨len3.trans (len2.trans (len1.trans (restoredLen.trans remLen))), ?_⟩
    let b0 := basisWithAdmitted members f rows basis
    let b1Model := reduceModelPrefix members ordinaryColumns b0 admission.foreignRemainder
      (modeledCapacities members ordinaryColumns b0).sum b0.length
    let b2Model := reduceModelPrefix members otherColumns b1Model.1 b1Model.2.1
      (modeledCapacities members otherColumns b1Model.1).sum b1Model.1.length
    have restoredLength : restored.length = b0.length := by simpa using congrArg List.length admittedRows
    have firstMatch : (b1.val.map baskets, left1.val, 0) = b1Model := by
      rw [modeledReductionPrefix, admittedRows, remForeign, hLocal, initialCapacities_model, admittedRows, restoredLength] at read1
      exact read1
    have b1Read : b1.val.map baskets = b1Model.1 := congrArg Prod.fst firstMatch
    have b1Left : left1.val = b1Model.2.1 := congrArg (·.2.1) firstMatch
    have b1Length : b1.length = b1Model.1.length := by simpa using congrArg List.length b1Read
    have secondMatch : (b2.val.map baskets, left2.val, 0) = b2Model := by
      rw [modeledReductionPrefix, b1Read, b1Left, otherRead, initialCapacities_model, b1Read, b1Length] at read2
      exact read2
    have b2Read : b2.val.map baskets = b2Model.1 := congrArg Prod.fst secondMatch
    have b2Left : left2.val = b2Model.2.1 := congrArg (·.2.1) secondMatch
    have b2Length : b2.length = b2Model.1.length := by simpa using congrArg List.length b2Read
    rw [modeledReductionPrefix, b2Read, hLeft, b2Left, remDomestic, homeRead, initialCapacities_model, b2Read, b2Length] at read3
    simp only [allocatedSaleBasis, nonzero, ↓reduceIte, afterBasisReductions]
    exact read3

def stripCapitalModel (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (basis : List ModelBasket) : List ModelBasket :=
  List.ofFn fun p : Fin basis.length => (basis[p.val]?.map fun old c s =>
    if c = .passive ∧ p.val ∈ members.val.map (·.val) then
      old c s - ((rows.val[p.val]?.map fun row => capitalGainAt row s).getD 0)
    else old c s).getD (fun _ _ => 0)

private theorem basisWithoutCapital_model (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (basis : alloc.vec.Vec Weights) :
    basisWithoutCapital members rows basis = stripCapitalModel members rows (basis.val.map baskets) := by
  apply List.ext_getElem
  · simp [basisWithoutCapital, stripCapitalModel]
  · intro j left right
    simp [basisWithoutCapital, stripCapitalModel, beforeRestoringGains]

/-- The allocated basis expressed solely in terms of the input weights and
identified source summaries. Later filing groups consume these rows. -/
def allocatedSaleBasisModel (members : alloc.vec.Vec Usize) (f : taxes.us.Filing)
    (rows : alloc.vec.Vec taxes.returns.sales.Sources) (basis : List ModelBasket) : List ModelBasket :=
  if candidateLosses members rows = 0 then basis else
    let admitted := capitalAfterLimit members f rows
    let restored := (restoredPrefix rows members (stripCapitalModel members rows basis) admitted.gain members.length).1
    afterBasisReductions members restored admitted.foreignRemainder admitted.domesticRemainder

theorem allocatedSaleBasis_read (members : alloc.vec.Vec Usize) (f : taxes.us.Filing)
    (rows : alloc.vec.Vec taxes.returns.sales.Sources) (basis : alloc.vec.Vec Weights) :
    allocatedSaleBasis members f rows basis = allocatedSaleBasisModel members f rows (basis.val.map baskets) := by
  simp [allocatedSaleBasis, allocatedSaleBasisModel, basisWithAdmitted, basisWithoutCapital_model]

def allocatedGroupPrefix (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing))
    (basis : List ModelBasket) (i : ℕ) : List ModelBasket :=
  (groups.val.take i).foldl (fun w group => allocatedSaleBasisModel group.1 group.2 rows w) basis

/-- Apply the allocator through the groups selected by annual preparation.
The alignment and arithmetic bounds are checked on each group's incoming
basis. The output follows the filing-group order used by Rust. -/
theorem allocate_filing_groups_spec (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing)) (basis : alloc.vec.Vec Weights)
    (ready : ∀ (i : ℕ) group, groups.val[i]? = some group → ∀ current : alloc.vec.Vec Weights,
      current.val.map baskets = allocatedGroupPrefix rows groups (basis.val.map baskets) i →
        SaleAllocationReady group.1 group.2 rows current) :
    taxes.returns.sales.prepare_loop1 basis rows groups 0#usize ⦃ r =>
      r.length = basis.length ∧ r.val.map baskets = allocatedGroupPrefix rows groups (basis.val.map baskets) groups.length ⦄ := by
  unfold taxes.returns.sales.prepare_loop1
  apply loop.spec_decr_nat (measure := fun (_, i) => groups.length - i.val)
    (inv := fun (current, i) => i.val ≤ groups.length ∧ current.length = basis.length ∧
      current.val.map baskets = allocatedGroupPrefix rows groups (basis.val.map baskets) i.val)
  · rintro ⟨current, i⟩ ⟨le, len, modeled⟩
    simp only
    unfold taxes.returns.sales.prepare_loop1.body
    dsimp only
    split
    · have lt : i.val < groups.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec groups i lt as ⟨members, filed, hg⟩
      have index : groups.val[i.val]? = some (members, filed) := by
        rw [List.getElem?_eq_getElem lt, ← hg]
      step with allocate_spec members filed rows current (ready i.val (members, filed) index current modeled) as ⟨next, nLen, nRead⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, nLen.trans len, ?_, by omega⟩
      rw [nRead, allocatedSaleBasis_read, modeled, hj]
      unfold allocatedGroupPrefix
      rw [List.take_succ_eq_append_getElem lt, ← hg, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · have done : i.val = groups.length := by scalar_tac
      simpa only [WP.spec_ok, done] using And.intro len modeled
  · simp [allocatedGroupPrefix]

end Merrillfront.Law.RustTaxes
