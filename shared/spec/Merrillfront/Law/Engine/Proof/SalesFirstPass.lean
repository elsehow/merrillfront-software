module

public import Merrillfront.Law.Engine.Proof.SalesAnnual

/-!
# The first pass over the people's sales

The preparation's first pass (`prepare_loop0`) reads each person's
dispositions, sources them, prices the Canadian tax they bear and builds
their opening baskets. On a valid, small year it finishes, and every row it
leaves is the specification's (`first_pass_spec`): the sourced dispositions
are `Returns.Stage.sourced`, the Canadian tax paid is
`Returns.Stage.canadaPaid`, each receipt places the gains in the US, and the
opening baskets are `Returns.Stage.opening`. The figures it reads are small
enough for the allocation that follows (`sourced_small`, `opening_le` in
`SalesAssembly`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ a, m = .ok a ∧ P a := by
  cases m <;> simp_all

private theorem index_ok {α : Type} (v : alloc.vec.Vec α) (p : Usize) (a : α)
    (h : v.val[p.val]? = some a) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v p = .ok a := by
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  split
  · rename_i outside
    have : v.val[p.val]? = Option.none := outside
    simp_all
  · rename_i value eq
    have : v.val[p.val]? = some value := eq
    rw [this] at h
    rw [Option.some.inj h]

private theorem usize_read {α : Type} {v : alloc.vec.Vec α} {p : Usize} {a : α}
    (run : v.index_usize p = .ok a) : v.val[p.val]? = some a := by
  unfold alloc.vec.Vec.index_usize at run
  split at run
  · simp at run
  · rename_i value eq
    exact eq.trans (congrArg some (Result.ok_injective run))

/-- The pool the classifier receives, with the estimate it keeps. -/
theorem poolValue_ok {input : taxes.returns.Input} {paid : alloc.vec.Vec taxes.Payment} {sales}
    {base : taxes.returns.Year1} {p : Usize} {expected}
    (row : SaleSummaryAtInputs input paid sales base p expected)
    (evidence : SalePaidAtInputs input paid base p row.member) :
    preparationPoolValue evidence.estimate evidence.net = .ok (evidence.estimate, row.pool) := by
  have run := row.poolAt
  unfold preparationPoolAt at run
  obtain ⟨filed, filedRun, run⟩ := SalesShape.bind_success run
  have filedEq : filed = evidence.filed := by
    have := usize_read filedRun
    rw [evidence.filedAt] at this
    exact (Option.some.inj this).symm
  subst filedEq
  have netAt := evidence.netAt
  unfold filedSaleNet at netAt
  obtain ⟨gain, gainRun, run⟩ := SalesShape.bind_success run
  obtain ⟨gain', gainRun', netAt⟩ := SalesShape.bind_success netAt
  rw [gainRun] at gainRun'
  obtain rfl := Result.ok_injective gainRun'
  obtain ⟨loss, lossRun, run⟩ := SalesShape.bind_success run
  obtain ⟨loss', lossRun', netAt⟩ := SalesShape.bind_success netAt
  rw [lossRun] at lossRun'
  obtain rfl := Result.ok_injective lossRun'
  obtain ⟨net, netRun, run⟩ := SalesShape.bind_success run
  rw [netRun] at netAt
  obtain rfl := Result.ok_injective netAt
  obtain ⟨estimate, estimateRun, run⟩ := SalesShape.bind_success run
  rw [evidence.estimateAt] at estimateRun
  obtain rfl := Result.ok_injective estimateRun
  obtain ⟨⟨kept, pool⟩, valueRun, run⟩ := SalesShape.bind_success run
  obtain rfl : pool = row.pool := Result.ok_injective run
  have keptEq : kept = evidence.estimate := by
    cases e : evidence.estimate with
    | none =>
      rw [e] at valueRun
      exact (Prod.mk.inj (Result.ok_injective valueRun)).1.symm
    | some pair =>
      obtain ⟨b, bill⟩ := pair
      rw [e] at valueRun
      simp only [preparationPoolValue] at valueRun
      obtain ⟨_, _, valueRun⟩ := SalesShape.bind_success valueRun
      obtain ⟨_, _, valueRun⟩ := SalesShape.bind_success valueRun
      exact (Prod.mk.inj (Result.ok_injective valueRun)).1.symm
  rw [keptEq] at valueRun
  exact valueRun

private theorem signed_sum_le (xs : List ℤ) : xs.sum.natAbs ≤ (xs.map Int.natAbs).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem signed_total_le {α : Type} (xs : List α) (f : α → ℤ) :
    (xs.map f).sum.natAbs ≤ (xs.map fun a => (f a).natAbs).sum := by
  have := signed_sum_le (xs.map f)
  simpa [List.map_map, Function.comp_def] using this

theorem residual_spec (us ca annualLong linkedLong : I128)
    (fits : I128.min ≤ annualLong.val - linkedLong.val ∧ annualLong.val - linkedLong.val ≤ I128.max) :
    preparedNativeResidual us ca annualLong linkedLong ⦃ r =>
      r.map disposition = projectedResidual (us.val, ca.val, annualLong.val - linkedLong.val) ⦄ := by
  have succeeds : preparedNativeResidual us ca annualLong linkedLong ⦃ _ => True ⦄ := by
    unfold preparedNativeResidual
    split
    · step as ⟨long, longEq⟩
      step with residual_disposition_spec as ⟨s, sEq⟩
    · split
      · step as ⟨long, longEq⟩
        step with residual_disposition_spec as ⟨s, sEq⟩
      · simp
  obtain ⟨r, run, -⟩ := ok_of_spec succeeds
  rw [run, WP.spec_ok]
  exact prepared_residual_read us ca annualLong linkedLong r run

/-- The classifier's row for one member's dispositions. -/
theorem classify_prepared_spec (linked : alloc.vec.Vec taxes.returns.sales.Sale)
    (residual : Option taxes.returns.sales.Sale)
    (expected : Option StockSales.Disposition) (abroad : Bool) (pool : U128)
    (related : residual.map disposition = expected)
    (bounds : PreparedClassificationBounds linked expected pool) :
    taxes.returns.sales.classify linked residual abroad pool ⦃ r =>
      r.2.2.val = ((preparedDispositions linked expected).map (·.canada.toNat)).sum ∧
      classified r.1 r.2.1 =
        StockSales.classifyAll abroad pool.val ((preparedDispositions linked expected).map (·.canada.toNat)).sum
          (preparedDispositions linked expected) ⦄ := by
  have same : (linked.val ++ residual.toList).map disposition = preparedDispositions linked expected := by
    rw [preparedDispositions, List.map_append, ← related]
    cases residual <;> rfl
  have usBound : ((linked.val ++ residual.toList).map (·.us.val.natAbs)).sum ≤ U128.max := by
    simpa only [← same, List.map_map, Function.comp_def, disposition] using bounds.fitsUS
  have caBound : ((linked.val ++ residual.toList).map (·.canada.val.toNat)).sum ≤ 2 ^ 52 := by
    simpa only [← same, List.map_map, Function.comp_def, disposition] using bounds.fitsCA
  have count : (linked.val ++ residual.toList).length ≤ Usize.max := by
    simpa only [← same, List.length_map] using bounds.count
  have observed : ∀ s ∈ linked.val ++ residual.toList, ∀ a ∈ s.paid_us, a.val ≤ big := by
    intro sale listed amount observed
    have hSale : disposition sale ∈ preparedDispositions linked expected :=
      same ▸ List.mem_map_of_mem listed
    have hAmount : amount.val ∈ (disposition sale).paidUS := by
      cases payment : sale.paid_us <;> simp_all [disposition]
    exact bounds.observed _ hSale _ hAmount
  apply WP.spec_mono (classify_sales_spec linked residual abroad pool usBound caBound count
    bounds.poolSmall observed)
  rintro r ⟨denominator, categories⟩
  constructor
  · simpa only [← same, List.map_map, Function.comp_def, disposition] using denominator
  · simpa only [← same, List.map_map, Function.comp_def, disposition, ← denominator] using categories

theorem classified_total (c : taxes.returns.sales.Sources) (weight : U128) (abroad : Bool) (pool positive : ℕ)
    (sales : List StockSales.Disposition)
    (eq : classified c weight = StockSales.classifyAll abroad pool positive sales) :
    c.canadian_gain.val + c.treaty_gain.val + c.domestic_gain.val + c.foreign_loss.val + c.domestic_loss.val =
      (sales.map (·.us.natAbs)).sum := by
  have := (StockSales.classifyAll_bounds abroad pool positive sales {}).1
  rw [← eq] at this
  simpa [StockSales.Classification.usTotal, classified] using this

theorem preparedDispositions_us (linked : alloc.vec.Vec taxes.returns.sales.Sale) (gains : ℤ × ℤ × ℤ) :
    ((preparedDispositions linked (projectedResidual gains)).map (·.us.natAbs)).sum ≤
      (linked.val.map (·.us.val.natAbs)).sum + gains.1.natAbs := by
  unfold preparedDispositions projectedResidual
  split <;> simp [List.map_map, Function.comp_def, disposition]

theorem gains_le_foreignIn (i : Income) (s : Source) : i.amount .gains s ≤ US.foreignIn i .passive s := by
  cases s <;> simp [US.foreignIn, Income.sum, Kind.all, Source.all, US.category] <;> omega

private theorem cont_of_spec {α β : Type} {m : Result (ControlFlow α β)}
    (h : WP.spec m (fun r => ∃ out, r = .cont out)) : ∃ out, m = .ok (.cont out) := by
  obtain ⟨r, run, out, rfl⟩ := ok_of_spec h
  exact ⟨out, run⟩

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}

theorem prepare_body_ok (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {base y : taxes.returns.Year1} (tables : TablesRep x g us ca base) (same : FilingTablesUnchanged base y)
    (gainLength : y.gain_at.length = x.people.length) (treatyLength : y.treaty.length = x.people.length)
    (paidLength : y.canada_paid.length = x.people.length)
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale))
    (basis : alloc.vec.Vec Weights) (rows : alloc.vec.Vec taxes.returns.sales.Sources) (p : Usize)
    (roomBasis : basis.length < Usize.max) (roomRows : rows.length < Usize.max)
    {expected : StockSales.Sourced}
    (row : SaleSummaryAtInputs x x.paid sales base p expected)
    (evidence : SalePaidAtInputs x x.paid base p row.member) :
    ∃ out, taxes.returns.sales.prepare_loop0.body x x.paid sales (alloc.vec.Vec.new _) y basis rows p =
      .ok (.cont out) := by
  have lt := (List.getElem?_eq_some_iff.mp row.memberAt).1
  have inside : p < x.people.len := by scalar_tac
  apply cont_of_spec
  unfold taxes.returns.sales.prepare_loop0.body
  simp only [inside, ↓reduceIte]
  rw [index_ok _ _ _ row.memberAt, bind_ok, same.filed, index_ok _ _ _ evidence.filedAt, bind_ok]
  obtain ⟨gain, gainRun, netRun⟩ := SalesShape.bind_success evidence.netAt
  obtain ⟨loss, lossRun, netRun⟩ := SalesShape.bind_success netRun
  rw [gainRun, bind_ok, lossRun, bind_ok, netRun, bind_ok]
  have treatyIn : p.val < y.treaty.length := by rw [treatyLength]; exact lt
  have paidIn : p.val < y.canada_paid.length := by rw [paidLength]; exact lt
  have zeroed : (if row.member.canada_view.taxes = true then Result.ok (y.treaty, y.canada_paid)
      else do
        let t ← taxes.us.zero
        let (_, index_mut_back) ← y.canada_paid.index_mut_usize p
        let (_, index_mut_back1) ← y.treaty.index_mut_usize p
        Result.ok (index_mut_back1 { wages := 0#u128, dividends := 0#u128, pensions := 0#u128 },
          index_mut_back t.foreign)) ⦃ r => r.1.length = x.people.length ∧ r.2.length = x.people.length ⦄ := by
    split
    · simp only [WP.spec_ok]
      exact ⟨treatyLength, paidLength⟩
    · step with us_zero_spec as ⟨t, tEq⟩
      step as ⟨old, back, oldEq, backEq⟩
      step as ⟨old1, back1, old1Eq, back1Eq⟩
      simp [backEq, back1Eq, treatyLength, paidLength]
  step with zeroed as ⟨treatyRows, paidRows, treatyRowsLen, paidRowsLen⟩
  have estimateAt := evidence.estimateAt
  unfold preparationPoolBase at estimateAt
  rw [same.paid, estimateAt, bind_ok]
  have poolRun := poolValue_ok row evidence
  refine WP.spec_bind (Pₘ := fun r => r = (evidence.estimate, row.pool)) ?_ fun kept keptEq => ?_
  · revert poolRun
    generalize evidence.estimate = est
    intro poolRun
    cases est with
    | none => simpa [preparationPoolValue] using poolRun
    | some pair =>
      obtain ⟨b, bill⟩ := pair
      simp only [preparationPoolValue] at poolRun
      obtain ⟨total, totalRun, poolRun⟩ := SalesShape.bind_success poolRun
      obtain ⟨pool, shareRun, poolRun⟩ := SalesShape.bind_success poolRun
      show (do
        let i3 ← taxes.income_total b
        let pool1 ← taxes.schedule.share bill evidence.net i3
        Result.ok (some (b, bill), pool1)) ⦃ r => r = (some (b, bill), row.pool) ⦄
      rw [totalRun, bind_ok, shareRun, bind_ok, WP.spec_ok]
      exact Result.ok_injective poolRun
  subst keptEq
  refine WP.spec_bind (Pₘ := fun linked => linked = preparedLinkedAt sales (alloc.vec.Vec.new _) p) ?_
    fun linked linkedEq => ?_
  · split
    · rename_i found
      have lt' : p.val < sales.length := by scalar_tac
      step with Slice.index_usize_spec sales p lt' as ⟨l, lEq⟩
      simp [preparedLinkedAt, lEq, List.getElem?_eq_getElem lt']
    · rename_i outside
      have : sales.length ≤ p.val := by scalar_tac
      simp [preparedLinkedAt, List.getElem?_eq_none this]
  subst linkedEq
  have usFit := row.linkedUsFits
  have caFit := row.linkedCaFits
  have longFit := row.linkedLongFits
  step with linked_gain_totals_spec _ usFit caFit longFit as ⟨givenUS, givenCA, givenLong, hUS, hCA, hLong⟩
  have usAbs := signed_total_le (preparedLinkedAt sales (alloc.vec.Vec.new _) p).val (·.us.val)
  have caAbs := signed_total_le (preparedLinkedAt sales (alloc.vec.Vec.new _) p).val (·.canada.val)
  have longAbs := signed_total_le (preparedLinkedAt sales (alloc.vec.Vec.new _) p).val (·.long.val)
  rw [← hUS] at usAbs
  rw [← hCA] at caAbs
  rw [← hLong] at longAbs
  have shortGainFit := row.shortFits.1
  have shortLossFit := row.shortFits.2
  let P : Fin x.people.length := ⟨p.val, lt⟩
  obtain ⟨_, _, _, ug, cg, _, _, _, _, _, _, ugAt, cgAt, _, _, _, _, rep0, _⟩ := tables.row P
  have ugEq : ug = row.annualUS := by
    have := row.usAt
    rw [show base.us_gain.val[p.val]? = some ug from ugAt] at this
    exact Option.some.inj this
  have cgEq : cg = row.annualCA := by
    have := row.caAt
    rw [show base.ca_gain.val[p.val]? = some cg from cgAt] at this
    exact Option.some.inj this
  subst ugEq cgEq
  have annualUSFit : row.annualUS.val.natAbs ≤ 2 ^ 50 := rep0.usGain ▸ usGainS_le hs P
  have annualCAFit : row.annualCA.val.natAbs ≤ 2 ^ 50 := rep0.caGain ▸ caGainS_le hs P
  have usGainLen := tables.us_gain_len
  have caGainLen := tables.ca_gain_len
  simp only [big] at usFit caFit longFit shortGainFit shortLossFit usAbs caAbs longAbs
  have aUS : -(2 ^ 50 : ℤ) ≤ row.annualUS.val ∧ row.annualUS.val ≤ 2 ^ 50 := by omega
  have aCA : -(2 ^ 50 : ℤ) ≤ row.annualCA.val ∧ row.annualCA.val ≤ 2 ^ 50 := by omega
  have gUS : -(2 ^ 56 : ℤ) ≤ givenUS.val ∧ givenUS.val ≤ 2 ^ 56 := by omega
  have gCA : -(2 ^ 56 : ℤ) ≤ givenCA.val ∧ givenCA.val ≤ 2 ^ 56 := by omega
  have gLong : -(2 ^ 56 : ℤ) ≤ givenLong.val ∧ givenLong.val ≤ 2 ^ 56 := by omega
  step with UScalar.hcast_inBounds_spec .I128 row.member.us_short_gain (by scalar_tac) as ⟨sg, sgEq⟩
  step with UScalar.hcast_inBounds_spec .I128 row.member.us_short_loss (by scalar_tac) as ⟨sl, slEq⟩
  step as ⟨short, shortEq⟩
  rw [same.usGain]
  step with alloc.vec.Vec.index_usize_spec base.us_gain p (by scalar_tac) as ⟨i6, i6Eq⟩
  have : i6 = row.annualUS := by
    have := List.getElem?_eq_getElem (l := base.us_gain.val) (i := p.val) (by scalar_tac)
    rw [row.usAt] at this
    exact i6Eq.trans (Option.some.inj this).symm
  subst this
  step as ⟨i7, i7Eq⟩
  step as ⟨remainingUS, remainingUSEq⟩
  rw [same.caGain]
  step with alloc.vec.Vec.index_usize_spec base.ca_gain p (by scalar_tac) as ⟨i8, i8Eq⟩
  have : i8 = row.annualCA := by
    have := List.getElem?_eq_getElem (l := base.ca_gain.val) (i := p.val) (by scalar_tac)
    rw [row.caAt] at this
    exact i8Eq.trans (Option.some.inj this).symm
  subst this
  step as ⟨remainingCA, remainingCAEq⟩
  have residualEq : (remainingUS.val, remainingCA.val, row.annualUS.val - givenLong.val) =
      preparedResidualGains (preparedLinkedAt sales (alloc.vec.Vec.new _) p) row.member row.annualUS row.annualCA := by
    simp [preparedResidualGains, remainingUSEq, i7Eq, shortEq, sgEq, slEq, hUS, remainingCAEq, hCA, hLong]
  refine WP.spec_bind (residual_spec remainingUS remainingCA row.annualUS givenLong (by scalar_tac))
    fun residual residualRead => ?_
  rw [residualEq] at residualRead
  refine WP.spec_bind (classify_prepared_spec _ residual _ row.member.facts.status.resident_in_canada row.pool
    residualRead row.classifier) fun classifiedRow classifiedRead => ?_
  obtain ⟨crow, weight, positive⟩ := classifiedRow
  obtain ⟨positiveEq, classifiedEq⟩ := classifiedRead
  have rowTotal := classified_total crow weight _ _ _ _ classifiedEq
  have dispositionsFit := preparedDispositions_us (preparedLinkedAt sales (alloc.vec.Vec.new _) p)
    (preparedResidualGains (preparedLinkedAt sales (alloc.vec.Vec.new _) p) row.member row.annualUS row.annualCA)
  rw [← rowTotal] at dispositionsFit
  have residualUS : (preparedResidualGains (preparedLinkedAt sales (alloc.vec.Vec.new _) p) row.member row.annualUS
      row.annualCA).1.natAbs ≤ 2 ^ 58 := by
    simp only [preparedResidualGains]
    rw [← hUS]
    omega
  have carriedFit := small_losses hs P
  have memberEq : x.people.val[p.val] = row.member := by
    have := row.memberAt
    rw [List.getElem?_eq_getElem lt] at this
    exact Option.some.inj this
  rw [show x.people.val[P.val]'(by simp) = row.member from memberEq] at carriedFit
  obtain ⟨carryShort, carryLong, -⟩ := carriedFit
  have lossFit : crow.foreign_loss.val + crow.domestic_loss.val ≤ 2 ^ 59 := by omega
  let carry := row.member.carried.us_losses.short.val + row.member.carried.us_losses.long.val
  let abroad := row.member.facts.status.resident_in_canada
  refine WP.spec_bind (Pₘ := fun r : U128 × U128 =>
      r.1.val = crow.foreign_loss.val + (if abroad then carry else 0) ∧
        r.2.val = crow.domestic_loss.val + (if abroad then 0 else carry)) ?_ fun losses lossesEq => ?_
  · split
    · step as ⟨c, cEq⟩
      step as ⟨fl, flEq⟩
      simp [flEq, cEq, carry]
    · step as ⟨c, cEq⟩
      step as ⟨dl, dlEq⟩
      simp [dlEq, cEq, carry]
  obtain ⟨foreignLoss, domesticLoss⟩ := losses
  have weightFit : weight.val ≤ positive.val := by
    let disp := preparedDispositions (preparedLinkedAt sales (alloc.vec.Vec.new _) p)
      (projectedResidual (preparedResidualGains (preparedLinkedAt sales (alloc.vec.Vec.new _) p) row.member
        row.annualUS row.annualCA))
    have := (StockSales.classifyAll_bounds row.member.facts.status.resident_in_canada row.pool.val
      (disp.map (·.canada.toNat)).sum disp {}).2.1
    rw [← classifiedEq] at this
    rw [positiveEq]
    simpa [classified, disp] using this
  have positiveFit : positive.val ≤ big := positiveEq ▸ row.classifier.fitsCA.trans (by simp [big])
  have netFit := evidence.netSmall
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun paidAfter _ => ?_
  · have incomeSmall := evidence.incomeSmall
    have billSmall := evidence.billSmall
    have totalSmall := evidence.totalSmall
    revert incomeSmall billSmall totalSmall
    generalize evidence.estimate = est
    intro incomeSmall billSmall totalSmall
    cases est with
    | none => simp
    | some pair =>
      obtain ⟨b, bill⟩ := pair
      have small := incomeSmall (b, bill) (by simp)
      have billLe := billSmall (b, bill) (by simp)
      have totalLe := totalSmall (b, bill) (by simp)
      dsimp only at billLe totalLe
      have fits : evidence.net.val * min weight.val positive.val ≤ U128.max := by
        have := Nat.mul_le_mul netFit
          (le_trans (Nat.min_le_right weight.val positive.val) positiveFit)
        simp only [big, U128.max_eq] at this ⊢
        omega
      step with canadian_part_spec evidence.net weight positive fits as ⟨caPart, caPartEq⟩
      have caLe : caPart.val ≤ evidence.net.val := caPartEq ▸ share_le _ _ _
      step as ⟨treatyPart, treatyPartEq⟩
      step as ⟨old, back, oldEq, backEq⟩
      have apportioned : usIncomeWithin big { b with gains := { b.gains with canada := caPart, resourced := treatyPart } } :=
        ⟨small.wages, small.interest, small.dividends,
          ⟨small.gains.1, show caPart.val ≤ big by omega, show treatyPart.val ≤ big by omega⟩, small.pensions,
          small.benefits⟩
      have apportionedFits : bill.val *
          (income { b with gains := { b.gains with canada := caPart, resourced := treatyPart } }).total ≤
            U128.max := by
        have total := apportioned_total_le b caPart treatyPart
        generalize (income { b with gains := { b.gains with canada := caPart, resourced := treatyPart } }).total = T
          at total ⊢
        have product := Nat.mul_le_mul billLe (show T ≤ 2 ^ 52 by omega)
        rw [U128.max_eq]
        omega
      step with tax_on_wide_spec bill _ .Passive .Canada apportioned apportionedFits as ⟨t1, t1Eq⟩
      step with tax_on_wide_spec bill _ .Passive .Resourced apportioned apportionedFits as ⟨t2, t2Eq⟩
  have gainIn : p.val < y.gain_at.length := by rw [gainLength]; exact lt
  step as ⟨oldSource, sourceBack, oldSourceEq, sourceBackEq⟩
  let prepared : taxes.returns.Year1 :=
    { xs_us := y.xs_us, paid := base.paid, us_gain := base.us_gain, ca_gain := base.ca_gain,
      filed := base.filed, gain_at := sourceBack taxes.Source.Us, treaty := treatyRows, canada_paid := paidAfter }
  have stable : FilingTablesUnchanged base prepared := ⟨rfl, same.xsUS, rfl, rfl, rfl⟩
  have newLength : prepared.gain_at.length = x.people.length := by
    simp [prepared, sourceBackEq, gainLength]
  let common : AssemblyView x g ca :=
    ⟨x.paid, Stages.Views.common (paidS x), caGainS x g ca, rfl, fun _ => rfl, fun _ => rfl⟩
  step with received_of_with_gain_spec (ctx := common) hv hs hd tables stable p lt newLength as ⟨raw, valid, within, within50, rawEq⟩
  have readSource : prepared.gain_at.val[p.val]'(by change p.val < prepared.gain_at.length; rw [newLength]; exact lt) =
      .Us := by
    simp [prepared, sourceBackEq]
  rw [readSource] at rawEq
  step with member_totals_spec x.us_figures.limits raw valid (small_usFigures hs).limits within as ⟨t, tEq⟩
  have totalsEq := tEq
  rw [← limits_eq hd, rawEq] at totalsEq
  have cells := us_received_totals_within us.rates.limits raw valid within50
  rw [rawEq] at cells
  have foreignCell (c : taxes.us.Category) (s' : taxes.Source) :
      (baskets t.foreign) (category c) (source s') ≤ 16 * 2 ^ 50 + 1 := by
    have := cells.foreign (category c) (source s')
    rw [← totalsEq] at this
    exact this
  have usCell := foreignCell .Passive .Us
  have caCell := foreignCell .Passive .Canada
  have trCell := foreignCell .Passive .Resourced
  simp only [baskets, perCategory, amounts, perSource, category, source] at usCell caCell trCell
  step with to_nat_spec row.annualUS as ⟨i11, i11Eq⟩
  step with UScalar.cast_inBounds_spec .U128 row.member.us_short_gain (by scalar_tac) as ⟨i12, i12Eq⟩
  have i11Le : i11.val ≤ 2 ^ 50 := by rw [i11Eq]; omega
  have i12Le : i12.val ≤ 2 ^ 56 := by rw [i12Eq]; exact shortGainFit
  step as ⟨old, oldEq⟩
  have covers : old.val ≤ t.foreign.passive.us.val := by
    have foreignEq := congrArg (fun t => t.foreign .passive .us) totalsEq
    simp only [totals, baskets, perCategory, amounts, perSource] at foreignEq
    rw [foreignEq]
    have gains := gains_le_foreignIn (receiveWithGain (g := g) (us := us) P .us).income .us
    have shortEq : row.member.us_short_gain.val = (g.usShort (input x).year P).toNat := by
      rw [← memberEq]; exact (hd.shortGain P).symm
    rw [oldEq, i11Eq, i12Eq, shortEq, rep0.usGain]
    simp only [US.Received.totals, receiveWithGain, Returns.usReceived, source, and_self, ↓reduceIte,
      reduceCtorEq] at gains ⊢
    have key : ∀ a b c d e : ℕ, a ≤ b → a + e ≤ b - 0 + c + d + e := by omega
    exact key _ _ _ _ _ gains
  step as ⟨i13, i13Eq⟩
  have gainsLe : crow.domestic_gain.val ≤ 2 ^ 59 ∧ crow.canadian_gain.val ≤ 2 ^ 59 ∧
      crow.treaty_gain.val ≤ 2 ^ 59 := by omega
  step as ⟨i14, i14Eq⟩
  step as ⟨i15, i15Eq⟩
  step as ⟨i16, i16Eq⟩
  step as ⟨basis1, basis1Eq⟩
  step as ⟨rows1, rows1Eq⟩
  step as ⟨p1, p1Eq⟩
  simp

/-! ## The specification's Canadian base and tax by category -/

theorem income_total_eq (i j : Income) (other : ∀ k, k ≠ .gains → ∀ s, i.amount k s = j.amount k s)
    (gains : i.amount .gains .us + i.amount .gains .canada + i.amount .gains .resourced =
      j.amount .gains .us + j.amount .gains .canada + j.amount .gains .resourced) : i.total = j.total := by
  simp only [Income.total, Income.sum, Kind.all, Source.all, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, ite_true]
  simp (disch := decide) only [other]
  omega

theorem taxOn_eq (tax : ℕ) (i j : Income) (c : US.Category) (s : Source)
    (cells : ∀ k, US.category k = c → i.amount k s = j.amount k s) (totals : i.total = j.total) :
    US.taxOn tax i c s = US.taxOn tax j c s := by
  have same : US.foreignIn i c s = US.foreignIn j c s := by
    simp only [US.foreignIn, Income.sum, Kind.all, Source.all, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    cases c <;> cases s <;> simp (disch := decide) [US.category, cells]
  unfold US.taxOn
  rw [same, totals]


/-- The preliminary Canadian base, which places the year's gain where the
annual test sources it. -/
abbrev annualBase (P : Fin x.people.length) : Income :=
  Stages.At.base g us ca (Stages.Views.common (paidS x)) (usGainS x g us) (caGainS x g ca) (input x).carried P

/-- The specification's Canadian base, which splits the gain as the sales
source it. -/
abbrev salesBase (P : Fin x.people.length) : Income :=
  Returns.Stage.base g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried P

theorem bases_other (P : Fin x.people.length) (k : Kind) (hk : k ≠ .gains) (s : Source) :
    (annualBase (g := g) (us := us) (ca := ca) P).amount k s = (salesBase (g := g) (us := us) (ca := ca) P).amount k s := by
  simp only [annualBase, salesBase, Stages.At.base, Returns.Stage.base, Income.withGains, Returns.caBaseAt, hk,
    ↓reduceIte]
  rfl

theorem bases_total (P : Fin x.people.length) :
    (annualBase (g := g) (us := us) (ca := ca) P).total = (salesBase (g := g) (us := us) (ca := ca) P).total := by
  refine income_total_eq _ _ (bases_other P) ?_
  have ordinary := share_le (Returns.Stage.netGain g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).carried P)
    (Returns.Stage.classified g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried P).canadianWeight
    (Returns.Stage.positive (year := (input x).year) g (usGainS x g us) (caGainS x g ca) (input x).sales P)
  simp only [annualBase, salesBase, Stages.At.base, Returns.Stage.base, Income.withGains, Returns.caBaseAt, ↓reduceIte]
  have net : Stages.At.netGain g us ca (Stages.Views.common (paidS x)) (usGainS x g us) (caGainS x g ca)
      (input x).carried P = Returns.Stage.netGain g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).carried P :=
    rfl
  rw [net]
  generalize Stages.At.gainAt g us ca (Stages.Views.common (paidS x)) (usGainS x g us) (caGainS x g ca)
    (input x).carried P = place
  cases place <;> simp only [reduceCtorEq, ↓reduceIte] <;> omega

theorem treaty_stage (P : Fin x.people.length) (k : Kind) (hk : k ≠ .gains) :
    Stages.At.treaty g us ca (Stages.Views.common (paidS x)) (usGainS x g us) (caGainS x g ca) (input x).carried P k =
      (Returns.Stage.usCredit g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried P k).1 := by
  unfold Stages.At.treaty Stages.At.canadaOn Returns.Stage.usCredit Returns.usTreatyCredit Returns.translatedTaxShare
  rw [bases_other P k hk .us, bases_total P]
  rfl

theorem left_stage (P : Fin x.people.length) (k : Kind) (hk : k ≠ .gains) :
    Stages.At.left g us ca (Stages.Views.common (paidS x)) (usGainS x g us) (caGainS x g ca) (input x).carried P k =
      (Returns.Stage.usCredit g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried P k).2 := by
  unfold Stages.At.left Stages.At.canadaOn Returns.Stage.usCredit Returns.usTreatyCredit Returns.translatedTaxShare
  rw [bases_other P k hk .us, bases_total P]
  rfl

/-- What the first pass leaves of a member's Canadian tax by category and
source: the preliminary row (none for a person Canada does not tax), with the
two passive foreign cells replaced on a positive estimate (`salePaidMember`). -/
def modelPaid (taxes : Bool) (old : US.Category → Source → ℕ) (estimate : Option (Income × ℕ))
    (net weight positive : ℕ) : US.Category → Source → ℕ :=
  let initial := if taxes then old else fun _ _ => 0
  match estimate with
  | none => initial
  | some (b, bill) => estimatedSalePaid initial b bill net weight positive

private theorem total_fromUS_congr (f h : Kind → ℕ) (c : US.Category) (same : ∀ k, k ≠ .gains → f k = h k) :
    total (Returns.fromUS.filter (US.category · = c)) f = total (Returns.fromUS.filter (US.category · = c)) h := by
  cases c <;> simp [total, Returns.fromUS, US.category, same]

/-- The preliminary row's cells that the sales do not replace are the
specification's. -/
theorem annual_paid_cell (P : Fin x.people.length) (c : US.Category) (s : Source)
    (kept : s = .us ∨ c = .general ∨
      Stages.At.netGain g us ca (Stages.Views.common (paidS x)) (usGainS x g us) (caGainS x g ca) (input x).carried P = 0) :
    Stages.At.canadaPaid g us ca (Stages.Views.common (paidS x)) (usGainS x g us) (caGainS x g ca) (input x).carried P c s =
      if s = .us then total (Returns.fromUS.filter (US.category · = c)) fun k =>
        (Returns.Stage.usCredit g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried P k).2
      else US.taxOn (Returns.Stage.before g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).carried P)
        (salesBase (g := g) (us := us) (ca := ca) P) c s := by
  unfold Stages.At.canadaPaid
  split
  · exact total_fromUS_congr _ _ c (left_stage P)
  · rename_i notUS
    refine taxOn_eq _ _ _ c s ?_ (bases_total P)
    intro k category
    by_cases gains : k = .gains
    · subst gains
      have passive : c = .passive := category.symm
      simp only [passive, reduceCtorEq, false_or, notUS] at kept
      have net : Returns.Stage.netGain g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).carried P = 0 := kept
      simp only [salesBase, Stages.At.base, Returns.Stage.base, Income.withGains, Returns.caBaseAt,
        ↓reduceIte, kept, net]
      cases s <;> simp [share] at notUS ⊢
    · exact bases_other P k gains s

theorem income_ext {i j : Income} (cells : ∀ k s, i.amount k s = j.amount k s) : i = j := by
  cases i; cases j
  congr
  funext k s
  exact cells k s

/-- **On a positive estimate the income the sales' tax is shared by is the
specification's base**: the Canadian part of the inclusion as the sales'
ordinary weight bears, the rest re-sourced, and the dividends from the US
less the s. 20(11) deduction. -/
theorem apportioned_stage (P : Fin x.people.length) :
    let filed := Stages.At.filed g us ca (Stages.Views.common (paidS x)) (usGainS x g us) (caGainS x g ca) (input x).carried P
    let net := Returns.netCapital filed
    let gross := Returns.caBaseAt g P (Stages.xsCA g ca (paidS x) P) (Stages.xsCA g ca (paidS x) P) net .canada 0
    let canadian := share net
      (Returns.Stage.classified g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried P).canadianWeight
      (Returns.Stage.positive (year := (input x).year) g (usGainS x g us) (caGainS x g ca) (input x).sales P)
    salePaidIncome (dispositionBase gross filed.foreign) canadian (net - canadian) =
      salesBase (g := g) (us := us) (ca := ca) P := by
  intro filed net gross canadian
  refine income_ext fun k s => ?_
  by_cases gains : k = .gains
  · subst gains
    cases s <;> simp [salePaidIncome, dispositionBase, gross, Returns.caBaseAt, salesBase, Returns.Stage.base,
      Income.withGains, canadian, net, filed] <;> rfl
  · have notGains : (salePaidIncome (dispositionBase gross filed.foreign) canadian (net - canadian)).amount k s =
        (dispositionBase gross filed.foreign).amount k s := by
      cases k <;> first | exact absurd rfl gains | (cases s <;> rfl)
    rw [notGains]
    simp only [dispositionBase, gross, Returns.caBaseAt, salesBase, Returns.Stage.base, Income.withGains, gains,
      ↓reduceIte]
    by_cases dividends : k = .dividends ∧ s = .us
    · obtain ⟨rfl, rfl⟩ := dividends
      simp only [and_self, ↓reduceIte, reduceCtorEq, false_and]
      have foreign : filed.foreign = total Returns.fromUS (fun k => (Returns.caBaseAt g P (Stages.xsCA g ca (paidS x) P)
          (Stages.xsCA g ca (paidS x) P) 0 .canada 0).amount k .us) -
          Returns.Stage.deducted g us ca (paidS x) (usGainS x g us) (input x).carried P := rfl
      have xs : Returns.Stage.xsCA g ca (paidS x) P = Stages.xsCA g ca (paidS x) P := rfl
      simp only [total, Returns.fromUS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Returns.caBaseAt,
        reduceCtorEq, ↓reduceIte, and_true, Nat.sub_zero, Nat.add_zero] at foreign
      simp only [total] at foreign ⊢
      rw [foreign, xs]
      generalize Returns.Stage.deducted g us ca (paidS x) (usGainS x g us) (input x).carried P = d
      omega
    · simp only [dividends, ↓reduceIte, Nat.sub_zero]
      rfl

/-- **The first pass's Canadian tax by category and source is the
specification's** (`Returns.Stage.canadaPaid`). -/
theorem paid_stage (P : Fin x.people.length) :
    let filed := Stages.At.filed g us ca (Stages.Views.common (paidS x)) (usGainS x g us) (caGainS x g ca) (input x).carried P
    modelPaid (Returns.Stage.taxes g ca P)
        (Stages.At.canadaPaid g us ca (Stages.Views.common (paidS x)) (usGainS x g us) (caGainS x g ca) (input x).carried P)
        (annualDispositionEstimate g P (Stages.xsCA g ca (paidS x) P) (Stages.xsCA g ca (paidS x) P) ca.rates filed
          (Returns.Stage.taxes g ca P))
        (Returns.netCapital filed)
        (Returns.Stage.classified g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried P).canadianWeight
        (Returns.Stage.positive (year := (input x).year) g (usGainS x g us) (caGainS x g ca) (input x).sales P) =
      Returns.Stage.canadaPaid g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried P := by
  intro filed
  funext c s
  unfold modelPaid Returns.Stage.canadaPaid annualDispositionEstimate
  cases taxes : Returns.Stage.taxes g ca P
  · simp
  · by_cases zero : Returns.netCapital filed = 0
    · simp only [zero, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact annual_paid_cell P c s (Or.inr (Or.inr zero))
    · have positive : (Returns.netCapital filed != 0) = true := by simpa using zero
      simp only [Bool.true_and, positive, ↓reduceIte, estimatedSalePaid]
      rw [apportioned_stage P]
      cases c <;> cases s <;> simp only [salePaidReplace, reduceCtorEq, ↓reduceIte]
      · exact annual_paid_cell P _ _ (Or.inl rfl)
      · rfl
      · rfl
      · exact annual_paid_cell P _ _ (Or.inl rfl)
      · exact annual_paid_cell P _ _ (Or.inr (Or.inl rfl))
      · exact annual_paid_cell P _ _ (Or.inr (Or.inl rfl))

/-! ## Each member's dispositions are small -/

theorem small_member (hs : (input x).Small) (p : Fin (input x).people) :
    total ((input x).usGains p) (·.gain.natAbs) + (input x).usShortGain p + (input x).usShortLoss p +
      total ((input x).sales p) Engine.Input.saleSize ≤ 2 ^ 50 := by
  have := hs.size
  simp only [Engine.Input.size, bound_eq] at this
  have := total_le_of_mem (fun p => total ((input x).usGains p) (·.gain.natAbs) +
    total ((input x).canadaGains p) (·.gain.natAbs) + Engine.Input.carrySize ((input x).carried p) +
      (input x).withheld p + (input x).usCurrencyLoss p + (input x).usCurrencyGain p +
        (input x).usShortGain p + (input x).usShortLoss p + total ((input x).sales p) Engine.Input.saleSize)
      (List.mem_finRange p)
  omega

/-- What the Rust links to a member is what the specification reads of them. -/
theorem linked_read (p : Fin x.people.length) (q : Usize) (index : q.val = p.val) :
    (preparedLinkedAt (alloc.vec.Vec.deref x.sales) (alloc.vec.Vec.new _) q).val.map disposition =
      (input x).sales p := by
  have same : (alloc.vec.Vec.deref x.sales).val = alloc.vec.Vec.val x.sales := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  simp only [preparedLinkedAt, same, input, index]
  cases x.sales.val[p.val]? <;> rfl

private theorem total_eq_sum {α : Type} (l : List α) (f : α → ℕ) : total l f = (l.map f).sum := rfl

theorem linked_bounds (hs : (input x).Small) (p : Fin x.people.length)
    (linked : alloc.vec.Vec taxes.returns.sales.Sale) (read : linked.val.map disposition = (input x).sales p) :
    (linked.val.map (·.us.val.natAbs)).sum + (linked.val.map (·.canada.val.natAbs)).sum +
      (linked.val.map (·.long.val.natAbs)).sum ≤ total ((input x).sales p) Engine.Input.saleSize ∧
    (∀ s ∈ linked.val, ∀ a ∈ s.paid_us, a.val ≤ total ((input x).sales p) Engine.Input.saleSize) ∧
    linked.val.length < 2 ^ 31 := by
  have count := hs.sales p
  rw [← read] at count ⊢
  simp only [List.length_map] at count
  refine ⟨?_, ?_, count⟩
  · rw [total_eq_sum, List.map_map]
    have : ∀ l : List taxes.returns.sales.Sale,
        (l.map (·.us.val.natAbs)).sum + (l.map (·.canada.val.natAbs)).sum + (l.map (·.long.val.natAbs)).sum ≤
          (l.map (Engine.Input.saleSize ∘ disposition)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp, Engine.Input.saleSize, disposition] at ih ⊢
        omega
    exact this linked.val
  · intro sale listed amount paid
    have each := total_le_of_mem Engine.Input.saleSize (List.mem_map_of_mem (f := disposition) listed)
    have : amount.val ≤ Engine.Input.saleSize (disposition sale) := by
      rw [Option.mem_def] at paid
      simp [Engine.Input.saleSize, disposition, paid]
    omega

theorem member_read (P : Fin x.people.length) (p : Usize) (index : p.val = P.val)
    (member : taxes.returns.Person) (memberAt : x.people.val[p.val]? = some member) :
    member.us_short_gain.val = (input x).usShortGain P ∧ member.us_short_loss.val = (input x).usShortLoss P := by
  rw [index, List.getElem?_eq_some_iff] at memberAt
  obtain ⟨_, eq⟩ := memberAt
  constructor <;> simp [input, eq]

theorem prepared_bounds (hs : (input x).Small) (P : Fin x.people.length)
    (p : Usize) (index : p.val = P.val) (member : taxes.returns.Person)
    (memberAt : x.people.val[p.val]? = some member) (annualUS annualCA : I128)
    (usLe : annualUS.val.natAbs ≤ 2 ^ 50) (caLe : annualCA.val.natAbs ≤ 2 ^ 50)
    (pool : U128) (poolLe : pool.val ≤ 2 ^ 75)
    (linked : alloc.vec.Vec taxes.returns.sales.Sale) (read : linked.val.map disposition = (input x).sales P) :
    PreparedClassificationBounds linked
      (projectedResidual (preparedResidualGains linked member annualUS annualCA)) pool := by
  obtain ⟨sizes, paidLe, count⟩ := linked_bounds hs P linked read
  have size := small_member hs P
  have usAbs := signed_total_le linked.val (·.us.val)
  have caAbs := signed_total_le linked.val (·.canada.val)
  obtain ⟨shortGain, shortLoss⟩ := member_read P p index member memberAt
  have sumUS := preparedDispositions_us linked (preparedResidualGains linked member annualUS annualCA)
  have each : ∀ l : List taxes.returns.sales.Sale,
      ((l.map disposition).map (·.canada.toNat)).sum ≤ (l.map (·.canada.val.natAbs)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, disposition] at ih ⊢
      omega
  have linkedCA := each linked.val
  have sumCA : ((preparedDispositions linked (projectedResidual (preparedResidualGains linked
      member annualUS annualCA))).map (·.canada.toNat)).sum ≤
      (linked.val.map (·.canada.val.natAbs)).sum +
        (annualCA.val - (linked.val.map (·.canada.val)).sum).natAbs := by
    unfold preparedDispositions projectedResidual preparedResidualGains
    split <;> simp only [Option.toList_none, Option.toList_some, List.append_nil, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega
  have first : (preparedResidualGains linked member annualUS annualCA).1 =
      ((input x).usShortGain P : ℤ) - (input x).usShortLoss P + annualUS.val - (linked.val.map (·.us.val)).sum := by
    rw [← shortGain, ← shortLoss]
    rfl
  rw [first] at sumUS
  have lengths : (preparedDispositions linked (projectedResidual (preparedResidualGains linked
      member annualUS annualCA))).length ≤ linked.val.length + 1 := by
    unfold preparedDispositions projectedResidual
    split <;> simp
  refine ⟨?_, ?_, ?_, poolLe, ?_⟩
  · rw [U128.max_eq]
    omega
  · omega
  · have : linked.val.length + 1 ≤ Usize.max := by scalar_tac
    omega
  · intro s listed a observed
    have twoFifty : (2 : ℕ) ^ 50 ≤ big := by simp [big]
    unfold preparedDispositions projectedResidual at listed
    split at listed
    · simp only [Option.toList_none, List.append_nil, List.mem_map] at listed
      obtain ⟨sale, mem, rfl⟩ := listed
      have hpaid : ∃ b ∈ sale.paid_us, b.val = a := by
        cases h : sale.paid_us <;> simp_all [disposition]
      obtain ⟨b, bmem, rfl⟩ := hpaid
      exact (paidLe sale mem b bmem).trans (by omega)
    · simp only [Option.toList_some, List.mem_append, List.mem_map, List.mem_singleton] at listed
      rcases listed with ⟨sale, mem, rfl⟩ | rfl
      · have hpaid : ∃ b ∈ sale.paid_us, b.val = a := by
          cases h : sale.paid_us <;> simp_all [disposition]
        obtain ⟨b, bmem, rfl⟩ := hpaid
        exact (paidLe sale mem b bmem).trans (by omega)
      · simp at observed

/-! ## The first pass's rows are the specification's -/

theorem member_at (P : Fin x.people.length) (p : Usize) (index : p.val = P.val)
    (member : taxes.returns.Person) (memberAt : x.people.val[p.val]? = some member) :
    x.people.val[P.val]'(by simp) = member := by
  rw [index, List.getElem?_eq_some_iff] at memberAt
  exact memberAt.2

theorem pool_stage (hd : (input x).Describes g us ca) (P : Fin x.people.length) (p : Usize) (index : p.val = P.val)
    (member : taxes.returns.Person) (memberAt : x.people.val[p.val]? = some member) :
    annualDispositionPool g P (Stages.xsCA g ca (paidS x) P) (Stages.xsCA g ca (paidS x) P) ca.rates
        (Stages.At.filed g us ca (Stages.Views.common (paidS x)) (usGainS x g us) (caGainS x g ca) (input x).carried P)
        member.canada_view.taxes =
      Returns.Stage.pool g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).carried P := by
  have taxes : member.canada_view.taxes = Returns.Stage.taxes g ca P := by
    unfold Returns.Stage.taxes
    rw [caView_eq hd P, member_at P p index member memberAt]
    rfl
  refine (annualDispositionPool_stages g us ca (Stages.Views.common (paidS x)) (usGainS x g us) (caGainS x g ca)
    (input x).carried P member.canada_view.taxes).trans ?_
  rw [taxes]
  rfl

theorem dispositions_stage (hd : (input x).Describes g us ca) (P : Fin x.people.length) (p : Usize)
    (index : p.val = P.val) (member : taxes.returns.Person) (memberAt : x.people.val[p.val]? = some member)
    (linked : alloc.vec.Vec taxes.returns.sales.Sale) (read : linked.val.map disposition = (input x).sales P)
    (annualUS annualCA : I128) (usEq : annualUS.val = usGainS x g us P) (caEq : annualCA.val = caGainS x g ca P) :
    preparedDispositions linked (projectedResidual (preparedResidualGains linked member annualUS annualCA)) =
      Returns.Stage.dispositions (year := (input x).year) g (usGainS x g us) (caGainS x g ca) (input x).sales P := by
  have short : g.usShort (input x).year P = (member.us_short_gain.val : ℤ) - member.us_short_loss.val := by
    have gain := hd.shortGain P
    have loss := hd.shortLoss P
    obtain ⟨shortGain, shortLoss⟩ := member_read P p index member memberAt
    rw [← shortGain] at gain
    rw [← shortLoss] at loss
    omega
  unfold Returns.Stage.dispositions preparedDispositions projectedResidual preparedResidualGains StockSales.residual
  rw [read, short, ← usEq, ← caEq]
  have us : (linked.val.map (·.us.val)).sum = (((input x).sales P).map (·.us)).sum := by
    rw [← read, List.map_map]; rfl
  have ca : (linked.val.map (·.canada.val)).sum = (((input x).sales P).map (·.canada)).sum := by
    rw [← read, List.map_map]; rfl
  have long : (linked.val.map (·.long.val)).sum = (((input x).sales P).map (·.long)).sum := by
    rw [← read, List.map_map]; rfl
  rw [us, ca, long]
  by_cases zero : (member.us_short_gain.val : ℤ) - member.us_short_loss.val + annualUS.val -
      (((input x).sales P).map (·.us)).sum = 0 ∧ annualCA.val - (((input x).sales P).map (·.canada)).sum = 0
  · simp only [zero, ↓reduceIte, Option.toList_none, and_self]
  · simp only [Prod.mk.injEq, zero, ↓reduceIte, Option.toList_some]

theorem sourced_stage (hd : (input x).Describes g us ca) (P : Fin x.people.length) (p : Usize)
    (index : p.val = P.val) (member : taxes.returns.Person) (memberAt : x.people.val[p.val]? = some member)
    (linked : alloc.vec.Vec taxes.returns.sales.Sale) (read : linked.val.map disposition = (input x).sales P)
    (annualUS annualCA : I128) (usEq : annualUS.val = usGainS x g us P) (caEq : annualCA.val = caGainS x g ca P) :
    preparedMemberSummaryAtValue member linked annualUS annualCA
        (Returns.Stage.pool g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).carried P) =
      Returns.Stage.sourced g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried P := by
  have same := member_at P p index member memberAt
  have abroad : g.abroad P = member.facts.status.resident_in_canada := by
    rw [abroad_eq hd P, same]
  have carriedEq : (input x).carried P = carry member.carried := by
    simp only [input, same]
  have dispositions := dispositions_stage hd P p index member memberAt linked read annualUS annualCA usEq caEq
  unfold preparedMemberSummaryAtValue Returns.Stage.sourced Returns.Stage.classified Returns.Stage.positive
  rw [dispositions, abroad, carriedEq]
  rfl

theorem pool_le (P : Fin x.people.length) :
    Returns.Stage.pool g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).carried P ≤
      Stages.At.before g us ca (Stages.Views.common (paidS x)) (usGainS x g us) (caGainS x g ca) (input x).carried P := by
  unfold Returns.Stage.pool
  split
  · exact share_le _ _ _
  · exact Nat.zero_le _

theorem salePaidMember_model {input paid sales base p expected}
    (row : SaleSummaryAtInputs input paid sales base p expected)
    (evidence : SalePaidAtInputs input paid base p row.member) (old : US.Category → Source → ℕ) :
    salePaidMember row evidence old = modelPaid row.member.canada_view.taxes old
      (evidence.estimate.map fun (b, bill) => (income b, bill.val)) evidence.net.val
      row.classification.canadianWeight row.positiveCanadian := by
  unfold salePaidMember modelPaid
  cases evidence.estimate <;> rfl

/-- **Each member's first pass has what it needs**: its row of the
classifier, the inputs of the share of Canada's tax its sales bear, and
the specification's row of that tax by category and source. -/
theorem member_ready (hs : (input x).Small) (hd : (input x).Describes g us ca) {base : taxes.returns.Year1}
    (tables : TablesRep x g us ca base) (P : Fin x.people.length) (p : Usize) (index : p.val = P.val) :
    ∃ row : SaleSummaryAtInputs x x.paid (alloc.vec.Vec.deref x.sales) base p
        (Returns.Stage.sourced g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales
          (input x).carried P),
      ∃ evidence : SalePaidAtInputs x x.paid base p row.member,
        base.canada_paid.val[p.val]?.map (salePaidMember row evidence ∘ baskets) =
          some (Returns.Stage.canadaPaid g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales
            (input x).carried P) := by
  let member := x.people.val[P.val]'(by simp)
  have memberAt : x.people.val[p.val]? = some member := by
    rw [index]; exact List.getElem?_eq_getElem _
  obtain ⟨_, _, _, annualUS, annualCA, _, _, _, cp, _, _, usAt, caAt, _, _, _, cpAt, first, second⟩ := tables.row P
  rw [← index] at usAt caAt cpAt
  have usEq : annualUS.val = usGainS x g us P := first.usGain
  have caEq : annualCA.val = caGainS x g ca P := first.caGain
  have read := linked_read P p index
  obtain ⟨sizes, _, _⟩ := linked_bounds hs P _ read
  have size := small_member hs P
  have short := small_short hs P
  have twoFifty : (2 : ℕ) ^ 50 ≤ big := by simp [big]
  obtain ⟨poolSpec, evidence⟩ := preparationPoolAt_common_and_paid_spec hs hd tables P p index member memberAt
  rw [pool_stage hd P p index member memberAt] at poolSpec
  obtain ⟨pool, poolAt, poolEq⟩ := preparationPoolAt_value poolSpec
  have poolLe : pool.val ≤ 2 ^ 75 := by
    rw [poolEq]; exact (pool_le P).trans second.before
  obtain ⟨evidence, netEq, estimateEq⟩ := evidence
  let row : SaleSummaryAtInputs x x.paid (alloc.vec.Vec.deref x.sales) base p
      (Returns.Stage.sourced g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales
        (input x).carried P) :=
    ⟨member, annualUS, annualCA, pool, memberAt, usAt, caAt, poolAt, ⟨short.1.trans twoFifty, short.2.trans twoFifty⟩,
      by omega, by omega, by omega,
      prepared_bounds hs P p index member memberAt annualUS annualCA
        (by rw [usEq]; exact usGainS_le hs P) (by rw [caEq]; exact caGainS_le hs P) pool poolLe _ read,
      by
        have summary := sourced_stage hd P p index member memberAt _ read annualUS annualCA usEq caEq
        rw [← poolEq] at summary
        exact summary⟩
  refine ⟨row, evidence, ?_⟩
  rw [cpAt, Option.map_some, Function.comp_apply, salePaidMember_model, second.canadaPaid]
  have dispositions := dispositions_stage hd P p index member memberAt _ read annualUS annualCA usEq caEq
  have taxes : member.canada_view.taxes = Returns.Stage.taxes g ca P := by
    unfold Returns.Stage.taxes
    rw [caView_eq hd P]
    rfl
  have abroad : g.abroad P = member.facts.status.resident_in_canada := abroad_eq hd P
  have positive : row.positiveCanadian =
      Returns.Stage.positive (year := (input x).year) g (usGainS x g us) (caGainS x g ca) (input x).sales P := by
    unfold SaleSummaryAtInputs.positiveCanadian SaleSummaryAtInputs.dispositions Returns.Stage.positive
    exact congrArg (fun l => (l.map (·.canada.toNat)).sum) dispositions
  have classified : row.classification =
      Returns.Stage.classified g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried P := by
    unfold SaleSummaryAtInputs.classification Returns.Stage.classified
    rw [positive]
    unfold SaleSummaryAtInputs.dispositions
    rw [dispositions, ← abroad]
    exact congrArg (fun v => StockSales.classifyAll _ v _ _) poolEq
  have rowTaxes : row.member.canada_view.taxes = Returns.Stage.taxes g ca P := taxes
  rw [rowTaxes, estimateEq, netEq, classified, positive, taxes]
  exact congrArg some (paid_stage P)

/-! ## The first pass finishes -/

theorem loop_ok {α β : Type} (body : α → Result (ControlFlow α β)) (inv : α → Prop) (post : β → Prop)
    (measure : α → ℕ)
    (step : ∀ a, inv a → ∃ out, body a = .ok out ∧
      match out with
      | .done b => post b
      | .cont b => inv b ∧ measure b < measure a) :
    ∀ a, inv a → ∃ out, loop body a = .ok out ∧ post out := by
  intro a hi
  induction h : measure a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    obtain ⟨out, run, next⟩ := step a hi
    rw [loop.eq_1, run, bind_ok]
    cases out with
    | done final => exact ⟨final, rfl, next⟩
    | cont b => exact ih (measure b) (h ▸ next.2) b next.1 rfl

theorem first_pass_ok (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {base : taxes.returns.Year1} (tables : TablesRep x g us ca base) :
    ∃ out, taxes.returns.sales.prepare_loop0 x x.paid (alloc.vec.Vec.deref x.sales) base (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = .ok out ∧
      SaleTableLengthsUnchanged base out.2.2.1 ∧ out.2.2.2.1.length = x.people.length ∧
        out.2.2.2.2.length = x.people.length := by
  have people := hs.people
  have peopleLe : x.people.length < 2 ^ 32 := people
  unfold taxes.returns.sales.prepare_loop0
  refine loop_ok
    (fun (t, b, r, p) => taxes.returns.sales.prepare_loop0.body x x.paid (alloc.vec.Vec.deref x.sales)
      (alloc.vec.Vec.new _) t b r p)
    (fun (t, b, r, p) => FilingTablesUnchanged base t ∧ SaleTableLengthsUnchanged base t ∧
      b.length = p.val ∧ r.length = p.val ∧ p.val ≤ x.people.length)
    (fun (_, _, t, b, r) => SaleTableLengthsUnchanged base t ∧ b.length = x.people.length ∧
      r.length = x.people.length)
    (fun (_, _, _, p) => x.people.length - p.val) ?_ (base, alloc.vec.Vec.new _, alloc.vec.Vec.new _, 0#usize) ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, by simp⟩
  rintro ⟨t, b, r, p⟩ ⟨same, lengths, bLength, rLength, le⟩
  by_cases active : p.val < x.people.length
  · let P : Fin x.people.length := ⟨p.val, active⟩
    obtain ⟨row, evidence, -⟩ := member_ready hs hd tables P p rfl
    have room : p.val < Usize.max := by scalar_tac
    obtain ⟨out, run⟩ := prepare_body_ok hv hs hd tables same
      (by rw [lengths.gainAtLength]; exact tables.gain_at_len)
      (by rw [lengths.treatyLength]; exact tables.treaty_len)
      (by rw [lengths.canadaPaidLength]; exact tables.canada_paid_len)
      (alloc.vec.Vec.deref x.sales) b r p (by omega) (by omega) row evidence
    refine ⟨_, run, ?_⟩
    have kept := prepare_body_preserves x x.paid (alloc.vec.Vec.deref x.sales) (alloc.vec.Vec.new _) t b r p _ run
    have shape := prepare_body_shape x x.paid (alloc.vec.Vec.deref x.sales) (alloc.vec.Vec.new _) t b r p _ run
    obtain ⟨next, nb, nr, q⟩ := out
    obtain ⟨unchanged, step, -⟩ := kept
    obtain ⟨lengthsNext, nbLength, nrLength, -, -⟩ := shape
    refine ⟨⟨⟨unchanged.paid.trans same.paid, unchanged.xsUS.trans same.xsUS, unchanged.usGain.trans same.usGain,
      unchanged.caGain.trans same.caGain, unchanged.filed.trans same.filed⟩,
      ⟨lengthsNext.gainAtLength.trans lengths.gainAtLength, lengthsNext.treatyLength.trans lengths.treatyLength,
        lengthsNext.canadaPaidLength.trans lengths.canadaPaidLength⟩, by omega, by omega, by omega⟩, ?_⟩
    simp only
    omega
  · have finished : ¬ p < x.people.len := by scalar_tac
    have ended : p.val = x.people.length := by omega
    refine ⟨.done (x.people, x.joint, t, b, r), ?_, lengths, by omega, by omega⟩
    unfold taxes.returns.sales.prepare_loop0.body
    simp only [finished, ↓reduceIte]

/-- The common view of the year's payments, for the native path. -/
abbrev commonView (x : taxes.returns.Input) (g : Given (Fin x.people.length) ℕ)
    (ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates) : AssemblyView x g ca :=
  ⟨x.paid, Stages.Views.common (paidS x), caGainS x g ca, rfl, fun _ => rfl, fun _ => rfl⟩

/-- **What the first pass leaves**: the filing tables, each member's
sourced dispositions and Canadian tax by category and source as the
specification gives them, the receipts' gains placed in the US, and each
member's opening credit basis. -/
structure FirstPassRows (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
    (base : taxes.returns.Year1) (basis : alloc.vec.Vec Weights) (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (y : taxes.returns.Year1) : Prop where
  same : FilingTablesUnchanged base y
  lengths : SaleTableLengthsUnchanged base y
  basisLength : basis.length = x.people.length
  rowsLength : rows.length = x.people.length
  sourced : rows.val.map sourced = List.ofFn
    (Returns.Stage.sourced g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried)
  paid : ∀ P : Fin x.people.length, y.canada_paid.val[P.val]?.map baskets =
    some (Returns.Stage.canadaPaid g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried P)
  credits : (y.gain_at.val, y.treaty.val) = saleCreditPrefix x base x.people.length
  opening : SaleBasisRows (g := g) us basis rows x.people.length

theorem first_pass_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {base : taxes.returns.Year1} (tables : TablesRep x g us ca base) :
    taxes.returns.sales.prepare_loop0 x x.paid (alloc.vec.Vec.deref x.sales) base (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize ⦃ r =>
        FirstPassRows (g := g) (ca := ca) us base r.2.2.2.1 r.2.2.2.2 r.2.2.1 ⦄ := by
  obtain ⟨⟨people, joint, y, basis, rows⟩, run, lengths, basisLength, rowsLength⟩ := first_pass_ok hv hs hd tables
  rw [run, WP.spec_ok]
  have ready : SaleSummariesReady x x.paid (alloc.vec.Vec.deref x.sales) base
      (Returns.Stage.sourced g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried) :=
    fun p active => by
      obtain ⟨row, -, -⟩ := member_ready hs hd tables ⟨p.val, active⟩ p rfl
      exact ⟨row⟩
  have paidReady : SalePaidPassInputs x x.paid (alloc.vec.Vec.deref x.sales) base
      (Returns.Stage.sourced g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried)
      (Returns.Stage.canadaPaid g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried) :=
    fun p active => member_ready hs hd tables ⟨p.val, active⟩ p rfl
  exact ⟨(prepare_first_pass_preserves_filing_tables x x.paid _ base people joint y basis rows run).2.2, lengths,
    basisLength, rowsLength,
    prepare_first_pass_summaries x x.paid _ base _ ready people joint y basis rows run,
    prepare_first_pass_paid_rows x x.paid _ base _ _ paidReady people joint y basis rows run,
    prepare_first_pass_credit_rows x x.paid _ base people joint y basis rows run,
    prepare_first_pass_basis (ctx := commonView x g ca) hv hs hd tables _ people joint y basis rows run⟩

/-! ## The specification's sale rows and credit bases are small -/

theorem dispositions_small (hs : (input x).Small) (hd : (input x).Describes g us ca) (P : Fin x.people.length) :
    ((Returns.Stage.dispositions (year := (input x).year) g (usGainS x g us) (caGainS x g ca) (input x).sales P).map
      (·.us.natAbs)).sum ≤ 2 ^ 51 := by
  have size := small_member hs P
  have gainLe := taxed_natAbs_le us g.wrapper ((input x).usGains P)
  have gain := hd.shortGain P
  have loss := hd.shortLoss P
  have each : ∀ l : List StockSales.Disposition, (l.map (·.us.natAbs)).sum ≤ total l Engine.Input.saleSize := by
    intro l
    induction l with
    | nil => simp [total]
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, total, Engine.Input.saleSize] at ih ⊢
      omega
  have sales := each ((input x).sales P)
  have signed := signed_total_le ((input x).sales P) (·.us)
  unfold Returns.Stage.dispositions StockSales.residual
  simp only [total] at size gainLe sales
  unfold usGainS
  split <;> simp only [List.map_append, List.sum_append, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
    Nat.add_zero] <;> omega

theorem sourced_small (hs : (input x).Small) (hd : (input x).Describes g us ca) (P : Fin x.people.length) :
    let r := Returns.Stage.sourced g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried P
    r.gains ≤ 2 ^ 51 ∧ r.foreignLoss + r.domesticLoss ≤ 2 ^ 51 + 2 ^ 50 ∧ ∀ s, r.longAt s ≤ r.gainAt s := by
  intro r
  have small := dispositions_small hs hd P
  have carry := small_carry hs P
  obtain ⟨total, -, -⟩ := StockSales.classifyAll_bounds (g.abroad P)
    (Returns.Stage.pool g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).carried P)
    (Returns.Stage.positive (year := (input x).year) g (usGainS x g us) (caGainS x g ca) (input x).sales P)
    (Returns.Stage.dispositions (year := (input x).year) g (usGainS x g us) (caGainS x g ca) (input x).sales P) {}
  obtain ⟨l1, l2, l3⟩ := StockSales.classifyAll_longsFit (g.abroad P)
    (Returns.Stage.pool g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).carried P)
    (Returns.Stage.positive (year := (input x).year) g (usGainS x g us) (caGainS x g ca) (input x).sales P)
    (Returns.Stage.dispositions (year := (input x).year) g (usGainS x g us) (caGainS x g ca) (input x).sales P) {}
    (by simp [StockSales.Classification.LongsFit])
  simp only [StockSales.Classification.usTotal] at total
  simp only [Engine.Input.carrySize, US.Losses.total] at carry
  simp only [r, Returns.Stage.sourced, Returns.Stage.classified, StockSales.Classification.withCarried,
    StockSales.Sourced.gains, StockSales.Sourced.longAt, StockSales.Sourced.gainAt]
  refine ⟨by omega, by split <;> omega, fun s => by cases s <;> omega⟩

theorem opening_stage (hd : (input x).Describes g us ca) (P : Fin x.people.length) :
    saleBasisAt (g := g) us P
        (Returns.Stage.sourced g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried P) =
      Returns.Stage.opening g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried P := by
  have short : (x.people.val[P.val]'(by simp)).us_short_gain.val = (g.usShort (input x).year P).toNat :=
    (hd.shortGain P).symm
  funext c s
  unfold saleBasisAt Returns.Stage.opening
  rw [short]
  cases c <;> cases s <;> simp only [openingSaleBasis, reduceCtorEq, and_true, and_self, ↓reduceIte,
    Nat.sub_zero, Nat.add_zero] <;> rfl

/-- **A member's foreign-source income in any category from any source is at
most eight times the bound on what they received.** -/
theorem us_received_foreign_le {n : ℕ} (l : US.Limits) (m : taxes.us.Received)
    (small : usReceivedWithin n m) (c : US.Category) (s : Source) :
    (US.Received.totals l (received m)).foreign c s ≤ 8 * n := by
  have := us_foreignIn_le m.income small.income c s
  have := us_sumOf_within small.distributions (usPartIn c s) (us_partIn_le c s) 0
  simp only [List.drop_zero] at this
  have := small.shortGain
  have : (received m).currencyIn c s ≤ n := by
    unfold US.Received.currencyIn
    split_ifs <;> first | exact small.currencyGain | exact Nat.zero_le _
  simp only [US.Received.totals, us_received_income]
  show _ - _ + US.sumOf (m.distributions.val.map distribution) (usPartIn c s) + (received m).currencyIn c s +
    (if c = .passive ∧ s = (received m).gainAt then m.short_gain.val else 0) ≤ _
  split_ifs <;> omega

end Merrillfront.Law.RustTaxes
