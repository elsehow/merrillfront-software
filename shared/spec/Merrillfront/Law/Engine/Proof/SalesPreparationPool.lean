module

public import Merrillfront.Law.Engine.Proof.SalesPreparationRows
public import Merrillfront.Law.Engine.Proof.SalesPreparationPaid

/-! The estimated Canadian tax on dispositions, from the annual return and
the treaty's Canadian income base. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-- The filing reports US-source income net of its deduction. Put the
difference against US dividends in the base used to allocate Canadian tax. -/
def dispositionBase (gross : Income) (foreign : ℕ) : Income :=
  ⟨fun k s => gross.amount k s -
    if k = .dividends ∧ s = .us then
      gross.amount .wages .us + gross.amount .dividends .us + gross.amount .pensions .us - foreign
    else 0⟩

/-- The corrected Canadian income and before-credit bill used to allocate
passive credit payments after processing the sales. -/
def annualDispositionEstimate {P : Type} (g : Given P ℕ) (p : P)
    (cad usd : List (Payment P ℕ Item × CanadaUS.Item)) (r : Canada.Rates)
    (filed : Canada.Return) (taxesInCanada : Bool) : Option (Income × ℕ) :=
  let net := Returns.netCapital filed
  if taxesInCanada && net != 0 then
    let gross := Returns.caBaseAt g p cad usd net .canada 0
    some (dispositionBase gross filed.foreign, Canada.Return.tax r { filed with foreignTax := 0 })
  else none

private theorem annualDispositionEstimate_bill {P : Type} {g : Given P ℕ} {p : P}
    {cad usd : List (Payment P ℕ Item × CanadaUS.Item)} {r : Canada.Rates}
    {filed : Canada.Return} {taxesInCanada : Bool} {base : Income} {bill : ℕ}
    (read : some (base, bill) = annualDispositionEstimate g p cad usd r filed taxesInCanada) :
    bill = Canada.Return.tax r { filed with foreignTax := 0 } := by
  unfold annualDispositionEstimate at read
  dsimp only at read
  split at read
  · exact congrArg Prod.snd (Option.some.inj read)
  · cases read

/-- Canada's tax before foreign credits, apportioned to the remaining
Canadian capital inclusion. A person outside the Canadian tax view supplies
no estimate. The amount is in the units of the Canadian return. -/
def annualDispositionPool {P : Type} (g : Given P ℕ) (p : P)
    (cad usd : List (Payment P ℕ Item × CanadaUS.Item)) (r : Canada.Rates)
    (filed : Canada.Return) (taxesInCanada : Bool) : ℕ :=
  if taxesInCanada then
    let net := Returns.netCapital filed
    let gross := Returns.caBaseAt g p cad usd net .canada 0
    share (Canada.Return.tax r { filed with foreignTax := 0 }) net (dispositionBase gross filed.foreign).total
  else 0

private theorem annualDispositionPool_from_estimate {P : Type} (g : Given P ℕ) (p : P)
    (cad usd : List (Payment P ℕ Item × CanadaUS.Item)) (r : Canada.Rates)
    (filed : Canada.Return) (taxesInCanada : Bool) :
    annualDispositionPool g p cad usd r filed taxesInCanada =
      ((annualDispositionEstimate g p cad usd r filed taxesInCanada).map fun (base, bill) =>
        share bill (Returns.netCapital filed) base.total).getD 0 := by
  cases taxesInCanada <;> by_cases zero : Returns.netCapital filed = 0 <;>
    simp [annualDispositionPool, annualDispositionEstimate, zero, share]

/-- Apportionment cannot assign more tax to the inclusion than the entire
Canadian bill before credits. -/
theorem annualDispositionPool_le {P : Type} (g : Given P ℕ) (p : P)
    (cad usd : List (Payment P ℕ Item × CanadaUS.Item)) (r : Canada.Rates)
    (filed : Canada.Return) (taxesInCanada : Bool) :
    annualDispositionPool g p cad usd r filed taxesInCanada ≤ Canada.Return.tax r { filed with foreignTax := 0 } := by
  unfold annualDispositionPool
  split
  · exact share_le _ _ _
  · exact Nat.zero_le _

private theorem dispositionBase_after_deduction {P : Type} (g : Given P ℕ) (p : P)
    (cad usd : List (Payment P ℕ Item × CanadaUS.Item)) (net deduction : ℕ) :
    let gross := Returns.caBaseAt g p cad usd net .canada 0
    dispositionBase gross
      (gross.amount .wages .us + gross.amount .dividends .us + gross.amount .pensions .us - deduction) =
        Returns.caBaseAt g p cad usd net .canada deduction := by
  simp only [dispositionBase, Returns.caBaseAt]
  congr 1
  funext k s
  cases k <;> cases s <;> simp
  omega

/-- In the preliminary annual model, the return's foreign amount already
reflects the treaty deduction. Reconstructing the deduction from that
amount gives the same allocation base, even at saturated subtraction. -/
theorem annualDispositionPool_stages {n : ℕ} {year : TaxYear} (g : Given (Fin n) ℕ)
    (us : TaxTreatment year (Fin n) Wrapper Status US.Rates)
    (ca : TaxTreatment year (Fin n) Wrapper Status Canada.Rates) (view : Stages.Views n)
    (usGain caGain : Fin n → ℤ) (carried : Fin n → Carry ℕ) (p : Fin n) (taxesInCanada : Bool) :
    annualDispositionPool g p (Stages.xsCA g ca view.canada p) (Stages.xsCA g ca view.us p) ca.rates
      (Stages.At.filed g us ca view usGain caGain carried p) taxesInCanada =
        if taxesInCanada then
          share (Stages.At.before g us ca view usGain caGain carried p)
            (Stages.At.netGain g us ca view usGain caGain carried p)
            (Returns.caBaseAt g p (Stages.xsCA g ca view.canada p) (Stages.xsCA g ca view.us p)
              (Stages.At.netGain g us ca view usGain caGain carried p) .canada
              (Stages.At.deducted g us ca view usGain carried p)).total
        else 0 := by
  unfold annualDispositionPool
  by_cases taxable : taxesInCanada = true
  · simp only [taxable, ↓reduceIte]
    let net := Stages.At.netGain g us ca view usGain caGain carried p
    let gross := Returns.caBaseAt g p (Stages.xsCA g ca view.canada p) (Stages.xsCA g ca view.us p) net .canada 0
    have foreign : (Stages.At.filed g us ca view usGain caGain carried p).foreign =
        gross.amount .wages .us + gross.amount .dividends .us + gross.amount .pensions .us -
          Stages.At.deducted g us ca view usGain carried p := by
      simp [Stages.At.filed, Stages.At.caFromUS, Returns.fromUS, total, gross, Returns.caBaseAt]
      omega
    change share _ net
      (dispositionBase gross (Stages.At.filed g us ca view usGain caGain carried p).foreign).total = _
    have baseEq : dispositionBase gross (Stages.At.filed g us ca view usGain caGain carried p).foreign =
        Returns.caBaseAt g p (Stages.xsCA g ca view.canada p) (Stages.xsCA g ca view.us p) net .canada
          (Stages.At.deducted g us ca view usGain carried p) := by
      rw [foreign]
      exact dispositionBase_after_deduction g p _ _ net _
    rw [baseEq]
    rfl
  · simp [taxable]

/-- Removing the treaty relief from the dividends lowers the total. -/
theorem dispositionBase_total_le (gross : Income) (foreign : ℕ) :
    (dispositionBase gross foreign).total ≤ gross.total := by
  simp only [Income.total, Income.sum, Kind.all, Source.all, dispositionBase, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, ite_true]
  simp only [reduceCtorEq, and_false, and_true, ↓reduceIte, Nat.sub_zero]
  omega

private theorem base_cell_le_big {P : Type} (g : Given P ℕ) (p : P)
    (cad usd : List (Payment P ℕ Item × CanadaUS.Item)) (net : ℕ)
    (cadFits : 2 * total cad (·.1.amount) ≤ big) (netFits : net ≤ big)
    (k : Kind) (s : Source) :
    (Returns.caBaseAt g p cad usd net .canada 0).amount k s ≤ big := by
  have cell := caBaseAt_cell_le g p cad usd k s
  simp only [Returns.caBaseAt]
  split
  · split <;> omega
  · exact le_trans (Nat.sub_le _ _) (cell.trans cadFits)

private theorem corrected_cell_le (gross : Income) (foreign : ℕ) (k : Kind) (s : Source) :
    (dispositionBase gross foreign).amount k s ≤ gross.amount k s :=
  Nat.sub_le _ _

private theorem read_index_spec {α : Type} (rows : alloc.vec.Vec α) (p : Usize) (row : α)
    (found : rows.val[p.val]? = some row) :
    rows.index_usize p ⦃ r => r = row ⦄ := by
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp found
  exact WP.spec_mono (alloc.vec.Vec.index_usize_spec rows p inside) (fun _ read => read.trans same)

/-- Read the native Canadian estimate once, with the corrected income,
before-credit bill, and bounds on every income cell. -/
theorem preparationPoolBase_spec {P : Type} (who : Usize → P) (g : Given P ℕ) (person : P)
    (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (y : taxes.returns.Year1) (p : Usize) (member : taxes.returns.Person)
    (filed : taxes.canada.Return) (net : U128) (netValue : net.val = Returns.netCapital (canadaReturn filed))
    (selected : alloc.vec.Vec Usize) (items : alloc.vec.Vec (Usize × taxes.treaty.Item))
    (selectedAt : y.paid.val[p.val]? = some selected)
    (readItems : taxes.returns.items input.wrappers input.canada_shelters paid selected = .ok items)
    (abroad : g.abroad person = member.facts.status.resident_in_canada)
    (cadPlaced : placed paid items) (usdPlaced : placed input.paid items)
    (cadFits : 2 * total (pairsOf paid items.val) (·.1) ≤ big)
    (usdFits : total (pairsOf input.paid items.val) (·.1) ≤ big)
    (small : ReturnSmall input.canada_rates filed) :
    preparationPoolBase input paid y p member filed net ⦃ r =>
      r.map (fun (base, bill) => (income base, bill.val)) = annualDispositionEstimate g person
        (itemsAs who paid items) (itemsAs who input.paid items) (canadaRates input.canada_rates)
        (canadaReturn filed) member.canada_view.taxes ∧ ∀ x ∈ r, usIncomeWithin big x.1 ⦄ := by
  by_cases noGain : net = 0#u128
  · have zero : Returns.netCapital (canadaReturn filed) = 0 := by rw [← netValue, noGain]; rfl
    simp [preparationPoolBase, noGain, annualDispositionEstimate, zero]
  by_cases taxable : member.canada_view.taxes = true
  · simp only [preparationPoolBase, noGain, taxable, ↓reduceIte]
    step with read_index_spec y.paid p selected selectedAt as ⟨selected', readSelected⟩
    subst selected'
    simp only [readItems, bind_ok]
    step with ca_base_at_spec who paid input.paid g person member.facts.status.resident_in_canada abroad
      items net .Canada 0#u128 cadPlaced usdPlaced usdFits cadFits as ⟨gross, grossEq⟩
    have cadTotal : 2 * total (itemsAs who paid items) (·.1.amount) ≤ big := by
      rw [show total (itemsAs who paid items) (·.1.amount) = total (pairsOf paid items.val) (·.1) from
        total_itemsOf who paid items.val Prod.fst]
      exact cadFits
    have netFits : net.val ≤ big := by
      have gainsFits := small.income.gains
      simp only [Returns.netCapital, Canada.Income.capital, Canada.taxableCapitalGain, canadaReturn, canadaIncome] at netValue
      omega
    have grossSmall (k : Kind) (s : Source) : (income gross).amount k s ≤ big := by
      rw [grossEq]
      exact base_cell_le_big g person _ _ _ cadTotal netFits k s
    have wageFits : gross.wages.us.val ≤ big := grossSmall .wages .us
    have dividendsFit : gross.dividends.us.val ≤ big := grossSmall .dividends .us
    have pensionsFit : gross.pensions.us.val ≤ big := grossSmall .pensions .us
    have := big_eq
    step as ⟨wagesAndDividends, wagesAndDividendsEq⟩
    step as ⟨fromUS, fromUSEq⟩
    step with sub_spec fromUS filed.foreign as ⟨relief, reliefEq⟩
    step with sub_spec gross.dividends.us relief as ⟨dividends, dividendsEq⟩
    have foreignFree : ReturnSmall input.canada_rates { filed with foreign_tax := 0#u128 } :=
      { small with foreignTax := by simp }
    step with canada_return_tax_spec input.canada_rates { filed with foreign_tax := 0#u128 } foreignFree as ⟨bill, billEq⟩
    let base : taxes.Income := { gross with dividends := { gross.dividends with us := dividends } }
    have baseEq : income base = dispositionBase (income gross) (canadaReturn filed).foreign := by
      simp only [income, dispositionBase]
      congr 1
      funext k s
      cases k <;> cases s <;>
        simp [base, amounts, perSource, dividendsEq, reliefEq, fromUSEq, wagesAndDividendsEq, canadaReturn]
    have baseSmall : usIncomeWithin big base := usIncomeWithin_of _ (fun k s => by
      rw [baseEq]
      exact (corrected_cell_le _ _ _ _).trans (grossSmall k s))
    have nonzero : Returns.netCapital (canadaReturn filed) ≠ 0 := fun h =>
      noGain (UScalar.eq_of_val_eq (netValue.trans h))
    refine ⟨?_, ?_⟩
    · change some (income base, bill.val) = _
      rw [baseEq, grossEq, netValue, billEq]
      simp [annualDispositionEstimate, nonzero]
      rfl
    · intro entry mem
      obtain rfl := Option.some.inj mem
      exact baseSmall
  · simp [preparationPoolBase, noGain, taxable, annualDispositionEstimate]

/-- The annual Rust preparation uses the Canadian items in the paid table
and the corresponding USD amounts from the original payments for source
tests. The selected index and item reads identify the exact input rows.
The final bound is on the multiplication before cent rounding. -/
theorem preparationPoolAt_spec {P : Type} (who : Usize → P) (g : Given P ℕ) (person : P)
    (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (y : taxes.returns.Year1) (p : Usize) (member : taxes.returns.Person)
    (filed : taxes.canada.Return) (selected : alloc.vec.Vec Usize)
    (items : alloc.vec.Vec (Usize × taxes.treaty.Item))
    (filedAt : y.filed.val[p.val]? = some filed)
    (selectedAt : y.paid.val[p.val]? = some selected)
    (readItems : taxes.returns.items input.wrappers input.canada_shelters paid selected = .ok items)
    (abroad : g.abroad person = member.facts.status.resident_in_canada)
    (cadPlaced : placed paid items) (usdPlaced : placed input.paid items)
    (cadFits : 2 * total (pairsOf paid items.val) (·.1) ≤ big)
    (usdFits : total (pairsOf input.paid items.val) (·.1) ≤ big)
    (small : ReturnSmall input.canada_rates filed)
    (shareFits : Canada.Return.tax (canadaRates input.canada_rates) { canadaReturn filed with foreignTax := 0 } *
      Returns.netCapital (canadaReturn filed) ≤ U128.max) :
    preparationPoolAt input paid y p member ⦃ r =>
      r.val = annualDispositionPool g person (itemsAs who paid items) (itemsAs who input.paid items)
        (canadaRates input.canada_rates) (canadaReturn filed) member.canada_view.taxes ⦄ := by
  unfold preparationPoolAt
  step with read_index_spec y.filed p filed filedAt as ⟨filed', readFiled⟩
  subst filed'
  step with canada_capital_spec filed.income as ⟨gain, gainEq⟩
  step with canada_loss_deduction_spec filed as ⟨loss, lossEq⟩
  step with sub_spec gain loss as ⟨net, netEq⟩
  have netValue : net.val = Returns.netCapital (canadaReturn filed) := by
    rw [netEq, gainEq, lossEq]
    rfl
  step with preparationPoolBase_spec who g person input paid y p member filed net netValue selected items
    selectedAt readItems abroad cadPlaced usdPlaced cadFits usdFits small as ⟨estimate, estimateEq, estateSmall⟩
  rw [annualDispositionPool_from_estimate, ← estimateEq]
  cases estimate with
  | none => simp [preparationPoolValue]
  | some pair =>
    obtain ⟨base, bill⟩ := pair
    have billValue : bill.val =
        Canada.Return.tax (canadaRates input.canada_rates) { canadaReturn filed with foreignTax := 0 } :=
      annualDispositionEstimate_bill estimateEq
    simp only [preparationPoolValue]
    step with us_income_total_spec base (estateSmall (base, bill) (by simp)) as ⟨whole, wholeEq⟩
    have fits : bill.val * min net.val whole.val ≤ U128.max := by
      rw [billValue, netValue]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.min_le_left _ _)) shareFits
    step with share_spec bill net whole fits as ⟨pool, poolEq⟩
    simp [poolEq, wholeEq, netValue]

/-- If Canada does not tax the member or the capital inclusion is fully
offset, preparation returns zero without reading the payment rows. -/
theorem preparationPoolAt_zero (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (y : taxes.returns.Year1) (p : Usize) (member : taxes.returns.Person)
    (filed : taxes.canada.Return) (filedAt : y.filed.val[p.val]? = some filed)
    (skip : member.canada_view.taxes = false ∨ Returns.netCapital (canadaReturn filed) = 0) :
    preparationPoolAt input paid y p member ⦃ r => r = 0#u128 ⦄ := by
  unfold preparationPoolAt
  step with read_index_spec y.filed p filed filedAt as ⟨entry, readEntry⟩
  subst entry
  step with canada_capital_spec filed.income as ⟨gain, gainEq⟩
  step with canada_loss_deduction_spec filed as ⟨loss, lossEq⟩
  step with sub_spec gain loss as ⟨net, netEq⟩
  rcases skip with taxesFalse | noGain
  · by_cases zero : net = 0#u128 <;> simp [preparationPoolBase, preparationPoolValue, taxesFalse, zero]
  · have zero : net = 0#u128 := UScalar.eq_of_val_eq
      (by rw [netEq, gainEq, lossEq]; exact noGain)
    simp [preparationPoolBase, preparationPoolValue, zero]

/-- Read the computed pool back as a successful Rust result. -/
theorem preparationPoolAt_value {input paid y p member expected}
    (ready : preparationPoolAt input paid y p member ⦃ r => r.val = expected ⦄) :
    ∃ r, preparationPoolAt input paid y p member = .ok r ∧ r.val = expected := by
  cases run : preparationPoolAt input paid y p member with
  | ret r =>
    simp only [run, WP.spec_ok] at ready
    exact ⟨r, rfl, ready⟩
  | vis _ _ | div => simp [run] at ready

/-- The modeled source summary at a Canadian tax pool expressed in cents. -/
def preparedMemberSummaryAtValue (member : taxes.returns.Person)
    (linked : alloc.vec.Vec taxes.returns.sales.Sale)
    (annualUS annualCA : I128) (pool : ℕ) : StockSales.Sourced :=
  let sales := preparedDispositions linked (projectedResidual (preparedResidualGains linked member annualUS annualCA))
  preparedSummaryWithCarry member
    (StockSales.classifyAll member.facts.status.resident_in_canada pool
      (sales.map (·.canada.toNat)).sum sales)

/-- Build the summary's checked inputs from the annual pool theorem and the
classifier's sale and arithmetic bounds at the modeled amount. -/
theorem saleSummaryAtInputs_of_pool_spec
    {input : taxes.returns.Input} {paid : alloc.vec.Vec taxes.Payment}
    {sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale)}
    {base : taxes.returns.Year1} {p : Usize} {member : taxes.returns.Person}
    {annualUS annualCA : I128} {pool : ℕ}
    (memberAt : input.people.val[p.val]? = some member)
    (usAt : base.us_gain.val[p.val]? = some annualUS) (caAt : base.ca_gain.val[p.val]? = some annualCA)
    (shortFits : member.us_short_gain.val ≤ big ∧ member.us_short_loss.val ≤ big)
    (linkedUsFits : ((preparedLinkedAt sales (alloc.vec.Vec.new _) p).val.map (·.us.val.natAbs)).sum ≤ big)
    (linkedCaFits : ((preparedLinkedAt sales (alloc.vec.Vec.new _) p).val.map (·.canada.val.natAbs)).sum ≤ big)
    (linkedLongFits : ((preparedLinkedAt sales (alloc.vec.Vec.new _) p).val.map (·.long.val.natAbs)).sum ≤ big)
    (poolSpec : preparationPoolAt input paid base p member ⦃ r => r.val = pool ⦄)
    (classifier : ∀ actual : U128, actual.val = pool →
      PreparedClassificationBounds (preparedLinkedAt sales (alloc.vec.Vec.new _) p)
        (projectedResidual (preparedResidualGains (preparedLinkedAt sales (alloc.vec.Vec.new _) p) member annualUS annualCA))
        actual) :
    Nonempty (SaleSummaryAtInputs input paid sales base p
      (preparedMemberSummaryAtValue member (preparedLinkedAt sales (alloc.vec.Vec.new _) p) annualUS annualCA pool)) := by
  obtain ⟨actual, read, value⟩ := preparationPoolAt_value poolSpec
  refine ⟨⟨member, annualUS, annualCA, actual, memberAt, usAt, caAt, read, shortFits,
    linkedUsFits, linkedCaFits, linkedLongFits, classifier actual value, ?_⟩⟩
  simp [preparedMemberSummary, preparedMemberSummaryAtValue, value]

private theorem computed {A : Type} {result : Result A} {P : A → Prop}
    (ready : WP.spec result P) : ∃ value, result = .ok value ∧ P value := by
  cases result <;> simp_all

section Tables

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}

/-- The preliminary annual tables supply both the classification pool and
the Canadian estimate evidence used to allocate the paid credits. -/
theorem preparationPoolAt_tables_and_paid_spec (hs : (input x).Small) (hd : (input x).Describes g us ca)
    (ctx : AssemblyView x g ca)
    (assembly : AssemblyInputs ctx) {y : taxes.returns.Year1}
    (tables : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain y)
    (q : Fin x.people.length) (p : Usize) (index : p.val = q.val)
    (member : taxes.returns.Person) (memberAt : x.people.val[p.val]? = some member) :
    (preparationPoolAt x ctx.cad y p member ⦃ r =>
      r.val = annualDispositionPool g q (Stages.xsCA g ca ctx.views.canada q)
        (Stages.xsCA g ca ctx.views.us q) ca.rates
        (Stages.At.filed g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried q)
        member.canada_view.taxes ⦄) ∧
      (∃ evidence : SalePaidAtInputs x ctx.cad y p member,
          evidence.net.val = Stages.At.netGain g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried q ∧
          evidence.estimate.map (fun (base, bill) => (income base, bill.val)) =
            annualDispositionEstimate g q (Stages.xsCA g ca ctx.views.canada q)
              (Stages.xsCA g ca ctx.views.us q) ca.rates
              (Stages.At.filed g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried q)
              member.canada_view.taxes) := by
  obtain ⟨selected, _, _, _, _, filed, _, _, _, selectedAt, _, _, _, filedAt, _, _, _, first, second⟩ :=
    tables.row q
  let who := personOr x.people.length q
  have selectedCA : placesAs who ctx.cad selected = ctx.views.canada q :=
    assembly.selectCA q selected first.range first.paid
  have range : ∀ i ∈ selected.val, i.val < ctx.cad.length := by
    rw [assembly.sameLength]
    exact first.range
  obtain ⟨items, readItems, itemRange, _, itemsCA⟩ := computed
    (items_spec who ctx.cad g x.wrappers hd.wrapper x.canada_shelters selected range)
  have itemsCAEq : itemsAs who ctx.cad items = Stages.xsCA g ca ctx.views.canada q := by
    rw [itemsCA, selectedCA, Stages.xsCA, hd.canadaShelters]
    rfl
  have cadPlaced : placed ctx.cad items :=
    placed_of_items who ctx.cad g (shelters x.canada_shelters) _ _ itemsCA itemRange
  have usdPlaced : placed x.paid items := fun item mem =>
    let h := cadPlaced item mem
    ⟨assembly.sameLength ▸ h.1, h.2⟩
  have itemsUSEq : itemsAs who x.paid items = Stages.xsCA g ca ctx.views.us q := by
    rw [ctx.usd]
    exact assembly.sourceRead q items itemsCAEq cadPlaced
  have caFits : total (pairsOf ctx.cad items.val) (·.1) ≤ 2 ^ 50 := by
    rw [← total_itemsOf who ctx.cad items.val (·.1), ← itemsAs, itemsCAEq]
    exact (total_items_le _ _ _).trans (assembly.boundPaid q)
  have usFits : total (pairsOf x.paid items.val) (·.1) ≤ 2 ^ 50 := by
    rw [← total_itemsOf who x.paid items.val (·.1), ← itemsAs, itemsUSEq, ctx.usd]
    exact (total_items_le _ _ _).trans (small_paidS hs q)
  have abroad : g.abroad q = member.facts.status.resident_in_canada := by
    have atQ : x.people.val[q.val]? = some member := by simpa only [index] using memberAt
    have same := (List.getElem?_eq_some_iff.mp atQ).2
    rw [abroad_eq hd q, same]
  have netBound : Stages.At.netGain g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried q ≤ 2 ^ 50 := by
    have gain := assembly.boundGain q
    have gain' : (ctx.caGain q).toNat ≤ (ctx.caGain q).natAbs := by
      cases ctx.caGain q <;> simp
    simp only [Stages.At.netGain, Returns.netCapital, Stages.At.filed, Returns.caIncome,
      Canada.Income.capital, Canada.taxableCapitalGain]
    omega
  have rates : ca.rates = canadaRates x.canada_rates := hd.canadaRates
  have shareFits : Canada.Return.tax (canadaRates x.canada_rates) { canadaReturn filed with foreignTax := 0 } *
      Returns.netCapital (canadaReturn filed) ≤ U128.max := by
    rw [← rates, second.filed]
    change Stages.At.before g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried q *
      Stages.At.netGain g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried q ≤ U128.max
    have product := Nat.mul_le_mul second.before netBound
    rw [U128.max_eq]
    omega
  have filedRead : y.filed.val[p.val]? = some filed := by simpa only [index] using filedAt
  have selectedRead : y.paid.val[p.val]? = some selected := by simpa only [index] using selectedAt
  have cadRead : 2 * total (pairsOf ctx.cad items.val) (·.1) ≤ big := by have := big_eq; omega
  have usdRead : total (pairsOf x.paid items.val) (·.1) ≤ big := by have := big_eq; omega
  constructor
  · apply WP.spec_mono (preparationPoolAt_spec who g q x ctx.cad y p member filed selected items
      filedRead selectedRead readItems abroad cadPlaced usdPlaced cadRead usdRead second.filedSmall shareFits)
    intro r value
    simpa only [itemsCAEq, itemsUSEq, ← rates, second.filed] using value
  · have netSpec : filedSaleNet filed ⦃ r => r.val = Returns.netCapital (canadaReturn filed) ⦄ := by
      unfold filedSaleNet
      step with canada_capital_spec filed.income as ⟨gain, gainEq⟩
      step with canada_loss_deduction_spec filed as ⟨loss, lossEq⟩
      step with sub_spec gain loss as ⟨net, netEq⟩
      rw [netEq, gainEq, lossEq]
      rfl
    obtain ⟨net, netRun, netEq⟩ := computed netSpec
    obtain ⟨estimate, estimateRun, estimateEq, estimateSmall⟩ := computed
      (preparationPoolBase_spec who g q x ctx.cad y p member filed net netEq selected items selectedRead readItems
        abroad cadPlaced usdPlaced cadRead usdRead second.filedSmall)
    have netSmall : net.val ≤ big := by
      rw [netEq, second.filed]
      change Stages.At.netGain g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried q ≤ big
      have := big_eq
      omega
    have estimateBillSmall (pair : taxes.Income × U128) (inEstimate : pair ∈ estimate) :
        pair.2.val ≤ 2 ^ 75 := by
      have found : estimate = some pair := inEstimate
      have read := estimateEq
      rw [found] at read
      have bill := annualDispositionEstimate_bill read
      rw [bill, ← rates, second.filed]
      have before := second.before
      unfold Stages.At.before at before
      exact before
    have estimateTotalSmall (pair : taxes.Income × U128) (inEstimate : pair ∈ estimate) :
        (income pair.1).total + net.val ≤ 2 ^ 52 := by
      have found : estimate = some pair := inEstimate
      have read := estimateEq
      rw [found] at read
      unfold annualDispositionEstimate at read
      dsimp only at read
      split at read
      · have baseEq := congrArg Prod.fst (Option.some.inj read)
        dsimp only at baseEq
        rw [baseEq]
        have gross := caBaseAt_total_le g q (itemsAs who ctx.cad items) (itemsAs who x.paid items)
          (Returns.netCapital (canadaReturn filed)) .canada 0
        have lower := dispositionBase_total_le
          (Returns.caBaseAt g q (itemsAs who ctx.cad items) (itemsAs who x.paid items)
            (Returns.netCapital (canadaReturn filed)) .canada 0) (canadaReturn filed).foreign
        have paidTotal : total (itemsAs who ctx.cad items) (·.1.amount) ≤ 2 ^ 50 := by
          rw [show total (itemsAs who ctx.cad items) (·.1.amount) = total (pairsOf ctx.cad items.val) (·.1) from
            total_itemsOf who ctx.cad items.val Prod.fst]
          exact caFits
        have netLe : net.val ≤ 2 ^ 50 := by
          rw [netEq, second.filed]
          exact netBound
        rw [← netEq] at gross lower ⊢
        omega
      · cases read
    refine ⟨⟨filed, net, estimate, filedRead, netRun, estimateRun, netSmall, estimateSmall,
      estimateBillSmall, estimateTotalSmall⟩, ?_, ?_⟩
    · simpa only [Stages.At.netGain, second.filed] using netEq
    · simpa only [itemsCAEq, itemsUSEq, ← rates, second.filed] using estimateEq

/-- Read the estimated disposition pool from the annual filing stage and
the aligned native payment tables. -/
theorem preparationPoolAt_tables_spec (hs : (input x).Small) (hd : (input x).Describes g us ca)
    (ctx : AssemblyView x g ca)
    (assembly : AssemblyInputs ctx) {y : taxes.returns.Year1}
    (tables : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain y)
    (q : Fin x.people.length) (p : Usize) (index : p.val = q.val)
    (member : taxes.returns.Person) (memberAt : x.people.val[p.val]? = some member) :
    preparationPoolAt x ctx.cad y p member ⦃ r =>
      r.val = annualDispositionPool g q (Stages.xsCA g ca ctx.views.canada q)
        (Stages.xsCA g ca ctx.views.us q) ca.rates
        (Stages.At.filed g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried q)
        member.canada_view.taxes ⦄ :=
  (preparationPoolAt_tables_and_paid_spec hs hd ctx assembly tables q p index member memberAt).1

/-- The common-unit entry reads the same payment rows in both views and
uses the native amounts directly for the paid credits. -/
theorem preparationPoolAt_common_and_paid_spec (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1} (tables : TablesRep x g us ca y)
    (q : Fin x.people.length) (p : Usize) (index : p.val = q.val)
    (member : taxes.returns.Person) (memberAt : x.people.val[p.val]? = some member) :
    let items := Stages.xsCA g ca (paidS x) q
    let view := Stages.Views.common (paidS x)
    let filed := Stages.At.filed g us ca view (usGainS x g us) (caGainS x g ca) (input x).carried q
    (preparationPoolAt x x.paid y p member ⦃ r =>
      r.val = annualDispositionPool g q items items ca.rates filed member.canada_view.taxes ⦄) ∧
      (∃ evidence : SalePaidAtInputs x x.paid y p member,
          evidence.net.val = Returns.netCapital filed ∧
          evidence.estimate.map (fun (base, bill) => (income base, bill.val)) =
            annualDispositionEstimate g q items items ca.rates filed member.canada_view.taxes) := by
  let common : AssemblyView x g ca :=
    ⟨x.paid, Stages.Views.common (paidS x), caGainS x g ca, rfl, fun _ => rfl, fun _ => rfl⟩
  have ready : AssemblyInputs common := by
    refine ⟨rfl, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?_, ?_, ?_, small_giftGain hs, caGainS_le hs,
      small_paidS hs, fun _ _ _ same => same, fun _ _ same _ => same⟩
    · intro _ _ bound
      exact bound
    · intro _ a bound
      change a ≤ 8 * big
      omega
    · intro _ a bound
      change a ≤ 4 * 2 ^ 50
      omega
  have estimates := preparationPoolAt_tables_and_paid_spec hs hd common ready tables q p index member memberAt
  exact estimates

theorem preparationPoolAt_common_spec (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1} (tables : TablesRep x g us ca y)
    (q : Fin x.people.length) (p : Usize) (index : p.val = q.val)
    (member : taxes.returns.Person) (memberAt : x.people.val[p.val]? = some member) :
    preparationPoolAt x x.paid y p member ⦃ r =>
      let items := Stages.xsCA g ca (paidS x) q
      r.val = annualDispositionPool g q items items ca.rates
        (Stages.At.filed g us ca (Stages.Views.common (paidS x)) (usGainS x g us) (caGainS x g ca)
          (input x).carried q) member.canada_view.taxes ⦄ :=
  (preparationPoolAt_common_and_paid_spec hs hd tables q p index member memberAt).1

end Tables

end Merrillfront.Law.RustTaxes
