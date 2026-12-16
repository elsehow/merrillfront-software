module

public import Merrillfront.Law.Engine.Proof.SalesPreparationRows

/-!
# Canadian tax allocated to the prepared US baskets

The annual sale pass changes two passive-source cells for a Canadian filer
with a positive net gain. The estimate uses the positive Canadian amounts
from classification and converts each allocated tax after apportioning it.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

private theorem from_success {α : Type} {m : Result α} {P : α → Prop} {out : α}
    (spec : m ⦃ r => P r ⦄) (run : m = .ok out) : P out := by
  simpa only [run, WP.spec_ok] using spec

private theorem sub_from_success {a b out : U128} (run : (a - b : Result U128) = .ok out) :
    out.val = a.val - b.val := by
  have eq := UScalar.sub_equiv a b
  rw [run] at eq
  have remaining := eq.2.1
  omega

private theorem read_index_from_success {α : Type} {v : alloc.vec.Vec α} {p : Usize} {a : α}
    (run : v.index_usize p = .ok a) : v.val[p.val]? = some a := by
  unfold alloc.vec.Vec.index_usize at run
  split at run
  · simp at run
  · rename_i old found
    exact found.trans (congrArg some (Result.ok_injective run))

private theorem index_set_from_success {α : Type} {v : alloc.vec.Vec α} {i : Usize}
    {old : α} {back : α → alloc.vec.Vec α}
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = .ok (old, back)) :
    v.val[i.val]? = some old ∧ back = v.set i := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at run
  obtain ⟨read, found, ends⟩ := SalesShape.bind_success run
  obtain ⟨rfl, setter⟩ := Prod.mk.inj (Result.ok_injective ends)
  exact ⟨read_index_from_success found, setter.symm⟩

/-- Substitute the classified capital inclusion in the income base used to
allocate the member's Canadian bill to the US passive baskets. -/
def salePaidIncome (base : Income) (canada resourced : ℕ) : Income :=
  ⟨fun kind source =>
    match kind, source with
    | .gains, .canada => canada
    | .gains, .resourced => resourced
    | _, _ => base.amount kind source⟩

/-- Replace the Canadian and resourced passive cells. The general basket
and the passive US-source cell retain their preliminary amounts. -/
def salePaidReplace (old : US.Category → Source → ℕ) (canada resourced : ℕ) :
    US.Category → Source → ℕ
  | .passive, .canada => canada
  | .passive, .resourced => resourced
  | category, source => old category source

/-- The modeled replacement from a nonzero Canadian gain. The share of
net inclusion supported by the ordinary Canadian basket uses the ratio
of supported to all positive Canadian gains. -/
def estimatedSalePaid (old : US.Category → Source → ℕ) (base : Income)
    (bill net weight positive : ℕ) (convert : ℕ → ℕ) : US.Category → Source → ℕ :=
  let canada := share net weight positive
  let apportioned := salePaidIncome base canada (net - canada)
  salePaidReplace old
    (convert (US.taxOn bill apportioned .passive .canada))
    (convert (US.taxOn bill apportioned .passive .resourced))

/-- The exact native calculation applied once the member's base, estimate,
and classifier output have been read. In the absent-base case the initial
paid vector already reflects any zeroing for a nontaxable member. -/
def nativeSalePaid (base : Option (taxes.Income × U128)) (net weight positive : U128)
    (quote : Option taxes.currency.Quote) (paid : alloc.vec.Vec Weights) (p : Usize) :
    Result (alloc.vec.Vec Weights) :=
  match base with
  | none => .ok paid
  | some estimate =>
    let (b, bill) := estimate
    do
      let ca ← taxes.returns.canadian_part net weight positive
      let treaty ← net - ca
      let (old, back) ← alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice (taxes.us.PerCategory (taxes.PerSource U128))) paid p
      let canadianTax ← taxes.us.tax_on bill { b with gains := { b.gains with canada := ca, resourced := treaty } }
        .Passive .Canada
      let canadianCredit ← taxes.returns.credit_amount canadianTax quote
      let treatyTax ← taxes.us.tax_on bill { b with gains := { b.gains with canada := ca, resourced := treaty } }
        .Passive .Resourced
      let treatyCredit ← taxes.returns.credit_amount treatyTax quote
      .ok (back { old with passive := { old.passive with canada := canadianCredit, resourced := treatyCredit } })

/-- Only a positive estimate changes this vector. The update is the member's
allocated Canadian bill in the two passive-source cells. -/
def salePaidFromEstimate (paid : List (US.Category → Source → ℕ)) (p : ℕ)
    (base : Option (taxes.Income × U128)) (net weight positive : ℕ) (convert : ℕ → ℕ) :
    List (US.Category → Source → ℕ) :=
  match base with
  | none => paid
  | some (b, bill) =>
    paid.set p (estimatedSalePaid (paid[p]?.getD (fun _ _ => 0)) (income b) bill.val net weight positive convert)

/-- The bounds needed by allocation of the Canadian bill and the
conversion of its allocated parts. -/
structure SalePaidBounds (base : Option (taxes.Income × U128)) (net weight positive : U128)
    (quote : Option taxes.currency.Quote) (convert : ℕ → ℕ) : Prop where
  allocationFits : net.val * min weight.val positive.val ≤ U128.max
  netSmall : net.val ≤ big
  incomeSmall : ∀ x ∈ base, usIncomeWithin big x.1
  billSmall : ∀ x ∈ base, x.2.val ≤ 16 * big
  conversion : ∀ amount : U128, amount.val ≤ 16 * big →
    taxes.returns.credit_amount amount quote ⦃ r => r.val = convert amount.val ⦄

/-- Read the native estimate's successful paid-vector update as exactly
one modeled list update. -/
theorem native_sale_paid_read (base : Option (taxes.Income × U128)) (net weight positive : U128)
    (quote : Option taxes.currency.Quote) (convert : ℕ → ℕ) (p : Usize) (paid after : alloc.vec.Vec Weights)
    (bounded : SalePaidBounds base net weight positive quote convert)
    (run : nativeSalePaid base net weight positive quote paid p = .ok after) :
    after.val.map baskets = salePaidFromEstimate (paid.val.map baskets) p.val base net.val weight.val positive.val convert := by
  cases base with
  | none =>
    have eq : paid = after := Result.ok_injective run
    simp [salePaidFromEstimate, eq]
  | some estimate =>
    obtain ⟨base, bill⟩ := estimate
    have smallIncome := bounded.incomeSmall (base, bill) (by simp)
    have smallBill := bounded.billSmall (base, bill) (by simp)
    simp only [nativeSalePaid] at run
    obtain ⟨ca, canadaRead, run⟩ := SalesShape.bind_success run
    obtain ⟨treaty, treatyRead, run⟩ := SalesShape.bind_success run
    have caEq := from_success (canadian_part_spec net weight positive bounded.allocationFits) canadaRead
    have treatyEq := sub_from_success treatyRead
    have caSmall : ca.val ≤ big := caEq ▸ (share_le _ _ _).trans bounded.netSmall
    have treatySmall : treaty.val ≤ big := treatyEq ▸ (Nat.sub_le _ _).trans bounded.netSmall
    let apportioned := { base with gains := { base.gains with canada := ca, resourced := treaty } }
    have apportionedSmall : usIncomeWithin big apportioned :=
      ⟨smallIncome.wages, smallIncome.interest, smallIncome.dividends,
        ⟨smallIncome.gains.1, caSmall, treatySmall⟩, smallIncome.pensions, smallIncome.benefits⟩
    have modelIncome : income apportioned = salePaidIncome (income base) ca.val treaty.val := by
      unfold income salePaidIncome
      congr 1
      funext kind source
      cases kind <;> cases source <;> rfl
    obtain ⟨⟨old, back⟩, indexed, run⟩ := SalesShape.bind_success run
    obtain ⟨oldAt, setter⟩ := index_set_from_success indexed
    obtain ⟨caTax, caTaxRead, run⟩ := SalesShape.bind_success run
    have caTaxEq := from_success (tax_on_spec bill apportioned .Passive .Canada apportionedSmall smallBill) caTaxRead
    have caTaxSmall : caTax.val ≤ 16 * big := by rw [caTaxEq]; exact (share_le _ _ _).trans smallBill
    obtain ⟨caCredit, caCreditRead, run⟩ := SalesShape.bind_success run
    have caCreditEq := from_success (bounded.conversion caTax caTaxSmall) caCreditRead
    obtain ⟨treatyTax, treatyTaxRead, run⟩ := SalesShape.bind_success run
    have treatyTaxEq := from_success (tax_on_spec bill apportioned .Passive .Resourced apportionedSmall smallBill) treatyTaxRead
    have treatyTaxSmall : treatyTax.val ≤ 16 * big := by rw [treatyTaxEq]; exact (share_le _ _ _).trans smallBill
    obtain ⟨treatyCredit, treatyCreditRead, finish⟩ := SalesShape.bind_success run
    have treatyCreditEq := from_success (bounded.conversion treatyTax treatyTaxSmall) treatyCreditRead
    have updated := Result.ok_injective finish
    rw [← updated, setter]
    simp only [alloc.vec.Vec.set_val_eq, List.map_set, salePaidFromEstimate, List.getElem?_map,
      oldAt, Option.map_some, Option.getD_some]
    congr 1
    funext category source
    cases category <;> cases source <;>
      simp [estimatedSalePaid, salePaidReplace, baskets, perCategory, amounts, perSource,
        category, caCreditEq, caTaxEq, treatyCreditEq, treatyTaxEq, modelIncome, caEq, treatyEq]

/-- The first paid-table action clears the member's whole row if their
Canadian tax view is absent. -/
def salePaidInitialize (member : taxes.returns.Person) (p : ℕ)
    (old : List (US.Category → Source → ℕ)) : List (US.Category → Source → ℕ) :=
  if member.canada_view.taxes then old else old.set p (fun _ _ => 0)

private theorem initial_paid_read (member : taxes.returns.Person) (y : taxes.returns.Year1)
    (p : Usize) (treaty : alloc.vec.Vec taxes.returns.FromUs) (canadaPaid : alloc.vec.Vec Weights)
    (run : (if member.canada_view.taxes then Result.ok (y.treaty, y.canada_paid) else do
      let t ← taxes.us.zero
      let (_, paidBack) ← alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice (taxes.us.PerCategory (taxes.PerSource U128))) y.canada_paid p
      let (_, treatyBack) ← alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice taxes.returns.FromUs) y.treaty p
      .ok (treatyBack ⟨0#u128, 0#u128, 0#u128⟩, paidBack t.foreign)) = .ok (treaty, canadaPaid)) :
    canadaPaid.val.map baskets = salePaidInitialize member p.val (y.canada_paid.val.map baskets) := by
  by_cases taxed : member.canada_view.taxes
  · simp only [taxed, ↓reduceIte] at run
    simp [salePaidInitialize, taxed, ← (Prod.mk.inj (Result.ok_injective run)).2]
  · simp only [taxed] at run
    obtain ⟨zero, zeroed, run⟩ := SalesShape.bind_success run
    obtain ⟨⟨_, back⟩, indexed, run⟩ := SalesShape.bind_success run
    obtain ⟨_, _, finish⟩ := SalesShape.bind_success run
    have setter := (index_set_from_success indexed).2
    have selected := (Prod.mk.inj (Result.ok_injective finish)).2
    have zeroBasket : baskets zero.foreign = fun _ _ => 0 := by
      have totalEq : totals zero = US.Totals.zero :=
        from_success (m := taxes.us.zero) us_zero_spec zeroed
      exact congrArg US.Totals.foreign totalEq
    simp [salePaidInitialize, taxed, ← selected, setter, List.map_set, zeroBasket]

private theorem pool_preserves_base (base after : Option (taxes.Income × U128)) (net pool : U128)
    (run : preparationPoolValue base net = .ok (after, pool)) : after = base := by
  cases base with
  | none => exact (Prod.mk.inj (Result.ok_injective run)).1.symm
  | some estimate =>
    obtain ⟨income, bill⟩ := estimate
    simp only [preparationPoolValue] at run
    obtain ⟨_, _, run⟩ := SalesShape.bind_success run
    obtain ⟨_, _, finish⟩ := SalesShape.bind_success run
    exact (Prod.mk.inj (Result.ok_injective finish)).1.symm

/-- The net Canadian inclusion in the preliminary filed return. -/
def filedSaleNet (filed : taxes.canada.Return) : Result U128 := do
  let gain ← taxes.canada.capital filed.income
  let loss ← taxes.canada.loss_deduction filed
  taxes.sub gain loss

/-- Additional per-member evidence for the paid cells. A separate pool
proof can establish the preliminary Canadian base, net inclusion and bill. -/
structure SalePaidAtInputs (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (base : taxes.returns.Year1) (p : Usize) (member : taxes.returns.Person)
    (quote : Option taxes.currency.Quote) (convert : ℕ → ℕ) where
  filed : taxes.canada.Return
  net : U128
  estimate : Option (taxes.Income × U128)
  filedAt : base.filed.val[p.val]? = some filed
  netAt : filedSaleNet filed = .ok net
  estimateAt : preparationPoolBase input paid base p member filed net = .ok estimate
  netSmall : net.val ≤ big
  incomeSmall : ∀ x ∈ estimate, usIncomeWithin big x.1
  billSmall : ∀ x ∈ estimate, x.2.val ≤ 16 * big
  conversion : ∀ amount : U128, amount.val ≤ 16 * big →
    taxes.returns.credit_amount amount quote ⦃ r => r.val = convert amount.val ⦄

/-- The classification also determines the amount of positive Canadian
gain supporting the ordinary passive basket, independently of carry-in. -/
def SaleSummaryAtInputs.dispositions {input paid quotes sales base p expected}
    (evidence : SaleSummaryAtInputs input paid quotes sales base p expected) : List StockSales.Disposition :=
  let linked := preparedLinkedAt sales (alloc.vec.Vec.new _) p
  preparedDispositions linked
    (projectedResidual (preparedResidualGains linked evidence.member evidence.annualUS evidence.annualCA))

def SaleSummaryAtInputs.positiveCanadian {input paid quotes sales base p expected}
    (evidence : SaleSummaryAtInputs input paid quotes sales base p expected) : ℕ :=
  (evidence.dispositions.map (·.canada.toNat)).sum

def SaleSummaryAtInputs.classification {input paid quotes sales base p expected}
    (evidence : SaleSummaryAtInputs input paid quotes sales base p expected) : StockSales.Classification :=
  StockSales.classifyAll evidence.member.facts.status.resident_in_canada evidence.pool.val
    evidence.positiveCanadian evidence.convert evidence.dispositions

/-- The paid table edit for the member's modeled classification and
preliminary tax. The edit has no effect on any other member. -/
def salePaidStep {input paid quotes sales base p expected}
    (row : SaleSummaryAtInputs input paid quotes sales base p expected)
    (evidence : SalePaidAtInputs input paid base p row.member (preparedQuoteAt quotes p) row.convert)
    (old : List (US.Category → Source → ℕ)) : List (US.Category → Source → ℕ) :=
  salePaidFromEstimate (salePaidInitialize row.member p.val old) p.val evidence.estimate evidence.net.val
    row.classification.canadianWeight row.positiveCanadian row.convert

set_option maxHeartbeats 600000 in
/-- On success a native member iteration writes precisely the modeled
paid-table edit. Reads of the filed return, gain totals and estimate use
the stable preliminary tables. -/
theorem prepare_body_paid_step
    (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes))
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale))
    {base y : taxes.returns.Year1} (same : FilingTablesUnchanged base y)
    (basis : alloc.vec.Vec Weights) (rows : alloc.vec.Vec taxes.returns.sales.Sources) (p : Usize)
    {expected : SaleSummary}
    (row : SaleSummaryAtInputs input paid quotes sales base p expected)
    (evidence : SalePaidAtInputs input paid base p row.member (preparedQuoteAt quotes p) row.convert)
    {after : taxes.returns.Year1} {basisAfter : alloc.vec.Vec Weights}
    {rowsAfter : alloc.vec.Vec taxes.returns.sales.Sources} {q : Usize}
    (run : taxes.returns.sales.prepare_loop0.body input paid quotes sales (alloc.vec.Vec.new _) y basis rows p =
      .ok (.cont (after, basisAfter, rowsAfter, q))) :
    after.canada_paid.val.map baskets = salePaidStep row evidence (y.canada_paid.val.map baskets) := by
  have lt := (List.getElem?_eq_some_iff.mp row.memberAt).1
  have inside : p < input.people.len := by scalar_tac
  unfold taxes.returns.sales.prepare_loop0.body at run
  dsimp only at run
  simp only [inside, ↓reduceIte] at run
  obtain ⟨member, memberRead, run⟩ := SalesShape.bind_success run
  have memberEq := read_index_from_success memberRead
  rw [row.memberAt, Option.some.injEq] at memberEq
  subst member
  obtain ⟨quote, quoteRead, run⟩ := SalesShape.bind_success run
  have quoteEq := prepared_quote_read quotes p quote quoteRead
  obtain ⟨filed, filedRead, run⟩ := SalesShape.bind_success run
  have preliminaryFiled := read_index_from_success filedRead
  rw [same.filed, evidence.filedAt, Option.some.injEq] at preliminaryFiled
  subst filed
  obtain ⟨gain, gainRead, run⟩ := SalesShape.bind_success run
  obtain ⟨loss, lossRead, run⟩ := SalesShape.bind_success run
  obtain ⟨net, netRead, run⟩ := SalesShape.bind_success run
  have netAt : filedSaleNet evidence.filed = .ok net := by simp [filedSaleNet, gainRead, lossRead, netRead]
  have netEq := Result.ok_injective (netAt.symm.trans evidence.netAt)
  subst net
  obtain ⟨⟨treaty, initialPaid⟩, initialRead, run⟩ := SalesShape.bind_success run
  have initial := initial_paid_read row.member y p treaty initialPaid initialRead
  obtain ⟨estimate, estimateRead, run⟩ := SalesShape.bind_success run
  change preparationPoolBase input paid y p row.member evidence.filed evidence.net = .ok estimate at estimateRead
  have estimateEq : estimate = evidence.estimate := by
    have stable : preparationPoolBase input paid y p row.member evidence.filed evidence.net =
        preparationPoolBase input paid base p row.member evidence.filed evidence.net := by
      simp only [preparationPoolBase, same.paid]
    exact Result.ok_injective (estimateRead.symm.trans (stable.trans evidence.estimateAt))
  subst estimate
  obtain ⟨⟨preserved, pool⟩, poolRead, run⟩ := SalesShape.bind_success run
  change preparationPoolValue evidence.estimate evidence.net = .ok (preserved, pool) at poolRead
  have retainedBase := pool_preserves_base evidence.estimate preserved evidence.net pool poolRead
  subst preserved
  change y.filed.index_usize p = .ok evidence.filed at filedRead
  have poolAt : preparationPoolAt input paid y p row.member = .ok pool := by
    simp [preparationPoolAt, filedRead, gainRead, lossRead, netRead, estimateRead, poolRead]
  have expectedPool := (preparationPoolAt_stable input paid same p row.member).trans row.poolAt
  have poolEq := Result.ok_injective (poolAt.symm.trans expectedPool)
  subst pool
  obtain ⟨linked, selectSales, run⟩ := SalesShape.bind_success run
  have selectedEq := prepared_linked_read sales (alloc.vec.Vec.new _) p linked selectSales
  subst linked
  obtain ⟨⟨givenUS, givenCA⟩, totals, run⟩ := SalesShape.bind_success run
  have ⟨totalUS, totalCA⟩ := from_success
    (linked_gain_totals_spec _ row.linkedUsFits row.linkedCaFits) totals
  obtain ⟨shortGain, castGain, run⟩ := SalesShape.bind_success run
  obtain ⟨shortLoss, castLoss, run⟩ := SalesShape.bind_success run
  have ⟨shortGainFit, shortLossFit⟩ := row.shortFits
  simp only [big] at shortGainFit shortLossFit
  have shortGainEq := from_success
    (UScalar.hcast_inBounds_spec .I128 row.member.us_short_gain (by scalar_tac)) castGain
  have shortLossEq := from_success
    (UScalar.hcast_inBounds_spec .I128 row.member.us_short_loss (by scalar_tac)) castLoss
  obtain ⟨short, shortRead, run⟩ := SalesShape.bind_success run
  obtain ⟨annualUS, usRead, run⟩ := SalesShape.bind_success run
  have usEq := read_index_from_success usRead
  rw [same.usGain, row.usAt, Option.some.injEq] at usEq
  subst annualUS
  obtain ⟨usTotal, usTotalRead, run⟩ := SalesShape.bind_success run
  obtain ⟨remainingUS, remainingUsRead, run⟩ := SalesShape.bind_success run
  obtain ⟨annualCA, caRead, run⟩ := SalesShape.bind_success run
  have caEq := read_index_from_success caRead
  rw [same.caGain, row.caAt, Option.some.injEq] at caEq
  subst annualCA
  obtain ⟨remainingCA, remainingCaRead, run⟩ := SalesShape.bind_success run
  have residualEq : (remainingUS.val, remainingCA.val) =
      preparedResidualGains (preparedLinkedAt sales (alloc.vec.Vec.new _) p) row.member row.annualUS row.annualCA := by
    simp [preparedResidualGains, sale_signed_sub_of_ok remainingUsRead, sale_signed_add_of_ok usTotalRead,
      sale_signed_sub_of_ok shortRead, shortGainEq, shortLossEq, totalUS, sale_signed_sub_of_ok remainingCaRead, totalCA]
  obtain ⟨residual, residualRead, run⟩ := SalesShape.bind_success run
  have residualMatches := (prepared_residual_read remainingUS remainingCA residual residualRead).trans
    (congrArg projectedResidual residualEq)
  obtain ⟨⟨classifiedRow, weight, positive⟩, classification, run⟩ := SalesShape.bind_success run
  have ⟨denominator, classifiedAs⟩ := prepared_classification_read _ residual _
    row.member.facts.status.resident_in_canada row.pool quote row.convert residualMatches
    (by simpa only [quoteEq] using row.classifier) classifiedRow weight positive classification
  have positiveEq : positive.val = row.positiveCanadian := denominator
  have weightEq : weight.val = row.classification.canadianWeight :=
    congrArg StockSales.Classification.canadianWeight classifiedAs
  have positiveSmall : positive.val ≤ big := by
    rw [positiveEq]
    exact row.classifier.fitsCA
  have fits : evidence.net.val * min weight.val positive.val ≤ U128.max :=
    (Nat.mul_le_mul evidence.netSmall ((Nat.min_le_right _ _).trans positiveSmall)).trans
      (by simp [big, U128.max_eq])
  obtain ⟨⟨_, _⟩, _, run⟩ := SalesShape.bind_success run
  obtain ⟨updated, paidRead, run⟩ := SalesShape.bind_success run
  have paidAs := native_sale_paid_read evidence.estimate evidence.net weight positive quote
    row.convert p initialPaid updated
    ⟨fits, evidence.netSmall, evidence.incomeSmall, evidence.billSmall, by rw [quoteEq]; exact evidence.conversion⟩
    paidRead
  repeat'
    obtain ⟨_, _, tail⟩ := SalesShape.bind_success run
    clear run
    have run := tail
    clear tail
  have returned := congrArg (fun state => state.1.canada_paid) (ControlFlow.cont.inj (Result.ok_injective run))
  change updated = after.canada_paid at returned
  rw [← returned, paidAs, initial, weightEq, positiveEq]
  rfl

/-- The modeled replacement for one preliminary paid row. -/
def salePaidMember {input paid quotes sales base p expected}
    (row : SaleSummaryAtInputs input paid quotes sales base p expected)
    (evidence : SalePaidAtInputs input paid base p row.member (preparedQuoteAt quotes p) row.convert)
    (old : US.Category → Source → ℕ) : US.Category → Source → ℕ :=
  let initial := if row.member.canada_view.taxes then old else fun _ _ => 0
  match evidence.estimate with
  | none => initial
  | some (incomeBase, bill) =>
    estimatedSalePaid initial (income incomeBase) bill.val evidence.net.val
      row.classification.canadianWeight row.positiveCanadian row.convert

private theorem salePaidStep_own {input paid quotes sales base p expected}
    (row : SaleSummaryAtInputs input paid quotes sales base p expected)
    (evidence : SalePaidAtInputs input paid base p row.member (preparedQuoteAt quotes p) row.convert)
    (old : List (US.Category → Source → ℕ)) :
    (salePaidStep row evidence old)[p.val]? = old[p.val]?.map (salePaidMember row evidence) := by
  cases estimate : evidence.estimate with
  | none =>
    by_cases taxes : row.member.canada_view.taxes <;>
      cases atRow : old[p.val]? <;>
      simp [salePaidStep, salePaidMember, salePaidInitialize, salePaidFromEstimate,
        List.getElem?_set_self', estimate, taxes, atRow, Function.const]
  | some pair =>
    obtain ⟨incomeBase, bill⟩ := pair
    by_cases taxes : row.member.canada_view.taxes <;>
      cases atRow : old[p.val]? <;>
      simp [salePaidStep, salePaidMember, salePaidInitialize, salePaidFromEstimate,
        List.getElem?_set_self', estimate, taxes, atRow, Function.const]

private theorem salePaidStep_other {input paid quotes sales base p expected}
    (row : SaleSummaryAtInputs input paid quotes sales base p expected)
    (evidence : SalePaidAtInputs input paid base p row.member (preparedQuoteAt quotes p) row.convert)
    (old : List (US.Category → Source → ℕ)) (j : ℕ) (different : p.val ≠ j) :
    (salePaidStep row evidence old)[j]? = old[j]? := by
  cases estimate : evidence.estimate with
  | none =>
    by_cases taxes : row.member.canada_view.taxes <;>
      simp [salePaidStep, salePaidInitialize, salePaidFromEstimate, estimate, taxes, different]
  | some pair =>
    obtain ⟨incomeBase, bill⟩ := pair
    by_cases taxes : row.member.canada_view.taxes <;>
      simp [salePaidStep, salePaidInitialize, salePaidFromEstimate, estimate, taxes, different]

/-- Each modeled final row comes from the same member's preliminary
paid row, classified gains, net inclusion and Canadian bill. -/
def SalePaidPassInputs (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes))
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale)) (base : taxes.returns.Year1)
    (summaries : Fin input.people.length → SaleSummary)
    (expected : Fin input.people.length → US.Category → Source → ℕ) : Prop :=
  ∀ (p : Usize) (active : p.val < input.people.length),
    ∃ (row : SaleSummaryAtInputs input paid quotes sales base p (summaries ⟨p.val, active⟩))
      (evidence : SalePaidAtInputs input paid base p row.member (preparedQuoteAt quotes p) row.convert),
      base.canada_paid.val[p.val]?.map (salePaidMember row evidence ∘ baskets) =
        some (expected ⟨p.val, active⟩)

/-- The successful first pass writes each member's modeled row using
the preliminary row for that member. -/
theorem prepare_first_pass_paid_rows
    (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes))
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale)) (base : taxes.returns.Year1)
    (summaries : Fin input.people.length → SaleSummary)
    (expected : Fin input.people.length → US.Category → Source → ℕ)
    (ready : SalePaidPassInputs input paid quotes sales base summaries expected)
    (people joint after basisAfter rowsAfter)
    (ran : taxes.returns.sales.prepare_loop0 input paid quotes sales base (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = .ok (people, joint, after, basisAfter, rowsAfter)) :
    ∀ j : Fin input.people.length, after.canada_paid.val[j.val]?.map baskets = some (expected j) := by
  unfold taxes.returns.sales.prepare_loop0 at ran
  refine SalesShape.successful_loop
    (fun (t, b, r, p) => taxes.returns.sales.prepare_loop0.body input paid quotes sales (alloc.vec.Vec.new _) t b r p)
    (fun (t, _, _, p) => FilingTablesUnchanged base t ∧ ∀ j : Fin input.people.length,
      t.canada_paid.val[j.val]?.map baskets =
        if j.val < p.val then some (expected j) else base.canada_paid.val[j.val]?.map baskets)
    (fun (_, _, t, _, _) => ∀ j : Fin input.people.length,
      t.canada_paid.val[j.val]?.map baskets = some (expected j))
    (fun (_, _, _, p) => input.people.length - p.val) ?_ _
    (people, joint, after, basisAfter, rowsAfter) ?_ ran
  · rintro ⟨t, basis, rows, p⟩ output ⟨same, paidRows⟩ body
    cases output with
    | done final =>
      obtain ⟨_, _, out, _, _⟩ := final
      have shape := prepare_body_shape input paid quotes sales (alloc.vec.Vec.new _) t basis rows p _ body
      have reachedEnd : input.people.length ≤ p.val := shape.2.2.2
      have finished : ¬ p < input.people.len := by scalar_tac
      unfold taxes.returns.sales.prepare_loop0.body at body
      dsimp only at body
      simp only [finished, ↓reduceIte] at body
      have finalEq := congrArg (fun state => state.2.2.1)
        (ControlFlow.done.inj (Result.ok_injective body))
      change t = out at finalEq
      intro j
      rw [← finalEq, paidRows j, ite_eq_left (j.isLt.trans_le reachedEnd)]
    | cont next =>
      obtain ⟨following, followingBasis, followingRows, q⟩ := next
      obtain ⟨kept, increment, active⟩ :=
        prepare_body_preserves input paid quotes sales (alloc.vec.Vec.new _) t basis rows p _ body
      obtain ⟨row, evidence, modeled⟩ := ready p active
      have exactStep := prepare_body_paid_step input paid quotes sales same basis rows p row evidence body
      refine ⟨⟨⟨kept.paid.trans same.paid, kept.xsUS.trans same.xsUS,
        kept.usGain.trans same.usGain, kept.caGain.trans same.caGain, kept.filed.trans same.filed⟩, ?_⟩, ?_⟩
      · intro j
        have read := congrArg (fun values : List (US.Category → Source → ℕ) => values[j.val]?) exactStep
        change (following.canada_paid.val.map baskets)[j.val]? = _ at read
        simp only [List.getElem?_map] at read
        change following.canada_paid.val[j.val]?.map baskets =
          ((salePaidStep row evidence (t.canada_paid.val.map baskets))[j.val]?) at read
        change following.canada_paid.val[j.val]?.map baskets = _
        rw [read]
        by_cases index : j.val = p.val
        · have atP : j = ⟨p.val, active⟩ := Fin.ext index
          subst j
          have before : t.canada_paid.val[p.val]?.map baskets = base.canada_paid.val[p.val]?.map baskets := by
            simpa only [Fin.val_mk, Nat.lt_irrefl, ↓reduceIte] using paidRows ⟨p.val, active⟩
          have written : p.val < q.val := by omega
          rw [salePaidStep_own, List.getElem?_map, before, Option.map_map]
          simpa only [Fin.val_mk, written, ↓reduceIte] using modeled
        · rw [salePaidStep_other _ _ _ _ (Ne.symm index), List.getElem?_map, paidRows]
          have before : j.val < q.val ↔ j.val < p.val := by omega
          simp only [before]
      · simp only
        omega
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun j => ?_⟩
    have first : ¬ j.val < (0#usize : Usize).val := by scalar_tac
    exact (ite_eq_right first).symm

/-- Group allocation preserves the Canada-paid rows derived by the
member pass, so a successful preparation supplies each row's model. -/
theorem prepare_paid_rows
    (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes))
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale)) (base : taxes.returns.Year1)
    (summaries : Fin input.people.length → SaleSummary)
    (expected : Fin input.people.length → US.Category → Source → ℕ)
    (ready : SalePaidPassInputs input paid quotes sales base summaries expected)
    (out) (run : taxes.returns.sales.prepare input paid quotes sales base = .ok out) :
    ∀ j : Fin input.people.length, out.2.canada_paid.val[j.val]?.map baskets = some (expected j) := by
  unfold taxes.returns.sales.prepare at run
  obtain ⟨⟨people, joint, prepared, basis, rows⟩, ran, rest⟩ := SalesShape.bind_success run
  have rowsRead := prepare_first_pass_paid_rows input paid quotes sales base summaries expected ready
    people joint prepared basis rows ran
  iterate 4
    obtain ⟨_, _, rest⟩ := SalesShape.bind_success rest
  obtain rfl := Result.ok_injective rest
  exact rowsRead

end Merrillfront.Law.RustTaxes
