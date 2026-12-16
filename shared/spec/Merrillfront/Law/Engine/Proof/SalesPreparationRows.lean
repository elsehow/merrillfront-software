module

public import Merrillfront.Law.Engine.Proof.Sales
public import Merrillfront.Law.Engine.Proof.SalesPreparationShape

/-!
# Disposition rows in annual preparation

A successful member iteration reads the linked dispositions, fills the
difference from the annual gain totals with the projected residual, and
appends the classified gains and losses with that member's carry-in.
-/

@[expose] public section

open Aeneas Aeneas.Std
open taxes.returns.sales (Sale)

namespace Merrillfront.Law.RustTaxes

private theorem bind_success {α β : Type} {m : Result α} {k : α → Result β} {r : β}
    (ok : Std.bind m k = .ok r) : ∃ a, m = .ok a ∧ k a = .ok r := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa [bind_tc_eq] using ok⟩
  | vis e tail => simp at ok
  | div => simp at ok

private theorem result_value {α : Type} {m : Result α} {P : α → Prop} {out : α}
    (spec : m ⦃ r => P r ⦄) (run : m = .ok out) : P out := by
  simpa only [run, WP.spec_ok] using spec

private theorem indexed_value {α : Type} (v : alloc.vec.Vec α) (p : Usize) (x : α)
    (read : v.index_usize p = .ok x) : v.val[p.val]? = some x := by
  unfold alloc.vec.Vec.index_usize at read
  split at read
  · simp at read
  · rename_i value eq
    exact eq.trans (congrArg some (Result.ok_injective read))

def preparedLinkedAt (sales : Slice (alloc.vec.Vec Sale)) (empty : alloc.vec.Vec Sale) (p : Usize) :
    alloc.vec.Vec Sale :=
  sales.val[p.val]?.getD empty

theorem prepared_linked_read (sales : Slice (alloc.vec.Vec Sale)) (empty : alloc.vec.Vec Sale)
    (p : Usize) (linked : alloc.vec.Vec Sale)
    (read : (if p < sales.len then sales.index_usize p else .ok empty) = .ok linked) :
    linked = preparedLinkedAt sales empty p := by
  by_cases found : p < sales.len
  · have lt : p.val < sales.length := by scalar_tac
    have indexed := result_value (Slice.index_usize_spec sales p lt) (by simpa [found] using read)
    simpa [preparedLinkedAt, List.getElem?_eq_getElem lt] using indexed
  · have outside : sales.length ≤ p.val := by scalar_tac
    have eq : empty = linked := Result.ok_injective (by simpa [found] using read)
    simp [preparedLinkedAt, List.getElem?_eq_none outside, ← eq]

def preparedQuoteAt (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes)) (p : Usize) :
    Option taxes.currency.Quote :=
  quotes.bind fun v => v.val[p.val]?.map (·.cad_to_usd)

theorem prepared_quote_read (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes)) (p : Usize)
    (out : Option taxes.currency.Quote)
    (read : (match quotes with
      | none => Result.ok none
      | some v => do
        let q ← v.index_usize p
        .ok (some q.cad_to_usd)) = .ok out) :
    out = preparedQuoteAt quotes p := by
  cases quotes with
  | none => exact (Result.ok_injective read).symm
  | some v =>
    obtain ⟨q, indexed, done⟩ := bind_success read
    have known := indexed_value v p q indexed
    simpa [preparedQuoteAt, known] using (Result.ok_injective done).symm

/-- The native Canadian base and bill used to estimate tax on dispositions. -/
def preparationPoolBase (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (y : taxes.returns.Year1) (p : Usize) (member : taxes.returns.Person)
    (filed : taxes.canada.Return) (net : U128) : Result (Option (taxes.Income × U128)) := do
  if net = 0#u128 then .ok none
  else if member.canada_view.taxes then
    let selected ← y.paid.index_usize p
    let items ← taxes.returns.items input.wrappers input.canada_shelters paid selected
    let base ← taxes.returns.ca_base_at member.facts.status.resident_in_canada paid
      input.paid items net taxes.Source.Canada 0#u128
    let wagesAndDividends ← base.wages.us + base.dividends.us
    let fromUS ← wagesAndDividends + base.pensions.us
    let relief ← taxes.sub fromUS filed.foreign
    let dividends ← taxes.sub base.dividends.us relief
    let bill ← taxes.canada.return_tax input.canada_rates { filed with foreign_tax := 0#u128 }
    .ok (some ({ base with dividends := { base.dividends with us := dividends } }, bill))
  else .ok none

/-- The preparation preserves the base for credit allocation and reads the
estimated Canadian pool from that same base and bill. -/
def preparationPoolValue (base : Option (taxes.Income × U128)) (net : U128) :
    Result (Option (taxes.Income × U128) × U128) :=
  match base with
  | none => .ok (none, 0#u128)
  | some withTax =>
    let (income, bill) := withTax
    do
      let total ← taxes.income_total income
      let pool ← taxes.schedule.share bill net total
      .ok (base, pool)

/-- Expose the actual pool input of the classifier using the translated
native Canadian tax calculation and the same annual inputs. -/
def preparationPoolAt (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (y : taxes.returns.Year1) (p : Usize) (member : taxes.returns.Person) : Result U128 := do
  let filed ← y.filed.index_usize p
  let gain ← taxes.canada.capital filed.income
  let loss ← taxes.canada.loss_deduction filed
  let net ← taxes.sub gain loss
  let base ← preparationPoolBase input paid y p member filed net
  let (_, pool) ← preparationPoolValue base net
  .ok pool

/-- The US and Canadian gain still unmatched by linked sales, in the
respective units of the annual preparation input. -/
def preparedResidualGains (linked : alloc.vec.Vec Sale) (member : taxes.returns.Person)
    (annualUS annualCA : I128) : ℤ × ℤ :=
  ((member.us_short_gain.val : ℤ) - member.us_short_loss.val + annualUS.val -
      (linked.val.map (·.us.val)).sum, annualCA.val - (linked.val.map (·.canada.val)).sum)

/-- A residual has no payment evidence. Its amounts are the difference
between the annual totals and the linked dispositions. -/
def projectedResidual (gains : ℤ × ℤ) : Option StockSales.Disposition :=
  if gains = (0, 0) then none else some ⟨gains.1, gains.2, none, true, 267500⟩

def preparedNativeResidual (us ca : I128) : Result (Option Sale) :=
  if us != 0#i128 then do
    let s ← taxes.returns.sales.Sale.projection us ca
    .ok (some s)
  else if ca != 0#i128 then do
    let s ← taxes.returns.sales.Sale.projection us ca
    .ok (some s)
  else .ok none

theorem prepared_residual_read (us ca : I128) (residual : Option Sale)
    (read : preparedNativeResidual us ca = .ok residual) :
    residual.map disposition = projectedResidual (us.val, ca.val) := by
  by_cases usZero : us = 0#i128
  · by_cases caZero : ca = 0#i128
    · subst us ca
      have empty := Result.ok_injective read
      rw [← empty]
      rfl
    · have valueNe : ca.val ≠ 0 := fun h => caZero (IScalar.eq_of_val_eq h)
      simp [preparedNativeResidual, usZero, caZero] at read
      obtain ⟨s, projected, finish⟩ := bind_success read
      have hs := result_value (residual_disposition_spec 0#i128 ca) projected
      rw [← Result.ok_injective finish]
      simp [projectedResidual, hs, Prod.mk.injEq, usZero, valueNe]
  · have valueNe : us.val ≠ 0 := fun h => usZero (IScalar.eq_of_val_eq h)
    simp [preparedNativeResidual, usZero] at read
    obtain ⟨s, projected, finish⟩ := bind_success read
    have hs := result_value (residual_disposition_spec us ca) projected
    rw [← Result.ok_injective finish]
    simp [projectedResidual, hs, Prod.mk.injEq, valueNe]

/-- The classifier's sale list, including any synthetic residual. -/
def preparedDispositions (linked : alloc.vec.Vec Sale) (residual : Option StockSales.Disposition) :
    List StockSales.Disposition :=
  linked.val.map disposition ++ residual.toList

/-- The conditions of the linked-plus-residual classification proof, read
on the modeled dispositions. A projected residual has no observed payment. -/
structure PreparedClassificationBounds (linked : alloc.vec.Vec Sale)
    (residual : Option StockSales.Disposition) (pool : U128)
    (quote : Option taxes.currency.Quote) (convert : ℕ → ℕ) : Prop where
  fitsUS : ((preparedDispositions linked residual).map (·.us.natAbs)).sum ≤ U128.max
  fitsCA : ((preparedDispositions linked residual).map (·.canada.toNat)).sum ≤ big
  count : (preparedDispositions linked residual).length ≤ Usize.max
  poolSmall : pool.val ≤ big
  observed : ∀ s ∈ preparedDispositions linked residual, ∀ a ∈ s.paidUS, a ≤ big
  translation : ∀ a : U128, a.val ≤ pool.val →
    taxes.returns.credit_amount a quote ⦃ r => r.val = convert a.val ⦄
  converted : ∀ n ≤ pool.val, convert n ≤ big

def preparedSummaryWithCarry (member : taxes.returns.Person) (c : StockSales.Classification) : SaleSummary :=
  let carry := member.carried.us_losses.short.val + member.carried.us_losses.long.val
  let abroad := member.facts.status.resident_in_canada
  ⟨c.canadianGain, c.treatyGain, c.domesticGain, c.foreignLoss + (if abroad then carry else 0),
    c.domesticLoss + (if abroad then 0 else carry), c.estimated⟩

def preparedMemberSummary (member : taxes.returns.Person) (linked : alloc.vec.Vec Sale)
    (annualUS annualCA : I128) (pool : U128) (convert : ℕ → ℕ) : SaleSummary :=
  let sales := preparedDispositions linked (projectedResidual (preparedResidualGains linked member annualUS annualCA))
  preparedSummaryWithCarry member
    (StockSales.classifyAll member.facts.status.resident_in_canada pool.val
      (sales.map (·.canada.toNat)).sum convert sales)

theorem prepared_classification_read (linked : alloc.vec.Vec Sale) (residual : Option Sale)
    (expected : Option StockSales.Disposition) (abroad : Bool) (pool : U128)
    (quote : Option taxes.currency.Quote) (convert : ℕ → ℕ)
    (related : residual.map disposition = expected)
    (bounds : PreparedClassificationBounds linked expected pool quote convert)
    (row : taxes.returns.sales.Sources) (weight positive : U128)
    (read : taxes.returns.sales.classify linked residual abroad pool quote = .ok (row, weight, positive)) :
    positive.val = ((preparedDispositions linked expected).map (·.canada.toNat)).sum ∧
    classified row weight =
      StockSales.classifyAll abroad pool.val ((preparedDispositions linked expected).map (·.canada.toNat)).sum
        convert (preparedDispositions linked expected) := by
  have same : (linked.val ++ residual.toList).map disposition = preparedDispositions linked expected := by
    rw [preparedDispositions, List.map_append, ← related]
    cases residual <;> rfl
  have usBound : ((linked.val ++ residual.toList).map (·.us.val.natAbs)).sum ≤ U128.max := by
    simpa only [← same, List.map_map, Function.comp_def, disposition] using bounds.fitsUS
  have caBound : ((linked.val ++ residual.toList).map (·.canada.val.toNat)).sum ≤ big := by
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
  obtain ⟨denominator, categories⟩ := result_value
    (classify_sales_spec linked residual abroad pool quote convert usBound caBound count
      bounds.poolSmall observed bounds.translation bounds.converted) read
  constructor
  · simpa only [← same, List.map_map, Function.comp_def, disposition] using denominator
  · simpa only [← same, List.map_map, Function.comp_def, disposition, ← denominator] using categories

theorem sale_signed_add_of_ok {a b out : I128} (run : (a + b : Result I128) = .ok out) :
    out.val = a.val + b.val := by
  have eq := IScalar.add_equiv a b
  rw [run] at eq
  exact eq.2.1

theorem sale_signed_sub_of_ok {a b out : I128} (run : (a - b : Result I128) = .ok out) :
    out.val = a.val - b.val := by
  have eq := IScalar.sub_equiv a b
  rw [run] at eq
  exact eq.2.1

private theorem unsigned_add_of_ok {a b out : U128} (run : (a + b : Result U128) = .ok out) :
    out.val = a.val + b.val := by
  have eq := UScalar.add_equiv a b
  rw [run] at eq
  exact eq.2.1

private def carriedLosses (member : taxes.returns.Person) (row : taxes.returns.sales.Sources) :
    Result (U128 × U128) :=
  if member.facts.status.resident_in_canada then do
    let carry ← member.carried.us_losses.short + member.carried.us_losses.long
    let foreignLoss ← row.foreign_loss + carry
    .ok (foreignLoss, row.domestic_loss)
  else do
    let carry ← member.carried.us_losses.short + member.carried.us_losses.long
    let domesticLoss ← row.domestic_loss + carry
    .ok (row.foreign_loss, domesticLoss)

private theorem carried_row_read (member : taxes.returns.Person) (row : taxes.returns.sales.Sources)
    (weight foreignLoss domesticLoss : U128)
    (read : carriedLosses member row = .ok (foreignLoss, domesticLoss)) :
    saleSummary { row with foreign_loss := foreignLoss, domestic_loss := domesticLoss } =
      preparedSummaryWithCarry member (classified row weight) := by
  cases abroad : member.facts.status.resident_in_canada <;>
    simp only [carriedLosses, abroad, Bool.false_eq_true, ite_false, ite_true] at read <;>
    obtain ⟨carry, addCarry, tail⟩ := bind_success read <;>
    obtain ⟨adjusted, added, finish⟩ := bind_success tail <;>
    obtain ⟨hForeign, hDomestic⟩ := Prod.mk.inj (Result.ok_injective finish) <;>
    simp [saleSummary, preparedSummaryWithCarry, classified, abroad, ← hForeign, ← hDomestic,
      unsigned_add_of_ok added, unsigned_add_of_ok addCarry]

/-- On a successful member iteration, the native appended row classifies
the member's actual linked sales plus the projected annual residual, then
adds the member's carried US losses. The pool in the conclusion is the one
computed by this iteration's native Canadian estimate. -/
theorem prepare_body_appends_summary
    (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes)) (sales : Slice (alloc.vec.Vec Sale))
    (empty : alloc.vec.Vec Sale) (y : taxes.returns.Year1)
    (basis : alloc.vec.Vec (taxes.us.PerCategory (taxes.PerSource U128)))
    (rows : alloc.vec.Vec taxes.returns.sales.Sources) (p : Usize)
    (member : taxes.returns.Person) (annualUS annualCA : I128) (convert : ℕ → ℕ)
    (memberAt : input.people.val[p.val]? = some member)
    (usAt : y.us_gain.val[p.val]? = some annualUS) (caAt : y.ca_gain.val[p.val]? = some annualCA)
    (shortFits : member.us_short_gain.val ≤ big ∧ member.us_short_loss.val ≤ big)
    (linkedUsFits : ((preparedLinkedAt sales empty p).val.map (·.us.val.natAbs)).sum ≤ big)
    (linkedCaFits : ((preparedLinkedAt sales empty p).val.map (·.canada.val.natAbs)).sum ≤ big)
    (room : rows.length < Usize.max)
    (bounds : ∀ pool, preparationPoolAt input paid y p member = .ok pool →
      PreparedClassificationBounds (preparedLinkedAt sales empty p)
        (projectedResidual (preparedResidualGains (preparedLinkedAt sales empty p) member annualUS annualCA))
        pool (preparedQuoteAt quotes p) convert)
    {after : taxes.returns.Year1} {basisAfter : alloc.vec.Vec (taxes.us.PerCategory (taxes.PerSource U128))}
    {rowsAfter : alloc.vec.Vec taxes.returns.sales.Sources} {q : Usize}
    (run : taxes.returns.sales.prepare_loop0.body input paid quotes sales empty y basis rows p =
      .ok (.cont (after, basisAfter, rowsAfter, q))) :
    ∃ pool, preparationPoolAt input paid y p member = .ok pool ∧
      rowsAfter.val.map saleSummary = rows.val.map saleSummary ++
        [preparedMemberSummary member (preparedLinkedAt sales empty p) annualUS annualCA pool convert] := by
  have lt := (List.getElem?_eq_some_iff.mp memberAt).1
  have inside : p < input.people.len := by scalar_tac
  unfold taxes.returns.sales.prepare_loop0.body at run
  dsimp only at run
  simp only [inside, ↓reduceIte] at run
  obtain ⟨person, personRead, run⟩ := bind_success run
  have personEq := indexed_value input.people p person personRead
  rw [memberAt, Option.some.injEq] at personEq
  subst person
  obtain ⟨quote, quoteRead, run⟩ := bind_success run
  have quoteEq := prepared_quote_read quotes p quote quoteRead
  obtain ⟨filed, filedRead, run⟩ := bind_success run
  obtain ⟨gain, gainRead, run⟩ := bind_success run
  obtain ⟨loss, lossRead, run⟩ := bind_success run
  obtain ⟨net, netRead, run⟩ := bind_success run
  obtain ⟨⟨_, _⟩, _, run⟩ := bind_success run
  obtain ⟨base, baseRead, run⟩ := bind_success run
  obtain ⟨⟨preservedBase, pool⟩, poolRead, run⟩ := bind_success run
  change y.filed.index_usize p = .ok filed at filedRead
  change preparationPoolBase input paid y p member filed net = .ok base at baseRead
  change preparationPoolValue base net = .ok (preservedBase, pool) at poolRead
  have poolAt : preparationPoolAt input paid y p member = .ok pool := by
    simp [preparationPoolAt, filedRead, gainRead, lossRead, netRead, baseRead, poolRead]
  obtain ⟨linked, selectSales, run⟩ := bind_success run
  have linkedEq := prepared_linked_read sales empty p linked selectSales
  obtain ⟨⟨givenUS, givenCA⟩, totals, run⟩ := bind_success run
  have ⟨totalUS, totalCA⟩ := result_value (linked_gain_totals_spec linked
    (by simpa only [linkedEq] using linkedUsFits) (by simpa only [linkedEq] using linkedCaFits)) totals
  obtain ⟨shortGain, castGain, run⟩ := bind_success run
  obtain ⟨shortLoss, castLoss, run⟩ := bind_success run
  have shortGainFit := shortFits.1
  have shortLossFit := shortFits.2
  simp only [big] at shortGainFit shortLossFit
  have shortGainEq := result_value
    (UScalar.hcast_inBounds_spec .I128 member.us_short_gain (by scalar_tac)) castGain
  have shortLossEq := result_value
    (UScalar.hcast_inBounds_spec .I128 member.us_short_loss (by scalar_tac)) castLoss
  obtain ⟨short, shortRead, run⟩ := bind_success run
  obtain ⟨us, usRead, run⟩ := bind_success run
  have annualUsEq := indexed_value y.us_gain p us usRead
  rw [usAt, Option.some.injEq] at annualUsEq
  subst us
  obtain ⟨usTotal, usTotalRead, run⟩ := bind_success run
  obtain ⟨remainingUS, remainingUsRead, run⟩ := bind_success run
  obtain ⟨ca, caRead, run⟩ := bind_success run
  have annualCaEq := indexed_value y.ca_gain p ca caRead
  rw [caAt, Option.some.injEq] at annualCaEq
  subst ca
  obtain ⟨remainingCA, remainingCaRead, run⟩ := bind_success run
  have residualEq : (remainingUS.val, remainingCA.val) = preparedResidualGains linked member annualUS annualCA := by
    simp [preparedResidualGains, sale_signed_sub_of_ok remainingUsRead, sale_signed_add_of_ok usTotalRead,
      sale_signed_sub_of_ok shortRead, shortGainEq, shortLossEq, totalUS, sale_signed_sub_of_ok remainingCaRead, totalCA]
  obtain ⟨residual, residualRead, run⟩ := bind_success run
  have residualMatches := (prepared_residual_read remainingUS remainingCA residual residualRead).trans
    (congrArg projectedResidual residualEq)
  obtain ⟨⟨row, weight, positive⟩, classification, run⟩ := bind_success run
  have ⟨_, classifiedAs⟩ := prepared_classification_read linked residual _ member.facts.status.resident_in_canada pool quote convert
    residualMatches (by simpa only [linkedEq, quoteEq] using bounds pool poolAt) row weight positive classification
  obtain ⟨⟨foreignLoss, domesticLoss⟩, carryRead, run⟩ := bind_success run
  have summary := carried_row_read member row weight foreignLoss domesticLoss carryRead
  rw [classifiedAs] at summary
  -- The intervening credit and basis calculations do not alter this row.
  repeat'
    fail_if_success change Std.bind (rows.push _) _ = _ at run
    obtain ⟨_, _, tail⟩ := bind_success run
    clear run
    have run := tail
    clear tail
  obtain ⟨updated, appended, run⟩ := bind_success run
  have hAppend := result_value (alloc.vec.Vec.push_spec rows _ room) appended
  obtain ⟨_, _, finish⟩ := bind_success run
  have returnedRows := congrArg (fun state => state.2.2.1)
    (ControlFlow.cont.inj (Result.ok_injective finish))
  change updated = rowsAfter at returnedRows
  refine ⟨pool, poolAt, ?_⟩
  rw [← returnedRows, hAppend, List.map_append, List.map_singleton, summary]
  simp only [preparedMemberSummary, linkedEq]

/-- Sale preparation changes source tables, but the paid selection and
filed return it reads to compute the pool remain preliminary. -/
theorem preparationPoolAt_stable (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    {base y : taxes.returns.Year1} (same : FilingTablesUnchanged base y)
    (p : Usize) (member : taxes.returns.Person) :
    preparationPoolAt input paid y p member = preparationPoolAt input paid base p member := by
  simp only [preparationPoolAt, preparationPoolBase, same.filed, same.paid]

/-- The modeled summary for one member and the inputs that justify
classifying it against the preliminary tables. In particular, the expected
pool is the result of the preliminary Canadian calculation. -/
structure SaleSummaryAtInputs (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes)) (sales : Slice (alloc.vec.Vec Sale))
    (base : taxes.returns.Year1) (p : Usize) (expected : SaleSummary) where
  member : taxes.returns.Person
  annualUS : I128
  annualCA : I128
  pool : U128
  convert : ℕ → ℕ
  memberAt : input.people.val[p.val]? = some member
  usAt : base.us_gain.val[p.val]? = some annualUS
  caAt : base.ca_gain.val[p.val]? = some annualCA
  poolAt : preparationPoolAt input paid base p member = .ok pool
  shortFits : member.us_short_gain.val ≤ big ∧ member.us_short_loss.val ≤ big
  linkedUsFits : ((preparedLinkedAt sales (alloc.vec.Vec.new _) p).val.map (·.us.val.natAbs)).sum ≤ big
  linkedCaFits : ((preparedLinkedAt sales (alloc.vec.Vec.new _) p).val.map (·.canada.val.natAbs)).sum ≤ big
  classifier : PreparedClassificationBounds (preparedLinkedAt sales (alloc.vec.Vec.new _) p)
    (projectedResidual (preparedResidualGains (preparedLinkedAt sales (alloc.vec.Vec.new _) p) member annualUS annualCA))
    pool (preparedQuoteAt quotes p) convert
  summary : preparedMemberSummary member (preparedLinkedAt sales (alloc.vec.Vec.new _) p) annualUS annualCA
    pool convert = expected

/-- Every member of the return has admissible inputs for the corresponding
summary. Choose the pool and conversion for each member independently. -/
def SaleSummariesReady (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes)) (sales : Slice (alloc.vec.Vec Sale))
    (base : taxes.returns.Year1) (expected : Fin input.people.length → SaleSummary) : Prop :=
  ∀ (p : Usize) (active : p.val < input.people.length),
    Nonempty (SaleSummaryAtInputs input paid quotes sales base p (expected ⟨p.val, active⟩))

/-- A successful first pass appends exactly one specified summary per
member, in filing order. Later members read the same preliminary tables
even though the pass updates the US-facing source rows as it goes. -/
theorem prepare_first_pass_summaries
    (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes)) (sales : Slice (alloc.vec.Vec Sale))
    (base : taxes.returns.Year1) (expected : Fin input.people.length → SaleSummary)
    (ready : SaleSummariesReady input paid quotes sales base expected)
    (people joint after basisAfter rowsAfter)
    (ran : taxes.returns.sales.prepare_loop0 input paid quotes sales base (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = .ok (people, joint, after, basisAfter, rowsAfter)) :
    rowsAfter.val.map saleSummary = List.ofFn expected := by
  let summaries := List.ofFn expected
  have size : summaries.length = input.people.length := by simp [summaries]
  have maxSize : input.people.length ≤ Usize.max := by have := input.people.property; scalar_tac
  unfold taxes.returns.sales.prepare_loop0 at ran
  refine SalesShape.successful_loop
    (fun (t, b, r, p) => taxes.returns.sales.prepare_loop0.body input paid quotes sales (alloc.vec.Vec.new _) t b r p)
    (fun (t, _, r, p) => FilingTablesUnchanged base t ∧ p.val ≤ input.people.length ∧
      r.val.map saleSummary = summaries.take p.val)
    (fun (_, _, _, _, r) => r.val.map saleSummary = summaries)
    (fun (_, _, _, p) => input.people.length - p.val) ?_ _
    (people, joint, after, basisAfter, rowsAfter) ?_ ran
  · rintro ⟨t, basis, rows, p⟩ output ⟨same, inRange, written⟩ body
    have kept := prepare_body_preserves input paid quotes sales (alloc.vec.Vec.new _) t basis rows p output body
    cases output with
    | done final =>
      obtain ⟨_, _, _, _, finalRows⟩ := final
      have shape := prepare_body_shape input paid quotes sales (alloc.vec.Vec.new _) t basis rows p _ body
      have reachedEnd : input.people.length ≤ p.val := shape.2.2.2
      have finished : ¬ p < input.people.len := by scalar_tac
      unfold taxes.returns.sales.prepare_loop0.body at body
      dsimp only at body
      simp only [finished, ↓reduceIte] at body
      have rowsEq := congrArg (fun state => state.2.2.2.2)
        (ControlFlow.done.inj (Result.ok_injective body))
      change rows = finalRows at rowsEq
      have allWritten : summaries.length ≤ p.val := by rw [size]; exact reachedEnd
      change finalRows.val.map saleSummary = summaries
      rw [← rowsEq, written, List.take_of_length_le allWritten]
    | cont next =>
      obtain ⟨following, followingBasis, followingRows, q⟩ := next
      obtain ⟨unchanged, increment, active⟩ := kept
      obtain ⟨evidence⟩ := ready p active
      have length := congrArg List.length written
      simp only [List.length_map, List.length_take, size, Nat.min_eq_left inRange] at length
      have room : rows.length < Usize.max := by
        change rows.val.length < Usize.max
        omega
      have pool := (preparationPoolAt_stable input paid same p evidence.member).trans evidence.poolAt
      obtain ⟨actualPool, actualPoolAt, appended⟩ := prepare_body_appends_summary
        input paid quotes sales (alloc.vec.Vec.new _) t basis rows p evidence.member
        evidence.annualUS evidence.annualCA evidence.convert evidence.memberAt
        (by rw [same.usGain]; exact evidence.usAt) (by rw [same.caGain]; exact evidence.caAt)
        evidence.shortFits evidence.linkedUsFits evidence.linkedCaFits room
        (by
          intro actual actualAt
          obtain rfl := Result.ok_injective (actualAt.symm.trans pool)
          exact evidence.classifier) body
      have poolEq := Result.ok_injective (actualPoolAt.symm.trans pool)
      rw [poolEq, evidence.summary] at appended
      have index : p.val < summaries.length := by rw [size]; exact active
      have atIndex : summaries[p.val] = expected ⟨p.val, active⟩ := by simp [summaries]
      have nextPrefix : followingRows.val.map saleSummary = summaries.take q.val := by
        rw [appended, written, increment, List.take_succ_eq_append_getElem index, atIndex]
      refine ⟨⟨⟨unchanged.paid.trans same.paid, unchanged.xsUS.trans same.xsUS,
        unchanged.usGain.trans same.usGain, unchanged.caGain.trans same.caGain, unchanged.filed.trans same.filed⟩,
        by omega, nextPrefix⟩, ?_⟩
      simp only
      omega
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, by scalar_tac, rfl⟩

/-- Filing-group allocation rewrites the basis vector. The complete
successful preparation returns the first pass's summary rows unchanged. -/
theorem prepare_summaries
    (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes)) (sales : Slice (alloc.vec.Vec Sale))
    (base : taxes.returns.Year1) (expected : Fin input.people.length → SaleSummary)
    (ready : SaleSummariesReady input paid quotes sales base expected)
    (out) (run : taxes.returns.sales.prepare input paid quotes sales base = .ok out) :
    out.1.2.val.map saleSummary = List.ofFn expected := by
  unfold taxes.returns.sales.prepare at run
  obtain ⟨⟨people, joint, prepared, basis, rows⟩, ran, rest⟩ := bind_success run
  have summaries := prepare_first_pass_summaries input paid quotes sales base expected ready
    people joint prepared basis rows ran
  iterate 4
    obtain ⟨_, _, rest⟩ := bind_success rest
  obtain rfl := Result.ok_injective rest
  exact summaries

/-- Attach the proved summary to any successful preparation contract.
This keeps the classifier requirements separate from the conditions
ensuring the whole preparation finishes. -/
theorem prepare_summaries_spec
    (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes)) (sales : Slice (alloc.vec.Vec Sale))
    (base : taxes.returns.Year1) (expected : Fin input.people.length → SaleSummary)
    (ready : SaleSummariesReady input paid quotes sales base expected)
    (P : (alloc.vec.Vec Weights × alloc.vec.Vec taxes.returns.sales.Sources) × taxes.returns.Year1 → Prop)
    (finishes : taxes.returns.sales.prepare input paid quotes sales base ⦃ r => P r ⦄) :
    taxes.returns.sales.prepare input paid quotes sales base ⦃ r =>
      r.1.2.val.map saleSummary = List.ofFn expected ∧ P r ⦄ := by
  cases run : taxes.returns.sales.prepare input paid quotes sales base with
  | ret out =>
    simp only [run, WP.spec_ok] at finishes ⊢
    exact ⟨prepare_summaries input paid quotes sales base expected ready out run, finishes⟩
  | vis _ _ | div => simp [run] at finishes

end Merrillfront.Law.RustTaxes
