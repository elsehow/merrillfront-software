module

public import Merrillfront.Law.Engine.Proof.Sales
public import Merrillfront.Law.Engine.Proof.NativeTreaty
public import Merrillfront.Law.Engine.Proof.SalesPreparation

/-!
# Filing with sales-derived source weights

The regular and minimum-tax calculations, the Canadian return, and the
carry-out assembler accept the final sales inputs. The suspension and
allocation calculations that turn the preliminary tables into those
inputs are a separate preparation obligation.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}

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

/-- The expected US-facing rows and disposition summary after the annual
sale preparation and loss allocation. -/
structure SalesFiling (n : ℕ) where
  receipt : Fin n → US.Received
  paid : Fin n → US.Category → Source → ℕ
  treaty : Fin n → Kind → ℕ
  weights : Fin n → US.Category → Source → ℕ
  sources : Fin n → SaleSummary

/-- The US-facing rows, source weights, and summary that the sale
preparation must establish before filing. -/
def SalesFiling.ready (f : SalesFiling x.people.length)
    (r : (alloc.vec.Vec Weights × alloc.vec.Vec taxes.returns.sales.Sources) × taxes.returns.Year1) : Prop :=
  USRows x r.2 f.receipt f.paid f.treaty ∧
    WeightsRep x.people.length (some r.1.1) (some f.weights) ∧ r.1.2.val.map saleSummary = List.ofFn f.sources

/-- The common-unit production projection files the prepared US and
Canadian returns and reads out the sale summary. This theorem requires
refinement of the annual preparation to `SalesFiling.ready`. -/
theorem sales_project_prepared_spec (hv : InputValid x) (hs : (input x).Small)
    (hd : (input x).Describes g us ca) (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale))
    (f : SalesFiling x.people.length)
    (prepare : ∀ base, TablesRep x g us ca base →
      taxes.returns.sales.prepare x x.paid none sales base ⦃ r => f.ready (x := x) r ⦄) :
    let common : AssemblyView x g ca := ⟨x.paid, Stages.Views.common (paidS x), caGainS x g ca,
      rfl, fun _ => rfl, fun _ => rfl⟩
    taxes.returns.sales.project x sales ⦃ r =>
      returns x.people.length r.1 = preparedAnnualReturns common us f.receipt f.paid f.treaty (some f.weights) ∧
      ReturnsOk x r.1 ∧ r.2.val.map saleSummary = List.ofFn f.sources ⦄ := by
  dsimp only
  unfold taxes.returns.sales.project
  step with year1_spec hv hs hd as ⟨base, tables⟩
  step with prepare_filing_tables_spec x x.paid none sales base _ (prepare base tables)
    as ⟨weights, sources, y, same, ready⟩
  obtain ⟨rows, basis, report⟩ := ready
  let common : AssemblyView x g ca := ⟨x.paid, Stages.Views.common (paidS x), caGainS x g ca,
    rfl, fun _ => rfl, fun _ => rfl⟩
  step with assemble_from_prepared_spec (ctx := common) hv hs hd tables (paidRep_ofTables hs tables)
    same f.receipt f.paid f.treaty rows (some weights) (some f.weights) basis as ⟨returns, result, ok⟩
  exact ⟨result, ok, report⟩

/-- The native production projection selects aligned CAD payments and
checks both quote directions before computing the preliminary tables.
Filing uses the same prepared-row contract as the common-unit projection. -/
theorem sales_native_prepared_spec (hv : InputValid x) (hs : (input x).Small)
    (hd : (input x).Describes g us ca)
    (amounts : alloc.vec.Vec taxes.returns.CanadaAmounts) (quotes : alloc.vec.Vec taxes.returns.CreditQuotes)
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale)) (f : SalesFiling x.people.length)
    (paidLength : x.paid.length = amounts.length) (quoteLength : x.people.length = quotes.length)
    (positive : ∀ q ∈ quotes.val, 0 < q.usd_to_cad.numerator.val ∧ 0 < q.usd_to_cad.denominator.val ∧
      0 < q.cad_to_usd.numerator.val ∧ 0 < q.cad_to_usd.denominator.val)
    (view : Stages.Views x.people.length) (caGain : Fin x.people.length → ℤ)
    (inputs : ∀ cad : alloc.vec.Vec taxes.Payment,
      cad.val.map (paymentAs id) = nativePaymentRows x.paid amounts →
      ∃ ctx : AssemblyView x g ca, ctx.cad = cad ∧ ctx.views = view ∧ ctx.caGain = caGain ∧
        AssemblyInputs ctx (some quotes))
    (prepare : ∀ cad base, TablesRepAt x g us ca cad view caGain base →
      taxes.returns.sales.prepare x cad (some quotes) sales base ⦃ r => f.ready (x := x) r ⦄) :
    taxes.returns.sales.native x amounts quotes sales ⦃ r =>
      ∃ filed sources, r = some (filed, sources) ∧
        returns x.people.length filed =
          preparedAnnualReturnsFor (g := g) (ca := ca) view caGain us f.receipt f.paid f.treaty (some f.weights) ∧
        ReturnsOk x filed ∧ sources.val.map saleSummary = List.ofFn f.sources ⦄ := by
  unfold taxes.returns.sales.native
  have pLen : x.paid.len = amounts.len := by scalar_tac
  have qLen : x.people.len = quotes.len := by scalar_tac
  simp only [pLen, qLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold taxes.returns.sales.native_loop0
  apply loop.spec_decr_nat (measure := fun i => quotes.length - i.val) (inv := fun i => i.val ≤ quotes.length)
  · intro i iler
    unfold taxes.returns.sales.native_loop0.body
    dsimp only
    split
    · have lt : i.val < quotes.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec quotes i lt as ⟨q, q_eq⟩
      have mem : q ∈ quotes.val := by rw [q_eq]; exact List.getElem_mem _
      obtain ⟨uN, uD, cN, cD⟩ := positive q mem
      have un : q.usd_to_cad.numerator ≠ 0#u32 := by scalar_tac
      have ud : q.usd_to_cad.denominator ≠ 0#u32 := by scalar_tac
      have cn : q.cad_to_usd.numerator ≠ 0#u32 := by scalar_tac
      have cd : q.cad_to_usd.denominator ≠ 0#u32 := by scalar_tac
      simp only [un, ud, cn, cd, ite_false]
      have room : i.val < Usize.max := by have := quotes.property; scalar_tac
      step as ⟨next, next_eq⟩
      exact ⟨by omega, by omega⟩
    · have paired : taxes.returns.sales.native_loop0_loop0 x.paid amounts (alloc.vec.Vec.new _) 0#usize ⦃ cad =>
          cad.val.map (paymentAs id) = nativePaymentRows x.paid amounts ⦄ :=
        canadian_payment_rows_spec id x.paid amounts paidLength
      step with paired as ⟨cad, rows⟩
      obtain ⟨ctx, cad_eq, view_eq, gain_eq, ready⟩ := inputs cad rows
      subst cad view caGain
      step with year1_at_spec hv hs hd ctx.cad ctx.views ctx.usd ctx.caGain ctx.gainLaw ready.sameLength (some quotes)
        ready.chosen ready.smallUS ready.smallCA ready.smallCap ready.boundGift ready.boundGain ready.selectCA
        ready.boundPaid ready.sourceRead as ⟨base, tables, pr⟩
      step with prepare_filing_tables_spec x ctx.cad (some quotes) sales base _ (prepare ctx.cad base tables)
        as ⟨weights, sources, y, same, preparedFiling⟩
      obtain ⟨preparedRows, basis, report⟩ := preparedFiling
      step with assemble_from_prepared_spec hv hs hd tables pr same f.receipt f.paid f.treaty
        preparedRows (some weights) (some f.weights) basis as ⟨filed, result, ok⟩
      exact ⟨filed, sources, rfl, result, ok, report⟩
  · simp

end Merrillfront.Law.RustTaxes
