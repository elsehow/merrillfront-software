module

public import Merrillfront.Law.Engine.Proof.Sales
public import Merrillfront.Law.Engine.Proof.SalesAllocatorShape
public import Merrillfront.Law.Engine.Proof.SalesAllocator
public import Merrillfront.Law.Engine.Proof.SalesPreparationRows
public import Merrillfront.Law.Engine.Proof.SalesPreparationCredits
public import Merrillfront.Law.Engine.Proof.SalesPreparationBasis
public import Merrillfront.Law.Engine.Proof.SalesPreparationPaid
public import Merrillfront.Law.Engine.Proof.SalesPreparationPool

/-!
# Annual filing with sales-derived source weights

The common and native projections prepare the sales rows, allocate losses
within the filing groups, and file returns using the adjusted source weights.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}

/-- The modeled Canadian tax payments, adjusted US source weights, and
disposition summaries for the annual sales projection. -/
structure SalesFiling (n : ℕ) where
  paid : Fin n → US.Category → Source → ℕ
  weights : Fin n → US.Category → Source → ℕ
  sources : Fin n → SaleSummary

/-- A member outside Canada sources the annual gain to the US. -/
def salePreparedReceipt (view : Stages.Views x.people.length) (caGain : Fin x.people.length → ℤ)
    (p : Fin x.people.length) : US.Received :=
  receiveWithGain (g := g) (us := us) p (if g.abroad p then
    Stages.At.gainAt g us ca view (usGainS x g us) caGain (input x).carried p else .us)

/-- A member outside the Canadian tax view has no treaty credit. -/
def salePreparedTreaty (view : Stages.Views x.people.length) (caGain : Fin x.people.length → ℤ)
    (p : Fin x.people.length) (k : Kind) : ℕ :=
  if (ca.view (g.facts p)).taxes then
    Stages.At.treaty g us ca view (usGainS x g us) caGain (input x).carried p k else 0

/-- **Each person's gross income §1(h) taxes on the sales path**, by category and source: their
qualified dividends, and the long-term part of the gains their sales source in each place, all
passive (`preferred_cells`). -/
def salesPreferred {n : ℕ} (receipt : Fin n → US.Received) (sources : Fin n → SaleSummary) (p : Fin n)
    (c : US.Category) (s : Source) : ℕ :=
  if c = .passive then (receipt p).qualified s + (sources p).longAt s else 0

/-- Annual filing with the sale-adjusted payment, treaty and source rows, and the preferential cells. -/
def salesAnnualReturns (view : Stages.Views x.people.length) (caGain : Fin x.people.length → ℤ)
    (f : SalesFiling x.people.length) :=
  preparedAnnualReturnsFor (g := g) (ca := ca) view caGain us
    (salePreparedReceipt (g := g) (us := us) (ca := ca) view caGain) f.paid
    (salePreparedTreaty (g := g) (us := us) (ca := ca) view caGain)
    (some (f.weights, salesPreferred (salePreparedReceipt (g := g) (us := us) (ca := ca) view caGain) f.sources))

/-- Canadian payment rows supplied by the per-person pass. -/
structure SalesFiling.MemberReady (f : SalesFiling x.people.length)
    (year : taxes.returns.Year1) : Prop where
  paidRead : ∀ p : Fin x.people.length, year.canada_paid.val[p.val]?.map baskets = some (f.paid p)
  paidBound : ∀ p c s, f.paid p c s ≤ 2 ^ 76

/-- Read the US-facing rows and allocated weights supplied before filing. -/
structure SalesFiling.ready (f : SalesFiling x.people.length)
    (ctx : AssemblyView x g ca)
    (r : (alloc.vec.Vec Weights × alloc.vec.Vec taxes.returns.sales.Sources) × taxes.returns.Year1) :
    Prop extends f.MemberReady (x := x) r.2 where
  receiptRead : ∀ p : Fin x.people.length, salePreparedReceipt (g := g) (us := us) (ca := ca)
    ctx.views ctx.caGain p = receiveWithGain (g := g) (us := us) p (source (r.2.gain_at.val[p.val]?.getD .Us))
  treatyRead : ∀ p : Fin x.people.length, (r.2.treaty.val[p.val]?.map fun t => (t.wages.val, t.dividends.val, t.pensions.val)) =
    let treaty := salePreparedTreaty (g := g) (us := us) (ca := ca) ctx.views ctx.caGain p
    some (treaty .wages, treaty .dividends, treaty .pensions)
  treatyBound : ∀ p, let treaty := salePreparedTreaty (g := g) (us := us) (ca := ca) ctx.views ctx.caGain p
    treaty .wages ≤ 4 * big ∧ treaty .dividends ≤ 4 * big ∧ treaty .pensions ≤ 4 * big
  weightsRead : ∀ p : Fin x.people.length, r.1.1.val[p.val]?.map baskets = some (f.weights p)
  weightsBound : ∀ p c s, f.weights p c s ≤ memberBound
  report : r.1.2.val.map saleSummary = List.ofFn f.sources

private theorem salesFiling_rows (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {ctx : AssemblyView x g ca} {base : taxes.returns.Year1}
    (tables : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain base)
    (f : SalesFiling x.people.length)
    (r : (alloc.vec.Vec Weights × alloc.vec.Vec taxes.returns.sales.Sources) × taxes.returns.Year1)
    (same : FilingTablesUnchanged base r.2) (shape : SalePreparationShape x base r)
    (ready : f.ready (us := us) ctx r) :
    USRows x r.2 (salePreparedReceipt (g := g) (us := us) (ca := ca) ctx.views ctx.caGain) f.paid
      (salePreparedTreaty (g := g) (us := us) (ca := ca) ctx.views ctx.caGain) ∧
      ∃ len : r.1.1.length = x.people.length, ∀ p : Fin x.people.length,
        baskets (r.1.1.val[p.val]'(by change p.val < r.1.1.length; rw [len]; exact p.isLt)) = f.weights p := by
  have gainLen : r.2.gain_at.length = x.people.length := shape.gainAtLength.trans tables.gain_at_len
  have paidLen : r.2.canada_paid.length = x.people.length := shape.canadaPaidLength.trans tables.canada_paid_len
  have treatyLen : r.2.treaty.length = x.people.length := shape.treatyLength.trans tables.treaty_len
  refine ⟨⟨?_, paidLen, ?_, ready.paidBound, treatyLen, ?_, ready.treatyBound⟩, shape.basisLength, ?_⟩
  · intro p lt
    apply WP.spec_mono (received_of_with_gain_spec hv hs hd tables same p lt gainLen)
    rintro raw ⟨valid, within, small, read⟩
    have eq := ready.receiptRead ⟨p.val, lt⟩
    have atGain : p.val < r.2.gain_at.length := by rw [gainLen]; exact lt
    rw [List.getElem?_eq_getElem atGain, Option.getD_some] at eq
    exact ⟨valid, within, small, read.trans eq.symm⟩
  · intro p
    have inside : p.val < r.2.canada_paid.length := by rw [paidLen]; exact p.isLt
    simpa only [List.getElem?_eq_getElem inside, Option.map_some, Option.some.injEq] using ready.paidRead p
  · intro p
    have inside : p.val < r.2.treaty.length := by rw [treatyLen]; exact p.isLt
    simpa only [List.getElem?_eq_getElem inside, Option.map_some, Option.some.injEq, Prod.mk.injEq] using ready.treatyRead p
  · intro p
    have inside : p.val < r.1.1.length := by rw [shape.basisLength]; exact p.isLt
    simpa only [List.getElem?_eq_getElem inside, Option.map_some, Option.some.injEq] using ready.weightsRead p

/-- **The preferential cells handed to filing are the specification's** (`salesPreferred`), for the
members' receipts the year's rows read and the sale summaries the rows report. -/
theorem preferred_cells_spec {y : taxes.returns.Year1} {receipt : Fin x.people.length → US.Received}
    {paid : Fin x.people.length → US.Category → Source → ℕ} {treaty : Fin x.people.length → Kind → ℕ}
    (rowsRead : USRows x y receipt paid treaty)
    (rows : alloc.vec.Vec taxes.returns.sales.Sources) (sources : Fin x.people.length → SaleSummary)
    (report : rows.val.map saleSummary = List.ofFn sources)
    (bound : ∀ p c s, salesPreferred receipt sources p c s ≤ memberBound) :
    taxes.returns.sales.preferred_cells x y rows ⦃ out => out.length = x.people.length ∧
      ∀ p : Fin x.people.length, out.val[p.val]?.map baskets = some (salesPreferred receipt sources p) ⦄ := by
  have rlen : rows.length = x.people.length := by
    have := congrArg List.length report
    simpa using this
  have hmax : memberBound ≤ U128.max := by simp [memberBound, U128.max_eq]
  unfold taxes.returns.sales.preferred_cells taxes.returns.sales.preferred_cells_loop
  apply loop.spec_decr_nat (measure := fun (_, p) => x.people.length - p.val)
    (inv := fun (out, p) => p.val ≤ x.people.length ∧ out.length = p.val ∧
      ∀ q (hq : q < x.people.length), q < p.val →
        out.val[q]?.map baskets = some (salesPreferred receipt sources ⟨q, hq⟩))
  · rintro ⟨out, p⟩ ⟨le, size, read⟩
    simp only
    unfold taxes.returns.sales.preferred_cells_loop.body
    dsimp only
    split
    · have lt : p.val < x.people.length := by scalar_tac
      step with rowsRead.received p lt as ⟨raw, valid, w1, w2, rread⟩
      have inRows : p.val < rows.length := by rw [rlen]; exact lt
      step with alloc.vec.Vec.index_usize_spec rows p inRows as ⟨r1, hr1⟩
      have summary : saleSummary r1 = sources ⟨p.val, lt⟩ := by
        have := congrArg (fun l => l[p.val]?) report
        simp only [List.getElem?_map, List.getElem?_ofFn, lt, List.getElem?_eq_getElem (show p.val < rows.val.length from inRows),
          Option.map_some] at this
        rw [hr1]; simpa using this
      have hqual : ∀ s, (receipt ⟨p.val, lt⟩).qualified s = amounts raw.qualified s := fun s => by
        rw [← rread, us_qualified_fun raw valid]
      have b1 := bound ⟨p.val, lt⟩ .passive .us
      have b2 := bound ⟨p.val, lt⟩ .passive .canada
      have b3 := bound ⟨p.val, lt⟩ .passive .resourced
      simp only [salesPreferred, ↓reduceIte, hqual, ← summary] at b1 b2 b3
      simp only [amounts, perSource, SaleSummary.longAt, saleSummary] at b1 b2 b3
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step with us_nothing_spec as ⟨ps, ps1, ps2, ps3⟩
      have room : out.length < Usize.max := by
        have := x.people.property; scalar_tac
      step with alloc.vec.Vec.push_spec out _ room as ⟨out1, hout1⟩
      step as ⟨p1, hp1⟩
      refine ⟨by omega, by simp [hout1, size, hp1], ?_, by omega⟩
      have size' : out.val.length = p.val := size
      intro q hq' qlt
      by_cases same : q = p.val
      · subst q
        rw [hout1, List.getElem?_append_right (by simp [size']), size', Nat.sub_self]
        simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq]
        funext c s
        cases c <;> cases s <;>
          simp [baskets, perCategory, amounts, perSource, salesPreferred, hqual, ← summary, SaleSummary.longAt,
            saleSummary, h1, h2, h3, ps1, ps2, ps3]
      · have : q < p.val := by omega
        rw [hout1, List.getElem?_append_left (by simp [size']; exact this)]
        exact read q hq' this
    · have done : p.val = x.people.length := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨size.trans done, fun q => read q.val q.isLt (by omega)⟩
  · exact ⟨by simp, by simp, fun q _ h => by simp at h⟩

/-- Assemble the prepared year from its per-person rows and the bounded
filing-group allocations. The preliminary tables and household views
identify the groups used by the shared Rust. -/
theorem prepare_after_member_rows_spec (hv : InputValid x) (hd : (input x).Describes g us ca)
    {ctx : AssemblyView x g ca} {base : taxes.returns.Year1}
    (tables : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain base)
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale))
    (personRows : alloc.vec.Vec Weights → alloc.vec.Vec taxes.returns.sales.Sources → taxes.returns.Year1 → Prop)
    (first : taxes.returns.sales.prepare_loop0 x ctx.cad sales base
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize ⦃ r => personRows r.2.2.2.1 r.2.2.2.2 r.2.2.1 ⦄)
    (allocation : ∀ basis rows y, personRows basis rows y → ∀ groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing),
      groups.val.map (groupAs x.people.length) = Stages.groups g us (paidS x) (usGainS x g us) →
      ∀ (i : ℕ) group, groups.val[i]? = some group → ∀ current : alloc.vec.Vec Weights,
        current.val.map baskets = allocatedGroupPrefix rows groups (basis.val.map baskets) i →
        SaleAllocationReady group.1 group.2 rows current) :
    taxes.returns.sales.prepare x ctx.cad sales base ⦃ r =>
      ∃ (basis : alloc.vec.Vec Weights) (groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing)),
        personRows basis r.1.2 r.2 ∧ groups.val.map (groupAs x.people.length) = Stages.groups g us (paidS x) (usGainS x g us) ∧
          r.1.1.val.map baskets = allocatedGroupPrefix r.1.2 groups (basis.val.map baskets) groups.length ⦄ := by
  have stable : taxes.returns.sales.prepare_loop0 x ctx.cad sales base
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize ⦃ r =>
        r.1 = x.people ∧ r.2.1 = x.joint ∧ FilingTablesUnchanged base r.2.2.1 ∧ personRows r.2.2.2.1 r.2.2.2.2 r.2.2.1 ⦄ := by
    cases ok : taxes.returns.sales.prepare_loop0 x ctx.cad sales base
        (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize with
    | ret r =>
      simp only [ok, WP.spec_ok] at first ⊢
      obtain ⟨people, joint, y, basis, rows⟩ := r
      obtain ⟨peopleEq, jointEq, same⟩ := prepare_first_pass_preserves_filing_tables x ctx.cad sales base
        people joint y basis rows ok
      exact ⟨peopleEq, jointEq, same, first⟩
    | vis _ _ | div => simp [ok] at first
  unfold taxes.returns.sales.prepare
  step with stable as ⟨people, joint, y, basis, rows, peopleEq, jointEq, same, rowRep⟩
  subst people joint
  step with views_spec x.people true as ⟨vs, vs_eq⟩
  have vlen : vs.length = x.people.length := by simp [alloc.vec.Vec.length, vs_eq]
  have plen : x.people.length ≤ y.paid.length := by rw [same.paid]; exact tables.paid_len.symm.le
  have glen : x.people.length ≤ y.us_gain.length := by rw [same.usGain]; exact tables.us_gain_len.symm.le
  step with filers_spec x.people vs y.paid y.us_gain true (by omega) plen glen as ⟨fl, fl_eq⟩
  have fin : ∀ q ∈ fl.val, q.val < x.people.length := by
    intro q m
    have : q.val ∈ (List.range x.people.length).filter (filesAt x.people vs y.paid y.us_gain true) := by
      rw [← fl_eq]; exact List.mem_map_of_mem m
    simpa using (List.mem_filter.mp this).1
  have hfl : fl.val.filterMap (person x.people.length) = Returns.filers g us (paidS x) (usGainS x g us) true :=
    filers_read g us (paidS x) (usGainS x g us) true _
      (fun p => by simpa only [same.paid, same.usGain] using filesAt_us hv hd tables vs vs_eq p) fl.val fl_eq
  have spouse : ∀ q : Fin x.people.length, (us.view (g.facts q)).spouse =
      (vs.val[q.val]?).bind fun v => v.spouse.bind (person x.people.length) := by
    intro q
    rw [usView_eq hd q, vs_eq, List.getElem?_map, List.getElem?_eq_getElem (by simp)]
    rfl
  step with us_groups_spec g us vs fl x.joint fin (by omega) spouse hd.joint as ⟨groups, hg⟩
  have hGroups : groups.val.map (groupAs x.people.length) = Stages.groups g us (paidS x) (usGainS x g us) := by
    rw [hg, hfl]; rfl
  step with allocate_filing_groups_spec rows groups basis (allocation basis rows y rowRep groups hGroups) as ⟨after, _, expected⟩
  exact ⟨basis, groups, rowRep, hGroups, expected⟩

/-- Successful per-person preparation, bounded Canadian payment and
group calculations, and the modeled final weights handed to filing. -/
structure SalesFiling.Preparation (f : SalesFiling x.people.length) (ctx : AssemblyView x g ca)
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale)) (base : taxes.returns.Year1) : Prop where
  firstPass : taxes.returns.sales.prepare_loop0 x ctx.cad sales base
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize ⦃ _ => True ⦄
  paid : SalePaidPassInputs x ctx.cad sales base f.sources f.paid
  paidBound : ∀ p c s, f.paid p c s ≤ 2 ^ 76
  groups : ∀ (basis : alloc.vec.Vec Weights) rows y, f.MemberReady (x := x) y →
    SaleBasisRows (g := g) us y basis rows x.people.length →
    rows.val.map saleSummary = List.ofFn f.sources →
    ∀ groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing),
      groups.val.map (groupAs x.people.length) = Stages.groups g us (paidS x) (usGainS x g us) →
      (∀ (i : ℕ) group, groups.val[i]? = some group → ∀ current : alloc.vec.Vec Weights,
        current.val.map baskets = allocatedGroupPrefix rows groups (basis.val.map baskets) i →
        SaleAllocationReady group.1 group.2 rows current) ∧
      allocatedGroupPrefix rows groups (basis.val.map baskets) groups.length = List.ofFn f.weights
  weightsBound : ∀ p c s, f.weights p c s ≤ memberBound
  preferredBound : ∀ p c s,
    salesPreferred (salePreparedReceipt (g := g) (us := us) (ca := ca) ctx.views ctx.caGain) f.sources p c s ≤ memberBound

/-- The prepared member rows and the exact group-allocation plan discharge
readiness of the extracted annual preparation. -/
theorem prepare_filing_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {ctx : AssemblyView x g ca} {base : taxes.returns.Year1}
    (tables : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain base)
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale))
    (f : SalesFiling x.people.length) (prepared : f.Preparation (us := us) ctx sales base) :
    taxes.returns.sales.prepare x ctx.cad sales base ⦃ r => f.ready (us := us) ctx r ⦄ := by
  let openingModel (basis : alloc.vec.Vec Weights) (rows : alloc.vec.Vec taxes.returns.sales.Sources)
      (y : taxes.returns.Year1) :=
    f.MemberReady (x := x) y ∧ SaleBasisRows (g := g) us y basis rows x.people.length ∧
      rows.val.map saleSummary = List.ofFn f.sources
  have opening : taxes.returns.sales.prepare_loop0 x ctx.cad sales base
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize
        ⦃ r => openingModel r.2.2.2.1 r.2.2.2.2 r.2.2.1 ⦄ := by
    have finishes := prepared.firstPass
    cases run : taxes.returns.sales.prepare_loop0 x ctx.cad sales base
        (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize with
    | ret out =>
      simp only [WP.spec_ok]
      obtain ⟨people, joint, y, basis, rows⟩ := out
      have summaryInputs : SaleSummariesReady x ctx.cad sales base f.sources := by
        intro p inside
        obtain ⟨row, _, _⟩ := prepared.paid p inside
        exact ⟨row⟩
      refine ⟨⟨?_, prepared.paidBound⟩, ?_, ?_⟩
      · exact prepare_first_pass_paid_rows x ctx.cad sales base f.sources f.paid prepared.paid
          people joint y basis rows run
      · exact prepare_first_pass_basis hv hs hd tables sales people joint y basis rows run
      · exact prepare_first_pass_summaries x ctx.cad sales base f.sources summaryInputs people joint y basis rows run
    | vis _ _ | div => simp [run] at finishes
  have withGroups := prepare_after_member_rows_spec hv hd tables sales openingModel opening
    (fun basis rows y opened groups read => (prepared.groups basis rows y opened.1 opened.2.1 opened.2.2 groups read).1)
  apply WP.spec_mono (prepare_credit_rows_spec x ctx.cad sales base _ withGroups)
  rintro r ⟨credits, basis, groups, ⟨readRows, openingBasis, report⟩, readGroups, allocated⟩
  have exactWeights := allocated.trans (prepared.groups basis r.1.2 r.2 readRows openingBasis report groups readGroups).2
  have sourcesEq := congrArg Prod.fst credits
  have treatyEq := congrArg Prod.snd credits
  change r.2.gain_at.val = (saleCreditPrefix x base x.people.length).1 at sourcesEq
  change r.2.treaty.val = (saleCreditPrefix x base x.people.length).2 at treatyEq
  have readAt (p : Fin x.people.length) :=
    saleCreditRows_at x base p _ _ (List.getElem?_eq_getElem (by rw [tables.gain_at_len]; exact p.isLt))
      (List.getElem?_eq_getElem (by rw [tables.treaty_len]; exact p.isLt))
  have canadaTax (p : Fin x.people.length) : (ca.view (g.facts p)).taxes = x.people.val[p.val].canada_view.taxes :=
    congrArg Legal.taxes (caView_eq hd p)
  refine ⟨readRows, ?_, ?_, ?_, ?_, prepared.weightsBound, report⟩
  · intro p
    rw [sourcesEq, (readAt p).1, Option.getD_some, salePreparedReceipt, abroad_eq hd p]
    split
    · rw [(tables.second p).gainAt]
    · rfl
  · intro p
    dsimp only
    rw [treatyEq, (readAt p).2]
    have row := tables.second p
    cases taxed : x.people.val[p.val].canada_view.taxes <;>
      simp [salePreparedTreaty, canadaTax, taxed, row.wages, row.dividends, row.pensions]
  · intro p
    dsimp only
    have row := tables.second p
    cases taxed : x.people.val[p.val].canada_view.taxes
    · simp [salePreparedTreaty, canadaTax, taxed]
    · simpa [salePreparedTreaty, canadaTax, taxed, row.wages, row.dividends, row.pensions] using row.treatyLe
  · intro p
    have atP := congrArg (fun (rows : List ModelBasket) => rows[p.val]?) exactWeights
    simpa only [List.getElem?_map, List.getElem?_ofFn, p.isLt, dite_eq_left] using atP

/-- The common-unit production projection files the prepared US and
Canadian returns and reads out the sale summary. The per-person pass and
bounded group plan supply the filing evidence. -/
theorem sales_project_prepared_spec (hv : InputValid x) (hs : (input x).Small)
    (hd : (input x).Describes g us ca) (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale))
    (f : SalesFiling x.people.length)
    (prepare : let common : AssemblyView x g ca := ⟨x.paid, Stages.Views.common (paidS x), caGainS x g ca,
      rfl, fun _ => rfl, fun _ => rfl⟩
      ∀ base, TablesRep x g us ca base → f.Preparation (us := us) common sales base) :
    let common : AssemblyView x g ca := ⟨x.paid, Stages.Views.common (paidS x), caGainS x g ca,
      rfl, fun _ => rfl, fun _ => rfl⟩
    taxes.returns.sales.project x sales ⦃ r =>
      returns x.people.length r.1 = salesAnnualReturns (g := g) (us := us) (ca := ca) common.views common.caGain f ∧
      ReturnsOk x r.1 ∧ r.2.val.map saleSummary = List.ofFn f.sources ⦄ := by
  dsimp only
  unfold taxes.returns.sales.project
  step with year1_spec hv hs hd as ⟨base, tables⟩
  let common : AssemblyView x g ca := ⟨x.paid, Stages.Views.common (paidS x), caGainS x g ca,
    rfl, fun _ => rfl, fun _ => rfl⟩
  have filingReady := prepare_filing_spec (ctx := common) hv hs hd tables sales f (prepare base tables)
  step with prepare_shape_spec allocate_preserves_length x x.paid sales base _
    (prepare_filing_tables_spec x x.paid sales base _ filingReady)
    as ⟨weights, sources, y, shape, same, ready⟩
  obtain ⟨rows, basisLen, basisRead⟩ := salesFiling_rows (ctx := common) hv hs hd tables f _ same shape ready
  step with preferred_cells_spec rows sources f.sources ready.report (prepare base tables).preferredBound
    as ⟨pref, prefLen, prefRead⟩
  have rep : WeightsRep x.people.length (some (weights, pref))
      (some (f.weights, salesPreferred (salePreparedReceipt (g := g) (us := us) (ca := ca) common.views common.caGain)
        f.sources)) := by
    refine ⟨⟨basisLen, prefLen, fun p => ⟨basisRead p, ?_⟩⟩, ?_⟩
    · have inside : p.val < pref.length := by rw [prefLen]; exact p.isLt
      simpa only [List.getElem?_eq_getElem inside, Option.map_some, Option.some.injEq] using prefRead p
    · intro w hw
      obtain rfl := Option.some.inj hw
      exact fun p c s => ⟨ready.weightsBound p c s, (prepare base tables).preferredBound p c s⟩
  step with assemble_from_prepared_spec (ctx := common) hv hs hd tables (paidRep_ofTables hs tables)
    same _ f.paid _ rows (some (weights, pref)) _ rep as ⟨returns, result, ok⟩
  exact ⟨result, ok, ready.report⟩

end Merrillfront.Law.RustTaxes
