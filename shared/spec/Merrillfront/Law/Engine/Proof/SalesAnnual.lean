module

public import Merrillfront.Law.Engine.Proof.Sales
public import Merrillfront.Law.Engine.Proof.SalesLossPhases
public import Merrillfront.Law.Engine.Proof.SalesPreparationShape
public import Merrillfront.Law.Engine.Proof.SalesAllocator
public import Merrillfront.Law.Engine.Proof.SalesPreparationRows
public import Merrillfront.Law.Engine.Proof.SalesPreparationCredits
public import Merrillfront.Law.Engine.Proof.SalesPreparationBasis
public import Merrillfront.Law.Engine.Proof.SalesPreparationPaid
public import Merrillfront.Law.Engine.Proof.SalesPreparationPool
public import Merrillfront.Law.Engine.Proof.SalesGroups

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

/-- **Each person's gross income §1(h) taxes on the sales path**, by category and source: their
qualified dividends, and the long-term part of the gains their sales source in each place, all
passive (`preferred_cells`). -/
def salesPreferred {n : ℕ} (receipt : Fin n → US.Received) (sources : Fin n → StockSales.Sourced) (p : Fin n)
    (c : US.Category) (s : Source) : ℕ :=
  if c = .passive then (receipt p).qualified s + (sources p).longAt s else 0

/-- **The preferential cells handed to filing are the specification's** (`salesPreferred`), for the
members' receipts the year's rows read and the sale summaries the rows report. -/
theorem preferred_cells_spec {y : taxes.returns.Year1} {receipt : Fin x.people.length → US.Received}
    {paid : Fin x.people.length → US.Category → Source → ℕ} {treaty : Fin x.people.length → Kind → ℕ}
    (rowsRead : USRows x y receipt paid treaty)
    (rows : alloc.vec.Vec taxes.returns.sales.Sources) (sources : Fin x.people.length → StockSales.Sourced)
    (report : rows.val.map sourced = List.ofFn sources)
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
      have summary : sourced r1 = sources ⟨p.val, lt⟩ := by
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
      simp only [amounts, perSource, StockSales.Sourced.longAt, sourced] at b1 b2 b3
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
          simp [baskets, perCategory, amounts, perSource, salesPreferred, hqual, ← summary, StockSales.Sourced.longAt,
            sourced, h1, h2, h3, ps1, ps2, ps3]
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
      (∀ grp ∈ groups.val, ∀ m ∈ grp.1.val, m.val < x.people.length) →
      ∀ (i : ℕ) group, groups.val[i]? = some group → ∀ current : alloc.vec.Vec Weights,
        current.val.map baskets = allocatedGroupPrefix rows groups (basis.val.map baskets) i →
        SaleAllocationReady group.1 group.2 rows current) :
    taxes.returns.sales.prepare x ctx.cad sales base ⦃ r =>
      ∃ (basis : alloc.vec.Vec Weights) (groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing)),
        personRows basis r.1.2 r.2 ∧ groups.val.map (groupAs x.people.length) = Stages.groups g us (paidS x) (usGainS x g us) ∧
          (∀ grp ∈ groups.val, ∀ m ∈ grp.1.val, m.val < x.people.length) ∧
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
  step with WP.spec_and (us_groups_spec g us vs fl x.joint fin (by omega) spouse hd.joint)
    (us_groups_members vs fl x.joint fun q m => by have := fin q m; omega) as ⟨groups, hg, hm⟩
  have inRange : ∀ grp ∈ groups.val, ∀ m ∈ grp.1.val, m.val < x.people.length :=
    fun grp mem m mm => fin m ((hm grp mem).1 m mm)
  have hGroups : groups.val.map (groupAs x.people.length) = Stages.groups g us (paidS x) (usGainS x g us) := by
    rw [hg, hfl]; rfl
  step with allocate_filing_groups_spec rows groups basis (allocation basis rows y rowRep groups hGroups inRange)
    as ⟨after, _, expected⟩
  exact ⟨basis, groups, rowRep, hGroups, inRange, expected⟩

end Merrillfront.Law.RustTaxes
