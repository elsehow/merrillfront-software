module

public import Merrillfront.Law.Engine.Proof.SalesPreparationCredits
public import Merrillfront.Law.Engine.Proof.SalesAllocator

/-! Preparing source weights before filing-group loss allocation. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

open SalesShape

/-- Replace the opening passive capital aggregate, which the receipt places
in the US, by the disposition-level amounts, preserving the ordinary income
in each basket. -/
def openingSaleBasis (foreign : ModelBasket) (aggregate : ℕ)
    (row : StockSales.Sourced) : ModelBasket
  | .general, s => foreign .general s
  | .passive, s => foreign .passive s - (if s = .us then aggregate else 0) + row.gainAt s

private theorem basis_read {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok a) : v.val[i.val]? = some a := by
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at run
  split at run
  · simp at run
  · rename_i value eq
    exact eq.trans (congrArg some (Result.ok_injective run))

private theorem add_value {a b out : U128} (run : (a + b : Result U128) = .ok out) : out.val = a.val + b.val := by
  have eq := UScalar.add_equiv a b
  rw [run] at eq
  exact eq.2.1

private theorem sub_value {a b out : U128} (run : (a - b : Result U128) = .ok out) : out.val = a.val - b.val := by
  have eq := UScalar.sub_equiv a b
  rw [run] at eq
  have := eq.2.1
  omega

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}

/-- The opening US credit weights for one member, from their receipts
and reported sale classification. -/
def saleBasisAt (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
    (p : Fin x.people.length) (row : StockSales.Sourced) : ModelBasket :=
  openingSaleBasis ((receiveWithGain (g := g) (us := us) p .us).totals us.rates.limits).foreign
    ((usGainS x g us p).toNat + x.people.val[p.val].us_short_gain.val) row

/-- The basis and summary appended for one member use the same sourced gross
sale gains. The retained annual income is computed with the gains in the US. -/
theorem prepare_body_appends_basis (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {ctx : AssemblyView x g ca} {base y after : taxes.returns.Year1}
    (tables : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain base)
    (same : FilingTablesUnchanged base y) (gainLength : y.gain_at.length = x.people.length)
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale))
    (empty : alloc.vec.Vec taxes.returns.sales.Sale) (basis basisAfter : alloc.vec.Vec Weights)
    (rows rowsAfter : alloc.vec.Vec taxes.returns.sales.Sources) (p q : Usize) (lt : p.val < x.people.length)
    (roomBasis : basis.length < Usize.max) (roomRows : rows.length < Usize.max)
    (run : taxes.returns.sales.prepare_loop0.body x ctx.cad sales empty y basis rows p =
      .ok (.cont (after, basisAfter, rowsAfter, q))) :
    let P : Fin x.people.length := ⟨p.val, lt⟩
    ∃ row, rowsAfter.val.map sourced = rows.val.map sourced ++ [row] ∧
      basisAfter.val.map baskets = basis.val.map baskets ++ [saleBasisAt (g := g) us P row] := by
  let P : Fin x.people.length := ⟨p.val, lt⟩
  have shape := (prepare_body_shape x ctx.cad sales empty y basis rows p _ run).1
  have inside : p < x.people.len := by scalar_tac
  unfold taxes.returns.sales.prepare_loop0.body at run
  simp only [inside, ↓reduceIte] at run
  obtain ⟨member, memberRun, run⟩ := bind_success run
  have memberRead := basis_read memberRun
  rw [List.getElem?_eq_getElem lt, Option.some.injEq] at memberRead
  -- Read the initial return and treaty amounts.
  iterate 4
    obtain ⟨_, _, rest⟩ := bind_success run
    clear run
    have run := rest
    clear rest
  obtain ⟨⟨treatyRows, _⟩, _, run⟩ := bind_success run
  -- Select the linked sales and read the signed annual gain.
  iterate 7
    obtain ⟨_, _, rest⟩ := bind_success run
    clear run
    have run := rest
    clear rest
  obtain ⟨usGain, gainRun, run⟩ := bind_success run
  have atGain := basis_read gainRun
  rw [same.usGain, List.getElem?_eq_getElem (by rw [tables.us_gain_len]; exact lt), Option.some.injEq] at atGain
  obtain ⟨_, rep⟩ := tables.first P
  -- Compute the residual, classification, carried losses and Canadian credit.
  iterate 5
    obtain ⟨_, _, rest⟩ := bind_success run
    clear run
    have run := rest
    clear rest
  obtain ⟨⟨row, _, _⟩, _, run⟩ := bind_success run
  obtain ⟨⟨foreignLoss, domesticLoss⟩, _, run⟩ := bind_success run
  obtain ⟨paymentRows, _, run⟩ := bind_success run
  obtain ⟨⟨_, back⟩, sourceRun, run⟩ := bind_success run
  obtain ⟨raw, receivedRun, run⟩ := bind_success run
  obtain ⟨total, totalRun, run⟩ := bind_success run
  obtain ⟨net, netRun, run⟩ := bind_success run
  obtain ⟨short, shortRun, run⟩ := bind_success run
  obtain ⟨old, oldRun, run⟩ := bind_success run
  obtain ⟨remaining, removeRun, run⟩ := bind_success run
  obtain ⟨u, addUS, run⟩ := bind_success run
  obtain ⟨c, addCA, run⟩ := bind_success run
  obtain ⟨r, addTreaty, run⟩ := bind_success run
  obtain ⟨b, pushBasis, run⟩ := bind_success run
  obtain ⟨rs, pushRow, run⟩ := bind_success run
  obtain ⟨_, _, finish⟩ := bind_success run
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ControlFlow.cont.inj (Result.ok_injective finish)
  let sourceRows := back taxes.Source.Us
  have newLength := shape.gainAtLength.trans gainLength
  have haveSource : p.val < sourceRows.length := by
    have : sourceRows.length = x.people.length := newLength
    omega
  have readSource : sourceRows.val[p.val]'haveSource = .Us := by
    have backEq : back = y.gain_at.set p := by
      rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at sourceRun
      obtain ⟨_, _, ends⟩ := bind_success sourceRun
      exact (Prod.mk.inj (Result.ok_injective ends)).2.symm
    simp only [sourceRows, backEq, alloc.vec.Vec.set_val_eq]
    exact List.getElem_set_self _
  let prepared := { y with gain_at := sourceRows, treaty := treatyRows, canada_paid := paymentRows }
  have stable : FilingTablesUnchanged base prepared :=
    ⟨same.paid, same.xsUS, same.usGain, same.caGain, same.filed⟩
  have actualReceipt := received_of_with_gain_spec hv hs hd tables stable p lt newLength
  rw [receivedRun, WP.spec_ok] at actualReceipt
  obtain ⟨valid, within, _, rawEq⟩ := actualReceipt
  have totalEq := member_totals_spec x.us_figures.limits raw valid (small_usFigures hs).limits within
  rw [totalRun, WP.spec_ok, ← limits_eq hd, rawEq] at totalEq
  change totals total = (receiveWithGain (g := g) (us := us) P (source (sourceRows.val[p.val]'haveSource))).totals
    us.rates.limits at totalEq
  rw [readSource] at totalEq
  simp only [source] at totalEq
  have foreignEq := congrArg US.Totals.foreign totalEq
  have netEq := to_nat_spec usGain
  rw [netRun, WP.spec_ok] at netEq
  have shortEq := UScalar.cast_inBounds_spec .U128 member.us_short_gain (by scalar_tac)
  rw [shortRun, WP.spec_ok] at shortEq
  have oldEq := add_value oldRun
  rw [netEq, shortEq, ← atGain, rep.usGain, ← memberRead] at oldEq
  have removed := sub_value removeRun
  let newBasis : Weights := { total.foreign with passive := { us := u, canada := c, resourced := r } }
  let newRow := { row with foreign_loss := foreignLoss, domestic_loss := domesticLoss }
  change basis.push newBasis = .ok basisAfter at pushBasis
  change rows.push newRow = .ok rowsAfter at pushRow
  have basisPushed := alloc.vec.Vec.push_spec basis newBasis roomBasis
  rw [pushBasis, WP.spec_ok] at basisPushed
  have rowsPushed := alloc.vec.Vec.push_spec rows newRow roomRows
  rw [pushRow, WP.spec_ok] at rowsPushed
  refine ⟨sourced newRow, ?_, ?_⟩
  · simp only [rowsPushed, List.map_append, List.map_singleton]
  · rw [basisPushed, List.map_append, List.map_singleton]
    congr 2
    funext category s
    change baskets total.foreign = _ at foreignEq
    rw [saleBasisAt, ← foreignEq]
    cases category with
    | general => rfl
    | passive =>
      rw [oldEq] at removed
      cases s <;>
        simp only [openingSaleBasis, baskets, perCategory, amounts, perSource, sourced, newBasis, newRow,
          StockSales.Sourced.gainAt, ↓reduceIte, reduceCtorEq, Nat.sub_zero]
      · rw [add_value addUS, removed]
      · rw [add_value addCA]
      · rw [add_value addTreaty]

/-- Every opened basis row follows the matching disposition summary. -/
def SaleBasisRows (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
    (basis : alloc.vec.Vec Weights)
    (rows : alloc.vec.Vec taxes.returns.sales.Sources) (count : ℕ) : Prop :=
  ∀ p : Fin x.people.length, p.val < count → ∃ row,
    (rows.val.map sourced)[p.val]? = some row ∧
      (basis.val.map baskets)[p.val]? = some (saleBasisAt (g := g) us p row)

/-- A successful first pass opens each basis row using that member's
receipts and matching per-disposition gross gains. -/
theorem prepare_first_pass_basis (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {ctx : AssemblyView x g ca} {base : taxes.returns.Year1}
    (tables : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain base)
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale))
    (people joint y basis rows)
    (run : taxes.returns.sales.prepare_loop0 x ctx.cad sales base
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = .ok (people, joint, y, basis, rows)) :
    SaleBasisRows (g := g) us basis rows x.people.length := by
  have maxSize : x.people.length ≤ Usize.max := by have := x.people.property; scalar_tac
  unfold taxes.returns.sales.prepare_loop0 at run
  refine successful_loop _
    (fun (t, b, r, i) => FilingTablesUnchanged base t ∧ t.gain_at.length = x.people.length ∧
      b.length = i.val ∧ r.length = i.val ∧ SaleBasisRows (g := g) us b r i.val)
    (fun (_, _, t, b, r) => SaleBasisRows (g := g) us b r x.people.length)
    (fun (_, _, _, i) => x.people.length - i.val) ?_ _ _
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, tables.gain_at_len, rfl, rfl, by simp [SaleBasisRows]⟩ run
  rintro ⟨t, b, r, i⟩ out ⟨stable, glen, blen, rlen, ih⟩ body
  have shape := prepare_body_shape x ctx.cad sales (alloc.vec.Vec.new _) t b r i out body
  cases out with
  | done final =>
    have endAt : x.people.length ≤ i.val := shape.2.2.2
    have ended : ¬ i < x.people.len := by scalar_tac
    unfold taxes.returns.sales.prepare_loop0.body at body
    dsimp only at body
    simp only [ended, ↓reduceIte] at body
    obtain rfl := ControlFlow.done.inj (Result.ok_injective body)
    exact fun p hp => ih p (hp.trans_le endAt)
  | cont next =>
    obtain ⟨following, followingBasis, followingRows, j⟩ := next
    obtain ⟨lengths, basisGrow, rowsGrow, raised, inside⟩ := shape
    have keep := (prepare_body_preserves x ctx.cad sales (alloc.vec.Vec.new _) t b r i _ body).1
    obtain ⟨row, rowsAppend, basisAppend⟩ := prepare_body_appends_basis hv hs hd tables stable glen
      sales (alloc.vec.Vec.new _) b followingBasis r followingRows i j inside (by omega) (by omega) body
    have mappedBasisLength : (b.val.map baskets).length = i.val := by simpa using blen
    have mappedRowsLength : (r.val.map sourced).length = i.val := by simpa using rlen
    refine ⟨⟨⟨keep.paid.trans stable.paid, keep.xsUS.trans stable.xsUS, keep.usGain.trans stable.usGain,
        keep.caGain.trans stable.caGain, keep.filed.trans stable.filed⟩,
      lengths.gainAtLength.trans glen, by omega, by omega, ?_⟩, ?_⟩
    · intro p previous
      by_cases thisMember : p.val = i.val
      · refine ⟨row, ?_, ?_⟩
        · rw [thisMember, rowsAppend, ← mappedRowsLength, List.getElem?_concat_length]
        · have personEq : (⟨i.val, inside⟩ : Fin x.people.length) = p := Fin.ext thisMember.symm
          rw [basisAppend, personEq, thisMember, ← mappedBasisLength, List.getElem?_concat_length]
      · have earlier : p.val < i.val := by change p.val < j.val at previous; omega
        obtain ⟨oldRow, oldSummary, oldBasis⟩ := ih p earlier
        refine ⟨oldRow, ?_, ?_⟩
        · rw [rowsAppend, List.getElem?_append_left (by omega)]
          exact oldSummary
        · rw [basisAppend, List.getElem?_append_left (by omega)]
          exact oldBasis
    · dsimp only
      omega

end Merrillfront.Law.RustTaxes
