module

public import Merrillfront.Law.Engine.Proof.SalesAllocation

/-! Apply the ordinary foreign, other foreign and domestic loss reductions. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

abbrev ModelBasket := US.Category → Source → ℕ
abbrev Cell := US.Category × Source
abbrev Reduction := ModelBasket × ℕ × ℕ
abbrev RustReduction := Weights × U128 × U128
abbrev LossState := alloc.vec.Vec Weights × U128 × U128 × Usize

def putCell (b : ModelBasket) (cell : Cell) (v : ℕ) (c : US.Category) (s : Source) : ℕ :=
  if cell = (c, s) then v else b c s

def reduceCell (state : Reduction) (cell : Cell) : Reduction :=
  let (row, left, total) := state
  let (net, left', total') := StockSales.reduceBalance (row cell.1 cell.2) left total
  (putCell row cell net, left', total')

def reduceRow (columns : List Cell) (row : ModelBasket) (left total : ℕ) : Reduction :=
  columns.foldl reduceCell (row, left, total)

def capacity (columns : List Cell) (row : ModelBasket) : ℕ := total columns fun cell => row cell.1 cell.2

def ordinaryColumns : List Cell := [(.passive, .canada)]
def otherColumns : List Cell := [(.passive, .resourced), (.general, .canada), (.general, .resourced)]
def domesticColumns : List Cell := [(.passive, .us), (.general, .us)]

def reduceOrdinary (row : Weights) (left total : U128) : Result RustReduction := do
  let (net, left', total') ← taxes.returns.sales.reduce row.passive.canada left total
  .ok ({row with passive := {row.passive with canada := net}}, left', total')

def reduceOtherForeign (row : Weights) (left total : U128) : Result RustReduction := do
  let (a, left', total') ← taxes.returns.sales.reduce row.passive.resourced left total
  let (b, left'', total'') ← taxes.returns.sales.reduce row.general.canada left' total'
  let (c, left''', total''') ← taxes.returns.sales.reduce row.general.resourced left'' total''
  .ok (⟨{row.passive with resourced := a}, {row.general with canada := b, resourced := c}⟩, left''', total''')

def reduceDomestic (row : Weights) (left total : U128) : Result RustReduction := do
  let (a, left', total') ← taxes.returns.sales.reduce row.passive.us left total
  let (b, left'', total'') ← taxes.returns.sales.reduce row.general.us left' total'
  .ok (⟨{row.passive with us := a}, {row.general with us := b}⟩, left'', total'')

private def RowContract (columns : List Cell) (action : Weights → U128 → U128 → Result RustReduction) : Prop :=
  ∀ row left total, capacity columns (baskets row) ≤ total.val → total.val ≤ big →
    action row left total ⦃ r =>
      (baskets r.1, r.2.1.val, r.2.2.val) = reduceRow columns (baskets row) left.val total.val ∧
      r.2.2.val = total.val - capacity columns (baskets row) ∧ r.2.1.val - r.2.2.val = left.val - total.val ⦄

private theorem reductionFits (cell left total : U128) (included : cell.val ≤ total.val) (small : total.val ≤ big) :
    min left.val total.val * cell.val ≤ U128.max :=
  (Nat.mul_le_mul ((Nat.min_le_right _ _).trans small) (included.trans small)).trans (by simp [big, U128.max_eq])

private theorem read_reduce (row : Weights) (v : U128) (c : US.Category) (s : Source) :
    let next : Weights := match c, s with
      | .passive, .canada => {row with passive := {row.passive with canada := v}}
      | .passive, .resourced => {row with passive := {row.passive with resourced := v}}
      | .passive, .us => {row with passive := {row.passive with us := v}}
      | .general, .canada => {row with general := {row.general with canada := v}}
      | .general, .resourced => {row with general := {row.general with resourced := v}}
      | .general, .us => {row with general := {row.general with us := v}}
    baskets next = putCell (baskets row) (c, s) v.val := by
  intro next
  funext k source
  cases c <;> cases s <;> cases k <;> cases source <;>
    simp [next, putCell, perCategory, perSource, amounts, baskets]

private theorem reduce_O_spec : RowContract ordinaryColumns reduceOrdinary := by
  intro row left whole bound small
  have covered : row.passive.canada.val ≤ whole.val := by
    simpa [ordinaryColumns, capacity, total, baskets, perCategory, amounts, perSource] using bound
  unfold reduceOrdinary
  step with reduce_balance_spec row.passive.canada left whole covered (reductionFits _ _ _ covered small)
    as ⟨v, l, w, h⟩
  have conserved := StockSales.reduceBalance_excess row.passive.canada.val left.val whole.val covered
  rw [← h] at conserved
  refine ⟨?_, ?_, conserved⟩
  · rw [show baskets {row with passive := {row.passive with canada := v}} = putCell (baskets row) (.passive, .canada) v.val from read_reduce row v .passive .canada]
    simp only [reduceRow, ordinaryColumns, List.foldl_cons, List.foldl_nil, reduceCell, baskets, perCategory, amounts, perSource]
    rw [← h]
  · simpa [StockSales.reduceBalance, ordinaryColumns, capacity, total, baskets, perCategory, amounts, perSource] using congrArg (·.2.2) h

private theorem reduce_F_spec : RowContract otherColumns reduceOtherForeign := by
  intro row left whole bound small
  have covered : row.passive.resourced.val + row.general.canada.val + row.general.resourced.val ≤ whole.val := by
    simpa [otherColumns, capacity, total, baskets, perCategory, amounts, perSource, Nat.add_assoc] using bound
  unfold reduceOtherForeign
  have fitA : row.passive.resourced.val ≤ whole.val := by omega
  step with reduce_balance_spec row.passive.resourced left whole fitA (reductionFits _ _ _ fitA small)
    as ⟨a, l1, t1, hA⟩
  have t1Eq : t1.val = whole.val - row.passive.resourced.val := congrArg (·.2.2) hA
  have fitB : row.general.canada.val ≤ t1.val := by omega
  step with reduce_balance_spec row.general.canada l1 t1 fitB (reductionFits _ _ _ fitB (by omega))
    as ⟨b, l2, t2, hB⟩
  have t2Eq : t2.val = t1.val - row.general.canada.val := congrArg (·.2.2) hB
  have fitC : row.general.resourced.val ≤ t2.val := by omega
  step with reduce_balance_spec row.general.resourced l2 t2 fitC (reductionFits _ _ _ fitC (by omega))
    as ⟨c, l3, t3, hC⟩
  have t3Eq : t3.val = t2.val - row.general.resourced.val := congrArg (·.2.2) hC
  have eA := StockSales.reduceBalance_excess row.passive.resourced.val left.val whole.val fitA
  have eB := StockSales.reduceBalance_excess row.general.canada.val l1.val t1.val fitB
  have eC := StockSales.reduceBalance_excess row.general.resourced.val l2.val t2.val fitC
  rw [← hA] at eA
  rw [← hB] at eB
  rw [← hC] at eC
  refine ⟨?_, ?_, eC.trans (eB.trans eA)⟩
  · let rowA : Weights := {row with passive := {row.passive with resourced := a}}
    let rowB : Weights := {rowA with general := {rowA.general with canada := b}}
    let rowC : Weights := {rowB with general := {rowB.general with resourced := c}}
    change (baskets rowC, l3.val, t3.val) = _
    have rA : baskets rowA = putCell (baskets row) (.passive, .resourced) a.val := read_reduce row a .passive .resourced
    have rB : baskets rowB = putCell (baskets rowA) (.general, .canada) b.val := read_reduce rowA b .general .canada
    have rC : baskets rowC = putCell (baskets rowB) (.general, .resourced) c.val := read_reduce rowB c .general .resourced
    rw [rC, rB, rA]
    simp only [reduceRow, otherColumns, List.foldl_cons, List.foldl_nil, reduceCell]
    change _ = (let (na, la, ta) := StockSales.reduceBalance row.passive.resourced.val left.val whole.val
      let a' := putCell (baskets row) (.passive, .resourced) na
      let (nb, lb, tb) := StockSales.reduceBalance (a' .general .canada) la ta
      let b' := putCell a' (.general, .canada) nb
      let (nc, lc, tc) := StockSales.reduceBalance (b' .general .resourced) lb tb
      (putCell b' (.general, .resourced) nc, lc, tc))
    simp [putCell, baskets, perCategory, amounts, perSource, ← hA, ← hB, ← hC]
  · simp only [capacity, otherColumns, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      baskets, perCategory, amounts, perSource]
    omega

private theorem reduce_D_spec : RowContract domesticColumns reduceDomestic := by
  intro row left whole bound small
  have covered : row.passive.us.val + row.general.us.val ≤ whole.val := by
    simpa [domesticColumns, capacity, total, baskets, perCategory, amounts, perSource] using bound
  unfold reduceDomestic
  have fitA : row.passive.us.val ≤ whole.val := by omega
  step with reduce_balance_spec row.passive.us left whole fitA (reductionFits _ _ _ fitA small)
    as ⟨a, l1, t1, hA⟩
  have t1Eq : t1.val = whole.val - row.passive.us.val := congrArg (·.2.2) hA
  have fitB : row.general.us.val ≤ t1.val := by omega
  step with reduce_balance_spec row.general.us l1 t1 fitB (reductionFits _ _ _ fitB (by omega))
    as ⟨b, l2, t2, hB⟩
  have t2Eq : t2.val = t1.val - row.general.us.val := congrArg (·.2.2) hB
  have eA := StockSales.reduceBalance_excess row.passive.us.val left.val whole.val fitA
  have eB := StockSales.reduceBalance_excess row.general.us.val l1.val t1.val fitB
  rw [← hA] at eA
  rw [← hB] at eB
  refine ⟨?_, ?_, eB.trans eA⟩
  · let rowA : Weights := {row with passive := {row.passive with us := a}}
    let rowB : Weights := {rowA with general := {rowA.general with us := b}}
    change (baskets rowB, l2.val, t2.val) = _
    have rA : baskets rowA = putCell (baskets row) (.passive, .us) a.val := read_reduce row a .passive .us
    have rB : baskets rowB = putCell (baskets rowA) (.general, .us) b.val := read_reduce rowA b .general .us
    rw [rB, rA]
    simp only [reduceRow, domesticColumns, List.foldl_cons, List.foldl_nil, reduceCell]
    change _ = (let (na, la, ta) := StockSales.reduceBalance row.passive.us.val left.val whole.val
      let a' := putCell (baskets row) (.passive, .us) na
      let (nb, lb, tb) := StockSales.reduceBalance (a' .general .us) la ta
      (putCell a' (.general, .us) nb, lb, tb))
    simp [putCell, baskets, perCategory, amounts, perSource, ← hA, ← hB]
  · simp only [capacity, domesticColumns, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      baskets, perCategory, amounts, perSource]
    omega

def reducePhaseStep {β : Type} (members : alloc.vec.Vec Usize)
    (action : Weights → U128 → U128 → Result RustReduction) (finish : alloc.vec.Vec Weights → U128 → β)
    (state : LossState) : Result (ControlFlow LossState β) := do
  let basis := state.1
  let total := state.2.1
  let left := state.2.2.1
  let p := state.2.2.2
  if p < basis.len then
    let b ← taxes.returns.contains members p
    let (basis', total', left') ←
      if b then do
        let (row, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Weights) basis p
        let (net, l, t) ← action row left total
        .ok (back net, t, l)
      else .ok (basis, total, left)
    let q ← p + 1#usize
    .ok (.cont (basis', total', left', q))
  else .ok (.done (finish basis left))

private theorem ordinary_action_eq (row : Weights) (left whole : U128) (back : Weights → alloc.vec.Vec Weights) :
    (do let (net, l, t) ← reduceOrdinary row left whole; .ok (back net, t, l)) =
    (do let (v, l, t) ← taxes.returns.sales.reduce row.passive.canada left whole
        .ok (back {row with passive := {row.passive with canada := v}}, t, l)) := by
  simp only [reduceOrdinary, bind_tc_eq, Aeneas.Std.bind_assoc]
  congr 1
  funext r
  obtain ⟨v, l, t⟩ := r
  simp

private theorem other_action_eq (row : Weights) (left whole : U128) (back : Weights → alloc.vec.Vec Weights) :
    (do let (net, l, t) ← reduceOtherForeign row left whole; .ok (back net, t, l)) =
    (do let (a, l1, t1) ← taxes.returns.sales.reduce row.passive.resourced left whole
        let (b, l2, t2) ← taxes.returns.sales.reduce row.general.canada l1 t1
        let (c, l3, t3) ← taxes.returns.sales.reduce row.general.resourced l2 t2
        .ok (back ⟨{row.passive with resourced := a}, {row.general with canada := b, resourced := c}⟩, t3, l3)) := by
  simp only [reduceOtherForeign, bind_tc_eq, Aeneas.Std.bind_assoc]
  congr 1
  funext r1
  obtain ⟨a, l1, t1⟩ := r1
  simp [Aeneas.Std.bind_assoc]
  congr 1
  funext r2
  obtain ⟨b, l2, t2⟩ := r2
  simp [Aeneas.Std.bind_assoc]
  congr 1
  funext r3
  obtain ⟨c, l3, t3⟩ := r3
  simp

private theorem domestic_action_eq (row : Weights) (left whole : U128) (back : Weights → alloc.vec.Vec Weights) :
    (do let (net, l, t) ← reduceDomestic row left whole; .ok (back net, t, l)) =
    (do let (a, l1, t1) ← taxes.returns.sales.reduce row.passive.us left whole
        let (b, l2, t2) ← taxes.returns.sales.reduce row.general.us l1 t1
        .ok (back ⟨{row.passive with us := a}, {row.general with us := b}⟩, t2, l2)) := by
  simp only [reduceDomestic, bind_tc_eq, Aeneas.Std.bind_assoc]
  congr 1
  funext r1
  obtain ⟨a, l1, t1⟩ := r1
  simp [Aeneas.Std.bind_assoc]
  congr 1
  funext r2
  obtain ⟨b, l2, t2⟩ := r2
  simp

theorem ordinary_body_eq (members : alloc.vec.Vec Usize) (basis : alloc.vec.Vec Weights)
    (total left : U128) (p : Usize) :
    taxes.returns.sales.allocate_loop4.body members basis total left p =
      reducePhaseStep members reduceOrdinary Prod.mk (basis, total, left, p) := by
  by_cases hp : p < basis.len
  · simp only [taxes.returns.sales.allocate_loop4.body, reducePhaseStep, hp, ↓reduceIte]
    congr 1
    funext member
    congr 1
    cases member
    · rfl
    · simp only [↓reduceIte]
      congr 1
      funext ref
      obtain ⟨row, back⟩ := ref
      exact (ordinary_action_eq row left total back).symm
  · simp [taxes.returns.sales.allocate_loop4.body, reducePhaseStep, hp]

theorem other_body_eq (members : alloc.vec.Vec Usize) (basis : alloc.vec.Vec Weights)
    (total left : U128) (p : Usize) :
    taxes.returns.sales.allocate_loop5.body members basis total left p =
      reducePhaseStep members reduceOtherForeign Prod.mk (basis, total, left, p) := by
  by_cases hp : p < basis.len
  · simp only [taxes.returns.sales.allocate_loop5.body, reducePhaseStep, hp, ↓reduceIte]
    congr 1
    funext member
    congr 1
    cases member
    · rfl
    · simp only [↓reduceIte]
      congr 1
      funext ref
      obtain ⟨row, back⟩ := ref
      exact (other_action_eq row left total back).symm
  · simp [taxes.returns.sales.allocate_loop5.body, reducePhaseStep, hp]

theorem domestic_body_eq (members : alloc.vec.Vec Usize) (basis : alloc.vec.Vec Weights)
    (total left : U128) (p : Usize) :
    taxes.returns.sales.allocate_loop6.body members basis total left p =
      reducePhaseStep members reduceDomestic (fun b _ => b) (basis, total, left, p) := by
  by_cases hp : p < basis.len
  · simp only [taxes.returns.sales.allocate_loop6.body, reducePhaseStep, hp, ↓reduceIte]
    congr 1
    funext member
    congr 1
    cases member
    · rfl
    · simp only [↓reduceIte]
      congr 1
      funext ref
      obtain ⟨row, back⟩ := ref
      exact (domestic_action_eq row left total back).symm
  · simp [taxes.returns.sales.allocate_loop6.body, reducePhaseStep, hp]

def selectedCapacity (members : alloc.vec.Vec Usize) (columns : List Cell) (basis : alloc.vec.Vec Weights) (i : ℕ) : ℕ :=
  if i ∈ members.val.map (·.val) then (basis.val[i]?.map (capacity columns ∘ baskets)).getD 0 else 0

def initialCapacities (members : alloc.vec.Vec Usize) (columns : List Cell) (basis : alloc.vec.Vec Weights) : List ℕ :=
  (List.range basis.length).map (selectedCapacity members columns basis)

def modeledReductionStep (members : alloc.vec.Vec Usize) (columns : List Cell)
    (state : List ModelBasket × ℕ × ℕ) (i : ℕ) : List ModelBasket × ℕ × ℕ :=
  if i ∈ members.val.map (·.val) then
    let b := state.1[i]?.getD (fun _ _ => 0)
    let (b', left, total) := reduceRow columns b state.2.1 state.2.2
    (state.1.set i b', left, total)
  else state

def reduceModelPrefix (members : alloc.vec.Vec Usize) (columns : List Cell)
    (basis : List ModelBasket) (left total i : ℕ) : List ModelBasket × ℕ × ℕ :=
  (List.range i).foldl (modeledReductionStep members columns) (basis, left, total)

def modeledReductionPrefix (members : alloc.vec.Vec Usize) (columns : List Cell)
    (basis : alloc.vec.Vec Weights) (left total i : ℕ) : List ModelBasket × ℕ × ℕ :=
  reduceModelPrefix members columns (basis.val.map baskets) left total i

private theorem index_in_group (members : alloc.vec.Vec Usize) (p : Usize) :
    p.val ∈ members.val.map (·.val) ↔ p ∈ members.val := by
  constructor
  · intro h
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp h
    have same : q = p := UScalar.eq_of_val_eq eq
    rwa [same] at hq
  · intro h
    exact List.mem_map_of_mem h

private theorem capacities_next (members : alloc.vec.Vec Usize) (columns : List Cell)
    (basis : alloc.vec.Vec Weights) (p : ℕ) (lt : p < basis.length) :
    ((initialCapacities members columns basis).drop p).sum = selectedCapacity members columns basis p +
      ((initialCapacities members columns basis).drop (p + 1)).sum := by
  conv_lhs => rw [List.drop_eq_getElem_cons (by simpa [initialCapacities] using lt)]
  simp [initialCapacities]

private theorem reduction_loop_spec {β : Type} (members : alloc.vec.Vec Usize) (columns : List Cell)
    (action : Weights → U128 → U128 → Result RustReduction) (finish : alloc.vec.Vec Weights → U128 → β)
    (contract : RowContract columns action) (basis : alloc.vec.Vec Weights) (total left : U128)
    (summed : total.val = (initialCapacities members columns basis).sum) (bounded : total.val ≤ big) :
    loop (reducePhaseStep members action finish) (basis, total, left, 0#usize) ⦃ out =>
      ∃ b rem, out = finish b rem ∧ b.length = basis.length ∧ rem.val = left.val - total.val ∧
        (b.val.map baskets, rem.val, 0) = modeledReductionPrefix members columns basis left.val total.val basis.length ⦄ := by
  let capacities := initialCapacities members columns basis
  let expected := modeledReductionPrefix members columns basis left.val total.val
  apply loop.spec_decr_nat (measure := fun (_, _, _, i) => basis.length - i.val)
    (inv := fun (current, cap, rest, i) =>
      i.val ≤ basis.length ∧ current.length = basis.length ∧
      (∀ j, i.val ≤ j → current.val[j]? = basis.val[j]?) ∧
      cap.val = (capacities.drop i.val).sum ∧ cap.val ≤ big ∧ rest.val - cap.val = left.val - total.val ∧
      (current.val.map baskets, rest.val, cap.val) = expected i.val)
  · rintro ⟨current, remaining, rest, i⟩ ⟨le, len, tail, pending, small, excess, modeled⟩
    simp only
    unfold reducePhaseStep
    dsimp only
    split
    · have lt : i.val < current.length := by scalar_tac
      have original : i.val < basis.length := by omega
      have next := capacities_next members columns basis i.val original
      change (capacities.drop i.val).sum = selectedCapacity members columns basis i.val + (capacities.drop (i.val + 1)).sum at next
      have advance : expected (i.val + 1) = modeledReductionStep members columns (current.val.map baskets, rest.val, remaining.val) i.val := by
        unfold expected
        rw [modeledReductionPrefix, reduceModelPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change modeledReductionStep members columns (expected i.val) i.val = _
        rw [← modeled]
      step with contains_spec members i as ⟨inside, hInside⟩
      split
      · have here : i.val ∈ members.val.map (·.val) := (index_in_group members i).mpr
          (by simpa [hInside] using (show inside = true by assumption))
        step with alloc.vec.Vec.index_mut_usize_spec current i lt as ⟨ref, hr, hback⟩
        obtain ⟨row, back⟩ := ref
        simp only at hr hback
        subst back
        have readOriginal : basis.val[i.val]? = some row := by
          rw [← tail i.val le_rfl, List.getElem?_eq_getElem lt, hr]
        have readCurrent : (current.val.map baskets)[i.val]? = some (baskets row) := by
          rw [List.getElem?_map, tail i.val le_rfl, readOriginal]; rfl
        have fromRow : selectedCapacity members columns basis i.val = capacity columns (baskets row) := by
          simp [selectedCapacity, here, readOriginal]
        have part : capacity columns (baskets row) ≤ remaining.val := by omega
        step with contract row rest remaining part small as ⟨result, hModel, hTotal, hExcess⟩
        obtain ⟨net, rest', remaining'⟩ := result
        simp only at hModel hTotal hExcess
        step as ⟨j, hj⟩
        refine ⟨by omega, by rw [length_vec_set]; exact len, ?_, ?_, by omega, by omega, ?_, by omega⟩
        · intro q past
          have different : i.val ≠ q := by omega
          simpa only [getElem?_vec_set _ _ _ _ lt, different, ↓reduceIte] using tail q (by omega)
        · rw [hj]
          omega
        · rw [hj, advance]
          simp only [modeledReductionStep, here, ↓reduceIte, readCurrent, Option.getD_some, alloc.vec.Vec.set_val_eq, List.map_set]
          rw [← hModel]
      · have absent : ¬ i.val ∈ members.val.map (·.val) := fun h => by
          have present := (index_in_group members i).mp h
          have truth : inside = true := by simp [hInside, present]
          contradiction
        have skipped : selectedCapacity members columns basis i.val = 0 := by
          simp only [selectedCapacity, absent, ↓reduceIte]
        step as ⟨j, hj⟩
        refine ⟨by omega, len, fun q past => tail q (by omega), ?_, small, excess, ?_, by omega⟩
        · rw [hj]; omega
        · rw [hj, advance]
          simp [modeledReductionStep, absent]
    · have complete : i.val = basis.length := by scalar_tac
      have exhausted : remaining.val = 0 := by simp [pending, complete, capacities, initialCapacities]
      simp only [WP.spec_ok]
      refine ⟨current, rest, rfl, len, by simpa [exhausted] using excess, ?_⟩
      rw [← complete, ← exhausted]
      exact modeled
  · exact ⟨by simp, rfl, fun _ _ => rfl, by simpa using summed, bounded, rfl, rfl⟩

theorem reduce_ordinary_spec (members : alloc.vec.Vec Usize) (basis : alloc.vec.Vec Weights)
    (total left : U128) (summed : total.val = (initialCapacities members ordinaryColumns basis).sum) (bounded : total.val ≤ big) :
    taxes.returns.sales.allocate_loop4 members basis total left 0#usize ⦃ r =>
      r.1.length = basis.length ∧ r.2.val = left.val - total.val ∧
      (r.1.val.map baskets, r.2.val, 0) = modeledReductionPrefix members ordinaryColumns basis left.val total.val basis.length ⦄ := by
  unfold taxes.returns.sales.allocate_loop4
  have same : (fun (b, t, l, p) => taxes.returns.sales.allocate_loop4.body members b t l p) =
      reducePhaseStep members reduceOrdinary Prod.mk := by
    funext state
    obtain ⟨b, t, l, p⟩ := state
    exact ordinary_body_eq members b t l p
  rw [same]
  apply WP.spec_mono (reduction_loop_spec members ordinaryColumns reduceOrdinary Prod.mk reduce_O_spec basis total left summed bounded)
  rintro r ⟨b, l, rfl, size, rest, eq⟩
  exact ⟨size, rest, eq⟩

theorem reduce_other_spec (members : alloc.vec.Vec Usize) (basis : alloc.vec.Vec Weights)
    (total left : U128) (summed : total.val = (initialCapacities members otherColumns basis).sum) (bounded : total.val ≤ big) :
    taxes.returns.sales.allocate_loop5 members basis total left 0#usize ⦃ r =>
      r.1.length = basis.length ∧ r.2.val = left.val - total.val ∧
      (r.1.val.map baskets, r.2.val, 0) = modeledReductionPrefix members otherColumns basis left.val total.val basis.length ⦄ := by
  unfold taxes.returns.sales.allocate_loop5
  have same : (fun (b, t, l, p) => taxes.returns.sales.allocate_loop5.body members b t l p) =
      reducePhaseStep members reduceOtherForeign Prod.mk := by
    funext state
    obtain ⟨b, t, l, p⟩ := state
    exact other_body_eq members b t l p
  rw [same]
  apply WP.spec_mono (reduction_loop_spec members otherColumns reduceOtherForeign Prod.mk reduce_F_spec basis total left summed bounded)
  rintro r ⟨b, l, rfl, size, rest, eq⟩
  exact ⟨size, rest, eq⟩

theorem reduce_domestic_spec (members : alloc.vec.Vec Usize) (basis : alloc.vec.Vec Weights)
    (total left : U128) (summed : total.val = (initialCapacities members domesticColumns basis).sum) (bounded : total.val ≤ big) :
    taxes.returns.sales.allocate_loop6 members basis total left 0#usize ⦃ r =>
      r.length = basis.length ∧
      r.val.map baskets = (modeledReductionPrefix members domesticColumns basis left.val total.val basis.length).1 ⦄ := by
  unfold taxes.returns.sales.allocate_loop6
  have same : (fun (b, t, l, p) => taxes.returns.sales.allocate_loop6.body members b t l p) =
      reducePhaseStep members reduceDomestic (fun b _ => b) := by
    funext state
    obtain ⟨b, t, l, p⟩ := state
    exact domestic_body_eq members b t l p
  rw [same]
  apply WP.spec_mono (reduction_loop_spec members domesticColumns reduceDomestic (fun b _ => b) reduce_D_spec basis total left summed bounded)
  rintro r ⟨b, l, rfl, size, rest, eq⟩
  exact ⟨size, congrArg Prod.fst eq⟩

theorem ordinary_capacities_eq (members : alloc.vec.Vec Usize) (basis : alloc.vec.Vec Weights) :
    initialCapacities members ordinaryColumns basis = localBalances members basis := by
  simp [initialCapacities, selectedCapacity, ordinaryColumns, capacity, total, localBalances,
    localBalance, Function.comp_def, baskets, perCategory, amounts, perSource]

/-- The outstanding ordinary foreign loss is the excess over the group's
original ordinary passive balance. -/
theorem reduce_local_excess_spec (members : alloc.vec.Vec Usize) (basis : alloc.vec.Vec Weights)
    (total rest : U128) (summed : total.val = (localBalances members basis).sum) (bounded : total.val ≤ big) :
    taxes.returns.sales.allocate_loop4 members basis total rest 0#usize ⦃ r =>
      r.1.length = basis.length ∧ r.2.val = rest.val - total.val ⦄ := by
  rw [← ordinary_capacities_eq] at summed
  apply WP.spec_mono (reduce_ordinary_spec members basis total rest summed bounded)
  rintro r ⟨len, excess, _⟩
  exact ⟨len, excess⟩

private theorem reduceRow_untouched (columns : List Cell) (seen : Cell) (apart : seen ∉ columns)
    (row : ModelBasket) (left cap : ℕ) : (reduceRow columns row left cap).1 seen.1 seen.2 = row seen.1 seen.2 := by
  induction columns generalizing row left cap with
  | nil => rfl
  | cons c cs ih =>
    have no : c ≠ (seen.1, seen.2) := by
      intro eq
      have : c = seen := eq.trans (Prod.eta _)
      exact apart (this ▸ List.mem_cons_self)
    have later : seen ∉ cs := fun mem => apart (List.mem_cons_of_mem _ mem)
    change (reduceRow cs (reduceCell (row, left, cap) c).1 (reduceCell (row, left, cap) c).2.1
      (reduceCell (row, left, cap) c).2.2).1 seen.1 seen.2 = _
    rw [ih later]
    simp [reduceCell, putCell, no]

private def readColumn (rows : List ModelBasket) (q : ℕ) (cell : Cell) : Option ℕ := rows[q]?.map fun b => b cell.1 cell.2

private theorem modeledReductionStep_untouched (members : alloc.vec.Vec Usize) (columns : List Cell)
    (state : List ModelBasket × ℕ × ℕ) (i q : ℕ) (cell : Cell) (apart : cell ∉ columns) :
    readColumn (modeledReductionStep members columns state i).1 q cell = readColumn state.1 q cell := by
  unfold modeledReductionStep
  split
  · unfold readColumn
    dsimp only
    by_cases atI : i = q
    · subst q
      by_cases existsRow : i < state.1.length
      · rw [List.getElem?_set_self existsRow]
        simp only [Option.map_some, List.getElem?_eq_getElem existsRow, Option.getD_some]
        rw [reduceRow_untouched columns cell apart]
      · rw [List.getElem?_eq_none (by simpa using existsRow), List.getElem?_eq_none (by omega)]
    · rw [List.getElem?_set_ne atI]
  · rfl

private theorem modeledReductionPrefix_untouched (members : alloc.vec.Vec Usize) (columns : List Cell)
    (basis : alloc.vec.Vec Weights) (left cap i q : ℕ) (cell : Cell) (apart : cell ∉ columns) :
    readColumn (modeledReductionPrefix members columns basis left cap i).1 q cell = readColumn (basis.val.map baskets) q cell := by
  unfold modeledReductionPrefix reduceModelPrefix
  have invariant : ∀ (indices : List ℕ) (state : List ModelBasket × ℕ × ℕ),
      readColumn (indices.foldl (modeledReductionStep members columns) state).1 q cell = readColumn state.1 q cell := by
    intro indices state
    induction indices generalizing state with
    | nil => rfl
    | cons j js ih =>
      simp only [List.foldl_cons]
      rw [ih, modeledReductionStep_untouched members columns state j q cell apart]
  exact invariant _ _

theorem capacity_unchanged (members : alloc.vec.Vec Usize) (columns preserved : List Cell)
    (basis final : alloc.vec.Vec Weights) (left cap i : ℕ) (len : final.length = basis.length)
    (shape : final.val.map baskets = (modeledReductionPrefix members columns basis left cap i).1)
    (separate : ∀ cell ∈ preserved, cell ∉ columns) :
    initialCapacities members preserved final = initialCapacities members preserved basis := by
  unfold initialCapacities
  rw [len]
  apply List.map_congr_left
  intro q hq
  unfold selectedCapacity
  split
  · have inBasis : q < basis.length := List.mem_range.mp hq
    have inFinal : q < final.length := len.symm ▸ inBasis
    rw [List.getElem?_eq_getElem inBasis, List.getElem?_eq_getElem inFinal]
    simp only [Option.map_some, Option.getD_some, Function.comp_apply, capacity, total]
    congr 1
    apply List.map_congr_left
    intro cell found
    have same := modeledReductionPrefix_untouched members columns basis left cap i q cell (separate cell found)
    rw [← shape] at same
    simpa only [readColumn, List.getElem?_map, List.getElem?_eq_getElem inBasis, List.getElem?_eq_getElem inFinal,
      Option.map_some, Option.some.injEq] using same
  · rfl

/-- The selected balances read directly from the mathematical basis. -/
def modeledCapacities (members : alloc.vec.Vec Usize) (columns : List Cell) (basis : List ModelBasket) : List ℕ :=
  (List.range basis.length).map fun i => if i ∈ members.val.map (·.val) then (basis[i]?.map (capacity columns)).getD 0 else 0

theorem initialCapacities_model (members : alloc.vec.Vec Usize) (columns : List Cell) (basis : alloc.vec.Vec Weights) :
    initialCapacities members columns basis = modeledCapacities members columns (basis.val.map baskets) := by
  simp [initialCapacities, modeledCapacities, selectedCapacity, alloc.vec.Vec.length, List.getElem?_map, Option.map_map]

end Merrillfront.Law.RustTaxes
