module

public import Merrillfront.Law.Engine.Proof.SalesPreparation

/-! Dimensions of the tables updated by successful annual sale preparation. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

namespace SalesShape

theorem index_mut_length {α : Type} {v : alloc.vec.Vec α} {i : Usize}
    {old : α} {back : α → alloc.vec.Vec α}
    (ok : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = .ok (old, back))
    (a : α) : (back a).length = v.length := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at ok
  obtain ⟨_, _, ends⟩ := bind_success ok
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective ends)
  simp

private theorem push_length {α : Type} {v out : alloc.vec.Vec α} {a : α}
    (ok : v.push a = .ok out) : out.length = v.length + 1 := by
  unfold alloc.vec.Vec.push at ok
  dsimp only at ok
  split at ok
  · obtain rfl := Result.ok_injective ok
    simp
  · simp at ok

end SalesShape

open SalesShape

/-- Shape of the three filing tables whose entries sale preparation can update. -/
structure SaleTableLengthsUnchanged (base prepared : taxes.returns.Year1) : Prop where
  gainAtLength : prepared.gain_at.length = base.gain_at.length
  treatyLength : prepared.treaty.length = base.treaty.length
  canadaPaidLength : prepared.canada_paid.length = base.canada_paid.length

private theorem SaleTableLengthsUnchanged.trans {a b c : taxes.returns.Year1}
    (first : SaleTableLengthsUnchanged a b) (later : SaleTableLengthsUnchanged b c) :
    SaleTableLengthsUnchanged a c :=
  ⟨later.gainAtLength.trans first.gainAtLength, later.treatyLength.trans first.treatyLength,
    later.canadaPaidLength.trans first.canadaPaidLength⟩

/-- Successful preparation preserves the filing table dimensions and writes
one basis row and one disposition summary for each person. -/
structure SalePreparationShape (input : taxes.returns.Input) (base : taxes.returns.Year1)
    (out : (alloc.vec.Vec Weights × alloc.vec.Vec taxes.returns.sales.Sources) × taxes.returns.Year1) :
    Prop extends SaleTableLengthsUnchanged base out.2 where
  basisLength : out.1.1.length = input.people.length
  rowsLength : out.1.2.length = input.people.length

/-- The filing group allocator only updates entries in the basis vector. -/
def SaleAllocationPreservesLength : Prop :=
  ∀ members filing rows basis after,
    taxes.returns.sales.allocate members filing rows basis = .ok after → after.length = basis.length

theorem prepare_body_shape (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes))
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale)) (empty : alloc.vec.Vec taxes.returns.sales.Sale)
    (y : taxes.returns.Year1) (basis : alloc.vec.Vec Weights) (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (p : Usize) (out) (run : taxes.returns.sales.prepare_loop0.body input paid quotes sales empty y basis rows p = .ok out) :
    match out with
    | .done (_, _, final, b, r) =>
      SaleTableLengthsUnchanged y final ∧ b.length = basis.length ∧ r.length = rows.length ∧ input.people.length ≤ p.val
    | .cont (next, b, r, q) =>
      SaleTableLengthsUnchanged y next ∧ b.length = basis.length + 1 ∧ r.length = rows.length + 1 ∧
        q.val = p.val + 1 ∧ p.val < input.people.length := by
  unfold taxes.returns.sales.prepare_loop0.body at run
  dsimp only at run
  by_cases hp : p < input.people.len
  · have lt : p.val < input.people.length := by scalar_tac
    simp only [hp, ↓reduceIte] at run
    -- Read the member, quote, filed return, gain and carry before updating the tables.
    iterate 6
      obtain ⟨_, _, rest⟩ := bind_success run
      clear run
      have run := rest
      clear rest
    obtain ⟨⟨treaty, canadaPaid⟩, zeroed, run⟩ := bind_success run
    have zeroedLengths : treaty.length = y.treaty.length ∧ canadaPaid.length = y.canada_paid.length := by
      split at zeroed
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective zeroed)
        exact ⟨rfl, rfl⟩
      · obtain ⟨_, _, zeroed⟩ := bind_success zeroed
        obtain ⟨⟨_, backPaid⟩, readPaid, zeroed⟩ := bind_success zeroed
        obtain ⟨⟨_, backTreaty⟩, readTreaty, zeroed⟩ := bind_success zeroed
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective zeroed)
        exact ⟨index_mut_length readTreaty _, index_mut_length readPaid _⟩
    -- Classify the sale rows, the residual and the carried losses.
    iterate 15
      obtain ⟨_, _, rest⟩ := bind_success run
      clear run
      have run := rest
      clear rest
    obtain ⟨paidAfter, passive, run⟩ := bind_success run
    have passiveLength : paidAfter.length = canadaPaid.length := by
      split at passive
      · obtain rfl := Result.ok_injective passive
        rfl
      · obtain ⟨_, _, passive⟩ := bind_success passive
        obtain ⟨_, _, passive⟩ := bind_success passive
        obtain ⟨⟨_, back⟩, read, passive⟩ := bind_success passive
        iterate 4
          obtain ⟨_, _, passive⟩ := bind_success passive
        obtain rfl := Result.ok_injective passive
        exact index_mut_length read _
    obtain ⟨gainAt, sourced, run⟩ := bind_success run
    have gainLength : gainAt.length = y.gain_at.length := by
      split at sourced
      · obtain rfl := Result.ok_injective sourced
        rfl
      · obtain ⟨⟨_, back⟩, read, sourced⟩ := bind_success sourced
        obtain rfl := Result.ok_injective sourced
        exact index_mut_length read _
    -- Read income totals, remove the annual aggregate and add the classified amounts.
    iterate 10
      obtain ⟨_, _, rest⟩ := bind_success run
      clear run
      have run := rest
      clear rest
    obtain ⟨_, basisPush, run⟩ := bind_success run
    obtain ⟨_, rowPush, run⟩ := bind_success run
    obtain ⟨_, next, run⟩ := bind_success run
    obtain rfl := Result.ok_injective run
    refine ⟨⟨gainLength, zeroedLengths.1, passiveLength.trans zeroedLengths.2⟩,
      push_length basisPush, push_length rowPush, ?_, lt⟩
    have arithmetic := UScalar.add_equiv p 1#usize
    rw [next] at arithmetic
    exact arithmetic.2.1
  · have done : input.people.length ≤ p.val := by scalar_tac
    simp only [hp, ↓reduceIte] at run
    obtain rfl := Result.ok_injective run
    exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, done⟩

private theorem prepare_loop0_shape (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes))
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale)) (y : taxes.returns.Year1)
    (out) (run : taxes.returns.sales.prepare_loop0 input paid quotes sales y (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = .ok out) :
    let (_, _, final, basis, rows) := out
    SaleTableLengthsUnchanged y final ∧ basis.length = input.people.length ∧ rows.length = input.people.length := by
  unfold taxes.returns.sales.prepare_loop0 at run
  refine successful_loop
    (fun (t, b, r, p) => taxes.returns.sales.prepare_loop0.body input paid quotes sales (alloc.vec.Vec.new _) t b r p)
    (fun (t, b, r, p) => SaleTableLengthsUnchanged y t ∧ b.length = p.val ∧ r.length = p.val ∧
      p.val ≤ input.people.length)
    (fun (_, _, t, b, r) => SaleTableLengthsUnchanged y t ∧
      b.length = input.people.length ∧ r.length = input.people.length)
    (fun (_, _, _, p) => input.people.length - p.val) ?_ _ out ?_ run
  · intro state output inv body
    obtain ⟨t, b, r, p⟩ := state
    obtain ⟨tables, basisLength, rowsLength, bound⟩ := inv
    have shape := prepare_body_shape input paid quotes sales (alloc.vec.Vec.new _) t b r p output body
    cases output with
    | done final =>
      obtain ⟨_, _, t', b', r'⟩ := final
      obtain ⟨kept, basisEq, rowsEq, done⟩ := shape
      exact ⟨tables.trans kept, by omega, by omega⟩
    | cont next =>
      obtain ⟨t', b', r', q⟩ := next
      obtain ⟨kept, basisEq, rowsEq, increment, active⟩ := shape
      exact ⟨⟨tables.trans kept, by omega, by omega, by omega⟩, by simp only; omega⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, by scalar_tac⟩

private theorem prepare_loop1_preserves_length (allocation : SaleAllocationPreservesLength)
    (basis : alloc.vec.Vec Weights) (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing))
    (g : Usize) (out) (run : taxes.returns.sales.prepare_loop1 basis rows groups g = .ok out) :
    out.length = basis.length := by
  unfold taxes.returns.sales.prepare_loop1 at run
  refine successful_loop
    (fun (b, i) => taxes.returns.sales.prepare_loop1.body rows groups b i)
    (fun (b, _) => b.length = basis.length) (fun final => final.length = basis.length)
    (fun (_, i) => groups.length - i.val) ?_ (basis, g) out rfl run
  intro state output length body
  obtain ⟨b, i⟩ := state
  unfold taxes.returns.sales.prepare_loop1.body at body
  dsimp only at body
  by_cases active : i < groups.len
  · have lt : i.val < groups.length := by scalar_tac
    simp only [active, ↓reduceIte] at body
    obtain ⟨⟨members, filing⟩, _, body⟩ := bind_success body
    obtain ⟨after, ran, body⟩ := bind_success body
    obtain ⟨next, increment, body⟩ := bind_success body
    obtain rfl := Result.ok_injective body
    have arithmetic := UScalar.add_equiv i 1#usize
    rw [increment] at arithmetic
    have nextIndex : next.val = i.val + 1 := arithmetic.2.1
    exact ⟨(allocation members filing rows b after ran).trans length, by simp only; omega⟩
  · simp only [active, ↓reduceIte] at body
    obtain rfl := Result.ok_injective body
    exact length

/-- Every successful annual sale preparation keeps the filing table lengths.
Length-preserving allocation leaves exactly one basis and summary row for
each person after the per-person pass. -/
theorem prepare_preserves_shape (allocation : SaleAllocationPreservesLength)
    (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes))
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale)) (y : taxes.returns.Year1)
    (out) (run : taxes.returns.sales.prepare input paid quotes sales y = .ok out) :
    SalePreparationShape input y out := by
  unfold taxes.returns.sales.prepare at run
  obtain ⟨⟨people, joint, next, basis, rows⟩, ran, rest⟩ := bind_success run
  have ⟨tables, basisLength, rowsLength⟩ := prepare_loop0_shape input paid quotes sales y
    (people, joint, next, basis, rows) ran
  obtain ⟨_, _, rest⟩ := bind_success rest
  obtain ⟨_, _, rest⟩ := bind_success rest
  obtain ⟨groups, _, rest⟩ := bind_success rest
  obtain ⟨after, allocated, rest⟩ := bind_success rest
  obtain rfl := Result.ok_injective rest
  have afterLength := prepare_loop1_preserves_length allocation basis rows groups 0#usize after allocated
  exact ⟨tables, afterLength.trans basisLength, rowsLength⟩

theorem prepare_shape_spec (allocation : SaleAllocationPreservesLength)
    (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes))
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale)) (y : taxes.returns.Year1)
    (P : (alloc.vec.Vec Weights × alloc.vec.Vec taxes.returns.sales.Sources) × taxes.returns.Year1 → Prop)
    (ready : taxes.returns.sales.prepare input paid quotes sales y ⦃ r => P r ⦄) :
    taxes.returns.sales.prepare input paid quotes sales y ⦃ r => SalePreparationShape input y r ∧ P r ⦄ := by
  cases ok : taxes.returns.sales.prepare input paid quotes sales y with
  | ret r =>
    simp only [ok, WP.spec_ok] at ready ⊢
    exact ⟨prepare_preserves_shape allocation input paid quotes sales y r ok, ready⟩
  | vis _ _ | div => simp [ok] at ready

end Merrillfront.Law.RustTaxes
