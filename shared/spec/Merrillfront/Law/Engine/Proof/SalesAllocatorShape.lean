module

public import Merrillfront.Law.Engine.Proof.SalesLossPhases
public import Merrillfront.Law.Engine.Proof.SalesPreparationShape

/-! A successful allocation changes only existing entries in the basis vector. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

open SalesShape

private theorem index_increases {i j : Usize} (ok : i + 1#usize = Result.ok j) : j.val = i.val + 1 := by
  have arith := UScalar.add_equiv i 1#usize
  rw [ok] at arith
  exact arith.2.1

private theorem remove_length (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (basis : alloc.vec.Vec Weights) (c t : U128) (i : Usize) (r)
    (run : taxes.returns.sales.allocate_loop1 members rows basis c t i = .ok r) : r.1.length = basis.length := by
  unfold taxes.returns.sales.allocate_loop1 at run
  refine successful_loop _ (fun (b, _, _, _) => b.length = basis.length)
    (fun (b, _, _) => b.length = basis.length) (fun (_, _, _, j) => members.length - j.val) ?_ _ _ rfl run
  rintro ⟨current, c, t, i⟩ out len ok
  unfold taxes.returns.sales.allocate_loop1.body at ok
  dsimp only at ok
  by_cases h : i < members.len
  · have openRow : i.val < members.length := by scalar_tac
    simp only [h, ↓reduceIte] at ok
    obtain ⟨_, _, ok⟩ := bind_success ok
    obtain ⟨j, hj, ok⟩ := bind_success ok
    obtain ⟨_, _, ok⟩ := bind_success ok
    obtain ⟨⟨old, back⟩, h1, ok⟩ := bind_success ok
    obtain ⟨_, _, ok⟩ := bind_success ok
    obtain ⟨⟨old1, back1⟩, h2, ok⟩ := bind_success ok
    obtain ⟨_, _, ok⟩ := bind_success ok
    obtain ⟨⟨old2, back2⟩, h3, ok⟩ := bind_success ok
    iterate 3
      obtain ⟨_, _, ok⟩ := bind_success ok
    obtain rfl := Result.ok_injective ok
    simp only
    refine ⟨?_, ?_⟩
    · rw [index_mut_length h3, index_mut_length h2, index_mut_length h1, len]
    · have hJ := index_increases hj
      omega
  · simp only [h, ↓reduceIte] at ok
    obtain rfl := Result.ok_injective ok
    exact len

private theorem restore_length (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (basis : alloc.vec.Vec Weights) (gU gC gT lU lC lT : U128) (i : Usize) (r)
    (run : taxes.returns.sales.allocate_loop2 members rows basis gU gC gT lU lC lT i = .ok r) :
    r.length = basis.length := by
  unfold taxes.returns.sales.allocate_loop2 at run
  refine successful_loop _ (fun (b, _, _, _, _, _, _, _) => b.length = basis.length)
    (fun b => b.length = basis.length) (fun (_, _, _, _, _, _, _, j) => members.length - j.val) ?_ _ _ rfl run
  rintro ⟨current, gU, gC, gT, lU, lC, lT, i⟩ out len ok
  unfold taxes.returns.sales.allocate_loop2.body at ok
  dsimp only at ok
  by_cases h : i < members.len
  · have openRow : i.val < members.length := by scalar_tac
    simp only [h, ↓reduceIte] at ok
    obtain ⟨_, _, ok⟩ := bind_success ok
    obtain ⟨j, hj, ok⟩ := bind_success ok
    iterate 2
      obtain ⟨_, _, ok⟩ := bind_success ok
    obtain ⟨⟨old, back⟩, h1, ok⟩ := bind_success ok
    iterate 5
      obtain ⟨_, _, ok⟩ := bind_success ok
    obtain ⟨⟨old1, back1⟩, h2, ok⟩ := bind_success ok
    obtain ⟨_, _, ok⟩ := bind_success ok
    obtain ⟨⟨old2, back2⟩, h3, ok⟩ := bind_success ok
    iterate 5
      obtain ⟨_, _, ok⟩ := bind_success ok
    obtain rfl := Result.ok_injective ok
    simp only
    refine ⟨?_, ?_⟩
    · rw [index_mut_length h3, index_mut_length h2, index_mut_length h1, len]
    · have hJ := index_increases hj
      omega
  · simp only [h, ↓reduceIte] at ok
    obtain rfl := Result.ok_injective ok
    exact len

private theorem reduction_length {β : Type} (members : alloc.vec.Vec Usize)
    (action : Weights → U128 → U128 → Result RustReduction) (finish : alloc.vec.Vec Weights → U128 → β)
    (size : β → ℕ) (sizeEq : ∀ basis left, size (finish basis left) = basis.length)
    (basis : alloc.vec.Vec Weights) (total left : U128) (i : Usize) (r : β)
    (run : loop (reducePhaseStep members action finish) (basis, total, left, i) = .ok r) : size r = basis.length := by
  refine successful_loop _ (fun (b, _, _, _) => b.length = basis.length)
    (fun b => size b = basis.length) (fun (_, _, _, j) => basis.length - j.val) ?_ _ _ rfl run
  rintro ⟨current, total, left, i⟩ out len ok
  unfold reducePhaseStep at ok
  dsimp only at ok
  by_cases h : i < current.len
  · have openRow : i.val < current.length := by scalar_tac
    simp only [h, ↓reduceIte] at ok
    obtain ⟨inside, _, ok⟩ := bind_success ok
    obtain ⟨⟨after, _, _⟩, changed, ok⟩ := bind_success ok
    obtain ⟨j, hj, ok⟩ := bind_success ok
    have afterLen : after.length = current.length := by
      split at changed
      · obtain ⟨⟨_, back⟩, linked, changed⟩ := bind_success changed
        obtain ⟨⟨row, _, _⟩, _, changed⟩ := bind_success changed
        have eq := congrArg Prod.fst (Result.ok_injective changed)
        dsimp only at eq
        rw [← eq, index_mut_length linked]
      · simpa only using congrArg (fun r : alloc.vec.Vec Weights × U128 × U128 => r.1.length) (Result.ok_injective changed).symm
    obtain rfl := Result.ok_injective ok
    exact ⟨afterLen.trans len, by have := index_increases hj; dsimp only; omega⟩
  · simp only [h, ↓reduceIte] at ok
    obtain rfl := Result.ok_injective ok
    exact (sizeEq _ _).trans len

theorem allocate_preserves_length : SaleAllocationPreservesLength := by
  intro members f rows basis result run
  unfold taxes.returns.sales.allocate at run
  obtain ⟨_, _, run⟩ := bind_success run
  obtain ⟨loss, _, run⟩ := bind_success run
  by_cases zero : loss = 0#u128
  · simp [zero] at run
    subst result
    rfl
  · simp only [zero, ↓reduceIte] at run
    iterate 5
      obtain ⟨_, _, run⟩ := bind_success run
    obtain ⟨⟨removed, _, _⟩, remOk, run⟩ := bind_success run
    have l0 := remove_length _ _ _ _ _ _ _ remOk
    iterate 3
      obtain ⟨_, _, run⟩ := bind_success run
    obtain ⟨restored, restoreOk, run⟩ := bind_success run
    have l1 := restore_length _ _ _ _ _ _ _ _ _ _ _ restoreOk
    obtain ⟨⟨l, o, h⟩, _, run⟩ := bind_success run
    obtain ⟨⟨one, left1⟩, ordinaryOk, run⟩ := bind_success run
    have bodyO : (fun (b, t, r, p) => taxes.returns.sales.allocate_loop4.body members b t r p) =
        reducePhaseStep members reduceOrdinary Prod.mk := by
      funext s
      obtain ⟨b, t, r, p⟩ := s
      exact ordinary_body_eq members b t r p
    rw [taxes.returns.sales.allocate_loop4, bodyO] at ordinaryOk
    have l2 := reduction_length members reduceOrdinary Prod.mk (fun r => r.1.length) (fun _ _ => rfl)
      restored l _ 0#usize (one, left1) ordinaryOk
    obtain ⟨⟨two, left2⟩, otherOk, run⟩ := bind_success run
    have bodyF : (fun (b, t, r, p) => taxes.returns.sales.allocate_loop5.body members b t r p) =
        reducePhaseStep members reduceOtherForeign Prod.mk := by
      funext s
      obtain ⟨b, t, r, p⟩ := s
      exact other_body_eq members b t r p
    rw [taxes.returns.sales.allocate_loop5, bodyF] at otherOk
    have l3 := reduction_length members reduceOtherForeign Prod.mk (fun r => r.1.length) (fun _ _ => rfl)
      one o _ 0#usize (two, left2) otherOk
    obtain ⟨left3, _, run⟩ := bind_success run
    have bodyD : (fun (b, t, r, p) => taxes.returns.sales.allocate_loop6.body members b t r p) =
        reducePhaseStep members reduceDomestic (fun b _ => b) := by
      funext s
      obtain ⟨b, t, r, p⟩ := s
      exact domestic_body_eq members b t r p
    rw [taxes.returns.sales.allocate_loop6, bodyD] at run
    have l4 := reduction_length members reduceDomestic (fun b _ => b) (·.length) (fun _ _ => rfl)
      two h left3 0#usize result run
    exact l4.trans (l3.trans (l2.trans (l1.trans l0)))

end Merrillfront.Law.RustTaxes
