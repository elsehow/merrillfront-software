module

public import Merrillfront.Law.Engine.Proof.Year

/-!
# Substituting source weights

When a sale-level assessment supplies foreign tax credit weights, the
translated Rust updates exactly the members of the filing group. Every
other field of every person's totals survives, including income, gains and
losses. The choice of the weights is separate from this operation.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

abbrev Weights := taxes.us.PerCategory (taxes.PerSource U128)

/-- The original row with just the foreign credit weights replaced, if
the person is in this return. The group may be empty or contain repeats. -/
def updated (group : List Usize) (q : ℕ) (original : taxes.us.Totals)
    (weights : Weights) : taxes.us.Totals :=
  if q ∈ group.map (·.val) then {original with foreign := weights} else original

theorem assign_basis_spec (each : alloc.vec.Vec taxes.us.Totals)
    (members : alloc.vec.Vec Usize) (weights : alloc.vec.Vec Weights)
    (len : each.length = weights.length)
    (valid : ∀ p ∈ members.val, p.val < each.length) :
    taxes.returns.assign_basis each members weights ⦃ result =>
      result.length = each.length ∧
      ∀ q (hq : q < each.val.length) (hw : q < weights.val.length), result.val[q]? = some
        (updated members.val q each.val[q] weights.val[q]) ⦄ := by
  unfold taxes.returns.assign_basis taxes.returns.assign_basis_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => members.length - i.val)
    (inv := fun (rows, i) => i.val ≤ members.length ∧ rows.length = each.length ∧
      ∀ q (hq : q < each.val.length) (hw : q < weights.val.length), rows.val[q]? = some
        (updated (members.val.take i.val) q each.val[q] weights.val[q]))
  · rintro ⟨rows, i⟩ ⟨le, size, read⟩
    simp only
    unfold taxes.returns.assign_basis_loop.body
    dsimp only
    split
    · have lt : i.val < members.length := by scalar_tac
      have atI : i.val < members.val.length := by simpa using lt
      step with alloc.vec.Vec.index_usize_spec members i lt as ⟨p, hp⟩
      have inside := valid p (by rw [hp]; exact List.getElem_mem _)
      have inRows : p.val < rows.length := size.symm ▸ inside
      step with alloc.vec.Vec.index_usize_spec weights p (by omega) as ⟨w, hw⟩
      step with alloc.vec.Vec.index_mut_usize_spec rows p inRows as ⟨t, back, ht, hb⟩
      subst hb
      step as ⟨j, hj⟩
      have next : members.val.take j.val = members.val.take i.val ++ [p] := by
        rw [hj, List.take_succ_eq_append_getElem atI, ← hp]
      refine ⟨by omega, by rw [length_vec_set]; exact size, ?_, by omega⟩
      intro q hq hweights
      rw [getElem?_vec_set _ _ _ _ inRows, next]
      by_cases same : p.val = q
      · subst q
        have prev := read p.val inside (show p.val < weights.length by omega)
        rw [List.getElem?_eq_getElem inRows] at prev
        rw [ht, Option.some.inj prev, hw]
        simp [updated]
        split <;> simp
      · simp [read q hq hweights, updated, same, Ne.symm same]
    · have done : i.val = members.length := by scalar_tac
      have all : members.val.take i.val = members.val := by rw [done]; simp
      simp only [WP.spec_ok]
      rw [all] at read
      exact ⟨size, read⟩
  · refine ⟨by simp, rfl, fun q hq _ => ?_⟩
    simp [updated, List.getElem?_eq_getElem hq]

end Merrillfront.Law.RustTaxes
