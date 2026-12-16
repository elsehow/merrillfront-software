module

public import Merrillfront.Law.Engine.Proof.SalesAllocation
public import Merrillfront.Law.Engine.Proof.Tables

/-! Restore the admitted capital gains in filing-group order. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

def sourceAmounts (u c t : U128) : Source → U128
  | .us => u
  | .canada => c
  | .resourced => t

def passiveSum (basis : alloc.vec.Vec Weights) (s : Source) : ℕ := total basis.val fun b => baskets b .passive s

def remainingGain (rows : alloc.vec.Vec taxes.returns.sales.Sources) (members : alloc.vec.Vec Usize)
    (i : ℕ) (s : Source) : ℕ := total (members.val.drop i) fun p => capitalGainAt (saleAt rows p) s

private theorem restGain_next (rows : alloc.vec.Vec taxes.returns.sales.Sources) (members : alloc.vec.Vec Usize)
    (i : Usize) (p : Usize) (lt : i.val < members.length) (hp : p = members.val[i.val]) (s : Source) :
    remainingGain rows members i.val s = capitalGainAt (saleAt rows p) s + remainingGain rows members (i.val + 1) s := by
  unfold remainingGain
  conv_lhs => rw [List.drop_eq_getElem_cons lt, ← hp]
  rfl

private theorem mapped_set_sum {α : Type} (xs : List α) (i : ℕ) (new : α) (f : α → ℕ) (lt : i < xs.length) :
    ((xs.set i new).map f).sum + f xs[i] = (xs.map f).sum + f new := by
  induction xs generalizing i with
  | nil => simp at lt
  | cons h t ih =>
    cases i with
    | zero => simp [Nat.add_comm, Nat.add_left_comm]
    | succ i =>
      have e := ih i (by simpa using lt)
      simp only [List.set, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      omega

private theorem sumBasis_set (basis : alloc.vec.Vec Weights) (p : Usize) (r : Weights)
    (lt : p.val < basis.length) (s : Source) :
    passiveSum (basis.set p r) s + baskets basis.val[p.val] .passive s = passiveSum basis s + baskets r .passive s := by
  simpa only [passiveSum, total, alloc.vec.Vec.set_val_eq] using
    mapped_set_sum basis.val p.val r (fun b => baskets b .passive s) lt

private theorem share_remainder_le {left part whole : ℕ} (allowed : left ≤ whole) (included : part ≤ whole) :
    left - share left part whole ≤ whole - part := by
  have excess := StockSales.reduceBalance_excess part left whole included
  simpa [StockSales.reduceBalance, Nat.min_eq_left allowed, Nat.sub_eq_zero_iff_le, allowed] using excess

private theorem gain_share_fits {left part whole : U128} (allowed : left.val ≤ whole.val) (cap : whole.val ≤ big) :
    left.val * min part.val whole.val ≤ U128.max :=
  (Nat.mul_le_mul (allowed.trans cap) ((Nat.min_le_right _ _).trans cap)).trans (by simp [big, U128.max_eq])

abbrev BasisRow := US.Category → Source → ℕ

def restoreMember (rows : alloc.vec.Vec taxes.returns.sales.Sources) (members : alloc.vec.Vec Usize)
    (state : List BasisRow × (Source → ℕ)) (i : ℕ) : List BasisRow × (Source → ℕ) :=
  let p := members.val[i]?.getD 0#usize
  let gain := fun s => capitalGainAt (saleAt rows p) s
  let admit := fun s => share (state.2 s) (gain s) (remainingGain rows members i s)
  let row := state.1[p.val]?.getD (fun _ _ => 0)
  (state.1.set p.val (fun c s => row c s + if c = .passive then admit s else 0), fun s => state.2 s - admit s)

/-- The expected basis after distributing the admitted gains in the
return's member order. The remaining admitted gain is carried through each
row so the final member receives the residual cent. -/
def restoredPrefix (rows : alloc.vec.Vec taxes.returns.sales.Sources) (members : alloc.vec.Vec Usize)
    (basis : List BasisRow) (left : Source → ℕ) (i : ℕ) : List BasisRow × (Source → ℕ) :=
  (List.range i).foldl (restoreMember rows members) (basis, left)

/-- Restore the admitted gains across the group. Every admitted cent is
assigned once, including the final cent after proportional rounding. -/
theorem restore_capital_basis_spec (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (basis : alloc.vec.Vec Weights) (gu gc gt lu lc lt : U128)
    (memberFits : ∀ p ∈ members.val, p.val < rows.length ∧ p.val < basis.length)
    (gross : ∀ s, (sourceAmounts gu gc gt s).val = remainingGain rows members 0 s)
    (used : ∀ s, (sourceAmounts lu lc lt s).val ≤ (sourceAmounts gu gc gt s).val)
    (small : ∀ s, (sourceAmounts gu gc gt s).val ≤ big)
    (sumFits : ∀ s, passiveSum basis s + (sourceAmounts lu lc lt s).val ≤ U128.max) :
    taxes.returns.sales.allocate_loop2 members rows basis gu gc gt lu lc lt 0#usize ⦃ r =>
      r.length = basis.length ∧
      (∀ s, passiveSum r s = passiveSum basis s + (sourceAmounts lu lc lt s).val) ∧
      r.val.map baskets = (restoredPrefix rows members (basis.val.map baskets)
        (fun s => (sourceAmounts lu lc lt s).val) members.length).1 ⦄ := by
  unfold taxes.returns.sales.allocate_loop2
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, _, i) => members.length - i.val)
    (inv := fun (current, u, c, t, a, b, d, i) =>
      i.val ≤ members.length ∧ current.length = basis.length ∧
      (∀ s, (sourceAmounts u c t s).val = remainingGain rows members i.val s) ∧
      (∀ s, (sourceAmounts a b d s).val ≤ (sourceAmounts u c t s).val) ∧
      (∀ s, (sourceAmounts u c t s).val ≤ big) ∧
      (∀ s, passiveSum current s + (sourceAmounts a b d s).val = passiveSum basis s + (sourceAmounts lu lc lt s).val) ∧
      (current.val.map baskets, fun s => (sourceAmounts a b d s).val) = restoredPrefix rows members (basis.val.map baskets)
        (fun s => (sourceAmounts lu lc lt s).val) i.val)
  · rintro ⟨current, u, c, t, a, b, d, i⟩ ⟨le, len, remain, admitted, cap, balance, modeled⟩
    simp only
    unfold taxes.returns.sales.allocate_loop2.body
    dsimp only
    split
    · have idx : i.val < members.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec members i idx as ⟨p, hp⟩
      step as ⟨j, hj⟩
      obtain ⟨rOk, bOk⟩ := memberFits p (by rw [hp]; exact List.getElem_mem _)
      have bCurrent : p.val < current.length := len.symm ▸ bOk
      step with alloc.vec.Vec.index_usize_spec rows p rOk as ⟨row, hr⟩
      have rowEq : saleAt rows p = row := by simp [saleAt, List.getElem?_eq_getElem rOk, ← hr]
      have next (s : Source) := restGain_next rows members i p idx hp s
      simp only [rowEq] at next
      have gU : u.val = row.domestic_gain.val + remainingGain rows members j.val .us := by
        rw [hj]; exact (remain .us).trans (next .us)
      have gC : c.val = row.canadian_gain.val + remainingGain rows members j.val .canada := by
        rw [hj]; exact (remain .canada).trans (next .canada)
      have gT : t.val = row.treaty_gain.val + remainingGain rows members j.val .resourced := by
        rw [hj]; exact (remain .resourced).trans (next .resourced)
      have aU : a.val ≤ u.val := admitted .us
      have aC : b.val ≤ c.val := admitted .canada
      have aT : d.val ≤ t.val := admitted .resourced
      step with share_spec a row.domestic_gain u (gain_share_fits aU (cap .us)) as ⟨usedU, hU⟩
      have uOut : usedU.val ≤ a.val := hU ▸ share_le _ _ _
      step with alloc.vec.Vec.index_mut_usize_spec current p bCurrent as ⟨old, back, oldEq, backEq⟩
      subst backEq
      have oldMem : old ∈ current.val := by rw [oldEq]; exact List.getElem_mem _
      have oldUnit (s : Source) : baskets old .passive s ≤ passiveSum current s := total_le_of_mem (fun v => baskets v .passive s) oldMem
      have fitU : old.passive.us.val + usedU.val ≤ U128.max := by
        have sum := (balance .us).symm ▸ sumFits .us
        have oldBound : old.passive.us.val ≤ passiveSum current .us := oldUnit .us
        change passiveSum current .us + a.val ≤ U128.max at sum
        omega
      step with U128.add_spec fitU as ⟨newU, hnewU⟩
      step with U128.sub_spec uOut as ⟨leftU, hleftU⟩
      step with U128.sub_spec (show row.domestic_gain.val ≤ u.val by omega) as ⟨totalU, htotalU⟩
      step with share_spec b row.canadian_gain c (gain_share_fits aC (cap .canada)) as ⟨usedC, hC⟩
      step with share_spec d row.treaty_gain t (gain_share_fits aT (cap .resourced)) as ⟨usedT, hT⟩
      have cOut : usedC.val ≤ b.val := hC ▸ share_le _ _ _
      have tOut : usedT.val ≤ d.val := hT ▸ share_le _ _ _
      let first : Weights := {old with passive := {old.passive with us := newU}}
      let v1 := current.set p first
      have v1_len : v1.length = current.length := length_vec_set _ _ _
      have v1_lt : p.val < v1.length := v1_len.symm ▸ bCurrent
      have v1_row : v1.val[p.val] = first := by
        have h := getElem?_vec_set current p first p.val bCurrent
        simp only [eq_self, ↓reduceIte] at h
        change v1.val[p.val]? = some first at h
        simpa only [List.getElem?_eq_getElem v1_lt, Option.some.injEq] using h
      step with alloc.vec.Vec.index_mut_usize_spec v1 p v1_lt as ⟨old1, back1, old1Eq, back1Eq⟩
      have old1_eq : old1 = first := old1Eq.trans v1_row
      clear old1Eq
      subst old1 back1
      have fitC : old.passive.canada.val + usedC.val ≤ U128.max := by
        have sum := (balance .canada).symm ▸ sumFits .canada
        have oldBound : old.passive.canada.val ≤ passiveSum current .canada := oldUnit .canada
        change passiveSum current .canada + b.val ≤ U128.max at sum
        omega
      step with U128.add_spec fitC as ⟨newC, hnewC⟩
      let second : Weights := {first with passive := {first.passive with canada := newC}}
      let v2 := v1.set p second
      have v2_len : v2.length = v1.length := length_vec_set _ _ _
      have v2_lt : p.val < v2.length := v2_len.symm ▸ v1_lt
      have v2_row : v2.val[p.val] = second := by
        have h := getElem?_vec_set v1 p second p.val v1_lt
        simp only [eq_self, ↓reduceIte] at h
        change v2.val[p.val]? = some second at h
        simpa only [List.getElem?_eq_getElem v2_lt, Option.some.injEq] using h
      step with alloc.vec.Vec.index_mut_usize_spec v2 p v2_lt as ⟨old2, back2, old2Eq, back2Eq⟩
      have old2_eq : old2 = second := old2Eq.trans v2_row
      clear old2Eq
      subst old2 back2
      have fitT : old.passive.resourced.val + usedT.val ≤ U128.max := by
        have sum := (balance .resourced).symm ▸ sumFits .resourced
        have oldBound : old.passive.resourced.val ≤ passiveSum current .resourced := oldUnit .resourced
        change passiveSum current .resourced + d.val ≤ U128.max at sum
        omega
      step with U128.add_spec fitT as ⟨newT, hnewT⟩
      step with U128.sub_spec cOut as ⟨leftC, hleftC⟩
      step with U128.sub_spec tOut as ⟨leftT, hleftT⟩
      step with U128.sub_spec (show row.canadian_gain.val ≤ c.val by omega) as ⟨totalC, htotalC⟩
      step with U128.sub_spec (show row.treaty_gain.val ≤ t.val by omega) as ⟨totalT, htotalT⟩
      let third : Weights := {second with passive := {second.passive with resourced := newT}}
      have v3_len : (v2.set p third).length = basis.length := by rw [length_vec_set, v2_len, v1_len, len]
      refine ⟨by omega, v3_len, ?_, ?_, ?_, ?_, ?_, by omega⟩
      · intro s
        cases s <;> simp only [sourceAmounts] <;> omega
      · have uAfter := share_remainder_le aU (show row.domestic_gain.val ≤ u.val by omega)
        have cAfter := share_remainder_le aC (show row.canadian_gain.val ≤ c.val by omega)
        have tAfter := share_remainder_le aT (show row.treaty_gain.val ≤ t.val by omega)
        intro s
        cases s <;> simp only [sourceAmounts] <;> omega
      · have uCap : u.val ≤ big := cap .us
        have cCap : c.val ≤ big := cap .canada
        have tCap : t.val ≤ big := cap .resourced
        intro s
        cases s <;> simp only [sourceAmounts] <;> omega
      · intro s
        change passiveSum (v2.set p third) s + (sourceAmounts leftU leftC leftT s).val = _
        have one := sumBasis_set current p first bCurrent s
        have two := sumBasis_set v1 p second v1_lt s
        have three := sumBasis_set v2 p third v2_lt s
        rw [← oldEq] at one
        rw [v1_row] at two
        rw [v2_row] at three
        change passiveSum v1 s + baskets old .passive s = passiveSum current s + baskets first .passive s at one
        change passiveSum v2 s + baskets first .passive s = passiveSum v1 s + baskets second .passive s at two
        change passiveSum (v2.set p third) s + baskets second .passive s = passiveSum v2 s + baskets third .passive s at three
        have original := balance s
        cases s <;>
          simp only [sourceAmounts, first, second, third, baskets, perCategory, perSource, amounts] at one two three original ⊢ <;>
          omega
      · have state : restoredPrefix rows members (basis.val.map baskets) (fun s => (sourceAmounts lu lc lt s).val) j.val =
          restoreMember rows members (current.val.map baskets, fun s => (sourceAmounts a b d s).val) i.val := by
          rw [hj, restoredPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [← restoredPrefix, ← modeled]
        rw [state]
        have readP : members.val[i.val]? = some p := by rw [List.getElem?_eq_getElem idx, ← hp]
        have readOld : (current.val.map baskets)[p.val]? = some (baskets old) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem bCurrent, ← oldEq]; rfl
        have setEq : (v2.set p third).val = current.val.set p.val third := by
          simp [v2, v1, alloc.vec.Vec.set_val_eq, List.set_set]
        simp only [restoreMember, readP, Option.getD_some, readOld, rowEq]
        have remU : remainingGain rows members i.val .us = u.val := (remain .us).symm
        have remC : remainingGain rows members i.val .canada = c.val := (remain .canada).symm
        have remT : remainingGain rows members i.val .resourced = t.val := (remain .resourced).symm
        apply Prod.ext
        · change (v2.set p third).val.map baskets = _
          simp only [setEq, List.map_set]
          congr 1
          funext k s
          cases k <;> cases s <;>
            simp [sourceAmounts, third, second, first, baskets, perCategory, perSource, amounts, capitalGainAt,
              hnewU, hnewC, hnewT, hU, hC, hT, remU, remC, remT]
        · funext s
          cases s <;> simp [sourceAmounts, capitalGainAt, remU, remC, remT, ← hU, ← hC, ← hT, hleftU, hleftC, hleftT]
    · have done : i.val = members.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨len, ?_, ?_⟩
      · intro s
        have capLeft := admitted s
        rw [remain, done] at capLeft
        simp [remainingGain, total] at capLeft
        simpa [capLeft] using balance s
      · rw [← done]
        exact congrArg Prod.fst modeled
  · exact ⟨by simp, rfl, gross, used, small, (fun _ => rfl), rfl⟩

end Merrillfront.Law.RustTaxes
