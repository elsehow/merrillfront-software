module

public import Merrillfront.Law.Engine.Proof.Sales
public import Merrillfront.Law.Engine.Proof.Readers
public import Merrillfront.Law.Engine.Proof.Basis

/-! Net the remaining allowed losses against each category in filing order. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.StockSales

/-- The outstanding reduction beyond the available balances survives each
step. The proportional split rounds down, and the final balance consumes
exactly the remaining available reduction. -/
theorem reduceBalance_excess (cell left total : ℕ) (fits : cell ≤ total) :
    let next := reduceBalance cell left total
    next.2.1 - next.2.2 = left - total := by
  rcases Nat.eq_zero_or_pos total with zero | pos
  · simp [reduceBalance, share, zero]
  have cap := Nat.min_eq_left fits
  by_cases enough : total ≤ left
  · have all : share total cell total = cell := by
      rw [share, cap, Nat.mul_comm, Nat.mul_div_cancel _ pos]
    simp only [reduceBalance, Nat.min_eq_right enough, all]
    omega
  · have remaining : left ≤ total := by omega
    have lower : left + cell - total ≤ share left cell total := by
      rw [share, cap, Nat.le_div_iff_mul_le pos]
      by_cases over : total ≤ left + cell
      · have prod : 0 ≤ ((total : ℤ) - left) * ((total : ℤ) - cell) :=
          mul_nonneg (sub_nonneg.mpr (by exact_mod_cast remaining)) (sub_nonneg.mpr (by exact_mod_cast fits))
        exact_mod_cast (show (↑(left + cell - total : ℕ) : ℤ) * total ≤ (left : ℤ) * cell from by
          push_cast [Nat.cast_sub over]
          nlinarith only [prod])
      · have zero : left + cell - total = 0 := by omega
        simp [zero]
    simp only [reduceBalance, Nat.min_eq_left remaining]
    omega

end Merrillfront.Law.StockSales

namespace Merrillfront.Law.RustTaxes

def capitalGainAt (sale : taxes.returns.sales.Sources) : Source → ℕ
  | .us => sale.domestic_gain.val
  | .canada => sale.canadian_gain.val
  | .resourced => sale.treaty_gain.val

def beforeRestoringGains (members : List Usize)
    (rows : alloc.vec.Vec taxes.returns.sales.Sources) (basis : alloc.vec.Vec Weights) (q : ℕ) :
    Option (US.Category → Source → ℕ) :=
  basis.val[q]?.map fun old c s =>
    if c = .passive ∧ q ∈ members.map (·.val) then
      baskets old c s - ((rows.val[q]?.map fun row => capitalGainAt row s).getD 0)
    else baskets old c s

private theorem current_not_in_prefix {α : Type} {xs : List α} (distinct : xs.Nodup)
    (i : ℕ) (lt : i < xs.length) : xs[i] ∉ xs.take i := by
  intro mem
  obtain ⟨j, hj, eq⟩ := List.getElem_of_mem mem
  have jlt : j < i := by simpa [List.length_take, Nat.min_eq_left (Nat.le_of_lt lt)] using hj
  have : xs[j]'(by omega) = xs[i] := by simpa [List.getElem_take] using eq
  have same := (distinct.getElem_inj_iff).mp this
  omega

/-- Remove each member’s gross gains from the initial passive credit basis
and sum the Canadian-category and treaty-category gains for the filing group.
Each subtracted gain must already be in the member’s passive credit basis. -/
theorem remove_capital_basis_spec (members : alloc.vec.Vec Usize) (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (basis : alloc.vec.Vec Weights) (distinct : members.val.Nodup)
    (membersRead : ∀ p ∈ members.val, p.val < rows.length ∧ p.val < basis.length)
    (included : ∀ p ∈ members.val, ∀ b r, basis.val[p.val]? = some b → rows.val[p.val]? = some r →
      ∀ s, capitalGainAt r s ≤ baskets b .passive s)
    (canadaFits : (members.val.map fun p => (saleAt rows p).canadian_gain.val).sum ≤ U128.max)
    (treatyFits : (members.val.map fun p => (saleAt rows p).treaty_gain.val).sum ≤ U128.max) :
    taxes.returns.sales.allocate_loop1 members rows basis 0#u128 0#u128 0#usize ⦃ r =>
      r.1.length = basis.length ∧ r.2.1.val = (members.val.map fun p => (saleAt rows p).canadian_gain.val).sum ∧
      r.2.2.val = (members.val.map fun p => (saleAt rows p).treaty_gain.val).sum ∧
      ∀ q, r.1.val[q]?.map baskets = beforeRestoringGains members.val rows basis q ⦄ := by
  let C := fun p => (saleAt rows p).canadian_gain.val
  let T := fun p => (saleAt rows p).treaty_gain.val
  unfold taxes.returns.sales.allocate_loop1
  apply loop.spec_decr_nat (measure := fun (_, _, _, i) => members.length - i.val)
    (inv := fun (current, c, t, i) =>
      i.val ≤ members.length ∧ current.length = basis.length ∧
      c.val = ((members.val.take i.val).map C).sum ∧ t.val = ((members.val.take i.val).map T).sum ∧
      ∀ q, current.val[q]?.map baskets = beforeRestoringGains (members.val.take i.val) rows basis q)
  · rintro ⟨current, c, t, i⟩ ⟨le, len, hc, ht, modeled⟩
    simp only
    unfold taxes.returns.sales.allocate_loop1.body
    dsimp only
    split
    · have lt : i.val < members.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec members i lt as ⟨p, hp⟩
      have mem : p ∈ members.val := by rw [hp]; exact List.getElem_mem _
      obtain ⟨inRows, inBasis⟩ := membersRead p mem
      have inCurrent : p.val < current.length := len.symm ▸ inBasis
      have unused : p ∉ members.val.take i.val := by rw [hp]; exact current_not_in_prefix distinct i.val lt
      have unusedIndex : p.val ∉ (members.val.take i.val).map (·.val) := fun h => by
        obtain ⟨q, hq, eq⟩ := List.mem_map.mp h
        have same : q = p := UScalar.eq_of_val_eq eq
        exact unused (same ▸ hq)
      step as ⟨j, hj⟩
      step with alloc.vec.Vec.index_usize_spec rows p inRows as ⟨sale, hs⟩
      have readSale : rows.val[p.val]? = some sale := by rw [List.getElem?_eq_getElem inRows, ← hs]
      have asSale : saleAt rows p = sale := by simp [saleAt, readSale]
      step with alloc.vec.Vec.index_mut_usize_spec current p inCurrent as ⟨old, back, oldEq, backEq⟩
      subst backEq
      have readOld : current.val[p.val]? = some old := by rw [List.getElem?_eq_getElem inCurrent, ← oldEq]
      let initial := basis.val[p.val]'inBasis
      have readInitial : basis.val[p.val]? = some initial := List.getElem?_eq_getElem inBasis
      have sameAmounts : baskets old = baskets initial := by
        simpa only [beforeRestoringGains, unusedIndex, and_false, ↓reduceIte, readOld, readInitial,
          Option.map_some, Option.some.injEq] using modeled p.val
      have covered := included p mem initial sale readInitial readSale
      rw [← sameAmounts] at covered
      have toUS : sale.domestic_gain.val ≤ old.passive.us.val := covered .us
      have toCA : sale.canadian_gain.val ≤ old.passive.canada.val := covered .canada
      have toTreaty : sale.treaty_gain.val ≤ old.passive.resourced.val := covered .resourced
      step with U128.sub_spec toUS as ⟨u, hu⟩
      let first : Weights := {old with passive := {old.passive with us := u}}
      let v1 := current.set p first
      have v1_len : v1.length = current.length := length_vec_set _ _ _
      have v1_lt : p.val < v1.length := v1_len.symm ▸ inCurrent
      have v1_row : v1.val[p.val] = first := by
        have h := getElem?_vec_set current p first p.val inCurrent
        simp only [eq_self, ↓reduceIte] at h
        change v1.val[p.val]? = some first at h
        simpa only [List.getElem?_eq_getElem v1_lt, Option.some.injEq] using h
      step with alloc.vec.Vec.index_mut_usize_spec v1 p v1_lt as ⟨old1, back1, old1Eq, back1Eq⟩
      have old1_eq : old1 = first := old1Eq.trans v1_row
      clear old1Eq
      subst old1 back1
      step with U128.sub_spec toCA as ⟨a, ha⟩
      let second : Weights := {first with passive := {first.passive with canada := a}}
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
      step with U128.sub_spec toTreaty as ⟨b, hb⟩
      let third : Weights := {second with passive := {second.passive with resourced := b}}
      have cNext : ((members.val.take j.val).map C).sum = c.val + sale.canadian_gain.val := by
        rw [hj, returns_sum_take_succ _ _ _ lt, ← hp, ← hc]
        simp [C, asSale]
      have tNext : ((members.val.take j.val).map T).sum = t.val + sale.treaty_gain.val := by
        rw [hj, returns_sum_take_succ _ _ _ lt, ← hp, ← ht]
        simp [T, asSale]
      have cFit : c.val + sale.canadian_gain.val ≤ U128.max :=
        cNext ▸ (returns_sum_take_le members.val C j.val).trans canadaFits
      have tFit : t.val + sale.treaty_gain.val ≤ U128.max :=
        tNext ▸ (returns_sum_take_le members.val T j.val).trans treatyFits
      step with U128.add_spec cFit as ⟨c', hc'⟩
      step with U128.add_spec tFit as ⟨t', ht'⟩
      have v3_len : (v2.set p third).length = basis.length := by rw [length_vec_set, v2_len, v1_len, len]
      refine ⟨by omega, v3_len, hc'.trans cNext.symm, ht'.trans tNext.symm, ?_, by omega⟩
      intro q
      have added : members.val.take j.val = members.val.take i.val ++ [p] := by
        rw [hj, List.take_succ_eq_append_getElem lt, ← hp]
      change (v2.set p third).val[q]?.map baskets = beforeRestoringGains _ _ _ _
      by_cases thisRow : p.val = q
      · subst q
        rw [getElem?_vec_set _ _ _ _ v2_lt]
        have hit : p.val ∈ (members.val.take j.val).map (·.val) := by simp [added]
        simp only [eq_self, ↓reduceIte, beforeRestoringGains, readInitial, Option.map_some, Option.some.injEq,
          hit, readSale, Option.getD_some]
        rw [← sameAmounts]
        funext category source
        cases category <;> cases source <;>
          simp [third, second, first, baskets, perCategory, perSource, amounts, capitalGainAt, hu, ha, hb]
      · rw [getElem?_vec_set _ _ _ _ v2_lt]
        simp only [thisRow, ↓reduceIte]
        dsimp only [v2, v1]
        rw [getElem?_vec_set _ _ _ _ v1_lt]
        simp only [thisRow, ↓reduceIte]
        rw [getElem?_vec_set _ _ _ _ inCurrent]
        simp only [thisRow, ↓reduceIte]
        rw [modeled, added]
        simp [beforeRestoringGains, Ne.symm thisRow]
    · have done : i.val = members.length := by scalar_tac
      simpa [done, C, T] using And.intro len (And.intro hc (And.intro ht modeled))
  · simp [beforeRestoringGains]

private def listed (members : alloc.vec.Vec Usize) (p : ℕ) : Prop := p ∈ members.val.map (·.val)

/-- The local passive balance included in the foreign loss reduction. -/
def localBalance (members : alloc.vec.Vec Usize) (basis : alloc.vec.Vec Weights) (p : ℕ) : ℕ :=
  if p ∈ members.val.map (·.val) then (basis.val[p]?.map (·.passive.canada.val)).getD 0 else 0

private theorem listed_iff (members : alloc.vec.Vec Usize) (p : Usize) :
    listed members p.val ↔ p ∈ members.val := by
  unfold listed
  constructor
  · intro h
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp h
    have same : q = p := UScalar.eq_of_val_eq eq
    rwa [same] at hq
  · intro h
    exact List.mem_map_of_mem h

/-- What the same-category balances can absorb, starting from the next
person to be processed. -/
def localBalances (members : alloc.vec.Vec Usize) (basis : alloc.vec.Vec Weights) : List ℕ :=
  (List.range basis.length).map (localBalance members basis)

def otherForeignBalance (members : alloc.vec.Vec Usize) (basis : alloc.vec.Vec Weights) (p : ℕ) : ℕ :=
  if p ∈ members.val.map (·.val) then
    (basis.val[p]?.map fun r => r.passive.resourced.val + r.general.canada.val + r.general.resourced.val).getD 0
  else 0

def domesticBalance (members : alloc.vec.Vec Usize) (basis : alloc.vec.Vec Weights) (p : ℕ) : ℕ :=
  if p ∈ members.val.map (·.val) then
    (basis.val[p]?.map fun r => r.passive.us.val + r.general.us.val).getD 0
  else 0

private theorem sum_range_next (f : ℕ → ℕ) (n : ℕ) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  simp [List.range_succ]

private theorem sum_range_le (f : ℕ → ℕ) {a b : ℕ} (le : a ≤ b) :
    ((List.range a).map f).sum ≤ ((List.range b).map f).sum := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    by_cases same : a = b + 1
    · simp [same]
    · rw [sum_range_next]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)

/-- Read the three sets of balances in the order used to apply the
remaining foreign and domestic losses. -/
theorem reduction_totals_spec (members : alloc.vec.Vec Usize) (basis : alloc.vec.Vec Weights)
    (limitLocal : (localBalances members basis).sum ≤ big)
    (limitOther : ((List.range basis.length).map (otherForeignBalance members basis)).sum ≤ big)
    (limitDomestic : ((List.range basis.length).map (domesticBalance members basis)).sum ≤ big) :
    taxes.returns.sales.allocate_loop3 members basis 0#u128 0#u128 0#u128 0#usize ⦃ r =>
      r.1.val = (localBalances members basis).sum ∧
      r.2.1.val = ((List.range basis.length).map (otherForeignBalance members basis)).sum ∧
      r.2.2.val = ((List.range basis.length).map (domesticBalance members basis)).sum ⦄ := by
  let F := localBalance members basis
  let O := otherForeignBalance members basis
  let D := domesticBalance members basis
  have fitsBig : big ≤ U128.max := by simp [big, U128.max_eq]
  unfold taxes.returns.sales.allocate_loop3
  apply loop.spec_decr_nat (measure := fun (_, _, _, i) => basis.length - i.val)
    (inv := fun (f, o, d, i) => i.val ≤ basis.length ∧
      f.val = ((List.range i.val).map F).sum ∧ o.val = ((List.range i.val).map O).sum ∧
      d.val = ((List.range i.val).map D).sum)
  · rintro ⟨f, o, d, i⟩ ⟨le, hf, ho, hd⟩
    simp only
    unfold taxes.returns.sales.allocate_loop3.body
    dsimp only
    split
    · have lt : i.val < basis.length := by scalar_tac
      have fNext := sum_range_next F i.val
      have oNext := sum_range_next O i.val
      have dNext := sum_range_next D i.val
      step with contains_spec members i as ⟨inside, hInside⟩
      split
      · have here : i.val ∈ members.val.map (·.val) := (listed_iff members i).mpr
          (by simpa [hInside] using (show inside = true by assumption))
        step with alloc.vec.Vec.index_usize_spec basis i lt as ⟨r, hr⟩
        have index : basis.val[i.val]? = some r := by rw [List.getElem?_eq_getElem lt, hr]
        have fRow : F i.val = r.passive.canada.val := by simp [F, localBalance, here, index]
        have oRow : O i.val = r.passive.resourced.val + r.general.canada.val + r.general.resourced.val := by
          simp [O, otherForeignBalance, here, index]
        have dRow : D i.val = r.passive.us.val + r.general.us.val := by simp [D, domesticBalance, here, index]
        have fBound := ((sum_range_le F (show i.val + 1 ≤ basis.length by omega)).trans limitLocal).trans fitsBig
        have oBound := ((sum_range_le O (show i.val + 1 ≤ basis.length by omega)).trans limitOther).trans fitsBig
        have dBound := ((sum_range_le D (show i.val + 1 ≤ basis.length by omega)).trans limitDomestic).trans fitsBig
        rw [fNext, ← hf, fRow] at fBound
        rw [oNext, ← ho, oRow] at oBound
        rw [dNext, ← hd, dRow] at dBound
        step with U128.add_spec fBound as ⟨f', hF⟩
        step as ⟨o1, ho1⟩
        step as ⟨o2, ho2⟩
        step as ⟨o3, ho3⟩
        step as ⟨d1, hd1⟩
        step as ⟨d2, hd2⟩
        step as ⟨j, hj⟩
        refine ⟨by omega, ?_, ?_, ?_, by omega⟩
        · rw [hj, fNext, fRow, ← hf, hF]
        · rw [hj, oNext, oRow, ← ho, ho3, ho2, ho1]; omega
        · rw [hj, dNext, dRow, ← hd, hd2, hd1]; omega
      · have absent : ¬ i.val ∈ members.val.map (·.val) := fun h => by
          have present := (listed_iff members i).mp h
          have truth : inside = true := by simp [hInside, present]
          contradiction
        have fRow : F i.val = 0 := by simp [F, localBalance, absent]
        have oRow : O i.val = 0 := by simp [O, otherForeignBalance, absent]
        have dRow : D i.val = 0 := by simp [D, domesticBalance, absent]
        step as ⟨j, hj⟩
        refine ⟨by omega, ?_, ?_, ?_, by omega⟩
        · simp only [hj, fNext, fRow, Nat.add_zero, hf]
        · simp only [hj, oNext, oRow, Nat.add_zero, ho]
        · simp only [hj, dNext, dRow, Nat.add_zero, hd]
    · have complete : i.val = basis.length := by scalar_tac
      simpa [complete, F, O, D, localBalances] using And.intro hf (And.intro ho hd)
  · simp

private theorem localBalances_next (members : alloc.vec.Vec Usize) (basis : alloc.vec.Vec Weights)
    (i : ℕ) (lt : i < basis.length) :
    ((localBalances members basis).drop i).sum = localBalance members basis i +
      ((localBalances members basis).drop (i + 1)).sum := by
  conv_lhs => rw [List.drop_eq_getElem_cons (by simpa [localBalances] using lt)]
  simp [localBalances]

/-- Applying the ordinary foreign loss to its own passive category leaves
exactly the excess over the group's original ordinary passive balance.
The Rust loop visits people in index order and credits only group members. -/
theorem reduce_local_excess_spec (members : alloc.vec.Vec Usize) (basis : alloc.vec.Vec Weights)
    (total rest : U128) (summed : total.val = (localBalances members basis).sum) (bounded : total.val ≤ big) :
    taxes.returns.sales.allocate_loop4 members basis total rest 0#usize ⦃ r =>
      r.1.length = basis.length ∧ r.2.val = rest.val - total.val ⦄ := by
  unfold taxes.returns.sales.allocate_loop4
  let balances := localBalances members basis
  apply loop.spec_decr_nat (measure := fun (_, _, _, i) => basis.length - i.val)
    (inv := fun (current, total', rest', i) =>
      i.val ≤ basis.length ∧ current.length = basis.length ∧
      (∀ j, i.val ≤ j → current.val[j]? = basis.val[j]?) ∧
      total'.val = (balances.drop i.val).sum ∧ total'.val ≤ big ∧ rest'.val - total'.val = rest.val - total.val)
  · rintro ⟨current, remaining, left, i⟩ ⟨le, len, tail, pending, small, excess⟩
    simp only
    unfold taxes.returns.sales.allocate_loop4.body
    dsimp only
    split
    · have lt : i.val < current.length := by scalar_tac
      have original : i.val < basis.length := by omega
      have next := localBalances_next members basis i.val original
      change (balances.drop i.val).sum = localBalance members basis i.val + (balances.drop (i.val + 1)).sum at next
      step with contains_spec members i as ⟨inside, hInside⟩
      split
      · have here : listed members i.val := (listed_iff members i).mpr (by simpa [hInside] using (show inside = true by assumption))
        step with alloc.vec.Vec.index_mut_usize_spec current i lt as ⟨cellRef, hr, hback⟩
        obtain ⟨row, back⟩ := cellRef
        simp only at hr hback
        subst back
        have read : basis.val[i.val]? = some row := by
          rw [← tail i.val le_rfl, List.getElem?_eq_getElem lt, hr]
        have fromRow : localBalance members basis i.val = row.passive.canada.val := by
          simp only [listed] at here
          simp [localBalance, here, read]
        have part : row.passive.canada.val ≤ remaining.val := by omega
        have fits : min left.val remaining.val * row.passive.canada.val ≤ U128.max :=
          (Nat.mul_le_mul ((Nat.min_le_right _ _).trans small) (part.trans small)).trans (by simp [big, U128.max_eq])
        step with reduce_balance_spec row.passive.canada left remaining part fits as ⟨result, heq⟩
        obtain ⟨cell, left', remaining'⟩ := result
        simp only at heq
        have kept := StockSales.reduceBalance_excess row.passive.canada.val left.val remaining.val part
        rw [← heq] at kept
        simp only at kept
        have smaller : remaining'.val = remaining.val - row.passive.canada.val := by
          exact congrArg (·.2.2) heq
        step as ⟨j, hj⟩
        refine ⟨by omega, by rw [length_vec_set]; exact len, ?_, ?_, by omega, by omega, by omega⟩
        · intro q past
          have different : i.val ≠ q := by omega
          simpa only [getElem?_vec_set _ _ _ _ lt, different, ↓reduceIte] using tail q (by omega)
        · rw [hj]
          omega
      · have absent : ¬ listed members i.val := fun known => by
          have present := (listed_iff members i).mp known
          have truth : inside = true := by simp [hInside, present]
          contradiction
        have skipped : localBalance members basis i.val = 0 := by
          simp only [localBalance, show ¬ i.val ∈ members.val.map (·.val) from absent, ↓reduceIte]
        step as ⟨j, hj⟩
        refine ⟨by omega, len, fun q past => tail q (by omega), ?_, small, excess, by omega⟩
        rw [hj]
        omega
    · have complete : i.val = basis.length := by scalar_tac
      have exhausted : remaining.val = 0 := by simp [pending, complete, balances, localBalances]
      simp only [WP.spec_ok]
      exact ⟨len, by simpa [exhausted] using excess⟩
  · exact ⟨by simp, rfl, fun _ _ => rfl, by simpa using summed, bounded, rfl⟩

end Merrillfront.Law.RustTaxes
