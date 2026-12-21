module

public import Merrillfront.Core.Books.Proof.Owners

/-!
# Rounding marks and assigning commissions

A price in fractional cents goes to the nearer cent, and a tie goes to
the even cent. A symbol's commission is split once, in source order,
using the same cumulative shares rule as a distribution to owners.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Rounding

private theorem inc (q : U128) (fits : q.val < U128.max) :
    ∃ z, q.checked_add 1#u128 = some z ∧ z.val = q.val + 1 := by
  have h := U128.checked_add_bv_spec q 1#u128
  cases eq : q.checked_add 1#u128 with
  | none => rw [eq] at h; simp at h; omega
  | some z => rw [eq] at h; exact ⟨z, rfl, by simpa using h.2.1⟩

theorem nearest_spec (n d : U128) (pos : 0 < d.val) :
    books.rounding.nearest n d ⦃ r => ∃ v, r = some v ∧ v.val = nearest n.val d.val ⦄ := by
  unfold books.rounding.nearest
  split
  · scalar_tac
  step with U128.div_spec n pos.ne' as ⟨q, hq⟩
  step with U128.rem_spec n pos.ne' as ⟨r, hr⟩
  have small : r.val < d.val := hr ▸ Nat.mod_lt _ pos
  step with U128.sub_spec small.le as ⟨gap, hg, _⟩
  have room (positive : 0 < r.val) : q.val < U128.max := by
    have := Nat.mod_add_div n.val d.val
    have := Nat.mul_le_mul_right (n.val / d.val) pos
    have : n.val ≤ U128.max := by scalar_tac
    omega
  simp only [nearest, ←hq, ←hr]
  split
  · have g : gap.val < r.val := by scalar_tac
    obtain ⟨z, hz, eq⟩ := inc q (room (by omega))
    simp [hz, eq, show 2 * r.val > d.val by omega]
  · have g : r.val ≤ gap.val := by scalar_tac
    split
    · have eq : r.val = gap.val := by subst gap; rfl
      step with U128.rem_spec q (y := 2#u128) (by scalar_tac) as ⟨odd, parity⟩
      change odd.val = q.val % 2 at parity
      split
      · obtain ⟨z, hz, next⟩ := inc q (room (by omega))
        have : odd.val = 1 := by subst odd; rfl
        simp [hz, next, show 2 * r.val = d.val by omega, ←parity, this]
      · have : odd.val ≠ 1 := fun h => (by assumption : odd ≠ 1#u128) (UScalar.eq_of_val_eq h)
        simp [show 2 * r.val = d.val by omega, ←parity, this]
    · have : r.val ≠ gap.val := by scalar_tac
      simp [show ¬2 * r.val > d.val by omega, show 2 * r.val ≠ d.val by omega]

private theorem plus {x y z : U128} (h : x.checked_add y = some z) :
    z.val = x.val + y.val := by
  have spec := U128.checked_add_bv_spec x y
  rw [h] at spec
  exact spec.2.1

private theorem times {x y z : U128} (h : x.checked_mul y = some z) :
    z.val = x.val * y.val := by
  have spec := U128.checked_mul_bv_spec x y
  rw [h] at spec
  exact spec.2.1

private theorem sum_spec (weights : Slice U128) :
    books.rounding.sum weights ⦃ r => ∀ total, r = some total →
      total.val = (weights.val.map (·.val)).sum ⦄ := by
  unfold books.rounding.sum books.rounding.sum_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => weights.val.length - i.val)
    (inv := fun (subtotal, i) => i.val ≤ weights.val.length ∧
      subtotal.val = ((weights.val.take i.val).map (·.val)).sum)
  · rintro ⟨subtotal, i⟩ ⟨le, acc⟩
    simp only
    simp only [books.rounding.sum_loop.body]
    split
    · have lt : i.val < weights.val.length := by scalar_tac
      step with Slice.index_usize_spec weights i lt as ⟨w, hw⟩
      simp only [lift, bind_ok]
      split
      · simp
      · rename_i next h
        step as ⟨j, hj⟩
        refine ⟨by omega, ?_, by omega⟩
        simp only [hj, List.take_succ_eq_append_getElem lt, plus h, hw, acc, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    · have : i.val = weights.val.length := by scalar_tac
      simp [this] at acc
      simp [acc]
  · simp

private theorem allocate_spec (amount : U64) (weights : Slice U128) (total : U128)
    (pos : 0 < total.val) (ht : total.val = (weights.val.map (·.val)).sum) :
    books.rounding.allocate amount weights total ⦃ r => ∀ parts, r = some parts →
      parts.val.map (·.val) = Shares.divide amount.val total.val 0 (weights.val.map (·.val)) ⦄ := by
  let ws := weights.val.map (·.val)
  unfold books.rounding.allocate books.rounding.allocate_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, j) => weights.val.length - j.val)
    (inv := fun (parts, before, paid, j) =>
      j.val ≤ weights.val.length ∧ parts.val.length = j.val ∧
      before.val + (ws.drop j.val).sum = total.val ∧
      paid.val = amount.val * before.val / total.val ∧
      parts.val.map (·.val) ++ Shares.divide amount.val total.val before.val (ws.drop j.val) =
        Shares.divide amount.val total.val 0 ws)
  · rintro ⟨parts, before, paid, j⟩ ⟨le, len, mass, prior, agree⟩
    simp only
    simp only [books.rounding.allocate_loop.body]
    split
    · have lt : j.val < weights.val.length := by scalar_tac
      step with Slice.index_usize_spec weights j lt as ⟨w, hw⟩
      have tail : ws.drop j.val = w.val :: ws.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa [ws] using lt)]
        simp [ws, hw]
      rw [tail, List.sum_cons] at mass
      rw [tail, Shares.divide] at agree
      simp only [lift, bind_ok]
      split
      · simp
      · rename_i upto added
        have accumulated := plus added
        have ha := UScalar.cast_inBounds_spec .U128 amount (by scalar_tac)
        rw [lift, WP.spec_ok] at ha
        split
        · simp
        · rename_i product mul
          have hp : product.val = amount.val * upto.val := by rw [times mul, ha]
          step with U128.div_spec product pos.ne' as ⟨q, hq⟩
          have small : q.val ≤ amount.val := by
            rw [hq, hp]
            apply Nat.div_le_of_le_mul
            rw [Nat.mul_comm total.val]
            exact Nat.mul_le_mul_left _ (by omega)
          have hc := UScalar.cast_inBounds_spec .U64 q (by scalar_tac)
          rw [lift, WP.spec_ok] at hc
          let cumulative : U64 := UScalar.cast .U64 q
          have mono : paid.val ≤ cumulative.val := by
            rw [prior, hc, hq, hp]
            exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
          step with U64.sub_spec mono as ⟨delta, hd, _⟩
          have room : parts.val.length < Usize.max := by scalar_tac
          step with alloc.vec.Vec.push_spec parts delta room as ⟨next, hn⟩
          step as ⟨k, hk⟩
          refine ⟨by omega, by simp [hn, len, hk], by rw [hk]; omega, ?_, ?_, by omega⟩
          · rw [hc, hq, hp]
          · rw [hn, hk, List.map_append, List.append_assoc]
            simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
              hd, hc, hq, hp, accumulated, prior] using agree
    · have he : j.val = weights.val.length := by scalar_tac
      simp [ws, he, Shares.divide] at agree
      simp [agree]
  · simp [ws, ht]

/-- If the intermediate weights or products overflow, Rust may return
no allocation. Every allocation it returns follows the specified division
and assigns exactly the original commission. -/
theorem split_spec (amount : U64) (weights : Slice U128) :
    books.rounding.split amount weights ⦃ r => ∀ parts, r = some parts →
      let ws := weights.val.map (·.val)
      let cents := parts.val.map (·.val)
      cents = Shares.divide amount.val ws.sum 0 ws ∧ cents.sum = amount.val ⦄ := by
  unfold books.rounding.split
  apply WP.spec_bind (sum_spec weights)
  intro total spec
  cases total with
  | none => simp
  | some t =>
    have ht := spec t rfl
    simp only
    split
    · simp
    · have pos : 0 < t.val := by scalar_tac
      apply WP.spec_mono (allocate_spec amount weights t pos ht)
      intro result h parts eq
      have distributed := h parts eq
      rw [ht] at distributed pos
      simp only [distributed, Shares.sum_divide, Nat.zero_add, Nat.mul_zero, Nat.zero_div,
        Nat.sub_zero, Nat.mul_div_cancel _ pos, and_self]

private theorem power10_spec (exponent : U32) :
    books.rounding.power10 exponent ⦃ r => ∀ p, r = some p → p.val = 10 ^ exponent.val ⦄ := by
  unfold books.rounding.power10 books.rounding.power10_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => exponent.val - i.val)
    (inv := fun (power, i) => i.val ≤ exponent.val ∧ power.val = 10 ^ i.val)
  · rintro ⟨power, i⟩ ⟨le, hp⟩
    simp only
    simp only [books.rounding.power10_loop.body]
    split
    · have lt : i.val < exponent.val := by scalar_tac
      simp only [lift, bind_ok]
      split
      · simp
      · rename_i next h
        step as ⟨j, hj⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [times h, hp, hj]
        exact (pow_succ 10 i.val).symm
    · have : i.val = exponent.val := by scalar_tac
      simp [hp, this]
  · simp

/-- An exact conversion preserves the represented quantity. A rounded
conversion uses the nearest unit, breaking a half-unit tie to even. -/
def Scaled (m scale places : ℕ) (strict : Bool) (out : ℕ) : Prop :=
  if scale ≤ places then out = m * 10 ^ (places - scale)
  else if strict then out * 10 ^ (scale - places) = m
  else out = nearest m (10 ^ (scale - places))

theorem units_spec (m : U128) (scale places : U32) (strict : Bool) :
    books.rounding.units m scale places strict ⦃ r => ∀ u, r = some u →
      Scaled m.val scale.val places.val strict u.val ⦄ := by
  unfold books.rounding.units
  split
  · have le : scale.val ≤ places.val := by scalar_tac
    step with U32.sub_spec le as ⟨n, hn, _⟩
    apply WP.spec_bind (power10_spec n)
    rintro (_|factor) h
    · simp
    · simp only [WP.spec_ok]
      intro out eq
      simp only [Scaled, le, ↓reduceIte, times eq, h factor rfl, hn]
  · have lt : places.val < scale.val := by scalar_tac
    step with U32.sub_spec lt.le as ⟨n, hn, _⟩
    apply WP.spec_bind (power10_spec n)
    rintro (_|divisor) h
    · simp
    · have hd := h divisor rfl
      have pos : 0 < divisor.val := by rw [hd]; exact pow_pos (by decide) _
      simp only [Scaled, Nat.not_le.mpr lt, ↓reduceIte, ←hn, ←hd]
      cases strict
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_mono (nearest_spec m divisor pos)
        rintro _ ⟨v, rfl, value⟩
        simpa using value
      · simp only [↓reduceIte]
        step with U128.rem_spec m pos.ne' as ⟨r, hr⟩
        split
        · have hz : r.val = 0 := by subst r; rfl
          step with U128.div_spec m pos.ne' as ⟨q, hq⟩
          simp [hq, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hr.symm.trans hz))]
        · simp

/-- **The part of an order** (`part_cents`): `take` after `before`, both numerators over `d`, is
paid the order's value through it rounded to the nearest once, less its value before it rounded the
same way; nothing only when the value through it does not fit. So the parts of an order taken in
turn add up to its value rounded once. -/
theorem part_cents_spec (before take d : U128) (pos : 0 < d.val) :
    books.rounding.part_cents before take d ⦃ r =>
      r.map (·.val) = if before.val + take.val ≤ U128.max then
        some (nearest (before.val + take.val) d.val - nearest before.val d.val) else none ⦄ := by
  unfold books.rounding.part_cents
  simp only [lift, bind_ok]
  have added := U128.checked_add_bv_spec before take
  cases h : before.checked_add take with
  | none =>
    rw [h] at added
    simp only [WP.spec_ok]
    simp at added
    simp [show ¬ before.val + take.val ≤ U128.max by omega]
  | some t =>
    have ht := plus h
    simp only
    apply WP.spec_bind (nearest_spec t d pos)
    rintro _ ⟨all, rfl, hall⟩
    simp only
    apply WP.spec_bind (nearest_spec before d pos)
    rintro _ ⟨earlier, rfl, hearlier⟩
    simp only [WP.spec_ok]
    have le : earlier.val ≤ all.val := by
      rw [hearlier, hall, ht]; exact nearest_mono pos (Nat.le_add_right _ _)
    have sub := U128.checked_sub_bv_spec all earlier
    have fits : before.val + take.val ≤ U128.max := by rw [← ht]; scalar_tac
    cases e : all.checked_sub earlier with
    | none => rw [e] at sub; simp at sub; omega
    | some c =>
      rw [e] at sub
      simp only [Option.map_some, fits, ↓reduceIte, Option.some.injEq]
      rw [← ht, ← hall, ← hearlier]
      omega

end Merrillfront.Rounding
