module

public import Merrillfront.Law.Currency
public import Merrillfront.Law.Extracted.Taxes

/-! # The translated Rust currency calculations meet the specification -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-- The annual assembler can translate amounts wider than `u64` when the
whole product and the rounding term fit. -/
theorem convert_positive_spec {C : Type} {c d : C} (m : Money c) (q : Quote c d)
    (a : U128) (n b : U32) (amount : a.val = m.cents) (num : n.val = q.num) (den : b.val = q.den)
    (fits : 2 * a.val * n.val + b.val ≤ U128.max) :
    taxes.currency.convert_positive a n b ⦃ r => r.val = (q.convert m).cents ⦄ := by
  have hn := q.num_pos
  have hd := q.den_pos
  unfold taxes.currency.convert_positive
  step with UScalar.cast_inBounds_spec .U128 b (by scalar_tac) as ⟨b', hb⟩
  have twiceFits : 2 * a.val ≤ U128.max :=
    (Nat.le_mul_of_pos_right _ (show 0 < n.val by omega)).trans (by omega)
  step as ⟨twice, ht⟩
  step with UScalar.cast_inBounds_spec .U128 n (by scalar_tac) as ⟨n', hn'⟩
  have prodFits : twice.val * n'.val ≤ U128.max := by rw [ht, hn']; scalar_tac
  step as ⟨prod, hp⟩
  have sumFits : prod.val + b'.val ≤ U128.max := by rw [hp, ht, hn', hb]; simpa using fits
  step as ⟨sum, hs⟩
  step as ⟨divisor, hv⟩
  step as ⟨result, hr⟩
  simp [hr, hs, hv, hp, ht, hn', hb, num, den, amount, Quote.convert]

theorem convert_wide_spec {C : Type} {c d : C} (m : Money c) (q : Quote c d)
    (a : U128) (n b : U32) (amount : a.val = m.cents) (num : n.val = q.num) (den : b.val = q.den)
    (fits : 2 * a.val * n.val + b.val ≤ U128.max) :
    taxes.currency.convert_wide a n b ⦃ r => r.map (·.val) = some (q.convert m).cents ⦄ := by
  have hn := q.num_pos
  have hd := q.den_pos
  unfold taxes.currency.convert_wide
  split
  · scalar_tac
  split
  · scalar_tac
  step with convert_positive_spec m q a n b amount num den fits as ⟨r, hr⟩
  simp [hr]

/-- At every representable positive quote the result is the converted
amount, including on a half-cent boundary. No bound on a `u64` amount beyond
its Rust type is needed. -/
theorem convert_spec {C : Type} {c d : C} (m : Money c) (q : Quote c d)
    (a : U64) (n b : U32) (amount : a.val = m.cents) (num : n.val = q.num) (den : b.val = q.den) :
    taxes.currency.convert a n b ⦃ r => r.map (·.val) = some (q.convert m).cents ⦄ := by
  unfold taxes.currency.convert
  step with UScalar.cast_inBounds_spec .U128 a (by scalar_tac) as ⟨wide, wide_eq⟩
  have bound : 2 * wide.val * n.val + b.val ≤ 2 * U64.max * U32.max + U32.max :=
    Nat.add_le_add (Nat.mul_le_mul (by scalar_tac) (by scalar_tac)) (by scalar_tac)
  exact convert_wide_spec m q wide n b (wide_eq.trans amount) num den
    (bound.trans (by simp [U64.max_eq, U32.max_eq, U128.max_eq]))

/-- Whole cents delivered by the Rust exchange at a positive quote.
`Quote.proceeds_round_trip` therefore applies to reciprocal sales. -/
theorem proceeds_spec {C : Type} {c d : C} (m : Money c) (q : Quote c d)
    (a : U64) (n b : U32) (amount : a.val = m.cents) (num : n.val = q.num) (den : b.val = q.den) :
    taxes.currency.proceeds a n b ⦃ r => r.map (·.val) = some (q.proceeds m).cents ⦄ := by
  have hn := q.num_pos
  have hd := q.den_pos
  unfold taxes.currency.proceeds
  split
  · scalar_tac
  split
  · scalar_tac
  step with UScalar.cast_inBounds_spec .U128 a (by scalar_tac) as ⟨a', ha⟩
  step with UScalar.cast_inBounds_spec .U128 n (by scalar_tac) as ⟨n', hn'⟩
  have bound : a'.val * n'.val ≤ U64.max * U32.max :=
    Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  step as ⟨prod, hp⟩
  step with UScalar.cast_inBounds_spec .U128 b (by scalar_tac) as ⟨b', hb⟩
  step as ⟨result, hr⟩
  simp [hr, hp, hn', hb, ha, num, den, amount, Quote.proceeds]

theorem proceeds_invalid (a : U64) (n b : U32) (bad : n.val = 0 ∨ b.val = 0) :
    taxes.currency.proceeds a n b ⦃ r => r = none ⦄ := by
  unfold taxes.currency.proceeds
  split
  · simp
  split
  · simp
  · scalar_tac

theorem convert_wide_invalid (a : U128) (n b : U32) (bad : n.val = 0 ∨ b.val = 0) :
    taxes.currency.convert_wide a n b ⦃ r => r = none ⦄ := by
  unfold taxes.currency.convert_wide
  split
  · simp
  split
  · simp
  · scalar_tac

theorem convert_invalid (a : U64) (n b : U32) (bad : n.val = 0 ∨ b.val = 0) :
    taxes.currency.convert a n b ⦃ r => r = none ⦄ := by
  unfold taxes.currency.convert
  step with UScalar.cast_inBounds_spec .U128 a (by scalar_tac) as ⟨wide, _⟩
  exact convert_wide_invalid wide n b bad

/-- Recognition per US transaction, including all representable losses. -/
theorem us_recognized_spec (p : Purpose) (g : I128) :
    taxes.currency.us_recognized (p == .personal) g ⦃ r => r.val = US.recognized p g.val ⦄ := by
  cases p <;> simp [taxes.currency.us_recognized, US.recognized, US.personalExclusion]
  split
  · rename_i h; simp [Int.not_lt.mpr h]
  · rename_i h; simp [Int.lt_of_not_ge h]

/-- Canada's allowance applies to the net of all gains and losses of one
person in one year. Only their difference has to fit. -/
theorem canada_currency_net_spec (net : I128) (gains losses : ℕ)
    (total : net.val = (gains : ℤ) - losses) :
    taxes.currency.canada_net net ⦃ r => r.val = Canada.currencyNet gains losses ⦄ := by
  unfold taxes.currency.canada_net
  simp only [Canada.currencyNet, Canada.threshold]
  split
  · step as ⟨r, hr⟩
    split_ifs <;> scalar_tac
  split
  · step as ⟨r, hr⟩
    split_ifs <;> scalar_tac
  · simp only [WP.spec_ok]
    split_ifs <;> scalar_tac

end Merrillfront.Law.RustTaxes
