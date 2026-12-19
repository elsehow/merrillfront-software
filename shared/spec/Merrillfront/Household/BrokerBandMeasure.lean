module

public import Merrillfront.Core.Extracted.Books

/-!
# How far stock ends outside its band

The rebalancing rule holds stock between two bounds, millionths of the
household. `outside` is the exact distance stock lies outside the band from
`lower` to `upper` millionths of `household`, in the unit of both amounts: zero
inside the band, below it the least amount to add to be inside, above it the
least amount to remove. All three are integer code that Aeneas translates.

For `lower ≤ upper ≤ 1_000_000` this file proves that the distance is zero
exactly when the stock is inside the band (both bounds included), that below the
band adding the distance reaches the lower bound and adding one unit less does
not, and that above the band the distance is at most the stock, removing it
reaches the upper bound and removing one unit less does not. The function never
fails, whatever it is given: an upper bound over one million is read as one
million, and a lower bound over the upper bound as the upper bound.

`band_shortfall` measures where the stock closed against the band that applies
after trading: the destinations when the stock opened outside the triggers, and
the triggers otherwise. The caller supplies the amounts, rounded to one unit,
and the four bounds as millionths.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.basket

namespace Merrillfront.BrokerCash.Native

private theorem million_val : MILLION.val = 1000000 := by
  simp [MILLION]

/-- `scaled x m` is the product, with no overflow. -/
private theorem scaled_spec (x : U64) (m : U32) : scaled x m ⦃ r => r.val = m.val * x.val ⦄ := by
  unfold scaled
  step with UScalar.cast_inBounds_spec .U128 x (by scalar_tac) as ⟨i, hi⟩
  step with UScalar.cast_inBounds_spec .U128 m (by scalar_tac) as ⟨i1, hi1⟩
  have h : i.val * i1.val ≤ U128.max := by
    have := Nat.mul_le_mul (show i.val ≤ 2 ^ 64 by scalar_tac) (show i1.val ≤ 2 ^ 32 by scalar_tac)
    scalar_tac
  step with U128.mul_spec h as ⟨p, hp⟩
  rw [hp, hi, hi1, Nat.mul_comm]

/-- The distance, for the bounds as `outside` reads them: `up` is the upper bound
or one million, and `lo` the lower bound or `up`. -/
private theorem outside_core (household stock : U64) (lo up : U32) (hlo : lo.val ≤ up.val)
    (hup : up.val ≤ 1000000) :
    (do
      let low ← scaled household lo
      let high ← scaled household up
      let «have» ← scaled stock MILLION
      if «have» < low
      then
        let i ← low - «have»
        let i1 ← i + 999999#u128
        let i2 ← i1 / 1000000#u128
        ok (UScalar.cast .U64 i2)
      else
        if «have» > high
        then
          let i ← «have» - high
          let i1 ← i + 999999#u128
          let i2 ← i1 / 1000000#u128
          ok (UScalar.cast .U64 i2)
        else ok 0#u64) ⦃ r =>
      (r.val = 0 ↔ lo.val * household.val ≤ 1000000 * stock.val ∧
          1000000 * stock.val ≤ up.val * household.val) ∧
      (1000000 * stock.val < lo.val * household.val →
        lo.val * household.val ≤ 1000000 * (stock.val + r.val) ∧
        1000000 * (stock.val + r.val - 1) < lo.val * household.val) ∧
      (up.val * household.val < 1000000 * stock.val →
        r.val ≤ stock.val ∧ 1000000 * (stock.val - r.val) ≤ up.val * household.val ∧
        up.val * household.val < 1000000 * (stock.val - r.val + 1)) ⦄ := by
  step with scaled_spec household lo as ⟨low, hlow⟩
  step with scaled_spec household up as ⟨high, hhigh⟩
  step with scaled_spec stock MILLION as ⟨hv, hhv⟩
  rw [million_val] at hhv
  have hlh : lo.val * household.val ≤ 1000000 * household.val :=
    Nat.mul_le_mul_right _ (by omega)
  have huh : up.val * household.val ≤ 1000000 * household.val :=
    Nat.mul_le_mul_right _ (by omega)
  have hh : household.val ≤ U64.max := by scalar_tac
  have hs : stock.val ≤ U64.max := by scalar_tac
  have hlh' : lo.val * household.val ≤ up.val * household.val :=
    Nat.mul_le_mul_right _ hlo
  split
  · rename_i lt
    have lt' : hv.val < low.val := by scalar_tac
    step with U128.sub_spec (by scalar_tac : hv.val ≤ low.val) as ⟨i, hi, _⟩
    have hb : i.val + 999999 ≤ U128.max := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have fit : i2.val ≤ UScalar.max .U64 := by scalar_tac
    have hc := UScalar.cast_inBounds_spec .U64 i2 fit
    rw [lift, WP.spec_ok] at hc
    rw [hc]
    refine ⟨by omega, by omega, by omega⟩
  · rename_i nlt
    have nlt' : ¬ hv.val < low.val := by scalar_tac
    split
    · rename_i gt
      have gt' : high.val < hv.val := by scalar_tac
      step with U128.sub_spec (by scalar_tac : high.val ≤ hv.val) as ⟨i, hi, _⟩
      have hb : i.val + 999999 ≤ U128.max := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have fit : i2.val ≤ UScalar.max .U64 := by scalar_tac
      have hc := UScalar.cast_inBounds_spec .U64 i2 fit
      rw [lift, WP.spec_ok] at hc
      rw [hc]
      refine ⟨by omega, by omega, by omega⟩
    · rename_i ngt
      have ngt' : ¬ high.val < hv.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨by simp; omega, by omega, by omega⟩

private theorem outside_clamped (household stock : U64) (lower upper : U32) :
    outside household stock lower upper ⦃ r => ∀ up lo : ℕ,
      up = min upper.val 1000000 → lo = min lower.val up →
      (r.val = 0 ↔ lo * household.val ≤ 1000000 * stock.val ∧
          1000000 * stock.val ≤ up * household.val) ∧
      (1000000 * stock.val < lo * household.val →
        lo * household.val ≤ 1000000 * (stock.val + r.val) ∧
        1000000 * (stock.val + r.val - 1) < lo * household.val) ∧
      (up * household.val < 1000000 * stock.val →
        r.val ≤ stock.val ∧ 1000000 * (stock.val - r.val) ≤ up * household.val ∧
        up * household.val < 1000000 * (stock.val - r.val + 1)) ⦄ := by
  have hm := million_val
  unfold outside
  split
  · rename_i hu
    have hu' : MILLION.val < upper.val := by scalar_tac
    rw [million_val] at hu'
    simp only [bind_ok]
    split
    · rename_i hl
      have hl' : MILLION.val < lower.val := by scalar_tac
      rw [million_val] at hl'
      simp only [bind_ok]
      refine WP.spec_mono (outside_core household stock MILLION MILLION (by omega)
        (by omega)) ?_
      intro r h up lo e1 e2
      rw [million_val] at h
      have u : up = 1000000 := by omega
      have l : lo = 1000000 := by omega
      rw [u, l]
      exact h
    · rename_i hl
      have hl' : ¬ MILLION.val < lower.val := by scalar_tac
      rw [million_val] at hl'
      simp only [bind_ok]
      refine WP.spec_mono (outside_core household stock lower MILLION
        (by rw [million_val]; omega) (by rw [million_val])) ?_
      intro r h up lo e1 e2
      rw [million_val] at h
      have u : up = 1000000 := by omega
      have l : lo = lower.val := by omega
      rw [u, l]
      exact h
  · rename_i hu
    have hu' : ¬ MILLION.val < upper.val := by scalar_tac
    rw [million_val] at hu'
    simp only [bind_ok]
    split
    · rename_i hl
      have hl' : upper.val < lower.val := by scalar_tac
      simp only [bind_ok]
      refine WP.spec_mono (outside_core household stock upper upper (by omega) (by omega)) ?_
      intro r h up lo e1 e2
      have u : up = upper.val := by omega
      have l : lo = upper.val := by omega
      rw [u, l]
      exact h
    · rename_i hl
      have hl' : ¬ upper.val < lower.val := by scalar_tac
      simp only [bind_ok]
      refine WP.spec_mono (outside_core household stock lower upper (by omega) (by omega)) ?_
      intro r h up lo e1 e2
      have u : up = upper.val := by omega
      have l : lo = lower.val := by omega
      rw [u, l]
      exact h

/-- The distance outside the band never fails, whatever the amounts and bounds are. -/
theorem outside_total (household stock : U64) (lower upper : U32) :
    outside household stock lower upper ⦃ _ => True ⦄ :=
  WP.spec_mono (outside_clamped household stock lower upper) (fun _ _ => trivial)

/-- For `lower ≤ upper ≤ 1_000_000`: the distance `d` is zero exactly when the stock
is inside the band, both bounds included; below the band, adding `d` reaches the
lower bound and adding one unit less does not; above it, `d` is at most the stock,
removing `d` reaches the upper bound and removing one unit less does not. -/
theorem outside_spec (household stock : U64) (lower upper : U32)
    (h1 : lower.val ≤ upper.val) (h2 : upper.val ≤ 1000000) :
    outside household stock lower upper ⦃ d =>
      (d.val = 0 ↔ lower.val * household.val ≤ 1000000 * stock.val ∧
          1000000 * stock.val ≤ upper.val * household.val) ∧
      (1000000 * stock.val < lower.val * household.val →
        lower.val * household.val ≤ 1000000 * (stock.val + d.val) ∧
        1000000 * (stock.val + d.val - 1) < lower.val * household.val) ∧
      (upper.val * household.val < 1000000 * stock.val →
        d.val ≤ stock.val ∧ 1000000 * (stock.val - d.val) ≤ upper.val * household.val ∧
        upper.val * household.val < 1000000 * (stock.val - d.val + 1)) ⦄ :=
  WP.spec_mono (outside_clamped household stock lower upper)
    (fun _ h => h upper.val lower.val (by omega) (by omega))

private theorem beyond_spec (household stock : U64) (lower upper : U32) :
    beyond household stock lower upper ⦃ r => (r = true ↔
      1000000 * stock.val < lower.val * household.val ∨
        upper.val * household.val < 1000000 * stock.val) ⦄ := by
  unfold beyond
  step with scaled_spec stock MILLION as ⟨i, hi⟩
  step with scaled_spec household lower as ⟨i1, hi1⟩
  rw [million_val] at hi
  split
  · rename_i lt
    have : i.val < i1.val := by scalar_tac
    simp only [WP.spec_ok]
    simp
    omega
  · rename_i lt
    have : ¬ i.val < i1.val := by scalar_tac
    step with scaled_spec household upper as ⟨i2, hi2⟩
    simp only [decide_eq_true_eq, UScalar.lt_equiv]
    omega

/-- A computation that satisfies a specification has a result that satisfies it. -/
private theorem ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ r => p r ⦄) :
    ∃ y, m = ok y ∧ p y := by
  cases m with
  | ret y => exact ⟨y, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- The shortfall is the distance `closing` lies outside the band of the
destinations when `opening` lies below the lower trigger or above the upper
trigger, and outside the band of the triggers otherwise. It never fails. -/
theorem band_shortfall_spec (household opening closing : U64)
    (lower_trigger lower_destination upper_destination upper_trigger : U32) :
    band_shortfall household opening closing lower_trigger lower_destination
        upper_destination upper_trigger ⦃ r =>
      (1000000 * opening.val < lower_trigger.val * household.val ∨
          upper_trigger.val * household.val < 1000000 * opening.val →
        outside household closing lower_destination upper_destination = ok r) ∧
      (¬ (1000000 * opening.val < lower_trigger.val * household.val ∨
          upper_trigger.val * household.val < 1000000 * opening.val) →
        outside household closing lower_trigger upper_trigger = ok r) ⦄ := by
  unfold band_shortfall
  apply WP.spec_bind (beyond_spec household opening lower_trigger upper_trigger)
  intro b hb
  split
  · rename_i eb
    obtain ⟨y, hy, -⟩ := ok_of_spec (outside_total household closing lower_destination
      upper_destination)
    simp only [hy, WP.spec_ok]
    exact ⟨fun _ => trivial, fun h => absurd (hb.mp eb) h⟩
  · rename_i eb
    obtain ⟨y, hy, -⟩ := ok_of_spec (outside_total household closing lower_trigger upper_trigger)
    simp only [hy, WP.spec_ok]
    exact ⟨fun h => absurd h (fun h' => eb (hb.mpr h')), fun _ => trivial⟩

end Merrillfront.BrokerCash.Native
