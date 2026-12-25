module

public import Merrillfront.Household.BrokerRounding

/-!
# A part of an amount, a currency, and a withdrawal's withholding

`books::postings` counts whole cents (`u64`), and a rate and an exchange rate
over `RATE`. Every amount is a product divided and rounded once. This file says
in plain numbers what each translated function computes and when it gives no
amount, and proves that `gross_for` finds the least withdrawal that still covers
what is needed after its withholding.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Postings

/-- The scale of a rate. -/
def rate : ℕ := 10 ^ 12

/-- The largest whole number of cents. -/
def top : ℕ := 2 ^ 64 - 1

/-- The nearest quotient, if the divisor is not zero and it fits `u64`. -/
def ratioV (n d : ℕ) : Option ℕ :=
  if d = 0 then none else if nearest n d ≤ top then some (nearest n d) else none

/-- The quotient rounded up, if the divisor is not zero and it fits `u64`. -/
def ratioUpV (n d : ℕ) : Option ℕ :=
  if d = 0 then none else if (n + d - 1) / d ≤ top then some ((n + d - 1) / d) else none

/-- `amount` times a rate. -/
def partV (amount r : ℕ) : Option ℕ := ratioV (amount * r) rate

/-- `cents` in the currency whose exchange rate is `r`. -/
def convertV (cents r : ℕ) : Option ℕ := ratioV (cents * rate) r

/-! ## The rounding, in general

Three facts about `nearest` carry the properties below: one rounding is within half
a unit, a whole multiple is exact, and a bigger numerator never rounds to less. -/

/-- A number is within half of `d` of zero exactly when twice it is between `-d` and `d`. -/
theorem abs_mul_two_le {x d : ℤ} : |x| * 2 ≤ d ↔ -d ≤ 2 * x ∧ 2 * x ≤ d := by
  rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega

/-- One rounding is within half of the divisor: the rounded quotient times the
divisor is at most half a divisor from the numerator. -/
theorem nearest_within_half (n d : ℕ) (pos : 0 < d) :
    |(d : ℤ) * nearest n d - n| * 2 ≤ d := by
  have h := Nat.div_add_mod n d
  have hr := Nat.mod_lt n pos
  rw [abs_mul_two_le]
  unfold nearest
  simp only
  generalize n / d = q at *
  generalize n % d = r at *
  have h' : (d : ℤ) * q + r = n := by exact_mod_cast h
  split_ifs with c <;> push_cast <;> (try simp only [mul_add, mul_one]) <;> omega

/-- A whole multiple of the divisor is exact. -/
theorem nearest_mul (k d : ℕ) (pos : 0 < d) : nearest (k * d) d = k := by
  simp [nearest, Nat.mul_div_cancel _ pos, Nat.mul_mod_left]
  omega

/-- A bigger numerator never rounds to less. -/
theorem nearest_mono {n m : ℕ} (d : ℕ) (pos : 0 < d) (le : n ≤ m) : nearest n d ≤ nearest m d := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact le_rfl
  by_contra gt
  have a := (abs_mul_two_le.mp (nearest_within_half n d pos))
  have b := (abs_mul_two_le.mp (nearest_within_half m d pos))
  have : d * (nearest m d + 1) ≤ d * nearest n d := Nat.mul_le_mul_left _ (by omega)
  have : (d : ℤ) * (nearest m d + 1) ≤ d * nearest n d := by exact_mod_cast this
  nlinarith

/-- Rounding up is the usual quotient, one more unless it divides exactly. -/
theorem ceil_eq (n d : ℕ) (pos : 0 < d) :
    (n + d - 1) / d = if n % d = 0 then n / d else n / d + 1 := by
  have h := Nat.div_add_mod n d
  have hr := Nat.mod_lt n pos
  generalize n / d = q at *
  generalize n % d = r at *
  have e1 : (q + 1) * d = d * q + d := by ring
  have e2 : q * d = d * q := Nat.mul_comm _ _
  have e3 : (q + 1 + 1) * d = d * q + d + d := by ring
  split_ifs with c
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem ratioV_ne {n d : ℕ} (h : d ≠ 0) :
    ratioV n d = if nearest n d ≤ top then some (nearest n d) else none := by
  simp [ratioV, h]

theorem ratioUpV_ne {n d : ℕ} (h : d ≠ 0) :
    ratioUpV n d = if (n + d - 1) / d ≤ top then some ((n + d - 1) / d) else none := by
  simp [ratioUpV, h]

/-- Adding less than a whole divisor to the numerator raises the rounded quotient by at
most one. (With a whole divisor it can rise by two: a tie goes to the even quotient.) -/
theorem nearest_add_le (n k d : ℕ) (pos : 0 < d) (lt : k < d) :
    nearest (n + k) d ≤ nearest n d + 1 := by
  have a := abs_mul_two_le.mp (nearest_within_half n d pos)
  have b := abs_mul_two_le.mp (nearest_within_half (n + k) d pos)
  by_contra gt
  have : d * (nearest n d + 2) ≤ d * nearest (n + k) d := Nat.mul_le_mul_left _ (by omega)
  have : (d : ℤ) * (nearest n d + 2) ≤ d * nearest (n + k) d := by exact_mod_cast this
  push_cast at *
  nlinarith

theorem rate_pos : 0 < rate := by unfold rate; omega

theorem top_eq : top = U64.max := by unfold top; scalar_tac

/-! ## What each function computes

Each statement reads: the translated function returns without failing, and what it
returns, as a plain number, is the pure value (`none` when the pure value is `none`). -/

private theorem max_val : (UScalar.cast .U128 core.num.U64.MAX).val = top := by
  simp [core.num.U64.MAX, UScalar.cast_val_eq, U64.rMax, top]

theorem to_u64_spec (n : U128) :
    books.postings.to_u64 n ⦃ r => r.map (·.val) = if n.val ≤ top then some n.val else none ⦄ := by
  unfold books.postings.to_u64
  simp only [lift, bind_ok]
  split
  · have : n.val ≤ top := by have := max_val; scalar_tac
    simp only [WP.spec_ok, Option.map_some, this, ↓reduceIte]
    simp [UScalar.cast_val_eq, top] at *
    omega
  · have : ¬ n.val ≤ top := by have := max_val; scalar_tac
    simp [this]

theorem ratio_spec (n d : U128) :
    books.postings.ratio n d ⦃ r => r.map (·.val) = ratioV n.val d.val ⦄ := by
  unfold books.postings.ratio
  by_cases z : d.val = 0
  · have : d = 0#u128 := UScalar.eq_of_val_eq (by simpa using z)
    simp [books.rounding.nearest, this, ratioV]
  · have pos : 0 < d.val := Nat.pos_of_ne_zero z
    apply WP.spec_bind (Merrillfront.Rounding.nearest_spec n d pos)
    rintro _ ⟨v, rfl, hv⟩
    simp only
    apply WP.spec_mono (to_u64_spec v)
    intro r hr
    rw [hr, ratioV_ne z, hv]

private theorem inc (q : U128) (fits : q.val < U128.max) :
    ∃ z, q.checked_add 1#u128 = some z ∧ z.val = q.val + 1 := by
  have h := U128.checked_add_bv_spec q 1#u128
  cases eq : q.checked_add 1#u128 with
  | none => rw [eq] at h; simp at h; omega
  | some z => rw [eq] at h; exact ⟨z, rfl, by simpa using h.2.1⟩

theorem ratio_up_spec (n d : U128) :
    books.postings.ratio_up n d ⦃ r => r.map (·.val) = ratioUpV n.val d.val ⦄ := by
  unfold books.postings.ratio_up
  by_cases z : d.val = 0
  · have : d = 0#u128 := UScalar.eq_of_val_eq (by simpa using z)
    simp [this, ratioUpV]
  · have pos : 0 < d.val := Nat.pos_of_ne_zero z
    have ne : d ≠ 0#u128 := fun h => z (by simp [h])
    simp only [ne, ↓reduceIte]
    step with U128.div_spec n z as ⟨q, hq⟩
    step with U128.rem_spec n z as ⟨r, hr⟩
    split
    · have : r.val = 0 := by simp_all
      apply WP.spec_mono (to_u64_spec q)
      intro o ho
      rw [ho, ratioUpV_ne z, ceil_eq _ _ pos, ← hq, ← hr]
      simp [this]
    · have : r.val ≠ 0 := fun h => (by assumption : r ≠ 0#u128) (UScalar.eq_of_val_eq (by simpa using h))
      have room : q.val < U128.max := by
        have h1 := Nat.div_add_mod n.val d.val
        have h2 : n.val / d.val ≤ d.val * (n.val / d.val) := Nat.le_mul_of_pos_left _ pos
        have h3 : n.val ≤ U128.max := by scalar_tac
        have h4 : 0 < n.val % d.val := Nat.pos_of_ne_zero (by rw [← hr]; exact this)
        rw [hq]
        omega
      obtain ⟨u, hu, eq⟩ := inc q room
      simp only [lift, bind_ok, hu]
      apply WP.spec_mono (to_u64_spec u)
      intro o ho
      rw [ho, ratioUpV_ne z, ceil_eq _ _ pos, ← hq, ← hr, eq]
      simp [this]

private theorem rate_val : books.postings.RATE.val = rate := by
  simp [books.postings.RATE, rate]

theorem part_spec (amount r : U64) :
    books.postings.part amount r ⦃ o => o.map (·.val) = partV amount.val r.val ⦄ := by
  unfold books.postings.part
  simp only [lift, bind_ok]
  step as ⟨p, hp⟩
  apply WP.spec_mono (ratio_spec p _)
  intro o ho
  simp [ho, hp, partV, rate_val]

theorem convert_spec (cents r : U64) :
    books.postings.convert cents r ⦃ o => o.map (·.val) = convertV cents.val r.val ⦄ := by
  unfold books.postings.convert
  simp only [lift, bind_ok]
  step as ⟨p, hp⟩
  · rw [rate_val]; have := cents.hBounds; unfold rate; scalar_tac
  apply WP.spec_mono (ratio_spec p _)
  intro o ho
  simp [ho, hp, convertV, rate_val]

/-! ## Withholding -/

/-- What is left of `g` cents after the withholding at rate `r`, if it fits. -/
def netV (g r : ℕ) : Option ℕ := (partV g r).bind fun w => if w ≤ g then some (g - w) else none

theorem net_of_spec (g r : U64) :
    books.postings.net_of g r ⦃ o => o.map (·.val) = netV g.val r.val ⦄ := by
  unfold books.postings.net_of
  apply WP.spec_bind (part_spec g r)
  intro o ho
  cases o with
  | none => simp [WP.spec_ok, netV, ← ho]
  | some w =>
    simp only [Option.map_some] at ho
    have h := U64.checked_sub_bv_spec g w
    simp only [WP.spec_ok]
    cases eq : U64.checked_sub g w with
    | none => rw [eq] at h; simp [netV, ← ho]; omega
    | some z => rw [eq] at h; simp [netV, ← ho, h.1, h.2.1]

/-- With a rate of at most one whole, a part always exists and is no more than the amount. -/
theorem part_some {a r : ℕ} (hr : r ≤ rate) (h : a ≤ top) :
    partV a r = some (nearest (a * r) rate) ∧ nearest (a * r) rate ≤ a := by
  have ne : rate ≠ 0 := by unfold rate; omega
  have := nearest_mono rate rate_pos (show a * r ≤ a * rate from Nat.mul_le_mul_left a hr)
  rw [nearest_mul _ _ rate_pos] at this
  refine ⟨?_, this⟩
  simp only [partV, ratioV_ne ne, show nearest (a * r) rate ≤ top by omega, ↓reduceIte]

/-- The net of `g` at rate `r`, as a plain number. -/
def netN (g r : ℕ) : ℕ := g - nearest (g * r) rate

theorem netV_eq {g r : ℕ} (hr : r ≤ rate) (h : g ≤ top) : netV g r = some (netN g r) := by
  obtain ⟨e, le⟩ := part_some hr h
  simp [netV, e, netN, le]

/-- One more cent of gross withholds at most one more cent, so the net does not fall. At a
whole rate everything is withheld. -/
theorem netN_succ {g r : ℕ} (hr : r ≤ rate) : netN g r ≤ netN (g + 1) r := by
  rcases Nat.eq_or_lt_of_le hr with rfl | lt
  · simp [netN, nearest_mul _ _ rate_pos]
  have a := nearest_add_le (g * r) r rate rate_pos lt
  unfold netN
  rw [show (g + 1) * r = g * r + r by ring]
  omega

theorem netN_mono {g g' r : ℕ} (hr : r ≤ rate) (h : g ≤ g') : netN g r ≤ netN g' r := by
  induction g', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (netN_succ hr)

/-- With a rate of at most one whole, the net of any gross is some number: `net_of` never
gives `none` (the withheld part cannot overflow nor exceed the gross). -/
theorem net_of_total (g r : U64) (hr : r.val ≤ rate) :
    books.postings.net_of g r ⦃ o => ∃ n : U64, o = some n ∧ n.val = netN g.val r.val ⦄ := by
  apply WP.spec_mono (net_of_spec g r)
  intro o ho
  have : g.val ≤ top := by rw [top_eq]; scalar_tac
  rw [netV_eq hr this] at ho
  cases o with
  | none => simp at ho
  | some n => exact ⟨n, rfl, by simpa using ho⟩

/-- The first loop of `gross_for` lowers the gross while one cent less still covers the need;
it stops at nothing or at a gross whose predecessor falls short. It never fails, and it
keeps a gross that covers the need covering it. -/
theorem gross_for_loop0_spec (need rt g : U64) (hr : rt.val ≤ rate) :
    books.postings.gross_for_loop0 need rt g true ⦃ p =>
      p.2 = false ∧ (need.val ≤ netN g.val rt.val → need.val ≤ netN p.1.val rt.val) ∧
      (p.1.val = 0 ∨ netN (p.1.val - 1) rt.val < need.val) ⦄ := by
  unfold books.postings.gross_for_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : U64 × Bool) => 2 * x.1.val + if x.2 then 1 else 0)
    (inv := fun (x : U64 × Bool) => (need.val ≤ netN g.val rt.val → need.val ≤ netN x.1.val rt.val) ∧
      (x.2 = false → x.1.val = 0 ∨ netN (x.1.val - 1) rt.val < need.val))
  · rintro ⟨gross, lowering⟩ ⟨keep, stop⟩
    simp only [books.postings.gross_for_loop0.body]
    cases lowering with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      simpa using ⟨keep, stop rfl⟩
    | true =>
      simp only [↓reduceIte]
      split
      · step as ⟨i, hi⟩
        apply WP.spec_bind (net_of_total i rt hr)
        rintro o ⟨n, rfl, hn⟩
        simp only
        split
        · have : n.val ≥ need.val := by scalar_tac
          simp only [WP.spec_ok]
          exact ⟨fun _ => by omega, by simp, by scalar_tac⟩
        · have : ¬ n.val ≥ need.val := by scalar_tac
          rw [hi] at hn
          simp only [WP.spec_ok]
          refine ⟨keep, fun _ => Or.inr (by omega), by simp⟩
      · simp only [WP.spec_ok]
        refine ⟨by simp, keep, Or.inl (by scalar_tac)⟩
  · exact ⟨id, by simp⟩

/-- The second loop raises the gross one cent at a time until the net covers the need. It
fails only at the top of `u64` with nothing below covering. -/
theorem gross_for_loop1_spec (need rt g : U64) (hr : rt.val ≤ rate)
    (below : ∀ h < g.val, netN h rt.val < need.val) :
    books.postings.gross_for_loop1 need rt g false true ⦃ p =>
      (p.2 = false → need.val ≤ netN p.1.val rt.val ∧ ∀ h < p.1.val, netN h rt.val < need.val) ∧
      (p.2 = true → ∀ h ≤ top, netN h rt.val < need.val) ⦄ := by
  unfold books.postings.gross_for_loop1
  apply loop.spec_decr_nat
    (measure := fun (x : U64 × Bool) => 2 * (U64.max - x.1.val) + if x.2 then 1 else 0)
    (inv := fun (x : U64 × Bool) => (∀ h < x.1.val, netN h rt.val < need.val) ∧
      (x.2 = false → need.val ≤ netN x.1.val rt.val))
  · rintro ⟨gross, raising⟩ ⟨low, found⟩
    simp only [books.postings.gross_for_loop1.body]
    cases raising with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨fun _ => ⟨found rfl, low⟩, by simp⟩
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (net_of_total gross rt hr)
      rintro o ⟨n, rfl, hn⟩
      simp only
      split
      · have : n.val ≥ need.val := by scalar_tac
        simp only [WP.spec_ok]
        exact ⟨⟨low, fun _ => by omega⟩, by simp⟩
      · have : ¬ n.val ≥ need.val := by scalar_tac
        simp only [lift, bind_ok]
        have h := U64.checked_add_bv_spec gross 1#u64
        cases eq : U64.checked_add gross 1#u64 with
        | none =>
          rw [eq] at h
          simp only [WP.spec_ok]
          refine ⟨by simp, fun _ k hk => ?_⟩
          have : gross.val = U64.max := by simp at h; scalar_tac
          rcases Nat.lt_or_ge k gross.val with lt | ge
          · exact low k lt
          · rw [top_eq] at hk; have : k = gross.val := by omega
            subst this; omega
        | some z =>
          rw [eq] at h
          simp only [WP.spec_ok]
          have hz : z.val = gross.val + 1 := by simpa using h.2.1
          refine ⟨⟨fun k hk => ?_, by simp⟩, ?_⟩
          · rcases Nat.lt_or_ge k gross.val with lt | ge
            · exact low k lt
            · have : k = gross.val := by omega
              subst this; omega
          · simp only [hz, ite_true]
            have : gross.val < U64.max := by have := z.hBounds; scalar_tac
            omega
  · exact ⟨below, by simp⟩

/-- `gross_for need rt` is the least gross whose net covers `need`. It gives nothing at a rate of
a whole or more; nothing when the first guess (`need` over what a cent of gross leaves, rounded
up) does not fit `u64`, even if the top gross would cover (this happens: at a rate of
`rate - 7` the top gross nets 129127209, but the guess for that need is too large); and
nothing when no gross up to the top covers. Otherwise the gross returned covers the need and
every smaller gross falls short. -/
theorem gross_for_spec (need rt : U64) :
    books.postings.gross_for need rt ⦃ o =>
      (∀ g, o = some g → rt.val < rate ∧ (ratioUpV (need.val * rate) (rate - rt.val)).isSome ∧
        need.val ≤ netN g.val rt.val ∧ ∀ h < g.val, netN h rt.val < need.val) ∧
      (o = none → rate ≤ rt.val ∨ ratioUpV (need.val * rate) (rate - rt.val) = none ∨
        ∀ h ≤ top, netN h rt.val < need.val) ⦄ := by
  unfold books.postings.gross_for
  simp only [lift, bind_ok]
  by_cases big : rate ≤ rt.val
  · have : (UScalar.cast .U128 rt) >= books.postings.RATE := by
      rw [ge_iff_le, UScalar.le_equiv]
      simp only [U64.cast_U128_val_eq, rate_val]
      exact big
    simp [this, WP.spec_ok, big]
  · have small : rt.val < rate := by omega
    have : ¬ (UScalar.cast .U128 rt) >= books.postings.RATE := by
      rw [ge_iff_le, UScalar.le_equiv]
      simp only [U64.cast_U128_val_eq, rate_val]
      omega
    simp only [this, ↓reduceIte]
    have n1 : need.val ≤ top := by rw [top_eq]; scalar_tac
    step as ⟨i2, h2⟩
    · have : need.val * rate ≤ U128.max := by
        have : need.val * rate ≤ top * rate := Nat.mul_le_mul_right _ n1
        have e : top * rate ≤ U128.max := by unfold top rate; scalar_tac
        omega
      simp only [U64.cast_U128_val_eq, rate_val]
      exact this
    step as ⟨i4, h4⟩
    apply WP.spec_bind (ratio_up_spec i2 i4)
    intro o ho
    have hi2 : i2.val = need.val * rate := by simpa [rate_val] using h2
    have hi4 : i4.val = rate - rt.val := by simpa [rate_val] using h4
    rw [hi2, hi4] at ho
    cases o with
    | none =>
      simp only [WP.spec_ok]
      refine ⟨by simp, fun _ => Or.inr (Or.inl (by simpa using ho.symm))⟩
    | some first =>
      simp only
      apply WP.spec_bind (gross_for_loop0_spec need rt first (by omega))
      rintro ⟨gross, failed⟩ ⟨nf, _, lowest⟩
      have nf' : failed = false := nf
      subst nf'
      replace lowest : gross.val = 0 ∨ netN (gross.val - 1) rt.val < need.val := lowest
      have below : ∀ h < gross.val, netN h rt.val < need.val := by
        intro h hh
        rcases lowest with z | lt
        · omega
        · exact lt_of_le_of_lt (netN_mono (by omega) (by omega)) lt
      apply WP.spec_bind (gross_for_loop1_spec need rt gross (by omega) below)
      rintro ⟨g, failed1⟩ ⟨ok, bad⟩
      replace ok : failed1 = false → need.val ≤ netN g.val rt.val ∧ ∀ h < g.val, netN h rt.val < need.val := ok
      replace bad : failed1 = true → ∀ h ≤ top, netN h rt.val < need.val := bad
      cases failed1 with
      | true =>
        simp [WP.spec_ok]
        exact Or.inr (Or.inr (bad rfl))
      | false =>
        simp [WP.spec_ok]
        obtain ⟨c, l⟩ := ok rfl
        refine ⟨small, ?_, c, l⟩
        rw [← ho]
        rfl

/-- The first guess can fail although a gross exists: at a rate of `rate - 7` the top gross
nets 129127209, yet the guess for that need does not fit `u64`, so `gross_for` gives nothing. -/
theorem gross_for_guess_overflow :
    ratioUpV (129127209 * rate) (rate - (rate - 7)) = none ∧
    netN top (rate - 7) = 129127209 := by
  constructor
  · unfold ratioUpV top rate; decide +kernel
  · unfold netN top rate nearest; decide +kernel

end Merrillfront.Postings
