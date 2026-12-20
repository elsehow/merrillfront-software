module

public import Merrillfront.Household.BrokerRounding

/-!
# The ledger's amounts

The ledger counts whole cents (`u64`), share units of 1e-8 of a share and a
quote that is the price of one share in 1e-8 of a cent, so `PER_CENT` of
quote-times-units make one cent. Every amount is a product divided and
rounded once. This file says in plain numbers what each translated function
computes and when it gives no amount, and proves what the ledger's design
relies on: a sale raises what it was asked, one rounding is within half a
cent, amounts grow with their inputs, the payments go in order and stay
within the cash, and the order in which lots are sold is a strict total order.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger


/-- Cents in one quote-unit times share-unit product. -/
def perCent : ℕ := 10 ^ 16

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

/-- What `units` are worth at `quote`, in cents. -/
def worthV (units quote : ℕ) : Option ℕ := ratioV (units * quote) perCent

/-- The share units that raise `cents` at `quote`, rounded up. -/
def unitsToRaiseV (cents quote : ℕ) : Option ℕ := ratioUpV (cents * perCent) quote

/-- The share units `cents` buy at `quote`. -/
def unitsForV (cents quote : ℕ) : Option ℕ := ratioV (cents * perCent) quote

/-- The cost of one share of `units` that cost `cents`, in quote units. -/
def costOfAShareV (cents units : ℕ) : Option ℕ := ratioV (cents * perCent) units

/-- `amount` times a rate. -/
def partV (amount r : ℕ) : Option ℕ := ratioV (amount * r) rate

/-- `cents` in the currency whose exchange rate is `r`. -/
def convertV (cents r : ℕ) : Option ℕ := ratioV (cents * rate) r

/-! ## The rounding, in general

Three facts about `nearest` carry every property below: one rounding is within half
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

/-! ## A. What each function computes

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

private theorem per_cent_val : books.postings.PER_CENT.val = perCent := by
  simp [books.postings.PER_CENT, perCent]

private theorem rate_val : books.postings.RATE.val = rate := by
  simp [books.postings.RATE, rate]

theorem worth_spec (units quote : U64) :
    books.postings.worth units quote ⦃ r => r.map (·.val) = worthV units.val quote.val ⦄ := by
  unfold books.postings.worth
  simp only [lift, bind_ok]
  step as ⟨p, hp⟩
  apply WP.spec_mono (ratio_spec p _)
  intro r hr
  simp [hr, hp, worthV, per_cent_val]

private theorem scaled_fits (c : U64) {k : ℕ} (hk : k ≤ perCent) :
    (UScalar.cast .U128 c).val * k ≤ U128.max := by
  have h : c.val ≤ 2 ^ 64 := by scalar_tac
  have : c.val * k ≤ 2 ^ 64 * perCent := Nat.mul_le_mul h hk
  have e : 2 ^ 64 * perCent ≤ U128.max := by unfold perCent; scalar_tac
  simp only [U64.cast_U128_val_eq]
  omega

theorem cost_of_a_share_spec (cents units : U64) :
    books.postings.cost_of_a_share cents units ⦃ r =>
      r.map (·.val) = costOfAShareV cents.val units.val ⦄ := by
  unfold books.postings.cost_of_a_share
  simp only [lift, bind_ok]
  step as ⟨p, hp⟩
  · rw [per_cent_val]; exact scaled_fits cents le_rfl
  apply WP.spec_mono (ratio_spec p _)
  intro r hr
  simp [hr, hp, costOfAShareV, per_cent_val]

theorem units_for_spec (cents quote : U64) :
    books.postings.units_for cents quote ⦃ r =>
      r.map (·.val) = unitsForV cents.val quote.val ⦄ := by
  unfold books.postings.units_for
  simp only [lift, bind_ok]
  step as ⟨p, hp⟩
  · rw [per_cent_val]; exact scaled_fits cents le_rfl
  apply WP.spec_mono (ratio_spec p _)
  intro r hr
  simp [hr, hp, unitsForV, per_cent_val]

theorem units_to_raise_spec (cents quote : U64) :
    books.postings.units_to_raise cents quote ⦃ r =>
      r.map (·.val) = unitsToRaiseV cents.val quote.val ⦄ := by
  unfold books.postings.units_to_raise
  simp only [lift, bind_ok]
  step as ⟨p, hp⟩
  · rw [per_cent_val]; exact scaled_fits cents le_rfl
  apply WP.spec_mono (ratio_up_spec p _)
  intro r hr
  simp [hr, hp, unitsToRaiseV, per_cent_val]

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
  · rw [rate_val]; exact scaled_fits cents (by unfold rate perCent; omega)
  apply WP.spec_mono (ratio_spec p _)
  intro o ho
  simp [ho, hp, convertV, rate_val]

/-! ## B. What the design relies on -/

theorem worthV_eq {u q w : ℕ} (h : worthV u q = some w) :
    w = nearest (u * q) perCent ∧ w ≤ top := by
  have := ratioV_ne (n := u * q) (d := perCent) (by unfold perCent; omega)
  unfold worthV at h
  rw [this] at h
  split_ifs at h with c
  · injection h with h; exact ⟨h.symm, h ▸ c⟩

theorem perCent_pos : 0 < perCent := by unfold perCent; omega

/-- A sale raises what was asked: the units that raise `c` cents are worth at least `c`. -/
theorem sale_raises {c q u w : ℕ} (hu : unitsToRaiseV c q = some u) (hw : worthV u q = some w) :
    c ≤ w := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp [unitsToRaiseV, ratioUpV] at hu
  have pos : 0 < q := Nat.pos_of_ne_zero hq
  unfold unitsToRaiseV at hu
  rw [ratioUpV_ne hq] at hu
  split_ifs at hu with fits
  injection hu with hu
  have raised : c * perCent ≤ u * q := by
    rw [← hu, ceil_eq _ _ pos]
    have h := Nat.div_add_mod (c * perCent) q
    have hr := Nat.mod_lt (c * perCent) pos
    generalize c * perCent = m at *
    have e0 : (m / q) * q = q * (m / q) := Nat.mul_comm _ _
    have e1 : (m / q + 1) * q = q * (m / q) + q := by ring
    split_ifs with z <;> omega
  obtain ⟨hw, -⟩ := worthV_eq hw
  have := nearest_mono perCent perCent_pos raised
  rw [nearest_mul _ _ perCent_pos] at this
  omega

/-- One rounding is within half a cent: twice the error, counted in the units of
a quote times a share unit, is at most the size of one cent. -/
theorem worth_within_half {u q w : ℕ} (h : worthV u q = some w) :
    |(perCent : ℤ) * w - (u * q : ℕ)| * 2 ≤ perCent := by
  obtain ⟨rfl, -⟩ := worthV_eq h
  exact nearest_within_half _ _ perCent_pos

/-- Pricing pieces separately, by lists: the errors add up. -/
private theorem pieces_error (q : ℕ) {us : List ℕ} {ws : List ℕ}
    (h : List.Forall₂ (fun u w => worthV u q = some w) us ws) :
    |(perCent : ℤ) * ws.sum - (us.sum * q : ℕ)| * 2 ≤ us.length * perCent := by
  induction h with
  | nil => simp
  | @cons u w us ws hw _ ih =>
    have a := abs_mul_two_le.mp (worth_within_half hw)
    have b := abs_mul_two_le.mp ih
    rw [abs_mul_two_le]
    simp only [List.sum_cons, List.length_cons] at *
    push_cast at *
    constructor <;> nlinarith

/-- Pricing pieces separately differs from pricing the total by at most half a cent
a piece and half a cent for the total: twice the difference is at most the number of
pieces plus one. -/
theorem worth_pieces {q : ℕ} {us ws : List ℕ} {w : ℕ}
    (hw : worthV us.sum q = some w) (hws : List.Forall₂ (fun u x => worthV u q = some x) us ws) :
    |(w : ℤ) - ws.sum| * 2 ≤ us.length + 1 := by
  have a := abs_mul_two_le.mp (worth_within_half hw)
  have b := abs_mul_two_le.mp (pieces_error q hws)
  rw [abs_mul_two_le]
  have : (0 : ℤ) < perCent := by unfold perCent; omega
  constructor <;> nlinarith

/-- The same, tight: the difference is a whole number of cents, so it is at most
`(pieces + 1) / 2` rounded down; with an even number of pieces that is half the
number of pieces. -/
theorem worth_pieces_tight {q : ℕ} {us ws : List ℕ} {w : ℕ}
    (hw : worthV us.sum q = some w) (hws : List.Forall₂ (fun u x => worthV u q = some x) us ws) :
    |(w : ℤ) - ws.sum| ≤ ((us.length + 1) / 2 : ℕ) := by
  have := abs_mul_two_le.mp (worth_pieces hw hws)
  rw [abs_le]
  omega

/-- The bound is reached: two pieces of half a cent each round to nothing, and together
to a cent. -/
theorem worth_pieces_reached :
    worthV [1, 1].sum 5000000000000000 = some 1 ∧
    List.Forall₂ (fun u x => worthV u 5000000000000000 = some x) [1, 1] [0, 0] := by
  refine ⟨by decide, ?_⟩
  repeat' first | exact List.Forall₂.nil | apply List.Forall₂.cons (by decide)

/-- Units are worth no less when there are more of them or each is worth more, and a
bigger value is no likelier to be out of range. -/
theorem worth_mono {u u' q q' w w' : ℕ} (hu : u ≤ u') (hq : q ≤ q')
    (h : worthV u q = some w) (h' : worthV u' q' = some w') : w ≤ w' := by
  obtain ⟨rfl, -⟩ := worthV_eq h
  obtain ⟨rfl, -⟩ := worthV_eq h'
  exact nearest_mono _ perCent_pos (Nat.mul_le_mul hu hq)

theorem worth_defined_of_le {u u' q q' w' : ℕ} (hu : u ≤ u') (hq : q ≤ q')
    (h' : worthV u' q' = some w') : ∃ w, worthV u q = some w := by
  obtain ⟨rfl, fits⟩ := worthV_eq h'
  have := nearest_mono _ perCent_pos (Nat.mul_le_mul hu hq)
  unfold worthV
  rw [ratioV_ne (by unfold perCent; omega)]
  simp only [show nearest (u * q) perCent ≤ top by omega, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem rate_pos : 0 < rate := by unfold rate; omega

/-- A part of an amount is no more than the amount when the rate is at most one whole. -/
theorem part_le {a r v : ℕ} (hr : r ≤ rate) (h : partV a r = some v) : v ≤ a := by
  have ne : rate ≠ 0 := by unfold rate; omega
  unfold partV at h
  rw [ratioV_ne ne] at h
  split_ifs at h with fits
  injection h with h
  have := nearest_mono rate rate_pos (show a * r ≤ a * rate from Nat.mul_le_mul_left a hr)
  rw [nearest_mul _ _ rate_pos] at this
  omega

/-- No rate, no part. -/
theorem part_zero (a : ℕ) : partV a 0 = some 0 := by
  have ne : rate ≠ 0 := by unfold rate; omega
  simp [partV, ratioV_ne ne, nearest, top]

/-- A whole rate gives the whole amount. -/
theorem part_whole {a : ℕ} (h : a ≤ top) : partV a rate = some a := by
  have ne : rate ≠ 0 := by unfold rate; omega
  simp [partV, ratioV_ne ne, nearest_mul _ _ rate_pos, h]

/-- At a rate of one the currency is the same. -/
theorem convert_whole {c : ℕ} (h : c ≤ top) : convertV c rate = some c := by
  have ne : rate ≠ 0 := by unfold rate; omega
  simp [convertV, ratioV_ne ne, nearest_mul _ _ rate_pos, h]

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

/-- Scaling numerator and divisor together does not move the rounding. -/
theorem nearest_scale (k n d : ℕ) (hk : 0 < k) : nearest (k * n) (k * d) = nearest n d := by
  unfold nearest
  rw [Nat.mul_div_mul_left _ _ hk, Nat.mul_mod_mul_left]
  have e : 2 * (k * (n % d)) = k * (2 * (n % d)) := by ring
  simp only [e, gt_iff_lt, Nat.mul_lt_mul_left hk, Nat.mul_right_inj hk.ne']

/-- Equal ratios tie: the cost of a share is the same for `k` times the cents and
`k` times the units. -/
theorem cost_of_a_share_scale (k c u : ℕ) (hk : 0 < k) :
    costOfAShareV (k * c) (k * u) = costOfAShareV c u := by
  unfold costOfAShareV
  by_cases z : u = 0
  · simp [ratioV, z]
  · have : k * u ≠ 0 := Nat.mul_ne_zero hk.ne' z
    rw [ratioV_ne this, ratioV_ne z, show k * c * perCent = k * (c * perCent) by ring,
      nearest_scale _ _ _ hk]

/-! ## Payments, the fee, the bill -/

/-- The cash a month has: what is available, plus income, less the bill, not below zero. -/
def cashV (available : ℕ) (income settlement : ℤ) : ℕ := (available + income - settlement).toNat

/-- What is paid, in the order essential, flexible, extra: each as far as the cash goes. -/
def paidV (cash essential flexible extra : ℕ) : ℕ × ℕ × ℕ :=
  (min essential cash, min flexible (cash - min essential cash),
    min extra (cash - min essential cash - min flexible (cash - min essential cash)))

private theorem hcast_val (x : U64) : (UScalar.hcast .I128 x).val = x.val := by
  simp only [UScalar.hcast_val_eq]
  have : (x.val : ℤ) < 2 ^ 64 := by scalar_tac
  rw [Int.bmod_eq_of_le] <;> norm_num; omega

private theorem icast_val (x : I64) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

attribute [local simp, local scalar_tac_simps] hcast_val icast_val

private theorem clip (x : U64) (c : U128) :
    ∃ y : U64, (if UScalar.cast .U128 x < c then Result.ok x else Result.ok (UScalar.cast .U64 c))
      = Result.ok y ∧ y.val = min x.val c.val := by
  split
  · refine ⟨x, rfl, ?_⟩
    have : x.val < c.val := by scalar_tac
    omega
  · refine ⟨_, rfl, ?_⟩
    have : ¬ x.val < c.val := by scalar_tac
    have := x.hBounds
    simp [UScalar.cast_val_eq]
    scalar_tac

theorem payments_spec (available : U64) (income settlement : I64)
    (essential flexible extra : U64) :
    books.postings.payments available income settlement essential flexible extra ⦃ p =>
      p.essential.val = (paidV (cashV available.val income.val settlement.val)
        essential.val flexible.val extra.val).1 ∧
      p.flexible.val = (paidV (cashV available.val income.val settlement.val)
        essential.val flexible.val extra.val).2.1 ∧
      p.extra.val = (paidV (cashV available.val income.val settlement.val)
        essential.val flexible.val extra.val).2.2 ∧
      p.need.val = settlement.val + (p.essential.val + p.flexible.val + p.extra.val : ℕ)
        - income.val ⦄ := by
  unfold books.postings.payments
  simp only [lift, bind_ok]
  step*
  obtain ⟨cash1, hk, hkv⟩ : ∃ c : U128, (if cash > 0#i128 then Result.ok (IScalar.hcast .U128 cash)
      else Result.ok 0#u128) = Result.ok c ∧ c.val = cashV available.val income.val settlement.val := by
    simp only [hcast_val, icast_val] at i2_post cash_post
    split
    · refine ⟨_, rfl, ?_⟩
      simp only [IScalar.hcast_val_eq, cashV, UScalarTy.U128_numBits_eq]
      have : cash.val > 0 := by scalar_tac
      have : cash.val < 2 ^ 127 := by scalar_tac
      omega
    · refine ⟨0#u128, rfl, ?_⟩
      have : ¬ cash.val > 0 := by scalar_tac
      simp only [cashV]
      simp
      omega
  rw [hk]
  simp only [bind_ok]
  obtain ⟨paid, hp, hpv⟩ := clip essential cash1
  rw [hp]
  simp only [bind_ok]
  step*
  obtain ⟨flex, hf, hfv⟩ := clip flexible cash2
  rw [hf]
  simp only [bind_ok]
  step*
  obtain ⟨more, hm, hmv⟩ := clip extra cash3
  rw [hm]
  simp only [bind_ok]
  step*
  simp only [hcast_val, icast_val, U64.cast_U128_val_eq] at *
  simp only [paidV]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- What the order of payment guarantees: nothing is paid beyond what was asked or
beyond the cash, everything is paid that the cash allows, and a later payment is made
only when every earlier one was made in full. -/
theorem paid_properties (cash e f x : ℕ) :
    (paidV cash e f x).1 ≤ e ∧ (paidV cash e f x).2.1 ≤ f ∧ (paidV cash e f x).2.2 ≤ x ∧
    (paidV cash e f x).1 + (paidV cash e f x).2.1 + (paidV cash e f x).2.2 = min (e + f + x) cash ∧
    ((paidV cash e f x).2.1 ≠ 0 → (paidV cash e f x).1 = e) ∧
    ((paidV cash e f x).2.2 ≠ 0 → (paidV cash e f x).1 = e ∧ (paidV cash e f x).2.1 = f) := by
  simp only [paidV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The same for the translated function: the three payments are within what was asked
and, together, within the cash `available + income - settlement` (not below zero); the
order is essential, flexible, extra; and `need`, what the accounts must supply, is the
bill plus what was paid less the income, which is between `settlement - income` and the
larger of `available` and `settlement - income`. -/
theorem payments_properties (available : U64) (income settlement : I64)
    (essential flexible extra : U64) :
    books.postings.payments available income settlement essential flexible extra ⦃ p =>
      p.essential.val ≤ essential.val ∧ p.flexible.val ≤ flexible.val ∧
      p.extra.val ≤ extra.val ∧
      p.essential.val + p.flexible.val + p.extra.val
        ≤ cashV available.val income.val settlement.val ∧
      (p.flexible.val ≠ 0 → p.essential = essential) ∧
      (p.extra.val ≠ 0 → p.essential = essential ∧ p.flexible = flexible) ∧
      p.need.val = settlement.val + (p.essential.val + p.flexible.val + p.extra.val : ℕ)
        - income.val ∧
      settlement.val - income.val ≤ p.need.val ∧
      p.need.val ≤ max (available.val : ℤ) (settlement.val - income.val) ⦄ := by
  apply WP.spec_mono (payments_spec available income settlement essential flexible extra)
  rintro p ⟨h1, h2, h3, h4⟩
  have := paid_properties (cashV available.val income.val settlement.val)
    essential.val flexible.val extra.val
  obtain ⟨a, b, c, d, e, f⟩ := this
  have cash : cashV available.val income.val settlement.val
      = (available.val + income.val - settlement.val).toNat := rfl
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, h4, by omega, by omega⟩
  · intro h
    exact UScalar.eq_of_val_eq (by omega)
  · intro h
    exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩

/-! ## The fee, the bill and the clamp -/

/-- The cents in a successful result, none for a fault. -/
def cents : core.result.Result U64 books.postings.Fault → Option ℕ
  | .Ok s => some s.val
  | .Err _ => none

/-- A sum of cents, if it fits. -/
def sumV (a b : ℕ) : Option ℕ := if a + b ≤ top then some (a + b) else none

theorem top_eq : top = U64.max := by unfold top; scalar_tac

theorem sum_spec (a b : U64) :
    books.postings.sum a b ⦃ r => cents r = sumV a.val b.val ∧
      ∀ f, r = .Err f → f = .Range ⦄ := by
  unfold books.postings.sum
  simp only [lift, bind_ok]
  have h := U64.checked_add_bv_spec a b
  cases eq : a.checked_add b with
  | none =>
    rw [eq] at h
    simp only [WP.spec_ok, cents, sumV]
    refine ⟨?_, by simp⟩
    have : ¬ a.val + b.val ≤ top := by rw [top_eq]; simp at h; omega
    simp [this]
  | some z =>
    rw [eq] at h
    simp only [WP.spec_ok, cents, sumV]
    refine ⟨?_, by simp⟩
    have h2 := h.2.1
    have : a.val + b.val ≤ top := by rw [top_eq]; have := z.hBounds; scalar_tac
    simp [this, h2]

/-- The fee on what was traded, sleeve by sleeve. -/
def feeV (stock bond r : ℕ) : Option ℕ :=
  (partV stock r).bind fun a => (partV bond r).bind fun b => sumV a b

private theorem stock_val : books.postings.STOCK.val = 0 := by
  simp [books.postings.STOCK]

private theorem bond_val : books.postings.BOND.val = 1 := by
  simp [books.postings.BOND]

theorem fee_spec (traded : Array U64 2#usize) (r : U64) :
    books.postings.fee traded r ⦃ o => cents o = feeV traded.val[0]! traded.val[1]! r.val ∧
      ∀ f, o = .Err f → f = .Range ⦄ := by
  unfold books.postings.fee
  have len : traded.val.length = 2 := traded.property
  step with Array.index_usize_spec traded books.postings.STOCK (by simp [stock_val, len]) as ⟨x, hx⟩
  have hx0 : traded.val[0]!.val = x.val := by
    rw [hx]; simp [stock_val, len]
  apply WP.spec_bind (part_spec x r)
  intro a ha
  cases a with
  | none =>
    simp only [WP.spec_ok]
    simp only [Option.map_none] at ha
    simp only [cents, feeV, hx0, ← ha]
    simp
  | some a =>
    simp only
    step with Array.index_usize_spec traded books.postings.BOND (by simp [bond_val, len]) as ⟨y, hy⟩
    have hy0 : traded.val[1]!.val = y.val := by
      rw [hy]; simp [bond_val, len]
    apply WP.spec_bind (part_spec y r)
    intro b hb
    cases b with
    | none =>
      simp only [WP.spec_ok]
      simp only [Option.map_none] at hb
      simp only [cents, feeV, hx0, hy0, ← hb, ← ha]
      simp [Option.bind]
    | some b =>
      simp only
      apply WP.spec_mono (sum_spec a b)
      rintro o ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      simp only [Option.map_some] at ha hb
      simp only [feeV, hx0, hy0, ← ha, ← hb, h1]
      simp

/-- The smallest and the largest `i64`. -/
def lo : ℤ := -2 ^ 63
def hi : ℤ := 2 ^ 63 - 1

/-- The whole number held to the range of `i64`. -/
def clampV (x : ℤ) : ℤ := max lo (min hi x)

private theorem max_i64 : (IScalar.cast .I128 core.num.I64.MAX).val = hi := by
  simp [core.num.I64.MAX, IScalar.cast_val_eq, I64.rMax, hi]

private theorem min_i64 : (IScalar.cast .I128 core.num.I64.MIN).val = lo := by
  simp [core.num.I64.MIN, IScalar.cast_val_eq, I64.rMin, lo]

/-- `bill` owing `cents` more is held to the range of `i64`. The sum itself must fit
`i128`: with `cents` at the top of `i128` and a positive bill the translated function
fails, as the Rust would panic on overflow. -/
theorem owe_spec (bill : I64) (c : I128)
    (fits : I128.min ≤ bill.val + c.val ∧ bill.val + c.val ≤ I128.max) :
    books.postings.owe bill c ⦃ r => r.val = clampV (bill.val + c.val) ⦄ := by
  unfold books.postings.owe
  simp only [lift, bind_ok]
  step as ⟨owed, ho⟩
  simp only [icast_val] at ho
  have hM := max_i64
  have hm := min_i64
  split
  · simp only [WP.spec_ok]
    have : owed.val > hi := by scalar_tac
    have : (core.num.I64.MAX).val = hi := by simp [core.num.I64.MAX, I64.rMax, hi]
    simp only [clampV, this]
    unfold lo hi at *
    omega
  · split
    · simp only [WP.spec_ok]
      have : owed.val < lo := by scalar_tac
      have : (core.num.I64.MIN).val = lo := by simp [core.num.I64.MIN, I64.rMin, lo]
      simp only [clampV, this]
      unfold lo hi at *
      omega
    · simp only [WP.spec_ok]
      have h1 : owed.val ≤ hi := by scalar_tac
      have h2 : lo ≤ owed.val := by scalar_tac
      simp only [clampV]
      rw [IScalar.cast_val_eq]
      have e : min IScalarTy.I64.numBits IScalarTy.I128.numBits = 64 := rfl
      rw [e, Int.bmod_eq_of_le] <;> unfold lo hi at * <;> omega

/-- The whole number of cents in a successful result, none for a fault. -/
def signed : core.result.Result I64 books.postings.Fault → Option ℤ
  | .Ok s => some s.val
  | .Err _ => none

/-- The number itself, if it fits `i64`. -/
def narrowV (x : ℤ) : Option ℤ := if lo ≤ x ∧ x ≤ hi then some x else none

theorem narrow_spec (x : I128) :
    books.postings.narrow x ⦃ r => signed r = narrowV x.val ∧ ∀ f, r = .Err f → f = .Range ⦄ := by
  unfold books.postings.narrow
  simp only [lift, bind_ok]
  have hM := max_i64
  have hm := min_i64
  split
  · split
    · have : lo ≤ x.val ∧ x.val ≤ hi := by constructor <;> scalar_tac
      simp only [WP.spec_ok, signed, narrowV, this, and_self, ↓reduceIte]
      refine ⟨?_, by simp⟩
      simp only [Option.some.injEq]
      rw [IScalar.cast_val_eq]
      have e : min IScalarTy.I64.numBits IScalarTy.I128.numBits = 64 := rfl
      rw [e, Int.bmod_eq_of_le] <;> unfold lo hi at * <;> omega
    · have : ¬ (lo ≤ x.val ∧ x.val ≤ hi) := by scalar_tac
      simp [WP.spec_ok, signed, narrowV, this]
  · have : ¬ (lo ≤ x.val ∧ x.val ≤ hi) := by scalar_tac
    simp [WP.spec_ok, signed, narrowV, this]

/-- What of the unfunded cents is owed again: the unfunded cents, at most the positive
settlement. -/
def unpaidV (settlement : ℤ) (unfunded : ℕ) : ℕ := min unfunded settlement.toNat

/-- Of a settlement, the part not already overdue. -/
def freshV (settlement : ℤ) (overdue : ℕ) : ℕ := (settlement - overdue).toNat

/-- Of what is unpaid, the part that was already overdue. -/
def olderV (settlement : ℤ) (overdue unfunded : ℕ) : ℕ :=
  unpaidV settlement unfunded - freshV settlement overdue

theorem carry_spec (bill : I64) (overdue : U64) (settlement : I64) (unfunded : U64) :
    books.postings.carry bill overdue settlement unfunded ⦃ out =>
      (∃ v : U64, out.1 = .Ok v ∧
        (lo ≤ bill.val + unpaidV settlement.val unfunded.val ∧
          bill.val + unpaidV settlement.val unfunded.val ≤ hi) ∧
        v.val = unfunded.val - olderV settlement.val overdue.val unfunded.val ∧
        out.2.1.val = bill.val + unpaidV settlement.val unfunded.val ∧
        out.2.2.val = unpaidV settlement.val unfunded.val) ∨
      (out.1 = .Err .Range ∧
        ¬ (lo ≤ bill.val + unpaidV settlement.val unfunded.val ∧
          bill.val + unpaidV settlement.val unfunded.val ≤ hi) ∧
        out.2.1 = bill ∧ out.2.2 = overdue) ⦄ := by
  unfold books.postings.carry
  simp only [lift, bind_ok]
  obtain ⟨due, hd, hdv⟩ : ∃ d : U64, (if settlement > 0#i64 then Result.ok (IScalar.hcast .U64 settlement)
      else Result.ok 0#u64) = Result.ok d ∧ d.val = settlement.val.toNat := by
    split
    · refine ⟨_, rfl, ?_⟩
      have : settlement.val > 0 := by scalar_tac
      have := settlement.hmax
      simp only [IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq]
      have : settlement.val < 2 ^ 63 := by scalar_tac
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
    · refine ⟨0#u64, rfl, ?_⟩
      have : ¬ settlement.val > 0 := by scalar_tac
      simp
      omega
  rw [hd]
  simp only [bind_ok]
  obtain ⟨unpaid, hu, huv⟩ : ∃ u : U64, (if unfunded < due then Result.ok unfunded else Result.ok due)
      = Result.ok u ∧ u.val = unpaidV settlement.val unfunded.val := by
    split
    · refine ⟨unfunded, rfl, ?_⟩
      have : unfunded.val < due.val := by scalar_tac
      simp only [unpaidV]; omega
    · refine ⟨due, rfl, ?_⟩
      have : ¬ unfunded.val < due.val := by scalar_tac
      simp only [unpaidV]; omega
  rw [hu]
  simp only [bind_ok]
  apply WP.spec_bind (Pₘ := fun f : U64 => f.val = freshV settlement.val overdue.val)
  · split
    · step as ⟨i4, h4⟩
      simp only [icast_val, hcast_val] at h4
      have : settlement.val > overdue.val := by scalar_tac
      simp only [freshV, IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq]
      have : settlement.val < 2 ^ 63 := by scalar_tac
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      rw [h4]
    · simp only [WP.spec_ok, freshV]
      have : ¬ settlement.val > overdue.val := by scalar_tac
      simp
      omega
  intro fresh hfv
  apply WP.spec_bind (Pₘ := fun o : U64 => o.val = olderV settlement.val overdue.val unfunded.val)
  · split
    · step as ⟨o, ho⟩
      have : unpaid.val > fresh.val := by scalar_tac
      simp only [olderV]
      omega
    · simp only [WP.spec_ok, olderV]
      have : ¬ unpaid.val > fresh.val := by scalar_tac
      simp
      omega
  intro older hov
  step as ⟨i4, h4⟩
  simp only [icast_val, hcast_val] at h4
  apply WP.spec_bind (narrow_spec i4)
  rintro r ⟨hr, hf⟩
  have unp : unpaid.val ≤ unfunded.val := by rw [huv]; simp [unpaidV]
  have old : older.val ≤ unpaid.val := by rw [hov, huv]; simp [olderV]
  cases r with
  | Ok v =>
    simp only [signed, narrowV, h4] at hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨i5, h5⟩
    by_cases fits : lo ≤ bill.val + unpaid.val ∧ bill.val + unpaid.val ≤ hi
    · simp only [fits, and_self, ↓reduceIte] at hr
      have hv : v.val = bill.val + unpaid.val := by simpa using hr
      left
      refine ⟨i5, rfl, ?_⟩
      simp only [← huv, ← hov]
      exact ⟨fits.1, fits.2, h5, hv, trivial⟩
    · simp only [fits, ↓reduceIte] at hr
      simp at hr
  | Err e =>
    have : e = .Range := hf e rfl
    subst this
    simp only [signed, narrowV, h4] at hr
    have fits : ¬ (lo ≤ bill.val + unpaid.val ∧ bill.val + unpaid.val ≤ hi) := by
      intro h; simp only [h, and_self, ↓reduceIte] at hr; simp at hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    apply WP.spec_bind (Pₘ := fun r1 => r1 = .Err .Range)
    · apply WP.spec_bind (Pₘ := fun v => v = .Range)
      · exact WP.spec_ok _ |>.mpr rfl
      · intro v hv; subst hv; exact WP.spec_ok _ |>.mpr rfl
    · intro r1 hr1; subst hr1
      apply (WP.spec_ok _).mpr
      right
      exact ⟨rfl, by rw [← huv]; exact fits, rfl, rfl⟩

/-- What the carry settles, in plain numbers: the unfunded cents that are owed again
are at most the unfunded cents and at most the positive settlement; with no positive
settlement nothing is carried and everything unfunded is reported; what is reported is
the unfunded cents not owed again, plus the owed-again cents that were not already
overdue. -/
theorem carry_laws (settlement : ℤ) (overdue unfunded : ℕ) :
    unpaidV settlement unfunded ≤ unfunded ∧
    unpaidV settlement unfunded ≤ settlement.toNat ∧
    (settlement ≤ 0 → unpaidV settlement unfunded = 0 ∧
      unfunded - olderV settlement overdue unfunded = unfunded) ∧
    olderV settlement overdue unfunded ≤ unpaidV settlement unfunded ∧
    unfunded - olderV settlement overdue unfunded =
      (unfunded - unpaidV settlement unfunded) +
        min (unpaidV settlement unfunded) (freshV settlement overdue) ∧
    (settlement ≤ overdue → unfunded - olderV settlement overdue unfunded
      = unfunded - unpaidV settlement unfunded) := by
  simp only [olderV, unpaidV, freshV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try intro h
  all_goals omega

/-- A month of inflation (`inflation` is the month's factor, `rate` for no change) on the
part of the bill not yet overdue: the overdue part is kept, the rest is scaled and
rounded once, keeping its sign. -/
def indexV (bill : ℤ) (overdue inflation : ℕ) : Option ℤ :=
  (partV (bill - overdue).natAbs inflation).bind fun g =>
    narrowV (overdue + if bill - overdue < 0 then -(g : ℤ) else g)

theorem index_bill_spec (bill : I64) (overdue inflation : U64)
    (fits : (bill.val - overdue.val).natAbs * inflation.val ≤ U128.max) :
    books.postings.index_bill bill overdue inflation ⦃ r =>
      signed r = indexV bill.val overdue.val inflation.val ∧ ∀ f, r = .Err f → f = .Range ⦄ := by
  unfold books.postings.index_bill
  simp only [lift, bind_ok]
  step as ⟨fresh, hf⟩
  simp only [icast_val, hcast_val] at hf
  apply WP.spec_bind (Pₘ := fun f1 : I128 => f1.val = |fresh.val|)
  · split
    · step as ⟨n, hn⟩
      have : fresh.val < 0 := by scalar_tac
      rw [abs_of_neg this]; exact hn
    · have : ¬ fresh.val < 0 := by scalar_tac
      simp only [WP.spec_ok]
      rw [abs_of_nonneg (by omega)]
  intro fresh1 h1
  have hsize : (IScalar.hcast .U128 fresh1).val = (bill.val - overdue.val).natAbs := by
    simp only [IScalar.hcast_val_eq, UScalarTy.U128_numBits_eq]
    rw [h1, hf]
    have b1 : -2 ^ 63 ≤ bill.val := by scalar_tac
    have b2 : bill.val < 2 ^ 63 := by scalar_tac
    have o2 : overdue.val < 2 ^ 64 := by scalar_tac
    rcases abs_cases ((bill.val : ℤ) - overdue.val) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
      rw [Int.emod_eq_of_lt (by omega) (by omega)] <;> omega
  step as ⟨i3, h3⟩
  apply WP.spec_bind (ratio_spec i3 _)
  intro o ho
  rw [rate_val] at ho
  have hi3 : i3.val = (bill.val - overdue.val).natAbs * inflation.val := by
    rw [h3, hsize]; simp
  rw [hi3] at ho
  change Option.map (·.val) o = partV _ _ at ho
  cases o with
  | none =>
    simp only
    apply (WP.spec_ok _).mpr
    refine ⟨?_, by simp⟩
    simp only [signed, indexV, ← ho]
    simp
  | some v =>
    simp only
    apply WP.spec_bind (Pₘ := fun g : I128 => g.val = if bill.val - overdue.val < 0 then -(v.val : ℤ) else v.val)
    · split
      · step as ⟨n, hn⟩
        have : fresh.val < 0 := by clear ho hi3 h3 hsize; scalar_tac
        simp only [show bill.val - overdue.val < 0 by omega, ↓reduceIte]
        simpa using hn
      · have : ¬ fresh.val < 0 := by clear ho hi3 h3 hsize; scalar_tac
        simp only [WP.spec_ok]
        simp only [show ¬ bill.val - overdue.val < 0 by omega, ↓reduceIte]
        simp
    intro grown hg
    have gb : -(2 ^ 64 : ℤ) < grown.val ∧ grown.val < 2 ^ 64 := by
      have : v.val < 2 ^ 64 := by clear h1 h3 hi3 ho hg hsize hf fits; scalar_tac
      split_ifs at hg <;> omega
    have ob : overdue.val < 2 ^ 64 := by clear h1 h3 hi3 ho hg hsize hf fits gb; scalar_tac
    step as ⟨i5, h5⟩
    simp only [hcast_val] at h5
    apply WP.spec_mono (narrow_spec i5)
    rintro r ⟨hr, hf'⟩
    refine ⟨?_, hf'⟩
    rw [hr, h5]
    simp only [indexV, ← ho, Option.map_some, Option.bind_some, hg]

/-- Nothing has no part. -/
theorem part_of_zero (r : ℕ) : partV 0 r = some 0 := by
  have ne : rate ≠ 0 := by unfold rate; omega
  simp [partV, ratioV_ne ne, nearest, top]

/-- With no inflation (the factor `rate`) the bill is unchanged, as long as the part
not yet overdue fits `u64`. -/
theorem index_bill_unchanged {bill : ℤ} {overdue : ℕ} (h : (bill - overdue).natAbs ≤ top)
    (hb : lo ≤ bill ∧ bill ≤ hi) : indexV bill overdue rate = some bill := by
  unfold indexV
  rw [part_whole h]
  simp only [Option.bind_some, narrowV]
  have hx : (overdue : ℤ) + (if bill - overdue < 0 then -((bill - overdue).natAbs : ℤ)
      else ((bill - overdue).natAbs : ℤ)) = bill := by
    split_ifs <;> omega
  rw [hx]
  simp [hb]

/-- The overdue part of a bill is never indexed. -/
theorem index_bill_overdue {overdue inflation : ℕ} (h : (overdue : ℤ) ≤ hi) :
    indexV overdue overdue inflation = some overdue := by
  unfold indexV
  simp only [sub_self, Int.natAbs_zero, part_of_zero, Option.bind_some, lt_self_iff_false,
    ↓reduceIte, Nat.cast_zero, add_zero, narrowV]
  have : lo ≤ (overdue : ℤ) := by unfold lo; omega
  simp [this, h]

/-! ## C. The order in which lots are sold -/

/-- A lot's place in the sale order, as a lexicographic triple: cost of a share, the day
acquired, the place it entered the books. -/
def lotKey (a : books.postings.LotKey) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (a.cost.val, toLex (a.day.val, a.entered.val))

/-- The lot `a` is sold before the lot `b`: its key is the greater. -/
def SellsBefore (a b : books.postings.LotKey) : Prop := lotKey b < lotKey a

theorem sells_before_spec (a b : books.postings.LotKey) :
    books.postings.sells_before a b ⦃ r => (r = true ↔ SellsBefore a b) ⦄ := by
  unfold books.postings.sells_before
  simp only [SellsBefore, lotKey, Prod.Lex.toLex_lt_toLex]
  split
  · rename_i h
    have hne : a.cost.val ≠ b.cost.val := by
      intro e; have := UScalar.eq_of_val_eq e; simp [this] at h
    simp only [WP.spec_ok, gt_iff_lt, UScalar.lt_equiv, decide_eq_true_eq]
    omega
  · rename_i h
    have heq : a.cost.val = b.cost.val := by
      by_contra e; apply h; simpa using fun x => e (by rw [x])
    split
    · rename_i h2
      have hne : a.day.val ≠ b.day.val := by
        intro e; have := UScalar.eq_of_val_eq e; simp [this] at h2
      simp only [WP.spec_ok, gt_iff_lt, UScalar.lt_equiv, decide_eq_true_eq]
      omega
    · rename_i h2
      have heq2 : a.day.val = b.day.val := by
        by_contra e; apply h2; simpa using fun x => e (by rw [x])
      simp only [WP.spec_ok, gt_iff_lt, UScalar.lt_equiv, decide_eq_true_eq]
      omega

/-- The sale order never ranks a lot before itself. -/
theorem sellsBefore_irrefl (a : books.postings.LotKey) : ¬ SellsBefore a a := lt_irrefl _

/-- If `a` sells before `b`, then `b` does not sell before `a`. -/
theorem sellsBefore_asymm {a b : books.postings.LotKey} (h : SellsBefore a b) :
    ¬ SellsBefore b a := lt_asymm h

theorem sellsBefore_trans {a b c : books.postings.LotKey} (h : SellsBefore a b)
    (h' : SellsBefore b c) : SellsBefore a c := lt_trans h' h

/-- Lots that entered the books at different places are ordered, and one way only. -/
theorem sellsBefore_total {a b : books.postings.LotKey} (h : a.entered ≠ b.entered) :
    (SellsBefore a b ∧ ¬ SellsBefore b a) ∨ (SellsBefore b a ∧ ¬ SellsBefore a b) := by
  have ne : lotKey a ≠ lotKey b := by
    intro e
    apply h
    have := congrArg (fun k => (ofLex (ofLex k).2).2) e
    exact UScalar.eq_of_val_eq this
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact Or.inr ⟨lt, lt_asymm lt⟩
  · exact Or.inl ⟨gt, lt_asymm gt⟩

/-- The same, for the translated comparison: it gives `false` on a lot against itself,
and for two lots that entered at different places it gives `true` one way only. -/
theorem sells_before_irrefl (a : books.postings.LotKey) :
    books.postings.sells_before a a ⦃ r => r = false ⦄ := by
  apply WP.spec_mono (sells_before_spec a a)
  intro r hr
  cases r with
  | true => exact absurd (hr.mp rfl) (sellsBefore_irrefl a)
  | false => rfl

theorem sells_before_total (a b : books.postings.LotKey) (h : a.entered ≠ b.entered) :
    books.postings.sells_before a b ⦃ r => books.postings.sells_before b a ⦃ s => r ≠ s ⦄ ⦄ := by
  apply WP.spec_mono (sells_before_spec a b)
  intro r hr
  apply WP.spec_mono (sells_before_spec b a)
  intro s hs
  rcases sellsBefore_total h with ⟨x, y⟩ | ⟨x, y⟩
  · have := hr.mpr x
    have : s = false := by cases s; rfl; exact absurd (hs.mp rfl) y
    simp [*]
  · have := hs.mpr x
    have : r = false := by cases r; rfl; exact absurd (hr.mp rfl) y
    simp [*]

end Merrillfront.Simulator.Ledger
