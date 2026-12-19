module

public import Merrillfront.Household.BrokerRounding
public import Merrillfront.Simulator.Ledger.Amounts
public import Merrillfront.Simulator.Tax.Annual

/-!
# The year's arithmetic of the ledger, in whole cents

The Rust module `books::year` keeps a household's tax figures for the year in whole cents:
gains and sale rows by owner and term, payouts divided among the owners, pay in two currencies,
the tax bill, carried losses, and the step-up and deemed sale at a death. Every amount that is
scaled by a price level or an exchange rate goes through one rounding to the nearest cent, ties
to even (`Rounding.nearest`), and an amount that does not fit is refused (`none` or `Err Range`),
never wrapped.

This file proves, for each translated function, what it computes and exactly when it gives no
value (the Rust never panics on the inputs stated). The statements are written against small pure
definitions over `ℕ` and `ℤ` defined here (`scaleU`, `scaledI`, `clampV`, `stepUp`, ...).
Then it proves the properties that matter:

* a step-up moves the basis the stated share of the way, and a whole share gives the value;
* a round trip through real cents is within `(rate + level) / (2 rate)` cents;
* a divided payout sums exactly to the amount;
* the bill agrees with the specification `Merrillfront.Annual` on the range where nothing is
  clamped, and the section on the bill names every difference.

The amounts of `books.postings` (`part`, `convert`, `worth`, `ratio`, `owe`) that these functions
call are proved in `Merrillfront.Simulator.Ledger.Amounts`, which this file imports and uses.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Year

open Merrillfront

def FINE : ℕ := 10000

/-- Same relation between a translated optional value and a pure one. -/
def Same (r : Option (UScalar ty)) (o : Option ℕ) : Prop := r.map (·.val) = o

private theorem times {x y z : U128} (h : x.checked_mul y = some z) :
    z.val = x.val * y.val := by
  have spec := U128.checked_mul_bv_spec x y
  rw [h] at spec
  exact spec.2.1

/-- The product of two `u64` is a `u128`. -/
theorem mul_fits (a b : ℕ) (ha : a ≤ top) (hb : b ≤ top) : a * b ≤ U128.max := by
  have : a * b ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul ha hb
  simp only [top] at *
  rw [U128.max_eq]
  omega

def scaleU (c n d : ℕ) : Option ℕ := ratioV (c * n) d

theorem up128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]; simp; scalar_tac

theorem mul128 (a b : U64) :
    ∃ z, U128.checked_mul (UScalar.cast .U128 a) (UScalar.cast .U128 b) = some z ∧
      z.val = a.val * b.val := by
  have fit := mul_fits a.val b.val (by simp only [top]; scalar_tac) (by simp only [top]; scalar_tac)
  have := U128.checked_mul_bv_spec (UScalar.cast .U128 a) (UScalar.cast .U128 b)
  cases h : U128.checked_mul (UScalar.cast .U128 a) (UScalar.cast .U128 b) with
  | none => rw [h] at this; simp at this; omega
  | some z => rw [h] at this; exact ⟨z, rfl, by simpa [up128] using this.2.1⟩

theorem to_u64_spec (n : Option U128) :
    books.year.to_u64 n ⦃ r => Same r (n.bind fun q => if q.val ≤ top then some q.val else none) ⦄ := by
  unfold books.year.to_u64
  cases n with
  | none => simp [Same]
  | some q =>
    have := Merrillfront.Simulator.Ledger.to_u64_spec q
    unfold books.postings.to_u64 at this
    exact this

theorem nearest_to_u64 (n d : U128) :
    (do let o ← books.rounding.nearest n d; books.year.to_u64 o) ⦃ r => Same r (ratioV n.val d.val) ⦄ := by
  by_cases h : d.val = 0
  · have : d = 0#u128 := UScalar.eq_of_val_eq (by simpa using h)
    subst this
    simp [books.rounding.nearest, ratioV, Same, books.year.to_u64]
  · have pos : 0 < d.val := Nat.pos_of_ne_zero h
    apply WP.spec_bind (Rounding.nearest_spec n d pos)
    rintro (_|q) ⟨v, hv, hq⟩
    · simp at hv
    · simp only [Option.some.injEq] at hv
      subst hv
      apply WP.spec_mono (to_u64_spec (some q))
      intro r hr
      simpa [ratioV, h, hq, Same] using hr

theorem scale_u_spec (c n d : U64) :
    books.year.scale_u c n d ⦃ r => Same r (scaleU c.val n.val d.val) ⦄ := by
  unfold books.year.scale_u
  simp only [lift, bind_ok]
  obtain ⟨z, hz, hv⟩ := mul128 c n
  rw [hz]
  have := nearest_to_u64 z (UScalar.cast .U128 d)
  simpa [scaleU, hv, up128] using this


/-! ### Casts between the widths -/

theorem i128_of_i64 (x : I64) : (IScalar.cast .I128 x).val = x.val := by
  have := IScalar.cast_inBounds_spec .I128 x (by scalar_tac)
  rw [lift, WP.spec_ok] at this; exact this

theorem i128_of_u64 (x : U64) : (UScalar.hcast .I128 x).val = x.val := by
  have := UScalar.hcast_inBounds_spec .I128 x (by scalar_tac)
  rw [lift, WP.spec_ok] at this; exact this

theorem i64_of_i128 (x : I128) (h : Ledger.lo ≤ x.val ∧ x.val ≤ Ledger.hi) :
    (IScalar.cast .I64 x).val = x.val := by
  have := IScalar.cast_inBounds_spec .I64 x (by simp only [Ledger.lo, Ledger.hi] at h; scalar_tac)
  rw [lift, WP.spec_ok] at this; exact this

theorem i64_of_u64 (x : U64) (h : x.val ≤ Ledger.hi) : (UScalar.hcast .I64 x).val = x.val := by
  have := UScalar.hcast_inBounds_spec .I64 x (by simp only [Ledger.hi] at h; scalar_tac)
  rw [lift, WP.spec_ok] at this; exact this

theorem u64_of_i128 (x : I128) (h : 0 ≤ x.val ∧ x.val ≤ top) : (IScalar.hcast .U64 x).val = x.val := by
  have := IScalar.hcast_inBounds_spec .U64 x (by simp only [top] at h; scalar_tac)
  rw [lift, WP.spec_ok] at this; exact this

theorem i128_max : (IScalar.cast .I128 core.num.I64.MAX).val = Ledger.hi := by decide +kernel
theorem i128_min : (IScalar.cast .I128 core.num.I64.MIN).val = Ledger.lo := by decide +kernel

theorem i64_max : core.num.I64.MAX.val = Ledger.hi := by decide +kernel
theorem i64_min : core.num.I64.MIN.val = Ledger.lo := by decide +kernel

/-- Both clamps (`clamp` and the end of `owe`) test against the `i64` bounds in `i128`. -/
theorem clamp_tail (x : I128) :
    (if x > IScalar.cast .I128 core.num.I64.MAX then Result.ok core.num.I64.MAX
      else if x < IScalar.cast .I128 core.num.I64.MIN then Result.ok core.num.I64.MIN
      else Result.ok (IScalar.cast .I64 x) : Result I64) ⦃ r => r.val = clampV x.val ⦄ := by
  have hM := i128_max
  have hm := i128_min
  split
  · rename_i h
    have : (IScalar.cast .I128 core.num.I64.MAX).val < x.val := by scalar_tac
    simp only [WP.spec_ok, i64_max, clampV]; simp only [Ledger.hi, Ledger.lo] at *; omega
  · split
    · rename_i h1 h2
      have : x.val < (IScalar.cast .I128 core.num.I64.MIN).val := by scalar_tac
      simp only [WP.spec_ok, i64_min, clampV]; simp only [Ledger.hi, Ledger.lo] at *; omega
    · rename_i h1 h2
      have : x.val ≤ (IScalar.cast .I128 core.num.I64.MAX).val := by scalar_tac
      have : (IScalar.cast .I128 core.num.I64.MIN).val ≤ x.val := by scalar_tac
      simp only [WP.spec_ok, clampV]
      rw [i64_of_i128 x (by simp only [Ledger.hi, Ledger.lo] at *; omega)]
      simp only [Ledger.hi, Ledger.lo] at *
      omega

theorem clamp_spec (x : I128) :
    books.year.clamp x ⦃ r => r.val = clampV x.val ⦄ := by
  unfold books.year.clamp
  simp only [lift, bind_ok]
  exact clamp_tail x

/-- Signed cents times `n` over `d`, to the nearest cent, ties to even; none when `d = 0`
or the size passes `i64`. -/
def scaledI (c : ℤ) (n d : ℕ) : Option ℤ :=
  match scaleU c.natAbs n d with
  | none => none
  | some q => if (q : ℤ) > Ledger.hi then none else some (if c < 0 then -(q : ℤ) else q)

theorem abs128 (cents : I64) :
    (if cents < 0#i64 then (do let i1 ← lift (IScalar.cast .I128 cents); -. i1)
      else Result.ok (IScalar.cast .I128 cents) : Result I128) ⦃ i => i.val = |cents.val| ⦄ := by
  split
  · rename_i h
    simp only [lift, bind_ok]
    have : cents.val < 0 := by scalar_tac
    step with IScalar.neg_step as ⟨r, hr⟩
    rw [hr, i128_of_i64, abs_of_neg this]
  · rename_i h
    have : 0 ≤ cents.val := by scalar_tac
    simp [WP.spec_ok, abs_of_nonneg this]

theorem scaled_spec (cents : I64) (n d : U64) :
    books.year.scaled cents n d ⦃ r => r.map (·.val) = scaledI cents.val n.val d.val ⦄ := by
  unfold books.year.scaled
  apply WP.spec_bind (abs128 cents)
  intro i hi
  rw [Int.abs_eq_natAbs] at hi
  have hb : cents.val.natAbs ≤ 2 ^ 63 := by scalar_tac
  have hs := IScalar.hcast_inBounds_spec .U64 i (by scalar_tac)
  rw [lift, WP.spec_ok] at hs
  simp only [lift, bind_ok]
  have hsz : (IScalar.hcast .U64 i).val = cents.val.natAbs := by omega
  apply WP.spec_bind (scale_u_spec (IScalar.hcast .U64 i) n d)
  rintro (_|q) hq
  · simp only [hsz, Same] at hq
    simp [WP.spec_ok, scaledI, ← hq]
  · simp only [hsz, Same] at hq
    simp only [scaledI, ← hq, Option.map_some]
    have hM : (IScalar.hcast .U64 core.num.I64.MAX).val = Ledger.hi.toNat := by decide +kernel
    split
    · rename_i h
      have : Ledger.hi < q.val := by
        have : (IScalar.hcast .U64 core.num.I64.MAX).val < q.val := by scalar_tac
        simp only [Ledger.hi] at *; omega
      simp [WP.spec_ok, this]
    · rename_i h
      have hq' : ¬ Ledger.hi < q.val := by
        have : q.val ≤ (IScalar.hcast .U64 core.num.I64.MAX).val := by scalar_tac
        simp only [Ledger.hi] at *; omega
      have hq'' : q.val ≤ Ledger.hi := not_lt.mp hq'
      split
      · rename_i hn
        have hn' : cents.val < 0 := by scalar_tac
        have := i64_of_u64 q (by simp only [Ledger.hi] at *; omega)
        step with IScalar.neg_step as ⟨r, hr⟩
        simp [hr, this, hn']
      · rename_i hn
        have hn' : ¬ cents.val < 0 := by scalar_tac
        have := i64_of_u64 q hq''
        simp [WP.spec_ok, this, hn']

/-- What a fallible function returns, against the pure value: `Ok` with that value,
or `Err Range` exactly when the pure value is none. -/
def Got (f : α → β) (r : core.result.Result α books.postings.Fault) (o : Option β) : Prop :=
  match r, o with
  | .Ok v, some n => f v = n
  | .Err .Range, none => True
  | _, _ => False

theorem got_none {α β : Type} {f : α → β} {o : Option β} (h : Option.map f none = o) :
    Got f (.Err .Range) o := by
  subst h; trivial

theorem got_some {α β : Type} {f : α → β} {v : α} {o : Option β} (h : Option.map f (some v) = o) :
    Got f (.Ok v) o := by
  subst h; rfl

theorem got_ok {α β : Type} {f : α → β} {v : α} {o : Option β} (h : Got f (.Ok v) o) :
    o = some (f v) := by
  cases o <;> simp_all [Got]

theorem got_err {α β : Type} {f : α → β} {e : books.postings.Fault} {o : Option β}
    (h : Got f (.Err e) o) : e = .Range ∧ o = none := by
  cases e <;> cases o <;> simp_all [Got]

theorem rate64_val : (UScalar.cast .U64 books.postings.RATE).val = rate := by
  decide +kernel

/-! ### Scaled amounts -/

def deflate (c : ℤ) (level : ℕ) : Option ℤ := scaledI c rate level
def inflate (c : ℤ) (level : ℕ) : Option ℤ := scaledI c level rate
def deflateAt (c : ℤ) (rate level : ℕ) : Option ℤ := scaledI c rate level
def deflateU (c level : ℕ) : Option ℕ := scaleU c rate level
def inflateU (c level : ℕ) : Option ℕ := scaleU c level rate

theorem deflate_spec (c : I64) (level : U64) :
    books.year.deflate c level ⦃ r => r.map (·.val) = deflate c.val level.val ⦄ := by
  unfold books.year.deflate
  simp only [lift, bind_ok]
  have := scaled_spec c (UScalar.cast .U64 books.postings.RATE) level
  simpa [deflate, rate64_val] using this

theorem inflate_spec (c : I64) (level : U64) :
    books.year.inflate c level ⦃ r => r.map (·.val) = inflate c.val level.val ⦄ := by
  unfold books.year.inflate
  simp only [lift, bind_ok]
  have := scaled_spec c level (UScalar.cast .U64 books.postings.RATE)
  simpa [inflate, rate64_val] using this

theorem deflate_at_spec (c : I64) (rate level : U64) :
    books.year.deflate_at c rate level ⦃ r => r.map (·.val) = deflateAt c.val rate.val level.val ⦄ :=
  scaled_spec c rate level

theorem deflate_u_spec (c level : U64) :
    books.year.deflate_u c level ⦃ r => Same r (deflateU c.val level.val) ⦄ := by
  unfold books.year.deflate_u
  simp only [lift, bind_ok]
  have := scale_u_spec c (UScalar.cast .U64 books.postings.RATE) level
  simpa [deflateU, rate64_val] using this

theorem inflate_u_spec (c level : U64) :
    books.year.inflate_u c level ⦃ r => Same r (inflateU c.val level.val) ⦄ := by
  unfold books.year.inflate_u
  simp only [lift, bind_ok]
  have := scale_u_spec c level (UScalar.cast .U64 books.postings.RATE)
  simpa [inflateU, rate64_val] using this

theorem prorate_spec (c : U64) (month : U32) :
    books.year.prorate c month ⦃ r => Same r (scaleU c.val month.val 12) ⦄ := by
  unfold books.year.prorate
  have h := UScalar.cast_inBounds_spec .U64 month (by scalar_tac)
  rw [lift, WP.spec_ok] at h
  simp only [lift, bind_ok]
  have := scale_u_spec c (UScalar.cast .U64 month) 12#u64
  simpa [h] using this

/-! ### Sums, gains and the bill -/

/-- A product that fits a `u64`. -/
def mulP (a b : ℕ) : Option ℕ := if a * b ≤ top then some (a * b) else none

theorem u64max_eq : top = U64.max := by simp [top, U64.max_eq]

theorem checked_add_same (a b : U64) : Same (U64.checked_add a b) (sumV a.val b.val) := by
  have h := U64.checked_add_bv_spec a b
  cases e : U64.checked_add a b with
  | none =>
    rw [e] at h
    have : ¬ a.val + b.val ≤ top := by rw [u64max_eq]; omega
    simp [Same, sumV, this]
  | some z =>
    rw [e] at h
    have : a.val + b.val ≤ top := by rw [u64max_eq]; omega
    simp [Same, sumV, this, h.2.1]

theorem checked_mul_same (a b : U64) : Same (U64.checked_mul a b) (mulP a.val b.val) := by
  have h := U64.checked_mul_bv_spec a b
  cases e : U64.checked_mul a b with
  | none =>
    rw [e] at h
    have : ¬ a.val * b.val ≤ top := by rw [u64max_eq]; omega
    simp [Same, mulP, this]
  | some z =>
    rw [e] at h
    have : a.val * b.val ≤ top := by rw [u64max_eq]; omega
    simp [Same, mulP, this, h.2.1]

theorem add_spec (a b : U64) :
    books.year.add a b ⦃ r => Got (·.val) r (sumV a.val b.val) ⦄ := by
  unfold books.year.add
  simp only [lift, bind_ok]
  have := checked_add_same a b
  cases e : U64.checked_add a b with
  | none => rw [e] at this; simp only [Same, Option.map_none] at this; simp [WP.spec_ok, Got, ← this]
  | some z => rw [e] at this; simp only [Same, Option.map_some] at this; simp [WP.spec_ok, Got, ← this]

/-- The gain of a sale, held to the range of the tally. -/
def gainOf (proceeds cost : ℕ) : ℤ := clampV ((proceeds : ℤ) - cost)

theorem gain_of_spec (p c : U64) :
    books.year.gain_of p c ⦃ r => r.val = gainOf p.val c.val ⦄ := by
  unfold books.year.gain_of
  simp only [lift, bind_ok]
  have hp := i128_of_u64 p
  have hc := i128_of_u64 c
  step with IScalar.sub_spec (x := UScalar.hcast .I128 p) (y := UScalar.hcast .I128 c)
    (by rw [hp, hc]; scalar_tac) (by rw [hp, hc]; scalar_tac) as ⟨d, hd⟩
  apply WP.spec_mono (clamp_spec d)
  intro r hr
  rw [hr, hd, hp, hc, gainOf]

/-- A sale's gain is the exact difference of proceeds and cost unless that passes the range
of a signed tally, where it stops at the edge. -/
theorem gain_of_exact (p c : U64) :
    books.year.gain_of p c ⦃ r => (-2 ^ 63 ≤ (p.val : ℤ) - c.val → (p.val : ℤ) - c.val ≤ 2 ^ 63 - 1 →
      r.val = (p.val : ℤ) - c.val) ⦄ := by
  apply WP.spec_mono (gain_of_spec p c)
  intro r hr h1 h2
  rw [hr, gainOf, clampV, Ledger.lo, Ledger.hi]
  omega

/-- The difference is not always in range: a gain of `2^63` cents is clamped. -/
theorem gain_of_clamps :
    books.year.gain_of 9223372036854775808#u64 0#u64 ⦃ r => r.val = Ledger.hi ⦄ := by
  apply WP.spec_mono (gain_of_spec 9223372036854775808#u64 0#u64)
  intro r hr
  rw [hr, gainOf, clampV, Ledger.lo, Ledger.hi]
  simp

theorem fine_val : books.year.FINE.val = FINE := by
  unfold books.year.FINE; decide +kernel

def deflateFine (c level : ℕ) : Option ℕ := (mulP c FINE).bind (deflateU · level)

theorem deflate_fine_spec (c level : U64) :
    books.year.deflate_fine c level ⦃ r => Same r (deflateFine c.val level.val) ⦄ := by
  unfold books.year.deflate_fine
  simp only [lift, bind_ok]
  have := checked_mul_same c books.year.FINE
  rw [fine_val] at this
  cases e : U64.checked_mul c books.year.FINE with
  | none =>
    rw [e] at this
    simp only [Same, Option.map_none] at this
    simp [WP.spec_ok, Same, deflateFine, ← this]
  | some z =>
    rw [e] at this
    simp only [Same, Option.map_some] at this
    simpa [deflateFine, ← this] using deflate_u_spec z level

theorem nearest_le (n d : ℕ) : Rounding.nearest n d ≤ n / d + 1 := by
  simp only [Rounding.nearest]; split <;> omega

/-- A year's tally in whole real cents, from the fine units. It never fails. -/
theorem whole_spec (fine : U64) :
    books.year.whole fine ⦃ r => r.val = Rounding.nearest fine.val FINE ⦄ := by
  unfold books.year.whole
  simp only [lift, bind_ok]
  have hf : (UScalar.cast .U128 books.year.FINE).val = FINE := by
    unfold books.year.FINE; decide +kernel
  have pos : 0 < (UScalar.cast .U128 books.year.FINE).val := by rw [hf]; simp [FINE]
  apply WP.spec_bind (Rounding.nearest_spec (UScalar.cast .U128 fine) _ pos)
  rintro (_|q) ⟨v, hv, hq⟩
  · simp at hv
  · simp only [Option.some.injEq] at hv
    subst hv
    rw [up128, hf] at hq
    have small := nearest_le fine.val FINE
    have : q.val < 2 ^ 64 := by
      have : fine.val ≤ top := by simp only [top]; scalar_tac
      simp only [FINE, top] at *; omega
    have hc := UScalar.cast_inBounds_spec .U64 q (by scalar_tac)
    rw [lift, WP.spec_ok] at hc
    simp [WP.spec_ok, hc, hq]

/-- The tax the return makes the household owe, by what is assessed. -/
def liab (total gains : ℤ) (prepaid includeSales : Bool) : ℤ :=
  if prepaid then (if includeSales then total else clampV (total - gains))
  else if includeSales then gains else 0

theorem liability_spec (total gains : I64) (prepaid includeSales : Bool) :
    books.year.liability total gains prepaid includeSales ⦃ r =>
      r.val = liab total.val gains.val prepaid includeSales ⦄ := by
  unfold books.year.liability
  cases prepaid <;> cases includeSales <;> simp [liab, WP.spec_ok, lift, bind_ok]
  have h1 := i128_of_i64 total
  have h2 := i128_of_i64 gains
  step with IScalar.sub_spec (x := IScalar.cast .I128 total) (y := IScalar.cast .I128 gains)
    (by rw [h1, h2]; scalar_tac) (by rw [h1, h2]; scalar_tac) as ⟨d, hd⟩
  apply WP.spec_mono (clamp_spec d)
  intro r hr
  rw [hr, hd, h1, h2]

/-- What remains due after the prepayments. -/
def dueP (liability : ℤ) (prepaid : ℕ) : ℤ := clampV (liability - prepaid)

theorem due_spec (l : I64) (prepaid : U64) :
    books.year.due l prepaid ⦃ r => r.val = dueP l.val prepaid.val ⦄ := by
  unfold books.year.due
  simp only [lift, bind_ok]
  have h1 := i128_of_i64 l
  have h2 := i128_of_u64 prepaid
  step with IScalar.sub_spec (x := IScalar.cast .I128 l) (y := UScalar.hcast .I128 prepaid)
    (by rw [h1, h2]; scalar_tac) (by rw [h1, h2]; scalar_tac) as ⟨d, hd⟩
  apply WP.spec_mono (clamp_spec d)
  intro r hr
  rw [hr, hd, h1, h2, dueP]

/-! ### Currency, carried losses and the bill -/

def postBill (bill : ℤ) (due : ℤ) (level : ℕ) : Option ℤ :=
  (inflate due level).map (fun v => clampV (bill + v))

theorem post_bill_spec (bill due : I64) (level : U64) :
    books.year.post_bill bill due level ⦃ r =>
      Got (·.val) r (postBill bill.val due.val level.val) ⦄ := by
  unfold books.year.post_bill
  apply WP.spec_bind (inflate_spec due level)
  rintro (_|v) h
  · exact (WP.spec_ok _).mpr (got_none (by simp [postBill, ← h]))
  · simp only [lift, bind_ok]
    have hv := i128_of_i64 v
    have small : (IScalar.cast .I128 v).val.natAbs ≤ 2 ^ 64 := by rw [hv]; scalar_tac
    have fits : I128.min ≤ bill.val + (IScalar.cast .I128 v).val ∧
        bill.val + (IScalar.cast .I128 v).val ≤ I128.max := by
      have := bill.hBounds
      constructor <;> scalar_tac
    apply WP.spec_bind (owe_spec bill (IScalar.cast .I128 v) fits)
    intro r hr
    simp only [Option.map_some] at h
    exact (WP.spec_ok _).mpr (got_some (by simp [postBill, ← h, hr, hv]))

def carryUs (real level : ℕ) : Option ℕ := inflateU real level
def carryCanadian (real level fx : ℕ) : Option ℕ := scaleU real level fx
def realUs (nominal level : ℕ) : Option ℕ := deflateU nominal level
def realCanadianInUs (nominal level fx : ℕ) : Option ℕ := scaleU nominal fx level
def spreadReal (cents years level : ℕ) : Option ℕ := (mulP years level).bind (scaleU cents rate ·)

theorem carry_us_spec (real level : U64) :
    books.year.carry_us real level ⦃ r => Got (·.val) r (carryUs real.val level.val) ⦄ := by
  unfold books.year.carry_us
  apply WP.spec_bind (inflate_u_spec real level)
  rintro (_|v) h
  · exact (WP.spec_ok _).mpr (got_none h)
  · exact (WP.spec_ok _).mpr (got_some h)

theorem carry_canadian_spec (real level fx : U64) :
    books.year.carry_canadian real level fx ⦃ r =>
      Got (·.val) r (carryCanadian real.val level.val fx.val) ⦄ := by
  unfold books.year.carry_canadian
  apply WP.spec_bind (scale_u_spec real level fx)
  rintro (_|v) h
  · exact (WP.spec_ok _).mpr (got_none h)
  · exact (WP.spec_ok _).mpr (got_some h)

theorem real_us_spec (nominal level : U64) :
    books.year.real_us nominal level ⦃ r => Got (·.val) r (realUs nominal.val level.val) ⦄ := by
  unfold books.year.real_us
  apply WP.spec_bind (deflate_u_spec nominal level)
  rintro (_|v) h
  · exact (WP.spec_ok _).mpr (got_none h)
  · exact (WP.spec_ok _).mpr (got_some h)

theorem real_canadian_in_us_spec (nominal level fx : U64) :
    books.year.real_canadian_in_us nominal level fx ⦃ r =>
      Got (·.val) r (realCanadianInUs nominal.val level.val fx.val) ⦄ := by
  unfold books.year.real_canadian_in_us
  apply WP.spec_bind (scale_u_spec nominal fx level)
  rintro (_|v) h
  · exact (WP.spec_ok _).mpr (got_none h)
  · exact (WP.spec_ok _).mpr (got_some h)

theorem spread_real_spec (cents years level : U64) :
    books.year.spread_real cents years level ⦃ r =>
      Got (·.val) r (spreadReal cents.val years.val level.val) ⦄ := by
  unfold books.year.spread_real
  simp only [lift, bind_ok]
  have := checked_mul_same years level
  cases e : U64.checked_mul years level with
  | none =>
    rw [e] at this
    simp only [Same, Option.map_none] at this
    simp [Got, WP.spec_ok, spreadReal, ← this]
  | some den =>
    rw [e] at this
    simp only [Same, Option.map_some] at this
    simp only 
    apply WP.spec_bind (scale_u_spec cents (UScalar.cast .U64 books.postings.RATE) den)
    simp only [rate64_val]
    rintro (_|v) h
    · exact (WP.spec_ok _).mpr (got_none (by simp only [spreadReal, ← this, Option.bind_some]; exact h))
    · exact (WP.spec_ok _).mpr (got_some (by simp only [spreadReal, ← this, Option.bind_some]; exact h))

/-- A year's real sale row `[US, Canadian]` from the nominal one. -/
def realRow (us ca : ℤ) (level fx : ℕ) : Option (List ℤ) :=
  match deflate us level, deflateAt ca fx level with
  | some x, some y => some [x, y]
  | _, _ => none

theorem real_row_spec (row : Array I64 2#usize) (us ca : I64) (hrow : row.val = [us, ca])
    (level fx : U64) :
    books.year.real_row row level fx ⦃ r =>
      Got (fun a => a.val.map (·.val)) r (realRow us.val ca.val level.val fx.val) ⦄ := by
  unfold books.year.real_row
  step as ⟨i, hi⟩
  apply WP.spec_bind (deflate_spec i level)
  rintro (_|v) h
  · simp only [hrow] at hi
    simp at hi; subst hi
    exact (WP.spec_ok _).mpr (got_none (by simp only [Option.map_none] at h; simp [realRow, ← h]))
  · step as ⟨i1, hi1⟩
    apply WP.spec_bind (deflate_at_spec i1 fx level)
    rintro (_|w) h1
    · simp only [hrow] at hi hi1
      simp at hi hi1; subst hi hi1
      exact (WP.spec_ok _).mpr (got_none (by simp only [Option.map_some, Option.map_none] at h h1; simp [realRow, ← h, ← h1]))
    · simp only [hrow] at hi hi1
      simp at hi hi1; subst hi hi1
      exact (WP.spec_ok _).mpr (got_some (by simp only [Option.map_some] at h h1; simp [realRow, ← h, ← h1]))

/-! ### Currency conversions -/

def credit (usd cad fx : ℕ) : Option ℕ := (partV cad fx).bind (sumV usd ·)

theorem to_usd_spec (cad fx : U64) :
    books.year.to_usd cad fx ⦃ r => Got (·.val) r (partV cad.val fx.val) ⦄ := by
  unfold books.year.to_usd
  apply WP.spec_bind (part_spec cad fx)
  rintro (_|v) h
  · exact (WP.spec_ok _).mpr (got_none h)
  · exact (WP.spec_ok _).mpr (got_some h)

theorem to_cad_spec (usd fx : U64) :
    books.year.to_cad usd fx ⦃ r => Got (·.val) r (convertV usd.val fx.val) ⦄ := by
  unfold books.year.to_cad
  apply WP.spec_bind (convert_spec usd fx)
  rintro (_|v) h
  · exact (WP.spec_ok _).mpr (got_none h)
  · exact (WP.spec_ok _).mpr (got_some h)

theorem credit_spec (usd cad fx : U64) :
    books.year.credit usd cad fx ⦃ r => Got (·.val) r (credit usd.val cad.val fx.val) ⦄ := by
  unfold books.year.credit
  apply WP.spec_bind (part_spec cad fx)
  rintro (_|v) h
  · exact (WP.spec_ok _).mpr (got_none (by simp only [Option.map_none] at h; simp only [credit, ← h, Option.bind_none, Option.map_none]))
  · simp only [Option.map_some] at h
    apply WP.spec_mono (add_spec usd v)
    intro r hr
    simpa only [credit, ← h, Option.bind_some] using hr

/-! ### The step-up at a death -/

/-- A part of an amount never rounds past the amount. -/
theorem nearest_mul_le (a s D : ℕ) (hs : s ≤ D) (pos : 0 < D) : Rounding.nearest (a * s) D ≤ a := by
  have hq : a * s / D ≤ a := Nat.div_le_of_le_mul (by nlinarith)
  have hm := Nat.mod_add_div (a * s) D
  have hr : a * s % D < D := Nat.mod_lt _ pos
  simp only [Rounding.nearest]
  split
  · rename_i h
    by_cases hlt : a * s / D < a
    · omega
    · have heq : a * s / D = a := by omega
      have hge : a * D ≤ a * s := by
        have := Nat.div_mul_le_self (a * s) D
        rw [heq] at this; nlinarith
      have : a * s ≤ a * D := Nat.mul_le_mul_left a hs
      have : a * s % D = 0 := by
        have : a * s = a * D := by omega
        rw [this]; simp
      omega
  · exact hq

/-- The basis moves from `b` toward `v` by the share `s / rate`, rounded to the nearest
cent; everything moves when the share is whole. -/
def stepUp (b v s : ℕ) : ℕ :=
  if rate ≤ s then v
  else if b ≤ v then b + Rounding.nearest ((v - b) * s) rate
  else b - Rounding.nearest ((b - v) * s) rate

theorem ratio_some (n d : ℕ) (hd : 0 < d) (h : Rounding.nearest n d ≤ top) :
    ratioV n d = some (Rounding.nearest n d) := by
  simp [ratioV_ne hd.ne', h]

/-- One rounding is within half of the divisor, in the form used below. -/
theorem nearest_err (n d : ℕ) (pos : 0 < d) :
    2 * |(Rounding.nearest n d : ℤ) * d - n| ≤ d := by
  have := nearest_within_half n d pos
  rw [mul_comm (Rounding.nearest n d : ℤ)]
  omega

/-- A step-up never fails: the share of the difference is at most the difference. -/
theorem step_up_spec (basis value share : U64) :
    books.year.step_up basis value share ⦃ r =>
      ∃ x, r = some x ∧ x.val = stepUp basis.val value.val share.val ⦄ := by
  unfold books.year.step_up
  simp only [lift, bind_ok]
  have hrate : books.postings.RATE.val = rate := by simp [books.postings.RATE, rate]
  have hb : basis.val ≤ top := by simp only [top]; scalar_tac
  have hv : value.val ≤ top := by simp only [top]; scalar_tac
  have hsh : (UScalar.cast .U128 share).val = share.val := up128 share
  have rpos : 0 < rate := by simp [rate]
  split
  · rename_i h
    have : rate ≤ share.val := by
      have : books.postings.RATE.val ≤ (UScalar.cast .U128 share).val := by scalar_tac
      omega
    simp [WP.spec_ok, stepUp, this]
  · rename_i h
    have hlt : ¬ rate ≤ share.val := by
      intro h'; apply h; scalar_tac
    have hsr : share.val ≤ rate := by omega
    split
    · rename_i hbv
      have hbv : basis.val ≤ value.val := by scalar_tac
      step with U64.sub_spec hbv as ⟨d, hd, _⟩
      have small := nearest_mul_le d.val share.val rate hsr rpos
      have dle : d.val ≤ top := by simp only [top]; scalar_tac
      have hr := ratio_some (d.val * share.val) rate rpos (by omega)
      apply WP.spec_bind (part_spec d share)
      rintro (_|up) h1
      · simp [partV, hr] at h1
      · simp only [Option.map_some, partV, hr, Option.some.injEq] at h1
        have hs := checked_add_same basis up
        have hadd : sumV basis.val up.val = some (basis.val + up.val) := by
          simp [sumV, show basis.val + up.val ≤ top by omega]
        rw [hadd] at hs
        cases e : U64.checked_add basis up with
        | none => rw [e] at hs; simp [Same] at hs
        | some z =>
          dsimp only
          rw [e] at hs ⊢
          simp only [Same, Option.map_some, Option.some.injEq] at hs
          refine (WP.spec_ok _).mpr ⟨z, rfl, ?_⟩
          simp only [stepUp, hlt, hbv, ite_false, ite_true]
          rw [hs, h1, hd]
    · rename_i hbv
      have hbv : value.val < basis.val := by scalar_tac
      step with U64.sub_spec hbv.le as ⟨d, hd, _⟩
      have small := nearest_mul_le d.val share.val rate hsr rpos
      have dle : d.val ≤ top := by simp only [top]; scalar_tac
      have hr := ratio_some (d.val * share.val) rate rpos (by omega)
      apply WP.spec_bind (part_spec d share)
      rintro (_|dn) h1
      · simp [partV, hr] at h1
      · simp only [Option.map_some, partV, hr, Option.some.injEq] at h1
        have : dn.val ≤ basis.val := by omega
        step with U64.sub_spec this as ⟨z, hz, _⟩
        refine ⟨z, rfl, ?_⟩
        have hnb : ¬ basis.val ≤ value.val := by omega
        simp only [stepUp, hlt, hnb, ite_false]
        rw [hz, h1, hd]

/-! ### The error of a scaled amount and the round trip through real cents -/

/-- Whenever a scaled amount is returned, the divisor is positive and the amount is within
half a cent of the exact quotient: `2 |z d − c n| ≤ d`. -/
theorem scaledI_err {c : ℤ} {n d : ℕ} {z : ℤ} (h : scaledI c n d = some z) :
    0 < d ∧ 2 * |z * d - c * n| ≤ d := by
  unfold scaledI scaleU ratioV at h
  by_cases hd : d = 0
  · simp [hd] at h
  · have pos : 0 < d := Nat.pos_of_ne_zero hd
    simp only [hd, ↓reduceIte] at h
    split at h
    · simp at h
    · rename_i q hq
      split at hq
      · simp only [Option.some.injEq] at hq
        subst hq
        have e := nearest_err (c.natAbs * n) d pos
        refine ⟨pos, ?_⟩
        split at h
        · simp at h
        · simp only [Option.some.injEq] at h
          by_cases hc : c < 0
          · simp only [hc, ↓reduceIte] at h
            rw [← h]
            have : (c.natAbs : ℤ) = -c := Int.ofNat_natAbs_of_nonpos hc.le
            have h2 : (-(Rounding.nearest (c.natAbs * n) d : ℤ)) * d - c * n
                = -((Rounding.nearest (c.natAbs * n) d : ℤ) * d - (c.natAbs : ℤ) * n) := by
              rw [this]; ring
            rw [h2, abs_neg]; exact_mod_cast e
          · simp only [hc, ↓reduceIte] at h
            rw [← h]
            have : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg (not_lt.mp hc)
            rw [← this]; exact_mod_cast e
      · simp at hq

/-- A round trip through real cents: deflating then indexing again at the same level moves
an amount by at most `(rate + level) / (2 rate)` cents, that is `2 · rate · |back − start| ≤ rate + level`.
It is within a cent while the level is at most `rate` (prices have not risen above the start)
and grows with the level beyond it, since a real cent then stands for more than one nominal cent. -/
theorem round_trip_pure {c x y : ℤ} {level : ℕ} (h1 : deflate c level = some x)
    (h2 : inflate x level = some y) : 2 * rate * |y - c| ≤ rate + level := by
  obtain ⟨_, e1⟩ := scaledI_err h1
  obtain ⟨_, e2⟩ := scaledI_err h2
  have hR : (0 : ℤ) < rate := by simp [rate]
  have : (2 * rate : ℤ) * |y - c| = 2 * |y * rate - c * rate| := by
    rw [show y * rate - c * rate = (y - c) * rate by ring, abs_mul, abs_of_pos hR]; ring
  rw [this]
  have t : |y * rate - c * rate| ≤ |y * rate - x * level| + |x * level - c * rate| := by
    have := abs_add_le (y * rate - x * level) (x * level - c * rate)
    simpa using this
  have a : |y * (rate : ℤ) - x * level| ≤ |y * rate - x * level| := le_refl _
  have e1' : 2 * |x * (level : ℤ) - c * rate| ≤ level := e1
  have e2' : 2 * |y * (rate : ℤ) - x * level| ≤ rate := e2
  omega

/-- A zero level has no real cents: deflating gives none. -/
theorem deflate_level_zero (c : ℤ) : deflate c 0 = none := by
  simp [deflate, scaledI, scaleU, ratioV]

/-- The round trip through real cents, on the translated functions: whenever both steps
return an amount, the amount is back within the bound of `round_trip_pure`; at a level no
higher than the start, within one cent. -/
theorem round_trip (c : I64) (level : U64) :
    books.year.deflate c level ⦃ r => ∀ x, r = some x →
      books.year.inflate x level ⦃ r' => ∀ y, r' = some y →
        2 * rate * |y.val - c.val| ≤ rate + level.val ∧
          (level.val ≤ rate → |y.val - c.val| ≤ 1) ⦄ ⦄ := by
  apply WP.spec_mono (deflate_spec c level)
  intro r hr x hx
  subst hx
  apply WP.spec_mono (inflate_spec x level)
  intro r' hr' y hy
  subst hy
  simp only [Option.map_some] at hr hr'
  have := round_trip_pure hr.symm hr'.symm
  refine ⟨this, fun hl => ?_⟩
  have hR : (0 : ℤ) < rate := by simp [rate]
  by_contra hc
  have : 2 ≤ |y.val - c.val| := by omega
  have : (2 * rate : ℤ) * 2 ≤ 2 * rate * |y.val - c.val| := by nlinarith
  omega

/-- The bound cannot be improved to a cent above the start: at five times the starting level,
3 cents deflate to 1 real cent and come back as 5. -/
theorem round_trip_exceeds_a_cent :
    deflate 3 (5 * rate) = some 1 ∧ inflate 1 (5 * rate) = some 5 := by
  decide +kernel

/-! ### The step-up at a death: what it computes -/

theorem stepUp_whole (b v s : ℕ) (h : rate ≤ s) : stepUp b v s = v := by simp [stepUp, h]

theorem stepUp_zero (b v : ℕ) : stepUp b v 0 = b := by
  have : ¬ rate ≤ 0 := by simp [rate]
  have h0 : Rounding.nearest 0 rate = 0 := by simp [Rounding.nearest]
  by_cases hb : b ≤ v <;> simp [stepUp, this, h0, hb]

theorem stepUp_between (b v s : ℕ) : min b v ≤ stepUp b v s ∧ stepUp b v s ≤ max b v := by
  by_cases h : rate ≤ s
  · simp [stepUp_whole b v s h]
  · have hs : s ≤ rate := by omega
    have rpos : 0 < rate := by simp [rate]
    unfold stepUp
    simp only [h, ite_false]
    split
    · rename_i hb
      have := nearest_mul_le (v - b) s rate hs rpos
      omega
    · rename_i hb
      have := nearest_mul_le (b - v) s rate hs rpos
      omega

/-- The basis moves the stated share of the way, to within half a cent:
`2 |(x − b) · rate − (v − b) · s| ≤ rate`. -/
theorem stepUp_share (b v s : ℕ) (h : s < rate) :
    2 * |((stepUp b v s : ℕ) - (b : ℤ)) * rate - ((v : ℤ) - b) * s| ≤ rate := by
  have rpos : 0 < rate := by simp [rate]
  have := nearest_mul_le (v - b) s rate h.le rpos
  have := nearest_mul_le (b - v) s rate h.le rpos
  unfold stepUp
  have hn : ¬ rate ≤ s := by omega
  simp only [hn, ite_false]
  split
  · rename_i hb
    have e := nearest_err ((v - b) * s) rate rpos
    have : (((v - b : ℕ) : ℤ)) = (v : ℤ) - b := by omega
    rw [← this]
    have h2 : (((b + Rounding.nearest ((v - b) * s) rate : ℕ) : ℤ) - b) = (Rounding.nearest ((v - b) * s) rate : ℤ) := by
      push_cast; ring
    rw [h2]; exact_mod_cast e
  · rename_i hb
    have e := nearest_err ((b - v) * s) rate rpos
    have hh : (((b - v : ℕ) : ℤ)) = (b : ℤ) - v := by omega
    have hh2 : ((b - Rounding.nearest ((b - v) * s) rate : ℕ) : ℤ) = (b : ℤ) - Rounding.nearest ((b - v) * s) rate := by
      have := nearest_mul_le (b - v) s rate h.le rpos
      omega
    rw [hh2]
    have h3 : (((b : ℤ) - (Rounding.nearest ((b - v) * s) rate : ℕ)) - b) * rate - ((v : ℤ) - b) * s
        = -(((Rounding.nearest ((b - v) * s) rate : ℤ) * rate) - ((b - v : ℕ) : ℤ) * s) := by
      rw [hh]; ring
    rw [h3, abs_neg]; exact_mod_cast e

/-- A whole share gives exactly the value. -/
theorem step_up_whole (basis value share : U64) (h : rate ≤ share.val) :
    books.year.step_up basis value share ⦃ r => r = some value ⦄ := by
  apply WP.spec_mono (step_up_spec basis value share)
  rintro r ⟨x, rfl, hx⟩
  simp [stepUp_whole _ _ _ h] at hx
  simp [UScalar.eq_of_val_eq hx]

/-- A zero share leaves the basis. -/
theorem step_up_zero (basis value : U64) :
    books.year.step_up basis value 0#u64 ⦃ r => r = some basis ⦄ := by
  apply WP.spec_mono (step_up_spec basis value 0#u64)
  rintro r ⟨x, rfl, hx⟩
  have := stepUp_zero basis.val value.val
  have hb : x.val = basis.val := hx.trans this
  simp [UScalar.eq_of_val_eq hb]

/-- The new basis lies between the old basis and the value. -/
theorem step_up_between (basis value share : U64) :
    books.year.step_up basis value share ⦃ r => ∃ x, r = some x ∧
      min basis.val value.val ≤ x.val ∧ x.val ≤ max basis.val value.val ⦄ := by
  apply WP.spec_mono (step_up_spec basis value share)
  rintro r ⟨x, rfl, hx⟩
  exact ⟨x, rfl, by rw [hx]; exact (stepUp_between _ _ _).1, by rw [hx]; exact (stepUp_between _ _ _).2⟩

/-- Below a whole share the basis becomes the basis plus (value above it) or minus (value
below it) the nearest cent of the difference times the share. -/
theorem step_up_form (basis value share : U64) (h : share.val < rate) :
    books.year.step_up basis value share ⦃ r => ∃ x, r = some x ∧
      (basis.val ≤ value.val → x.val = basis.val + Rounding.nearest ((value.val - basis.val) * share.val) rate) ∧
      (value.val < basis.val → x.val = basis.val - Rounding.nearest ((basis.val - value.val) * share.val) rate) ⦄ := by
  apply WP.spec_mono (step_up_spec basis value share)
  rintro r ⟨x, rfl, hx⟩
  refine ⟨x, rfl, fun hb => ?_, fun hb => ?_⟩
  · rw [hx]; simp [stepUp, hb, not_le.mpr h]
  · rw [hx]; simp [stepUp, not_le.mpr hb, not_le.mpr h]

/-- Below a whole share, the basis has moved the stated share of the way to the value, to
within half a cent: `2 |(new − basis) · rate − (value − basis) · share| ≤ rate`. -/
theorem step_up_share (basis value share : U64) (h : share.val < rate) :
    books.year.step_up basis value share ⦃ r => ∃ x, r = some x ∧
      2 * |((x.val : ℤ) - basis.val) * rate - ((value.val : ℤ) - basis.val) * share.val| ≤ rate ⦄ := by
  apply WP.spec_mono (step_up_spec basis value share)
  rintro r ⟨x, rfl, hx⟩
  exact ⟨x, rfl, by rw [hx]; exact stepUp_share _ _ _ h⟩

/-! ### The deemed sale at a death -/

/-- Canadian cents a pool of `units` is deemed sold for. -/
def deemed (units quote fx : ℕ) : Option ℕ := (worthV units quote).bind (convertV · fx)

theorem deemed_spec (units quote fx : U64) :
    books.year.deemed units quote fx ⦃ r => Same r (deemed units.val quote.val fx.val) ⦄ := by
  unfold books.year.deemed
  apply WP.spec_bind (worth_spec units quote)
  rintro (_|n) h
  · simp only [Option.map_none] at h
    simp [WP.spec_ok, Same, deemed, ← h]
  · simp only [Option.map_some] at h
    apply WP.spec_mono (convert_spec n fx)
    intro r hr
    simpa [deemed, ← h, Same] using hr

/-- The deemed value is, as a computation, the conversion of the worth of the units. -/
theorem deemed_eq (units quote fx : U64) :
    books.year.deemed units quote fx = (do
      let o ← books.postings.worth units quote
      match o with
      | none => Result.ok none
      | some nominal => books.postings.convert nominal fx) := rfl

theorem deemed_gain_spec (value cost : U64) :
    books.year.deemed_gain value cost ⦃ r => r.val = gainOf value.val cost.val ⦄ := by
  unfold books.year.deemed_gain
  exact gain_of_spec value cost

/-- A running total of real cents plus one more amount: the new total, or `Err Range`
and the old total when the sum does not fit. -/
theorem accrue_spec (total more : U64) :
    books.year.accrue total more ⦃ r => match sumV total.val more.val with
      | some s => r.1 = .Ok () ∧ r.2.val = s
      | none => r.1 = .Err .Range ∧ r.2 = total ⦄ := by
  unfold books.year.accrue
  apply WP.spec_bind (add_spec total more)
  rintro (v|e) h
  · cases hs : sumV total.val more.val with
    | none => simp [Got, hs] at h
    | some s =>
      simp only [Got, hs] at h
      simp [h, WP.spec_ok, core.result.Result.Insts.CoreOpsTry.branch]
  · cases e with
    | Range =>
      cases hs : sumV total.val more.val with
      | some s => simp [Got, hs] at h
      | none =>
        simp [WP.spec_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Quantity => simp [Got] at h
    | Lots _ => simp [Got] at h

/-! ### Pay in both currencies -/

/-- Whether a fallible step reports success (`Ok`) or the one failure `Err Range`. -/
def Done (r : core.result.Result Unit books.postings.Fault) (ok : Bool) : Prop :=
  if ok then r = .Ok () else r = .Err .Range

/-- Adding pay to a person's `[US, Canadian]` total: whether it succeeded and the total left.
A sum failing at the Canadian total leaves the US total already added. -/
def addPay (t0 t1 usd cad fx : ℕ) : Bool × List ℕ :=
  match partV cad fx, convertV usd fx with
  | some a, some b =>
    match sumV usd a, sumV cad b with
    | some f, some s =>
      match sumV t0 f with
      | none => (false, [t0, t1])
      | some t0' =>
        match sumV t1 s with
        | none => (false, [t0', t1])
        | some t1' => (true, [t0', t1'])
    | _, _ => (false, [t0, t1])
  | _, _ => (false, [t0, t1])

theorem add_pay_spec (total : Array U64 2#usize) (t0 t1 : U64) (ht : total.val = [t0, t1])
    (usd cad fx : U64) :
    books.year.add_pay total usd cad fx ⦃ r =>
      Done r.1 (addPay t0.val t1.val usd.val cad.val fx.val).1 ∧
        r.2.val.map (·.val) = (addPay t0.val t1.val usd.val cad.val fx.val).2 ⦄ := by
  unfold books.year.add_pay
  apply WP.spec_bind (part_spec cad fx)
  rintro (_|a) ha
  · simp only [Option.map_none] at ha
    simp [WP.spec_ok, addPay, Done, ← ha, ht]
  · simp only [Option.map_some] at ha
    apply WP.spec_bind (convert_spec usd fx)
    rintro (_|b) hb
    · simp only [Option.map_none] at hb
      simp [WP.spec_ok, addPay, Done, ← ha, ← hb, ht]
    · simp only [Option.map_some] at hb
      apply WP.spec_bind (add_spec usd a)
      have hA : partV cad.val fx.val = some a.val := ha.symm
      have hB : convertV usd.val fx.val = some b.val := hb.symm
      rintro (f|e) hf
      · have hF := got_ok hf
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        apply WP.spec_bind (add_spec cad b)
        rintro (s|e) hs
        · have hS := got_ok hs
          simp only [bind_ok]
          step as ⟨i, hi⟩
          have hi0 : i.val = t0.val := by simp [hi, ht]
          apply WP.spec_bind (add_spec i f)
          rintro (t|e) ht0
          · have hT := got_ok ht0
            rw [hi0] at hT
            simp only [bind_ok]
            step as ⟨total2, h2⟩
            step as ⟨i1, hi1⟩
            have hi1' : i1.val = t1.val := by simp [hi1, h2, ht]
            apply WP.spec_bind (add_spec i1 s)
            rintro (u|e) hu
            · have hU := got_ok hu
              rw [hi1'] at hU
              dsimp only
              step as ⟨total3, h3⟩
              simp [addPay, hA, hB, hF, hS, hT, hU, Done, h3, h2, ht]
            · obtain ⟨rfl, hU⟩ := got_err hu
              rw [hi1'] at hU
              simp only [bind_ok,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
]
              simp [addPay, hA, hB, hF, hS, hT, hU, Done, h2, ht]
          · obtain ⟨rfl, hT⟩ := got_err ht0
            rw [hi0] at hT
            simp only [bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
]
            simp [addPay, hA, hB, hF, hS, hT, Done, ht]
        · obtain ⟨rfl, hS⟩ := got_err hs
          simp only [bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
]
          simp [addPay, hA, hB, hF, hS, Done, ht]
      · obtain ⟨rfl, hF⟩ := got_err hf
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
]
        simp [addPay, hA, hB, hF, Done, ht]

/-! ### The bill against the specification of the year

Correspondence with `Merrillfront.Annual`. Let `r` be the year's return with its sales and
`r0` the same return without them (the pair `with_sales` compares). Then, in real cents,
* `total` is `Annual.liability r`, the tax the whole return assesses;
* `gains` is `Annual.liability r - Annual.liability r0`, the tax the sales add;
* `prepaid` (the `u64`) is the amount `Annual.balance r prepaid` credits;
* the flag `prepaid = true` is the household that has prepayments (the ordinary mode):
  `include_sales = true` bills the whole return, `false` the return without its sales.

The ledger differs from the specification in these ways, each proved or shown below:
1. Every amount is a signed `i64` of cents, and a result past the range is held at the edge
   (`clampV`); the specification's integers are unbounded. Agreement is proved on the range.
2. `prepaid` is a `u64`.
3. The modes with no prepayment (`prepaid = false`: only the tax on the sales, or nothing) have no
   counterpart in `Annual`; they report `gains` or `0` and are proved as such.
4. `due` is the signed balance. The split into what is paid, owed as debt and refunded
   (`Annual.settle`) is not made here; the signed `due` goes to `post_bill`.
5. `post_bill` turns real cents into nominal ones at the price level, rounding once to the nearest
   cent, so the bill added to the ledger is within half a cent of the real balance times the
   level; the specification has one common unit and no such rounding. -/

def InRange (x : ℤ) : Prop := Ledger.lo ≤ x ∧ x ≤ Ledger.hi

theorem clampV_of_inRange {x : ℤ} (h : InRange x) : clampV x = x := by
  simp only [InRange, clampV] at *; omega

variable {P A : Type}

/-- The bill of a return with its sales, and of the same return without them, are those of
`Annual.liability`, when the amounts are in range. -/
theorem liability_agrees (r r0 : Law.Returns P A) (total gains : I64)
    (ht : total.val = Annual.liability r)
    (hg : gains.val = Annual.liability r - Annual.liability r0)
    (hin : InRange (Annual.liability r0)) :
    books.year.liability total gains true true ⦃ x => x.val = Annual.liability r ⦄ ∧
    books.year.liability total gains true false ⦃ x => x.val = Annual.liability r0 ⦄ := by
  constructor
  · apply WP.spec_mono (liability_spec total gains true true)
    intro x hx; simp [liab] at hx; omega
  · apply WP.spec_mono (liability_spec total gains true false)
    intro x hx
    simp only [liab, Bool.false_eq_true, ite_true, ite_false] at hx
    rw [hx, show total.val - gains.val = Annual.liability r0 by omega]
    exact clampV_of_inRange hin

/-- Without prepayments the ledger bills only the tax on the sales, or nothing. -/
theorem liability_unprepaid (total gains : I64) :
    books.year.liability total gains false true ⦃ x => x.val = gains.val ⦄ ∧
    books.year.liability total gains false false ⦃ x => x.val = 0 ⦄ := by
  constructor
  · apply WP.spec_mono (liability_spec total gains false true)
    intro x hx; simpa [liab] using hx
  · apply WP.spec_mono (liability_spec total gains false false)
    intro x hx; simpa [liab] using hx

/-- What remains due is `Annual.balance`, when it is in range. Otherwise it is held at the
edge of the range. -/
theorem due_agrees (r : Law.Returns P A) (l : I64) (hl : l.val = Annual.liability r) (prepaid : U64) :
    books.year.due l prepaid ⦃ x =>
      x.val = clampV (Annual.balance r prepaid.val) ∧
        (InRange (Annual.balance r prepaid.val) → x.val = Annual.balance r prepaid.val) ⦄ := by
  apply WP.spec_mono (due_spec l prepaid)
  intro x hx
  have e : (l.val - prepaid.val : ℤ) = Annual.balance r prepaid.val := by
    simp only [Annual.balance]; omega
  rw [dueP, e] at hx
  exact ⟨hx, fun h => hx.trans (clampV_of_inRange h)⟩

/-- The two bills that `Annual.with_sales` compares: with the sales, and without them plus the
tax on the sales, are the same balance. In the ledger's terms (everything in range): what is
due without the sales, plus the tax on them, is what is due with them. -/
theorem due_with_sales (r r0 : Law.Returns P A) (total gains : I64) (prepaid : U64)
    (ht : total.val = Annual.liability r)
    (hg : gains.val = Annual.liability r - Annual.liability r0)
    (h0 : InRange (Annual.balance r0 prepaid.val)) (h1 : InRange (Annual.balance r prepaid.val))
    (l0 l1 d0 d1 : I64)
    (hl0 : books.year.liability total gains true false = .ok l0)
    (hl1 : books.year.liability total gains true true = .ok l1)
    (hd0 : books.year.due l0 prepaid = .ok d0) (hd1 : books.year.due l1 prepaid = .ok d1)
    (in0 : InRange (Annual.liability r0)) :
    d0.val + gains.val = d1.val := by
  have s0 := liability_spec total gains true false
  have s1 := liability_spec total gains true true
  rw [hl0, WP.spec_ok] at s0
  rw [hl1, WP.spec_ok] at s1
  simp only [liab, Bool.false_eq_true, ite_true, ite_false] at s0 s1
  have v0 : l0.val = Annual.liability r0 := by
    rw [s0, show total.val - gains.val = Annual.liability r0 by omega]
    exact clampV_of_inRange in0
  have v1 : l1.val = Annual.liability r := by omega
  have t0 := due_agrees r0 l0 v0 prepaid
  have t1 := due_agrees r l1 v1 prepaid
  rw [hd0, WP.spec_ok] at t0
  rw [hd1, WP.spec_ok] at t1
  have w := Annual.with_sales r r0 prepaid.val
  have a0 := t0.2 h0
  have a1 := t1.2 h1
  omega

/-- The bill added to the ledger is the real balance indexed at the level, to the nearest cent:
`2 |added · rate − due · level| ≤ rate`; then it joins the unpaid bill, held to the range. -/
theorem post_bill_adds_due (bill due : I64) (level : U64) :
    books.year.post_bill bill due level ⦃ r => ∀ x, r = .Ok x →
      ∃ v : ℤ, 2 * |v * rate - due.val * level.val| ≤ rate ∧ x.val = clampV (bill.val + v) ⦄ := by
  apply WP.spec_mono (post_bill_spec bill due level)
  intro r hr x hx
  subst hx
  have g := got_ok hr
  simp only [postBill] at g
  cases hi : inflate due.val level.val with
  | none => simp [hi] at g
  | some v =>
    simp only [hi, Option.map_some, Option.some.injEq] at g
    exact ⟨v, (scaledI_err hi).2, g.symm⟩

/-! ### Dividing a payout -/

/-- `p0`, `p1` is a division of `amount` by the weights `w0`, `w1`: the parts add up to the amount,
and a positive amount is shared by positive total weight, the first owner getting its share
rounded down. -/
def Divides (amount w0 w1 p0 p1 : ℕ) : Prop :=
  p0 + p1 = amount ∧ (amount ≠ 0 → 0 < w0 + w1 ∧ p0 = amount * w0 / (w0 + w1))

/-- What `divide` returns, for two owners with weights `w0`, `w1`: nothing to share needs no
weights; otherwise the first owner has `amount · w0 / (w0 + w1)` rounded down and the last
owner the rest, so that the parts add up to the amount; or the split fails (a zero total weight
or a product past `u128`) with `Err Range`. -/
theorem divide_spec (amount : U64) (weights : Array U64 2#usize) (w0 w1 : U64)
    (hw : weights.val = [w0, w1]) :
    books.year.divide amount weights ⦃ r => match r with
      | .Ok p => ∃ p0 p1, p.val = [p0, p1] ∧ Divides amount.val w0.val w1.val p0.val p1.val
      | .Err f => f = .Range ∧ amount.val ≠ 0 ⦄ := by
  unfold books.year.divide
  split
  · rename_i h
    have : amount.val = 0 := by scalar_tac
    dsimp only
    rw [WP.spec_ok]
    exact ⟨0#u64, 0#u64, by simp, by simp [Divides, this]⟩
  · rename_i h
    have hne : amount.val ≠ 0 := by
      intro e; apply h; exact UScalar.eq_of_val_eq (by simpa using e)
    step as ⟨i, hi⟩
    step as ⟨i2, hi2⟩
    step as ⟨j, hj⟩
    step as ⟨j2, hj2⟩
    step as ⟨sl, hsl⟩
    have hws : sl.val.map (·.val) = [w0.val, w1.val] := by
      have e0 : i2.val = w0.val := by
        rw [hi2, up128, hi]; simp [hw]
      have e1 : j2.val = w1.val := by
        rw [hj2, up128, hj]; simp [hw]
      simp [hsl, Array.to_slice, e0, e1]
    apply WP.spec_bind (Rounding.split_spec amount sl)
    rintro (_|v) hv
    · simp only [WP.spec_ok]
      exact ⟨trivial, hne⟩
    · obtain ⟨hd, hs⟩ := hv v rfl
      rw [hws] at hd
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hd
      have hlen : v.val.length = 2 := by
        have := congrArg List.length hd
        simpa [Shares.divide] using this
      obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
      rw [hab] at hd hs
      simp only [Shares.divide, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hd
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hs
      have hT : 0 < w0.val + w1.val := by
        by_contra hz
        have hz : w0.val + w1.val = 0 := by omega
        simp [hz] at hd
        omega
      have hl : v.len = 2#usize := by
        apply UScalar.eq_of_val_eq
        simpa using hlen
      dsimp only
      simp only [hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      simp only [hab] at h5 h6
      simp at h5 h6
      subst h5 h6
      exact ⟨i5, i6, by simp, by omega, fun _ => ⟨hT, by simpa using hd.1⟩⟩

/-! ### The year's tallies -/

/-- The gain tally of owner `i` for column `j` (US short, US long, Canadian), `0` out of range. -/
def cell (g : Array (Array I64 3#usize) 2#usize) (i j : ℕ) : ℤ :=
  ((g.val[i]?).bind fun a => (a.val[j]?).map (·.val)).getD 0

/-- The sale rows of owner `k` as `[US, Canadian]` pairs. -/
def rowsOf (rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) (k : ℕ) : List (List ℤ) :=
  ((rows.val[k]?).map fun v => v.val.map fun a => a.val.map (·.val)).getD []

/-- The tallies after a sale: the US tally of `term` takes `us`, then the Canadian tally takes `ca`,
each held to the range. -/
def recordCells (f : ℕ → ℕ → ℤ) (owner term : ℕ) (us ca : ℤ) : ℕ → ℕ → ℤ :=
  let f1 := fun i j => if i = owner ∧ j = term then clampV (f owner term + us) else f i j
  fun i j => if i = owner ∧ j = 2 then clampV (f1 owner 2 + ca) else f1 i j

theorem add_canadian_spec (gains : Array (Array I64 3#usize) 2#usize) (owner : Usize) (gain : I64)
    (ho : owner.val < 2) :
    books.year.add_canadian gains owner gain ⦃ g' =>
      ∀ i j, cell g' i j = if i = owner.val ∧ j = 2 then clampV (cell gains owner.val 2 + gain.val)
        else cell gains i j ⦄ := by
  unfold books.year.add_canadian
  step as ⟨a, ha⟩
  step as ⟨x, hx⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have e1 : i1.val = x.val := by rw [hi1, i128_of_i64]
  have e2 : i2.val = gain.val := by rw [hi2, i128_of_i64]
  step with IScalar.add_spec (x := i1) (y := i2) (by rw [e1, e2]; scalar_tac) (by rw [e1, e2]; scalar_tac) as ⟨i3, hi3⟩
  apply WP.spec_bind (clamp_spec i3)
  intro i4 hi4
  step as ⟨a1, back, h1, h2⟩
  step as ⟨a2, ha2⟩
  intro i j
  subst h1 h2 ha2 ha hx
  have hg : gains.val.length = 2 := by simp
  have hrow : ((gains.val)[owner.val]).val.length = 3 := by simp
  have hlt : owner.val < gains.val.length := by omega
  have hlt2 : owner.val ≤ 1 := by omega
  by_cases hi : i = owner.val
  · subst hi
    by_cases hj : j = 2
    · subst hj
      simp [cell, Array.set_val_eq, hlt2, hi4, hi3, hi1, e2]
    · simp [cell, Array.set_val_eq, hlt2, hj, Ne.symm hj]
  · simp [cell, Array.set_val_eq, hi, Ne.symm hi]

theorem cell_set (g : Array (Array I64 3#usize) 2#usize) (o : Usize) (a : Array I64 3#usize)
    (ho : o.val < 2) (i j : ℕ) :
    cell (g.set o a) i j = if i = o.val then ((a.val[j]?).map (·.val)).getD 0 else cell g i j := by
  by_cases h : i = o.val
  · subst h; simp [cell, Array.set_val_eq, ho]
  · simp [cell, Array.set_val_eq, h, Ne.symm h]

theorem cell_eq (g : Array (Array I64 3#usize) 2#usize) (o : Usize) (ho : o.val < 2) (j : ℕ) :
    cell g o.val j = (((g.val[o.val]'(by simp; omega)).val[j]?).map (·.val)).getD 0 := by
  simp [cell, List.getElem?_eq_getElem (show o.val < g.val.length by simp; omega)]

theorem arr_set (a : Array I64 3#usize) (t : Usize) (y : I64) (ht : t.val < 3) (j : ℕ) :
    (((a.set t y).val[j]?).map (·.val)).getD 0 = if j = t.val then y.val else ((a.val[j]?).map (·.val)).getD 0 := by
  by_cases h : j = t.val
  · subst h; simp [Array.set_val_eq, ht]
  · simp [Array.set_val_eq, h, Ne.symm h]

/-- The common body of `record`: a sale with a gain joins the tallies and its row is kept. -/
theorem record_core (gains : Array (Array I64 3#usize) 2#usize)
    (rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize)
    (owner term : Usize) (us ca : I64) (ho : owner.val < 2) (ht : term.val < 3)
    (room : ∀ v ∈ rows.val, v.length < Usize.max) :
    (do
      let a ← Array.index_usize gains owner
      let i ← Array.index_usize a term
      let i1 ← lift (IScalar.cast .I128 i)
      let i2 ← lift (IScalar.cast .I128 us)
      let i3 ← i1 + i2
      let i4 ← books.year.clamp i3
      let (a1, index_mut_back) ← Array.index_mut_usize gains owner
      let a2 ← Array.update a1 term i4
      let gains1 := index_mut_back a2
      let a3 ← Array.index_usize gains1 owner
      let i5 ← Array.index_usize a3 2#usize
      let i6 ← lift (IScalar.cast .I128 i5)
      let i7 ← lift (IScalar.cast .I128 ca)
      let i8 ← i6 + i7
      let i9 ← books.year.clamp i8
      let (a4, index_mut_back1) ← Array.index_mut_usize gains1 owner
      let a5 ← Array.update a4 2#usize i9
      let (v, index_mut_back2) ← Array.index_mut_usize rows owner
      let v1 ←
        alloc.vec.Vec.push v (Array.make 2#usize [ us, ca ] : Array I64 2#usize)
      let gains2 := index_mut_back1 a5
      let rows1 := index_mut_back2 v1
      Result.ok (gains2, rows1) : Result ((Array (Array I64 3#usize) 2#usize) ×
        (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize))) ⦃ r =>
      (∀ i j, cell r.1 i j = recordCells (cell gains) owner.val term.val us.val ca.val i j) ∧
      (∀ k, rowsOf r.2 k = if k = owner.val then rowsOf rows k ++ [[us.val, ca.val]]
        else rowsOf rows k) ⦄ := by
  have hg : gains.val.length = 2 := by simp
  have hrow : ((gains.val)[owner.val]).val.length = 3 := by simp
  step as ⟨a, ha⟩
  step as ⟨x, hx⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have e1 : i1.val = x.val := by rw [hi1, i128_of_i64]
  have e2 : i2.val = us.val := by rw [hi2, i128_of_i64]
  step with IScalar.add_spec (x := i1) (y := i2) (by rw [e1, e2]; scalar_tac) (by rw [e1, e2]; scalar_tac) as ⟨i3, hi3⟩
  apply WP.spec_bind (clamp_spec i3)
  intro i4 hi4
  step as ⟨a1, back, h1, h2⟩
  step as ⟨a2, ha2⟩
  step as ⟨a3, ha3⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have e6 : i6.val = i5.val := by rw [hi6, i128_of_i64]
  have e7 : i7.val = ca.val := by rw [hi7, i128_of_i64]
  step with IScalar.add_spec (x := i6) (y := i7) (by rw [e6, e7]; scalar_tac) (by rw [e6, e7]; scalar_tac) as ⟨i8, hi8⟩
  apply WP.spec_bind (clamp_spec i8)
  intro i9 hi9
  step as ⟨a4, back1, h4, h5⟩
  step as ⟨a5, ha5⟩
  step as ⟨v, back2, h6, h7⟩
  step with alloc.vec.Vec.push_spec v (Array.make 2#usize [us, ca]) (by rw [h6]; exact room _ (List.getElem_mem _)) as ⟨v1, hv1⟩
  refine ⟨fun i j => ?_, fun k => ?_⟩
  · have cx : x.val = cell gains owner.val term.val := by
      subst hx ha
      rw [cell_eq gains owner ho term.val]
      simp [List.getElem?_eq_getElem (show term.val < ((gains.val[owner.val]'(by simp; omega)).val.length) by simp; omega)]
    have c4 : i4.val = clampV (cell gains owner.val term.val + us.val) := by
      rw [hi4, hi3, e1, e2, cx]
    have ha3' : a3 = a2 := by
      subst ha3 h2
      simp [Array.set_val_eq]
    have ha4 : a4 = a2 := by
      subst h4 h2
      simp [Array.set_val_eq]
    have cell1 : ∀ j, ((a2.val[j]?).map (·.val)).getD 0 =
        if j = term.val then i4.val else cell gains owner.val j := by
      intro j
      rw [ha2, arr_set a1 term i4 ht j, h1, cell_eq gains owner ho j]
    have c5 : i5.val = if 2 = term.val then i4.val else cell gains owner.val 2 := by
      rw [← cell1 2, hi5, ha3']
      simp 
    have c9 : i9.val = clampV (i5.val + ca.val) := by rw [hi9, hi8, e6, e7]
    have hfin : back1 a5 = (gains.set owner a2).set owner (a2.set 2#usize i9) := by
      rw [h5, h2, ha5, ha4]
    rw [hfin, cell_set _ _ _ ho, cell_set _ _ _ ho]
    by_cases hi : i = owner.val
    · simp only [hi, ite_true, recordCells]
      rw [arr_set a2 2#usize i9 (by decide) j, cell1]
      by_cases hj : j = 2
      · subst hj
        simp [c9, c5, c4]
      · simp [hj, c4]
    · simp [hi, recordCells]
  · have hr : rows.val.length = 2 := by simp
    subst h7 h6
    by_cases hk : k = owner.val
    · subst hk
      simp [rowsOf, Array.set_val_eq, hv1, ho, hr]
    · simp [rowsOf, Array.set_val_eq, hk, Ne.symm hk]



theorem record_spec (gains : Array (Array I64 3#usize) 2#usize)
    (rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize)
    (owner term : Usize) (us ca : I64) (ho : owner.val < 2) (ht : term.val < 3)
    (room : ∀ v ∈ rows.val, v.length < Usize.max) :
    books.year.record gains rows owner term us ca ⦃ r =>
      (∀ i j, cell r.1 i j = if us.val = 0 ∧ ca.val = 0 then cell gains i j
        else recordCells (cell gains) owner.val term.val us.val ca.val i j) ∧
      (∀ k, rowsOf r.2 k = if k = owner.val ∧ ¬(us.val = 0 ∧ ca.val = 0)
        then rowsOf rows k ++ [[us.val, ca.val]] else rowsOf rows k) ⦄ := by
  unfold books.year.record
  split
  · rename_i h
    simp only [bne_iff_ne, ne_eq] at h
    have hus : us.val ≠ 0 := fun e => h (IScalar.eq_of_val_eq (by simpa using e))
    apply WP.spec_mono (record_core gains rows owner term us ca ho ht room)
    rintro r ⟨h1, h2⟩
    refine ⟨fun i j => ?_, fun k => ?_⟩
    · simp [h1, hus]
    · simp [h2, hus]
  · rename_i h
    simp only [bne_iff_ne, ne_eq, not_not] at h
    have hus : us.val = 0 := by rw [h]; rfl
    split
    · rename_i h'
      simp only [bne_iff_ne, ne_eq] at h'
      have hca : ca.val ≠ 0 := fun e => h' (IScalar.eq_of_val_eq (by simpa using e))
      apply WP.spec_mono (record_core gains rows owner term us ca ho ht room)
      rintro r ⟨h1, h2⟩
      refine ⟨fun i j => ?_, fun k => ?_⟩
      · simp [h1, hca]
      · simp [h2, hca]
    · rename_i h'
      simp only [bne_iff_ne, ne_eq, not_not] at h'
      have hca : ca.val = 0 := by rw [h']; rfl
      simp [WP.spec_ok, hus, hca]

/-- Forgetting the year's gains and rows leaves every tally zero and every row list empty. -/
theorem clear_spec (gains : Array (Array I64 3#usize) 2#usize)
    (rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) :
    books.year.clear gains rows ⦃ r => (∀ i j, cell r.1 i j = 0) ∧ ∀ k, rowsOf r.2 k = [] ⦄ := by
  unfold books.year.clear
  step as ⟨g1, h1⟩
  step as ⟨g2, h2⟩
  refine ⟨fun i j => ?_, fun k => ?_⟩
  · subst h1 h2
    have hz : ∀ j : ℕ, (Option.map (fun x : I64 => x.val) ([0#i64, 0#i64, 0#i64][j]?)).getD 0 = 0 := by
      intro j
      rcases j with _ | _ | _ | j <;> simp
    have hg : gains.val.length = 2 := by simp
    rw [cell_set _ _ _ (by decide), cell_set _ _ _ (by decide)]
    by_cases h1 : i = 1
    · simp [h1, hz]
    · by_cases h0 : i = 0
      · simp [h0, hz]
      · have : i ≥ 2 := by omega
        simp [h1, h0, cell, List.getElem?_eq_none (show gains.val.length ≤ i by omega)]
  · simp [rowsOf]
    rcases k with _ | _ | k <;> simp [alloc.vec.Vec.new]

/-! ### A year's payouts, divided among the owners -/

/-- The two-owner tallies as numbers. -/
def tallyVals (t : Array (Array U64 2#usize) 2#usize) : List (List ℕ) :=
  t.val.map fun a => a.val.map (·.val)

theorem view_loop_spec (stock bond cash : Array U64 2#usize) (out : Array (Array U64 2#usize) 2#usize)
    (s0 s1 b0 b1 c0 c1 : U64) (hs : stock.val = [s0, s1]) (hb : bond.val = [b0, b1])
    (hc : cash.val = [c0, c1]) :
    books.year.view_payouts_loop stock bond cash out 0#usize ⦃ r => match r with
      | .Ok o => ∃ t0 t1, sumV b0.val c0.val = some t0 ∧ sumV b1.val c1.val = some t1 ∧
          tallyVals o = [[s0.val, t0], [s1.val, t1]]
      | .Err f => f = .Range ∧ (sumV b0.val c0.val = none ∨ sumV b1.val c1.val = none) ⦄ := by
  unfold books.year.view_payouts_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => 2 - i.val)
    (inv := fun (o, i) =>
      (i.val = 0 ∧ o.val.length = 2) ∨
      (i.val = 1 ∧ o.val.length = 2 ∧ ∃ t0, sumV b0.val c0.val = some t0 ∧
        (tallyVals o)[0]? = some [s0.val, t0]) ∨
      (i.val = 2 ∧ ∃ t0 t1, sumV b0.val c0.val = some t0 ∧ sumV b1.val c1.val = some t1 ∧
        tallyVals o = [[s0.val, t0], [s1.val, t1]]))
  · rintro ⟨o, i⟩ h
    simp only
    simp only [books.year.view_payouts_loop.body]
    split
    · rename_i lt
      have hi : i.val < 2 := by scalar_tac
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      have hlen : o.val.length = 2 := by simp
      have hv : (i.val = 0 ∧ i1 = s0 ∧ i2 = b0 ∧ i3 = c0) ∨ (i.val = 1 ∧ i1 = s1 ∧ i2 = b1 ∧ i3 = c1) := by
        rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
        · left; simp [e1, e2, e3, hs, hb, hc, h0]
        · right; simp [e1, e2, e3, hs, hb, hc, h1]
      apply WP.spec_bind (add_spec i2 i3)
      rintro (t|e) ht
      · have hT := got_ok ht
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step as ⟨o', ho'⟩
        step as ⟨j, hj⟩
        obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp hlen
        rcases hv with ⟨h0, rfl, rfl, rfl⟩ | ⟨h1, rfl, rfl, rfl⟩
        · refine ⟨Or.inr (Or.inl ⟨by omega, by simp [ho', Array.set_val_eq, hlen], ?_⟩), by omega⟩
          refine ⟨t.val, hT, ?_⟩
          simp [tallyVals, ho', Array.set_val_eq, hpq, h0]
        · rcases h with h | h | h
          · omega
          · obtain ⟨_, _, t0, ht0, hh⟩ := h
            refine ⟨Or.inr (Or.inr ⟨by omega, t0, t.val, ht0, hT, ?_⟩), by omega⟩
            simp [tallyVals, hpq] at hh
            simp [tallyVals, ho', Array.set_val_eq, hpq, h1, hh]
          · omega
      · obtain ⟨rfl, hT⟩ := got_err ht
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        rcases hv with ⟨h0, rfl, rfl, rfl⟩ | ⟨h1, rfl, rfl, rfl⟩
        · simp [WP.spec_ok, hT]
        · simp [WP.spec_ok, hT]
    · rename_i nl
      have hi : i.val = 2 := by
        rcases h with h | h | h <;> scalar_tac
      simp only [WP.spec_ok]
      rcases h with h | h | h
      · omega
      · omega
      · obtain ⟨_, t0, t1, h0, h1, hh⟩ := h
        exact ⟨t0, t1, h0, h1, hh⟩
  · left; refine ⟨rfl, by simp⟩

theorem view_payouts_spec (stock bond interest : U64) (weights : books.year.Weights)
    (ws0 ws1 wb0 wb1 wc0 wc1 : U64) (hs : weights.stock.val = [ws0, ws1])
    (hb : weights.bond.val = [wb0, wb1]) (hc : weights.cash.val = [wc0, wc1]) :
    books.year.view_payouts stock bond interest weights ⦃ r => match r with
      | .Ok out => ∃ S B C s0 s1 b0 b1 c0 c1 t0 t1,
          mulP stock.val FINE = some S ∧ mulP bond.val FINE = some B ∧
          mulP interest.val FINE = some C ∧
          Divides S ws0.val ws1.val s0 s1 ∧ Divides B wb0.val wb1.val b0 b1 ∧
          Divides C wc0.val wc1.val c0 c1 ∧ sumV b0 c0 = some t0 ∧ sumV b1 c1 = some t1 ∧
          tallyVals out = [[s0, t0], [s1, t1]]
      | .Err f => f = .Range ⦄ := by
  unfold books.year.view_payouts
  simp only [lift, bind_ok]
  have m1 := checked_mul_same stock books.year.FINE
  have m2 := checked_mul_same bond books.year.FINE
  have m3 := checked_mul_same interest books.year.FINE
  rw [fine_val] at m1 m2 m3
  cases e1 : stock.checked_mul books.year.FINE with
  | none => simp [WP.spec_ok]
  | some v =>
    rw [e1] at m1
    simp only [Same, Option.map_some] at m1
    dsimp only
    apply WP.spec_bind (divide_spec v weights.stock ws0 ws1 hs)
    rintro (p|e) hp
    · obtain ⟨p0, p1, hp0, hd0⟩ := hp
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      cases e2 : bond.checked_mul books.year.FINE with
      | none => simp [WP.spec_ok]
      | some v1 =>
        rw [e2] at m2
        simp only [Same, Option.map_some] at m2
        dsimp only
        apply WP.spec_bind (divide_spec v1 weights.bond wb0 wb1 hb)
        rintro (q|e) hq
        · obtain ⟨q0, q1, hq0, hd1⟩ := hq
          simp only [bind_ok]
          cases e3 : interest.checked_mul books.year.FINE with
          | none => simp [WP.spec_ok]
          | some v2 =>
            rw [e3] at m3
            simp only [Same, Option.map_some] at m3
            dsimp only
            apply WP.spec_bind (divide_spec v2 weights.cash wc0 wc1 hc)
            rintro (c|e) hcc
            · obtain ⟨c0, c1, hc0, hd2⟩ := hcc
              simp only [bind_ok]
              apply WP.spec_mono (view_loop_spec p q c _ p0 p1 q0 q1 c0 c1 hp0 hq0 hc0)
              rintro (o|f) ho
              · obtain ⟨t0, t1, h0, h1, ht⟩ := ho
                exact ⟨v.val, v1.val, v2.val, p0.val, p1.val, q0.val, q1.val, c0.val, c1.val,
                  t0, t1, m1.symm, m2.symm, m3.symm, hd0, hd1, hd2, h0, h1, ht⟩
              · exact ho.1
            · simp only [bind_ok,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
              simp [WP.spec_ok, hcc.1]
        · simp only [bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          simp [WP.spec_ok, hq.1]
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      simp [WP.spec_ok, hp.1]

/-- One owner's row `[dividends, interest]` after a month's shares `s` (dividends), `b` (bond
interest) and `c` (cash interest) are added, each sum fitting a `u64`. -/
def rowTally (d i s b c D I : ℕ) : Prop :=
  sumV d s = some D ∧ ∃ F, sumV i b = some F ∧ sumV F c = some I

theorem rows2 (o : Array (Array U64 2#usize) 2#usize) : ∃ r0 r1, o.val = [r0, r1] := by
  obtain ⟨a, b, h⟩ := List.length_eq_two.mp (by simp : o.val.length = 2)
  exact ⟨a, b, h⟩

theorem row2 (r : Array U64 2#usize) : ∃ x y, r.val = [x, y] := by
  obtain ⟨a, b, h⟩ := List.length_eq_two.mp (by simp : r.val.length = 2)
  exact ⟨a, b, h⟩

/-- One step of the loop: the owner `i`'s row `[x, y]` takes the shares `s`, `b`, `c` when every
sum fits (and the loop goes on to the next owner), or the loop stops with `Range`, the tallies
unchanged. -/
theorem tally_body_spec (stock bond cash : Array U64 2#usize)
    (o : Array (Array U64 2#usize) 2#usize) (i : Usize) (hi : i.val < 2) (x y s b c : ℕ)
    (hrow : (tallyVals o)[i.val]? = some [x, y])
    (hs : (stock.val.map (·.val))[i.val]? = some s) (hb : (bond.val.map (·.val))[i.val]? = some b)
    (hc : (cash.val.map (·.val))[i.val]? = some c) :
    books.year.tally_payouts_loop.body stock bond cash o i ⦃ r => match r with
      | .cont (o', j) => j.val = i.val + 1 ∧ ∃ D I, rowTally x y s b c D I ∧
          tallyVals o' = (tallyVals o).set i.val [D, I]
      | .done (o', fault) => o' = o ∧ fault = some .Range ∧ ¬ ∃ D I, rowTally x y s b c D I ⦄ := by
  simp only [books.year.tally_payouts_loop.body]
  have lt : i < 2#usize := by scalar_tac
  simp only [lt, ↓reduceIte]
  have hlo : i.val < o.val.length := by simp; omega
  step as ⟨a, ea⟩
  obtain ⟨x', y', hxy⟩ := row2 a
  have hav : x'.val = x ∧ y'.val = y := by
    have h1 : (tallyVals o)[i.val]? = some (a.val.map (·.val)) := by
      simp [tallyVals, ea, List.getElem?_eq_getElem hlo]
    rw [hrow, hxy] at h1
    simpa using h1.symm
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have hsv : i2.val = s := by
    have : (stock.val.map (·.val))[i.val]? = some i2.val := by
      simp [e2, List.getElem?_eq_getElem (show i.val < stock.val.length by simp; omega)]
    rw [hs] at this; simpa using this.symm
  have hi1 : i1.val = x := by simp [e1, hxy, hav.1]
  apply WP.spec_bind (add_spec i1 i2)
  intro dv hdv
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have hbv : i4.val = b := by
    have : (bond.val.map (·.val))[i.val]? = some i4.val := by
      simp [e4, List.getElem?_eq_getElem (show i.val < bond.val.length by simp; omega)]
    rw [hb] at this; simpa using this.symm
  have hi3 : i3.val = y := by simp [e3, hxy, hav.2]
  apply WP.spec_bind (add_spec i3 i4)
  intro fv hfv
  rw [hi1, hsv] at hdv
  rw [hi3, hbv] at hfv
  rcases dv with d | ed
  · rcases fv with f | ef
    · have hD := got_ok hdv
      have hF := got_ok hfv
      dsimp only
      step as ⟨i5, e5⟩
      have hcv : i5.val = c := by
        have : (cash.val.map (·.val))[i.val]? = some i5.val := by
          simp [e5, List.getElem?_eq_getElem (show i.val < cash.val.length by simp; omega)]
        rw [hc] at this; simpa using this.symm
      apply WP.spec_bind (add_spec f i5)
      intro rv hrv
      rw [hcv] at hrv
      rcases rv with t | et
      · have hT := got_ok hrv
        dsimp only
        step as ⟨o', ho'⟩
        step as ⟨j, hj⟩
        refine ⟨by omega, d.val, t.val, ⟨hD, f.val, hF, hT⟩, ?_⟩
        simp [tallyVals, ho', Array.set_val_eq, List.map_set]
      · obtain ⟨rfl, hT⟩ := got_err hrv
        dsimp only
        simp only [WP.spec_ok]
        refine ⟨by simp, by simp, ?_⟩
        rintro ⟨D, I, h1, F, h2, h3⟩
        rw [hF] at h2
        simp only [Option.some.injEq] at h2
        subst h2
        rw [h3] at hT; simp at hT
    · obtain ⟨rfl, hF⟩ := got_err hfv
      simp only [WP.spec_ok]
      refine ⟨by simp, by simp, ?_⟩
      rintro ⟨D, I, h1, F, h2, h3⟩
      rw [hF] at h2; simp at h2
  · obtain ⟨rfl, hD⟩ := got_err hdv
    simp only [WP.spec_ok]
    refine ⟨by simp, by simp, ?_⟩
    rintro ⟨D, I, h1, F, h2, h3⟩
    rw [hD] at h1; simp at h1

theorem tally_loop_spec (stock bond cash : Array U64 2#usize) (payouts : Array (Array U64 2#usize) 2#usize)
    (s0 s1 b0 b1 c0 c1 : U64) (d0 i0 d1 i1 : ℕ) (hs : stock.val = [s0, s1]) (hb : bond.val = [b0, b1])
    (hc : cash.val = [c0, c1]) (hp : tallyVals payouts = [[d0, i0], [d1, i1]]) :
    books.year.tally_payouts_loop payouts stock bond cash 0#usize ⦃ r => match r.2 with
      | none => ∃ D0 I0 D1 I1, rowTally d0 i0 s0.val b0.val c0.val D0 I0 ∧
          rowTally d1 i1 s1.val b1.val c1.val D1 I1 ∧ tallyVals r.1 = [[D0, I0], [D1, I1]]
      | some f => f = .Range ∧ (tallyVals r.1 = [[d0, i0], [d1, i1]] ∨
          ∃ D0 I0, rowTally d0 i0 s0.val b0.val c0.val D0 I0 ∧ tallyVals r.1 = [[D0, I0], [d1, i1]]) ⦄ := by
  unfold books.year.tally_payouts_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => 2 - i.val)
    (inv := fun (o, i) =>
      (i.val = 0 ∧ tallyVals o = [[d0, i0], [d1, i1]]) ∨
      (i.val = 1 ∧ ∃ D0 I0, rowTally d0 i0 s0.val b0.val c0.val D0 I0 ∧
        tallyVals o = [[D0, I0], [d1, i1]]) ∨
      (i.val = 2 ∧ ∃ D0 I0 D1 I1, rowTally d0 i0 s0.val b0.val c0.val D0 I0 ∧
        rowTally d1 i1 s1.val b1.val c1.val D1 I1 ∧ tallyVals o = [[D0, I0], [D1, I1]]))
  · rintro ⟨o, i⟩ h
    simp only at h ⊢
    by_cases hi : i.val < 2
    · rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
      · rcases h with h | h | h
        · have hrow : (tallyVals o)[i.val]? = some [d0, i0] := by simp [h.2, h0]
          apply WP.spec_mono (tally_body_spec stock bond cash o i hi d0 i0 s0.val b0.val c0.val hrow
            (by simp [hs, h0]) (by simp [hb, h0]) (by simp [hc, h0]))
          rintro (⟨o', j⟩ | ⟨o', f⟩) hr
          · obtain ⟨hj, D, I, hrt, ho'⟩ := hr
            refine ⟨Or.inr (Or.inl ⟨by show j.val = 1; omega, D, I, hrt, ?_⟩), by show 2 - j.val < 2 - i.val; omega⟩
            rw [ho', h.2, h0]; rfl
          · obtain ⟨rfl, rfl, hn⟩ := hr
            exact ⟨rfl, Or.inl h.2⟩
        · omega
        · omega
      · rcases h with h | h | h
        · omega
        · obtain ⟨_, D0, I0, hr0, hv⟩ := h
          have hrow : (tallyVals o)[i.val]? = some [d1, i1] := by simp [hv, h1]
          apply WP.spec_mono (tally_body_spec stock bond cash o i hi d1 i1 s1.val b1.val c1.val hrow
            (by simp [hs, h1]) (by simp [hb, h1]) (by simp [hc, h1]))
          rintro (⟨o', j⟩ | ⟨o', f⟩) hr
          · obtain ⟨hj, D, I, hrt, ho'⟩ := hr
            refine ⟨Or.inr (Or.inr ⟨by show j.val = 2; omega, D0, I0, D, I, hr0, hrt, ?_⟩), by show 2 - j.val < 2 - i.val; omega⟩
            rw [ho', hv, h1]; rfl
          · obtain ⟨rfl, rfl, hn⟩ := hr
            exact ⟨rfl, Or.inr ⟨D0, I0, hr0, hv⟩⟩
        · omega
    · simp only [books.year.tally_payouts_loop.body]
      have nl : ¬ i < 2#usize := by scalar_tac
      simp only [nl, ↓reduceIte, WP.spec_ok]
      rcases h with h | h | h
      · omega
      · omega
      · obtain ⟨_, D0, I0, D1, I1, h0, h1, ht⟩ := h
        exact ⟨D0, I0, D1, I1, h0, h1, ht⟩
  · left; exact ⟨rfl, hp⟩

/-- A month's taxable payouts, deflated to real fine units and shared among the two owners,
join each owner's tallies. `Err Range` when a deflation or a sum does not fit, or a division
fails; then owner 1's tallies are untouched, and owner 0's may already have taken their shares
(the tallies are the caller's to discard on failure). -/
theorem tally_payouts_spec (payouts : Array (Array U64 2#usize) 2#usize) (d0 i0 d1 i1 : ℕ)
    (hp : tallyVals payouts = [[d0, i0], [d1, i1]]) (got : books.postings.Got)
    (weights : books.year.Weights) (after before : U64)
    (ws0 ws1 wb0 wb1 wc0 wc1 : U64) (hs : weights.stock.val = [ws0, ws1])
    (hb : weights.bond.val = [wb0, wb1]) (hc : weights.cash.val = [wc0, wc1]) :
    books.year.tally_payouts payouts got weights after before ⦃ r => match r.1 with
      | .Ok () => ∃ V V1 V2 s0 s1 b0 b1 c0 c1 D0 I0 D1 I1,
          deflateFine got.stock.val after.val = some V ∧
          deflateFine got.bond.val after.val = some V1 ∧
          deflateFine got.interest.val before.val = some V2 ∧
          Divides V ws0.val ws1.val s0 s1 ∧ Divides V1 wb0.val wb1.val b0 b1 ∧
          Divides V2 wc0.val wc1.val c0 c1 ∧
          rowTally d0 i0 s0 b0 c0 D0 I0 ∧ rowTally d1 i1 s1 b1 c1 D1 I1 ∧
          tallyVals r.2 = [[D0, I0], [D1, I1]]
      | .Err f => f = .Range ∧ (tallyVals r.2 = [[d0, i0], [d1, i1]] ∨
          ∃ D0 I0, tallyVals r.2 = [[D0, I0], [d1, i1]]) ⦄ := by
  unfold books.year.tally_payouts
  apply WP.spec_bind (deflate_fine_spec got.stock after)
  rintro (_|v) h
  · simp [WP.spec_ok, hp]
  · apply WP.spec_bind (deflate_fine_spec got.bond after)
    rintro (_|v1) h1
    · simp [WP.spec_ok, hp]
    · apply WP.spec_bind (deflate_fine_spec got.interest before)
      rintro (_|v2) h2
      · simp [WP.spec_ok, hp]
      · apply WP.spec_bind (divide_spec v weights.stock ws0 ws1 hs)
        rintro (p|e) hpp
        · obtain ⟨p0, p1, hp0, hd0⟩ := hpp
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          apply WP.spec_bind (divide_spec v1 weights.bond wb0 wb1 hb)
          rintro (q|e) hq
          · obtain ⟨q0, q1, hq0, hd1⟩ := hq
            simp only [bind_ok]
            apply WP.spec_bind (divide_spec v2 weights.cash wc0 wc1 hc)
            rintro (c|e) hcc
            · obtain ⟨c0, c1, hc0, hd2⟩ := hcc
              simp only [bind_ok]
              apply WP.spec_bind (tally_loop_spec p q c payouts p0 p1 q0 q1 c0 c1 d0 i0 d1 i1 hp0 hq0 hc0 hp)
              rintro ⟨o, _|f⟩ ho
              · dsimp only at ho
                refine (WP.spec_ok (core.result.Result.Ok (), o)).mpr ?_
                obtain ⟨D0, I0, D1, I1, r0, r1, ht⟩ := ho
                exact ⟨v.val, v1.val, v2.val, p0.val, p1.val, q0.val, q1.val, c0.val, c1.val,
                  D0, I0, D1, I1, by simpa [Same] using h.symm, by simpa [Same] using h1.symm,
                  by simpa [Same] using h2.symm, hd0, hd1, hd2, r0, r1, ht⟩
              · dsimp only at ho
                refine (WP.spec_ok (core.result.Result.Err f, o)).mpr ?_
                obtain ⟨hf, hh⟩ := ho
                refine ⟨hf, hh.imp id fun ⟨D0, I0, _, h⟩ => ⟨D0, I0, h⟩⟩
            · simp only [bind_ok,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
              simp [WP.spec_ok, hcc.1, hp]
          · simp only [bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
            simp [WP.spec_ok, hq.1, hp]
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          simp [WP.spec_ok, hpp.1, hp]

end Merrillfront.Simulator.Ledger.Year
