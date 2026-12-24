module

public import Merrillfront.Household.OneBasketBuys

/-!
# One basket: the cash to keep

What the household's rule does when the taxable account opens short of the cash to
keep. What an order brings and costs is counted in whole cents (`gross`, `charge`).
What the review's sales leave is set aside for the purchase of stock (`aside`, S16).
And the taxable account sells down a sleeve to the first point whose booked cents cover
the cash to keep and every charge (`Raises`, S17). Each has one answer, and the
translated Rust gives it (`order_spec`, `book_spec`, `set_aside_spec`, `raise_spec`).
What the sheltered accounts give is in `Simulator/Funding/CashOrder.lean`.

**What "fewest" means.** A sale one share longer can leave less cash than the one
before: its security is new and brings a least commission, or a share is worth less
than its charge. So the points that are enough need not follow one another. The rule
takes the first of them along the walk, share by share: no shorter start of the walk is
enough (`FirstEnough.least`), whatever a longer one would leave. When none is enough,
it takes all there is.

Not stated here: that the bonds are sold before the stock, and that only the cash to
keep is asked of the stock.
`Household/OneBasketCashExample.lean` works an invented household through it.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice
open Merrillfront.BrokerCash.Native (narrow_spec clipped)
open books.broker_cash (Charges)

namespace Merrillfront.OneBasket

/-! ## What an order brings and costs -/

/-- What an order worth `worth` brings, in cents, to the nearest once. -/
def gross (worth : ℕ) : ℕ := nearest worth cent

/-- What is charged on an order of `units` share units worth `worth`, in cents: the
commission, the greater of the least and so much a share, and the spread allowance, each
to the nearest once; nothing on an order of no units. -/
def charge (c : Charges) (units worth : ℕ) : ℕ :=
  if units = 0 then 0 else
    nearest (max (c.minimum.val * c.unit.val) (c.per_share.val * units) * 100)
        (10 ^ c.fee_scale.val * c.unit.val) +
      nearest (c.spread.val * worth) (10 ^ c.spread_scale.val * cent)

private theorem over_spec (figure : U128) (scale : U32) (per : U128) :
    over figure scale per ⦃ r => ∀ v, r = some v →
      v.val = nearest figure.val (10 ^ scale.val * per.val) ⦄ := by
  unfold over
  apply WP.spec_bind (Rounding.power10_spec scale)
  rintro (_ | power) hp
  · simp
  simp only [lift, bind_ok]
  cases e : power.checked_mul per with
  | none => simp
  | some whole =>
    have hw := times128 e
    rw [hp power rfl] at hw
    simp only
    rcases Nat.eq_zero_or_pos whole.val with z | pos
    · have : whole = 0#u128 := UScalar.eq_of_val_eq (by simpa using z)
      subst this
      simp [books.rounding.nearest]
    apply WP.spec_bind (Rounding.nearest_spec figure whole pos)
    rintro _ ⟨n, rfl, hn⟩
    simp only
    refine WP.spec_mono (narrow_spec n) fun r h v hv => ?_
    rw [h v hv, hn, hw]

/-- **What an order brings and costs.** It gives nothing only when a figure does not fit. -/
theorem order_spec (sold : Sold) (c : Charges) :
    order sold c ⦃ r => ∀ g m s, r = some (g, m, s) →
      g.val = gross sold.worth.val ∧
        m.val + s.val = charge c sold.units.val sold.worth.val ⦄ := by
  have cent_ : CENT.val = cent := by simp [CENT, cent]
  unfold order
  apply WP.spec_bind (Rounding.nearest_spec sold.worth CENT (by rw [cent_]; simp [cent]))
  rintro _ ⟨g0, rfl, h0⟩
  simp only
  apply WP.spec_bind (narrow_spec g0)
  rintro (_ | g) hg
  · simp
  have hg : g.val = gross sold.worth.val := by rw [hg g rfl, h0, cent_, gross]
  simp only
  split
  · rename_i z
    simp only [WP.spec_ok]
    rintro g' m s h
    cases h
    exact ⟨hg, by simp [charge, z]⟩
  rename_i nz
  have nz : sold.units.val ≠ 0 := fun h => nz (UScalar.eq_of_val_eq (by simpa using h))
  simp only [lift, bind_ok]
  cases e1 : c.minimum.checked_mul (UScalar.cast .U128 c.unit) with
  | none => simp
  | some least =>
  simp only
  cases e2 : c.per_share.checked_mul (UScalar.cast .U128 sold.units) with
  | none => simp
  | some each =>
  simp only
  have most : (if each > least then ok each else ok least : Result U128) ⦃ f =>
      f.val = max least.val each.val ⦄ := by
    split
    · rename_i l
      have : least.val < each.val := l
      simp only [WP.spec_ok]; omega
    · rename_i l
      have : ¬ least.val < each.val := l
      simp only [WP.spec_ok]; omega
  apply WP.spec_bind most
  intro fee hf
  cases e3 : fee.checked_mul 100#u128 with
  | none => simp
  | some fee1 =>
  simp only
  apply WP.spec_bind (over_spec fee1 c.fee_scale (UScalar.cast .U128 c.unit))
  rintro (_ | m) hm
  · simp
  have hm := hm m rfl
  simp only
  cases e4 : c.spread.checked_mul sold.worth with
  | none => simp
  | some weighted =>
  simp only
  apply WP.spec_bind (over_spec weighted c.spread_scale CENT)
  rintro (_ | s) hs
  · simp
  have hs := hs s rfl
  simp only [WP.spec_ok]
  rintro g' m' s' h
  cases h
  have h1 := times128 e1
  have h2 := times128 e2
  have h3 := times128 e3
  have h4 := times128 e4
  simp only [U64.cast_U128_val_eq, UScalar.ofNatCore_val_eq] at h1 h2 h3 hm
  refine ⟨hg, ?_⟩
  rw [charge, ite_eq_right nz, hm, hs, h3, hf, h1, h2, h4, cent_]

/-! ## What the orders of a run bring and cost -/

section Orders

variable {n k : ℕ} (o : Fin n → Offer) (before : Fin k → Sold) (c : Charges)

/-- What `v` of each unit adds to a figure over the lots of security `s`. -/
def ofSecurity (s : ℕ) (v : Fin n → ℕ) (sold : Fin n → ℕ) : ℕ :=
  ∑ a, if (o a).security.val = s then v a * sold a else 0

/-- The share units of the order of security `s` once `sold` units of each lot join
what it held before, and what the order is worth. -/
def orderUnits (sold : Fin n → ℕ) (s : Fin k) : ℕ :=
  (before s).units.val + ofSecurity o s (fun _ => 1) sold

def orderWorth (sold : Fin n → ℕ) (s : Fin k) : ℕ :=
  (before s).worth.val + ofSecurity o s (fun a => (o a).price.val) sold

/-- What all orders bring in cents, and what is charged on them. -/
def brought (sold : Fin n → ℕ) : ℕ := ∑ s, gross (orderWorth o before sold s)

def charged (sold : Fin n → ℕ) : ℕ :=
  ∑ s, charge c (orderUnits o before sold s) (orderWorth o before sold s)

/-- **The books cover the cash to keep** (S17): `cash` and what the orders bring are
at least `keep` and every charge on them, in whole cents. -/
def Covers (cash keep : ℕ) (sold : Fin n → ℕ) : Prop :=
  keep + charged o before c sold ≤ cash + brought o before sold

/-- **What is sold of a sleeve for the cash to keep** (S17): the first point of its walk
whose books cover it, or all of the sleeve. -/
abbrev Raises (unit cash keep : ℕ) : (Fin n → ℕ) → Prop :=
  Sells o unit (Covers o before c cash keep)

variable {o before c}

private theorem of_security_mono {s : ℕ} {v p q : Fin n → ℕ} (le : ∀ a, p a ≤ q a) :
    ofSecurity o s v p ≤ ofSecurity o s v q :=
  Finset.sum_le_sum fun a _ => by
    split
    · exact Nat.mul_le_mul_left _ (le a)
    · exact le_rfl

private theorem nearest_le {n m d : ℕ} (le : n ≤ m) : nearest n d ≤ nearest m d := by
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · simp only [nearest, Nat.div_zero, Nat.mod_zero]
    split <;> split <;> omega
  · exact nearest_mono pos le

private theorem charge_mono {u u' w w' : ℕ} (hu : u ≤ u') (hw : w ≤ w') :
    charge c u w ≤ charge c u' w' := by
  unfold charge
  split
  · exact Nat.zero_le _
  rw [ite_eq_right (by omega)]
  have m := Nat.mul_le_mul_left c.per_share.val hu
  exact Nat.add_le_add (nearest_le (by omega)) (nearest_le (Nat.mul_le_mul_left _ hw))

/-- What an order brings is within half a cent of its worth. -/
private theorem gross_near (w : ℕ) :
    2 * (gross w * cent) ≤ 2 * w + cent ∧ 2 * w ≤ 2 * (gross w * cent) + cent := by
  have h := Nat.div_add_mod w cent
  have r := Nat.mod_lt w (show 0 < cent by simp [cent])
  unfold gross nearest
  simp only
  generalize cent = C at *
  rw [Nat.mul_comm] at h
  split <;> (try rw [Nat.add_mul, Nat.one_mul]) <;>
    generalize w / C * C = q at * <;> omega

/-- What two orders bring differs by no more than their worth, and a cent. -/
private theorem gross_step (w w' : ℕ) :
    gross w' * cent + w ≤ gross w * cent + w' + cent := by
  have a := (gross_near w).2
  have b := (gross_near w').1
  generalize cent = C at *
  omega

/-- The lots' worth is the sum of what they add to each order. -/
private theorem dollars_by_order (known : ∀ a, (o a).security.val < k) (sold : Fin n → ℕ) :
    ∑ s : Fin k, ofSecurity o s (fun a => (o a).price.val) sold = dollars o sold := by
  unfold ofSecurity dollars
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single ⟨(o a).security.val, known a⟩]
  · simp
  · intro s _ ne
    exact ite_eq_right fun e => ne (Fin.ext e.symm)
  · simp

/-- **How much further a sale must go.** If the books cover the cash to keep after a sale
`q` and not after a shorter one `p`, then `q` is worth more than `p` by what `p` leaves
missing, but for a cent an order. -/
private theorem further {cash keep : ℕ} {p q : Fin n → ℕ} (le : ∀ a, p a ≤ q a)
    (known : ∀ a, (o a).security.val < k) (priced : ∀ a, 0 < (o a).price.val)
    (enough : Covers o before c cash keep q) (short : ¬ Covers o before c cash keep p) :
    dollars o p + max 1 ((keep + charged o before c p - (cash + brought o before p) - k) * cent) ≤
      dollars o q := by
  unfold Covers at enough short
  have rounding : ∀ w w', gross w' * cent + w ≤ gross w * cent + w' + cent := gross_step
  generalize cent = C at rounding ⊢
  have fees : charged o before c p ≤ charged o before c q :=
    Finset.sum_le_sum fun s _ => charge_mono
      (Nat.add_le_add_left (of_security_mono le) _) (Nat.add_le_add_left (of_security_mono le) _)
  have step : brought o before q * C + dollars o p ≤
      brought o before p * C + dollars o q + k * C := by
    have all : ∑ s, (gross (orderWorth o before q s) * C + orderWorth o before p s) ≤
        ∑ s, (gross (orderWorth o before p s) * C + orderWorth o before q s + C) :=
      Finset.sum_le_sum fun s _ => rounding _ _
    simp only [orderWorth, Finset.sum_add_distrib, dollars_by_order known, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.sum_mul] at all
    simp only [brought, orderWorth]
    omega
  have more : dollars o p < dollars o q := by
    have worth_le : ∀ a, (o a).price.val * p a ≤ (o a).price.val * q a :=
      fun a => Nat.mul_le_mul_left _ (le a)
    refine lt_of_le_of_ne (Finset.sum_le_sum fun a _ => worth_le a) fun e => ?_
    have same := (Finset.sum_eq_sum_iff_of_le fun a _ => worth_le a).mp e
    obtain rfl : p = q := funext fun a =>
      Nat.eq_of_mul_eq_mul_left (priced a) (same a (Finset.mem_univ a))
    exact short enough
  have gap : (keep + charged o before c p - (cash + brought o before p) - k) * C + dollars o p ≤
      dollars o q := by
    rcases Nat.le_total (keep + charged o before c p - (cash + brought o before p)) k with z | z
    · rw [Nat.sub_eq_zero_of_le z]; omega
    have : (keep + charged o before c p - (cash + brought o before p) - k) + k +
        brought o before p ≤ brought o before q := by omega
    have := Nat.mul_le_mul_right C this
    rw [Nat.add_mul, Nat.add_mul] at this
    omega
  omega

end Orders

/-! ## The translated functions -/

/-- What `g` adds up to over the first `j`. -/
private def first {n : ℕ} (g : Fin n → ℕ) (j : ℕ) : ℕ := ∑ a, if a.val < j then g a else 0

private theorem first_succ {n : ℕ} (g : Fin n → ℕ) {j : ℕ} (h : j < n) :
    first g (j + 1) = first g j + g ⟨j, h⟩ := by
  have each : ∀ a : Fin n, (if a.val < j + 1 then g a else 0) =
      (if a.val < j then g a else 0) + if a = ⟨j, h⟩ then g a else 0 := by
    intro a
    rcases lt_trichotomy a.val j with lt | e | gt
    · have : a ≠ ⟨j, h⟩ := fun e => by simp [e] at lt
      simp [lt, this, show a.val < j + 1 by omega]
    · have : a = ⟨j, h⟩ := Fin.ext e
      simp [this]
    · have : a ≠ ⟨j, h⟩ := fun e => by simp [e] at gt
      simp [this, show ¬ a.val < j + 1 by omega, show ¬ a.val < j by omega]
  unfold first
  rw [Finset.sum_congr rfl fun a _ => each a, Finset.sum_add_distrib]
  simp

private theorem first_all {n : ℕ} (g : Fin n → ℕ) {j : ℕ} (h : n ≤ j) : first g j = ∑ a, g a :=
  Finset.sum_congr rfl fun a _ => ite_eq_left (lt_of_lt_of_le a.isLt h)

private theorem taken_at {n : ℕ} {sold : Slice U64} {j : Usize} (hj : j.val < n)
    (len : sold.val.length = n) :
    Slice.index_usize sold j ⦃ x => x.val = takenOf sold.val (⟨j.val, hj⟩ : Fin n) ⦄ := by
  have h : j.val < sold.val.length := by omega
  refine WP.spec_mono (Slice.index_usize_spec sold j h) fun x hx => ?_
  rw [hx]
  simp [takenOf, List.getElem?_eq_getElem h]

private theorem lot_at {offers : Slice Offer} {j : Usize} (h : j.val < offers.val.length) :
    Slice.index_usize offers j ⦃ x => x = lotsOf offers ⟨j.val, h⟩ ⦄ :=
  WP.spec_mono (Slice.index_usize_spec offers j h) fun _ e => e

private theorem next_ {j : Usize} {n : ℕ} (h : j.val < n) (most : n ≤ Usize.max) :
    (j + 1#usize : Result Usize) ⦃ j1 => j1.val = j.val + 1 ⦄ :=
  WP.spec_mono (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac)) fun _ e => by simpa using e

private theorem joined_spec (offers : Slice Offer) (sold : Slice U64) (s : Usize) (b : Sold)
    (len : sold.val.length = offers.val.length) :
    joined offers sold s b ⦃ r => ∀ v, r = some v →
      v.units.val = b.units.val + ofSecurity (lotsOf offers) s.val (fun _ => 1) (takenOf sold.val) ∧
      v.worth.val = b.worth.val + ofSecurity (lotsOf offers) s.val
        (fun a => (lotsOf offers a).price.val) (takenOf sold.val) ⦄ := by
  let o := lotsOf offers
  let t : Fin offers.val.length → ℕ := takenOf sold.val
  let g (v : Fin offers.val.length → ℕ) : Fin offers.val.length → ℕ :=
    fun a => if (o a).security.val = s.val then v a * t a else 0
  unfold joined joined_loop
  apply loop.spec_decr_nat (measure := fun (x : Sold × Usize) => offers.val.length - x.2.val)
    (inv := fun (x : Sold × Usize) =>
      x.1.units.val = b.units.val + first (g fun _ => 1) x.2.val ∧
      x.1.worth.val = b.worth.val + first (g fun a => (o a).price.val) x.2.val)
  · rintro ⟨all, j⟩ ⟨hu, hw⟩
    replace hu : all.units.val = b.units.val + first (g fun _ => 1) j.val := hu
    replace hw : all.worth.val = b.worth.val + first (g fun a => (o a).price.val) j.val := hw
    simp only [joined_loop.body]
    split
    · rename_i lt
      have hj : j.val < offers.val.length := by simpa using lt
      have s1 := first_succ (g fun _ => 1) hj
      have s2 := first_succ (g fun a => (o a).price.val) hj
      apply WP.spec_bind (lot_at hj)
      rintro lot rfl
      split
      · rename_i same
        have same : (o ⟨j.val, hj⟩).security.val = s.val := congrArg UScalar.val same
        apply WP.spec_bind (taken_at hj len)
        intro x hx
        rw [show g (fun _ => 1) ⟨j.val, hj⟩ = x.val by simp [g, same, hx, t]] at s1
        rw [show g (fun a => (o a).price.val) ⟨j.val, hj⟩ =
          (o ⟨j.val, hj⟩).price.val * x.val by simp only [g, same, ite_true, hx, t]] at s2
        simp only [lift, bind_ok]
        have a1 := U64.checked_add_bv_spec all.units x
        cases e1 : all.units.checked_add x with
        | none => simp
        | some units =>
        rw [e1] at a1
        simp only
        cases e2 : (lotsOf offers ⟨j.val, hj⟩).price.checked_mul (UScalar.cast .U128 x) with
        | none => simp
        | some more =>
        have a2 := times128 e2
        simp only [U64.cast_U128_val_eq] at a2
        simp only
        cases e3 : all.worth.checked_add more with
        | none => simp
        | some worth =>
        have a3 := plus128 e3
        simp only
        apply WP.spec_bind (next_ hj offers.property)
        intro j1 hj1
        simp only [WP.spec_ok]
        refine ⟨⟨?_, ?_⟩, by omega⟩
        · show units.val = _
          rw [hj1, a1.2.1, hu]
          exact (Nat.add_assoc _ _ _).trans (congrArg _ s1.symm)
        · show worth.val = _
          rw [hj1, a3, a2, hw]
          exact (Nat.add_assoc _ _ _).trans (congrArg _ s2.symm)
      · rename_i other
        have other : ¬ (o ⟨j.val, hj⟩).security.val = s.val :=
          fun e => other (UScalar.eq_of_val_eq e)
        rw [show g (fun _ => 1) ⟨j.val, hj⟩ = 0 from ite_eq_right other, Nat.add_zero] at s1
        rw [show g (fun a => (o a).price.val) ⟨j.val, hj⟩ = 0 from ite_eq_right other,
          Nat.add_zero] at s2
        apply WP.spec_bind (next_ hj offers.property)
        intro j1 hj1
        simp only [WP.spec_ok]
        exact ⟨⟨hu.trans (by rw [hj1]; exact congrArg _ s1.symm),
          hw.trans (by rw [hj1]; exact congrArg _ s2.symm)⟩, by omega⟩
    · rename_i ge
      have ge : offers.val.length ≤ j.val := by
        have : ¬ j.val < offers.val.length := by simpa using ge
        omega
      simp only [WP.spec_ok]
      rintro v e
      cases e
      rw [first_all _ ge] at hu hw
      exact ⟨hu, hw⟩
  · simp [first]

/-- The orders of a slice, by security. -/
abbrev ordersOf (before : Slice Sold) (s : Fin before.val.length) : Sold := before.val[s]

/-- **What the orders bring and cost**, once `sold` units of each lot join them. -/
theorem book_spec (offers : Slice Offer) (sold : Slice U64) (before : Slice Sold) (c : Charges)
    (len : sold.val.length = offers.val.length) :
    book offers sold before c ⦃ r => ∀ g m, r = some (g, m) →
      g.val = brought (lotsOf offers) (ordersOf before) (takenOf sold.val) ∧
      m.val = charged (lotsOf offers) (ordersOf before) c (takenOf sold.val) ⦄ := by
  let o := lotsOf offers
  let b := ordersOf before
  let t : Fin offers.val.length → ℕ := takenOf sold.val
  let G : Fin before.val.length → ℕ := fun s => gross (orderWorth o b t s)
  let M : Fin before.val.length → ℕ := fun s => charge c (orderUnits o b t s) (orderWorth o b t s)
  unfold book book_loop
  apply loop.spec_decr_nat
    (measure := fun (x : U64 × U64 × Usize) => before.val.length - x.2.2.val)
    (inv := fun (x : U64 × U64 × Usize) => x.1.val = first G x.2.2.val ∧
      x.2.1.val = first M x.2.2.val)
  · rintro ⟨g, m, s⟩ ⟨hg, hm⟩
    replace hg : g.val = first G s.val := hg
    replace hm : m.val = first M s.val := hm
    simp only [book_loop.body]
    split
    · rename_i lt
      have hs : s.val < before.val.length := by simpa using lt
      apply WP.spec_bind (Slice.index_usize_spec before s hs)
      intro prior hp
      apply WP.spec_bind (joined_spec offers sold s prior len)
      rintro (_ | all) ha
      · simp
      obtain ⟨hu, hw⟩ := ha all rfl
      replace hu : all.units.val = orderUnits o b t ⟨s.val, hs⟩ := by rw [hu, hp]; rfl
      replace hw : all.worth.val = orderWorth o b t ⟨s.val, hs⟩ := by rw [hw, hp]; rfl
      simp only
      apply WP.spec_bind (order_spec all c)
      rintro (_ | ⟨og, oc, os⟩) ho
      · simp
      obtain ⟨h1, h2⟩ := ho og oc os rfl
      rw [hu, hw] at h2
      rw [hw] at h1
      simp only [lift, bind_ok]
      show WP.spec (match g.checked_add og with
        | none => ok (ControlFlow.done none)
        | some sum => match oc.checked_add os with
          | none => ok (ControlFlow.done none)
          | some charge => match m.checked_add charge with
            | none => ok (ControlFlow.done none)
            | some sum1 => do
              let s1 ← s + 1#usize
              ok (ControlFlow.cont (sum, sum1, s1))) _
      have a1 := U64.checked_add_bv_spec g og
      cases e1 : g.checked_add og with
      | none => simp
      | some sum =>
      rw [e1] at a1
      simp only
      have a2 := U64.checked_add_bv_spec oc os
      cases e2 : oc.checked_add os with
      | none => simp
      | some cost =>
      rw [e2] at a2
      simp only
      have a3 := U64.checked_add_bv_spec m cost
      cases e3 : m.checked_add cost with
      | none => simp
      | some sum1 =>
      rw [e3] at a3
      simp only
      apply WP.spec_bind (next_ hs before.property)
      intro s1 hs1
      simp only [WP.spec_ok]
      refine ⟨⟨?_, ?_⟩, by omega⟩
      · show sum.val = _
        rw [hs1, first_succ G hs, a1.2.1, hg, h1]
      · show sum1.val = _
        rw [hs1, first_succ M hs, a3.2.1, a2.2.1, hm, h2]
    · rename_i ge
      have ge : before.val.length ≤ s.val := by
        have : ¬ s.val < before.val.length := by simpa using ge
        omega
      simp only [WP.spec_ok]
      rintro g' m' e
      cases e
      rw [first_all _ ge] at hg hm
      exact ⟨hg, hm⟩
  · simp [first]

private theorem value_spec (offers : Slice Offer) (sold : Slice U64) (k : Usize)
    (len : sold.val.length = offers.val.length) :
    value offers sold k ⦃ r => ∀ w, r = some w →
      w.val = dollars (lotsOf offers) (takenOf sold.val) ∧
      (∀ a, (lotsOf offers a).security.val < k.val) ∧
      ∀ a, 0 < (lotsOf offers a).price.val ⦄ := by
  let o := lotsOf offers
  let g : Fin offers.val.length → ℕ := fun a => (o a).price.val * takenOf sold.val a
  unfold value value_loop
  apply loop.spec_decr_nat (measure := fun (x : U128 × Usize) => offers.val.length - x.2.val)
    (inv := fun (x : U128 × Usize) => x.1.val = first g x.2.val ∧
      ∀ a : Fin offers.val.length, a.val < x.2.val →
        (o a).security.val < k.val ∧ 0 < (o a).price.val)
  · rintro ⟨sum, j⟩ ⟨hs, ha⟩
    replace hs : sum.val = first g j.val := hs
    replace ha : ∀ a : Fin offers.val.length, a.val < j.val →
      (o a).security.val < k.val ∧ 0 < (o a).price.val := ha
    simp only [value_loop.body]
    split
    · rename_i lt
      have hj : j.val < offers.val.length := by simpa using lt
      apply WP.spec_bind (lot_at hj)
      rintro lot rfl
      split
      · simp
      rename_i nz
      split
      · simp
      rename_i in_
      have p0 : 0 < (o ⟨j.val, hj⟩).price.val := by
        rcases Nat.eq_zero_or_pos (o ⟨j.val, hj⟩).price.val with z | p
        · exact absurd (UScalar.eq_of_val_eq (z.trans (by simp))) nz
        · exact p
      have k0 : (o ⟨j.val, hj⟩).security.val < k.val := not_le.mp in_
      apply WP.spec_bind (taken_at hj len)
      intro x hx
      simp only [lift, bind_ok]
      cases e2 : (lotsOf offers ⟨j.val, hj⟩).price.checked_mul (UScalar.cast .U128 x) with
      | none => simp
      | some more =>
      have a2 := times128 e2
      simp only [U64.cast_U128_val_eq] at a2
      simp only
      cases e3 : sum.checked_add more with
      | none => simp
      | some next =>
      have a3 := plus128 e3
      simp only
      apply WP.spec_bind (next_ hj offers.property)
      intro j1 hj1
      simp only [WP.spec_ok]
      refine ⟨⟨?_, fun a la => ?_⟩, by omega⟩
      · show next.val = _
        rw [hj1, first_succ g hj, a3, a2, hs, hx]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp (hj1 ▸ la) with l | e
        · exact ha a l
        · rw [show a = ⟨j.val, hj⟩ from Fin.ext e]; exact ⟨k0, p0⟩
    · rename_i ge
      have ge : offers.val.length ≤ j.val := by
        have : ¬ j.val < offers.val.length := by simpa using ge
        omega
      simp only [WP.spec_ok]
      rintro w e
      cases e
      rw [first_all _ ge] at hs
      exact ⟨hs, fun a => (ha a (lt_of_lt_of_le a.isLt ge)).1,
        fun a => (ha a (lt_of_lt_of_le a.isLt ge)).2⟩
  · simp [first]

/-- A longer start sells no less of any lot. -/
private theorem units_mono {n : ℕ} {o : Fin n → Offer} {unit : ℕ} {t z : Fin n → ℕ}
    (le : ∀ a, t a ≤ z a) (most : ∀ a, unitsOf o unit t a ≤ (o a).left.val) (a : Fin n) :
    unitsOf o unit t a ≤ unitsOf o unit z a := by
  classical
  by_cases g : Gone o unit z a
  · exact (most a).trans_eq (by rw [unitsOf, ite_eq_left g])
  · have : ¬ Gone o unit t a := fun h =>
      g ⟨fun b sb => ⟨(h.1 b sb).1, (h.1 b sb).2.trans (le b)⟩,
        h.2.imp fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 (le b)⟩⟩
    rw [unitsOf, unitsOf, ite_eq_right g, ite_eq_right this]
    exact Nat.mul_le_mul_right _ (le a)

/-- **The rule sells a sleeve down to the first point whose books cover the cash to
keep, and there is no other** (S17). `short` is what is then still missing: nothing,
unless all of the sleeve is sold. The function never fails, and gives nothing only when
a figure does not fit or the lots are not in the order of the walk. -/
theorem raise_spec (offers : Slice Offer) (unit : U64) (before : Slice Sold) (cash keep : U64)
    (c : Charges) :
    raise offers unit before cash keep c ⦃ r => ∀ x, r = some x →
      x.sold.val.length = offers.val.length ∧
      Raises (lotsOf offers) (ordersOf before) c unit.val cash.val keep.val
        (takenOf x.sold.val) ∧
      (∀ s, Raises (lotsOf offers) (ordersOf before) c unit.val cash.val keep.val s →
        s = takenOf x.sold.val) ∧
      x.short.val =
        keep.val + charged (lotsOf offers) (ordersOf before) c (takenOf x.sold.val) -
          (cash.val + brought (lotsOf offers) (ordersOf before) (takenOf x.sold.val)) ⦄ := by
  classical
  let o := lotsOf offers
  let b := ordersOf before
  unfold raise
  split
  · simp
  rename_i nz
  have pos : 0 < unit.val := by
    rcases Nat.eq_zero_or_pos unit.val with z | p
    · exact absurd (UScalar.eq_of_val_eq (by simpa using z)) nz
    · exact p
  apply WP.spec_bind (sleeve_spec offers unit pos)
  rintro (_ | items) ⟨-, found⟩
  · simp
  have hx := found items rfl
  rw [← deref_val] at hx
  simp only
  let x : Fin offers.val.length → Item := fun a =>
    (alloc.vec.Vec.deref items).val[a.val]'(by have := a.isLt; have := hx.choose; omega)
  have piece : ∀ a, IsPiece o unit.val a (x a) := hx.choose_spec
  let all := ∑ a, (o a).price.val * (o a).left.val
  unfold raise_loop
  apply loop.spec_decr_nat (measure := fun need : U128 => all + 1 - need.val)
    (inv := fun need : U128 => ∀ z, IsStart x z → dollars o (unitsOf o unit.val z) < need.val →
      ¬ Covers o b c cash.val keep.val (unitsOf o unit.val z))
  · intro need sofar
    simp only [raise_loop.body]
    apply WP.spec_bind (sell_spec offers unit _ need pos hx)
    rintro (_ | sold) ⟨-, right⟩
    · simp
    obtain ⟨size, up, t, first_, e⟩ := right sold rfl
    replace first_ : FirstEnough x (fun z => need.val ≤ dollars o (unitsOf o unit.val z)) t :=
      first_
    have size' : (alloc.vec.Vec.deref sold).val.length = offers.val.length := by
      rw [deref_val]; exact size
    simp only
    apply WP.spec_bind (value_spec offers _ _ size')
    rintro (_ | worth) hv
    · simp
    obtain ⟨hw, known, priced⟩ := hv worth rfl
    rw [deref_val] at hw
    replace known : ∀ a, (o a).security.val < before.val.length := fun a =>
      lt_of_lt_of_eq (known a) (by simp)
    simp only
    apply WP.spec_bind (book_spec offers _ before c size')
    rintro (_ | ⟨got, cost⟩) hb
    · simp
    obtain ⟨hg, hm⟩ := hb got cost rfl
    rw [deref_val] at hg hm
    simp only [lift, bind_ok]
    show WP.spec (match cash.checked_add got with
      | none => ok (ControlFlow.done none)
      | some have_ => match keep.checked_add cost with
        | none => ok (ControlFlow.done none)
        | some out =>
          let short := core.num.U64.saturating_sub out have_
          if short = 0#u64 then ok (ControlFlow.done (some ({ sold, short } : Raised)))
          else if worth < need then ok (ControlFlow.done (some ({ sold, short } : Raised)))
          else
            match U128.checked_mul (UScalar.cast .U128 (core.num.U64.saturating_sub short
              (UScalar.cast .U64 (Slice.len before)))) CENT with
            | none => ok (ControlFlow.done none)
            | some more => do
              let more1 ← if more = 0#u128 then ok 1#u128 else ok more
              match worth.checked_add more1 with
              | none => ok (ControlFlow.done none)
              | some next => ok (ControlFlow.cont next)) _
    have a1 := U64.checked_add_bv_spec cash got
    cases e1 : cash.checked_add got with
    | none => simp
    | some have_ =>
    rw [e1] at a1
    simp only
    have a2 := U64.checked_add_bv_spec keep cost
    cases e2 : keep.checked_add cost with
    | none => simp
    | some out =>
    rw [e2] at a2
    simp only
    have hs := clipped out have_
    generalize core.num.U64.saturating_sub out have_ = short at hs
    replace hs : short.val = keep.val + charged o b c (takenOf sold.val) -
        (cash.val + brought o b (takenOf sold.val)) := by
      rw [hs, a1.2.1, a2.2.1, hg, hm]
    -- What is sold is the answer, when it covers or is all there is.
    have answer : Covers o b c cash.val keep.val (unitsOf o unit.val t) ∨
          dollars o (unitsOf o unit.val t) < need.val →
        ∀ y, some ({ sold := sold, short := short } : Raised) = some y →
          y.sold.val.length = offers.val.length ∧
          Raises o b c unit.val cash.val keep.val (takenOf y.sold.val) ∧
          (∀ s, Raises o b c unit.val cash.val keep.val s → s = takenOf y.sold.val) ∧
          y.short.val = keep.val + charged o b c (takenOf y.sold.val) -
            (cash.val + brought o b (takenOf y.sold.val)) := by
      rintro stop y hy
      cases hy
      have raised : Raises o b c unit.val cash.val keep.val (takenOf sold.val) := by
        refine ⟨x, t, piece, ⟨first_.start, ?_, fun z hz le ne => ?_⟩, e⟩
        · exact stop.imp_right fun lt => first_.reached.resolve_left (not_le.mpr lt)
        · exact sofar z hz (not_le.mp (first_.least z hz le ne))
      exact ⟨size, raised, fun s h => sells_unique up h raised, hs⟩
    split
    · rename_i zero
      have zero : short.val = 0 := by rw [zero]; rfl
      simp only [WP.spec_ok]
      refine answer (Or.inl ?_)
      rw [← e]
      show _ ≤ _
      omega
    rename_i nonzero
    have nonzero : short.val ≠ 0 := fun h => nonzero (UScalar.eq_of_val_eq (by simpa using h))
    split
    · rename_i lt
      have lt : worth.val < need.val := lt
      simp only [WP.spec_ok]
      exact answer (Or.inr (by rw [← e, ← hw]; exact lt))
    rename_i ge
    have ge : need.val ≤ worth.val := not_lt.mp ge
    have missing := clipped short (UScalar.cast .U64 (Slice.len before))
    generalize core.num.U64.saturating_sub short (UScalar.cast .U64 (Slice.len before)) = left
      at missing
    have cast_ : (UScalar.cast .U64 (Slice.len before)).val = before.val.length := by simp
    rw [cast_] at missing
    cases e5 : U128.checked_mul (UScalar.cast .U128 left) CENT with
    | none => simp
    | some more =>
    have a5 := times128 e5
    simp only [U64.cast_U128_val_eq] at a5
    replace a5 : more.val = left.val * cent := by rw [a5]; simp [CENT, cent]
    simp only
    have least : (if more = 0#u128 then ok 1#u128 else ok more : Result U128) ⦃ m =>
        m.val = max 1 more.val ⦄ := by
      split
      · rename_i z
        simp [z]
      · rename_i z
        have : more.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq (by simpa using h))
        simp only [WP.spec_ok]; omega
    apply WP.spec_bind least
    intro more1 h1
    cases e6 : worth.checked_add more1 with
    | none => simp
    | some next =>
    have a6 := plus128 e6
    simp only [WP.spec_ok]
    have most := (sells_means pos up (enough := fun s => need.val ≤ dollars o s)
      ⟨x, t, piece, first_, rfl⟩).1
    have bound : worth.val ≤ all := by
      rw [hw, e]
      exact Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ (most a)
    refine ⟨fun z hz lt cover => ?_, by omega⟩
    have distinct : ∀ a b, key (x a).rank = key (x b).rank → a = b := by
      intro a b h
      rw [(piece a).rank, (piece b).rank] at h
      rcases lt_trichotomy a b with l | rfl | l
      · exact absurd h (ne_of_lt (up a b l))
      · rfl
      · exact absurd h.symm (ne_of_lt (up b a l))
    have uncovered : ¬ Covers o b c cash.val keep.val (unitsOf o unit.val t) := by
      rw [← e]
      show ¬ _ ≤ _
      omega
    rcases starts_comparable distinct hz first_.start with le | le
    · by_cases same : z = t
      · exact uncovered (same ▸ cover)
      · exact sofar z hz (not_le.mp (first_.least z hz le same)) cover
    · have far := further (units_mono le most) known priced cover uncovered
      rw [← e, ← hs, ← hw, ← missing, ← a5, ← h1, ← a6] at far
      exact absurd lt (not_lt.mpr far)
  · intro z _ lt
    simp at lt

/-- **What is set aside for the purchase of stock** (S16), in cents: what the orders of
the review bring after their charges, less the stock sold for bonds. -/
def aside {k : ℕ} (orders : Fin k → Sold) (c : Charges) (forBonds : ℕ) : ℕ :=
  ∑ s, gross (orders s).worth.val -
    ∑ s, charge c (orders s).units.val (orders s).worth.val - nearest forBonds cent

/-- **What is set aside is that.** It gives nothing only when a figure does not fit. -/
theorem set_aside_spec (orders : Slice Sold) (forBonds : U128) (c : Charges) :
    set_aside orders forBonds c ⦃ r => ∀ v, r = some v →
      v.val = aside (ordersOf orders) c forBonds.val ⦄ := by
  have cent_ : CENT.val = cent := by simp [CENT, cent]
  unfold set_aside
  simp only [lift, bind_ok]
  generalize h1 : Array.to_slice (Std.Array.empty Offer) = none1
  generalize h2 : Array.to_slice (Std.Array.empty U64) = none2
  have z1 : none1.val.length = 0 := by rw [← h1]; simp
  have z2 : none2.val.length = 0 := by rw [← h2]; simp
  have bare : ∀ s v t, ofSecurity (lotsOf none1) s v t = 0 := fun s v t =>
    Finset.sum_eq_zero fun a _ => absurd a.isLt (by omega)
  apply WP.spec_bind (book_spec none1 none2 orders c (z2.trans z1.symm))
  rintro (_ | ⟨g, m⟩) hb
  · simp
  obtain ⟨hg, hm⟩ := hb g m rfl
  simp only [brought, charged, orderWorth, orderUnits, bare, Nat.add_zero] at hg hm
  simp only
  apply WP.spec_bind (Rounding.nearest_spec forBonds CENT (by rw [cent_]; simp [cent]))
  rintro _ ⟨v, rfl, hv⟩
  simp only
  apply WP.spec_bind (narrow_spec v)
  rintro (_ | moved) hn
  · simp
  simp only [WP.spec_ok]
  rintro r hr
  cases hr
  rw [clipped, clipped, hn moved rfl, hv, hg, hm, cent_, aside]

end Merrillfront.OneBasket
