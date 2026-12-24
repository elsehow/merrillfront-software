module

public import Merrillfront.Household.OneBasketBuys

/-!
# One basket: the cash to keep

What an order brings and costs in whole cents (`gross`, `charge`), and what the orders
of a review leave for the purchase of stock when the taxable account opens short of the
cash to keep (`aside`, S16). Each has one answer, and the translated Rust gives it
(`order_spec`, `book_spec`, `set_aside_spec`). What the sheltered accounts give is in
`Simulator/Funding/CashOrder.lean`.

`Household/OneBasketCashExample.lean` works an invented order through it.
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
