module

public import Merrillfront.Household.OneBasketCash
public import Merrillfront.Household.BrokerSaleRows
public import Merrillfront.Household.BrokerLossCheck
public import Mathlib.Data.Nat.Size

/-!
# One basket: the lots held back because a sale could be a loss

The translated Rust is `needs` and `could_lose` of `shared/spec/rust/src/choice.rs`. They read
only the smallest sale of a lot: one share, or the whole lot when it holds less. The lot could
lose unless that sale brings (`brings`) its cost, seven cents (or more, when the cost is in
money dearer than the US dollar), and a cent for each doubling of the lots that share the cost
(`Clears`), after its part of the order's minimum commission. The
rule (`books::answer`, `Household/HouseholdAnswer.lean`) asks three times: before its first
choice with no part of the minimum; of that finished basket with the part the order leaves each
such sale; and, only when one of those could be at a barred loss, before a second choice with the
whole minimum.

**What is not proved here.** That the margin is enough. The lots a basket sells of one security
are one order, valued once and charged once, so rounding can move a cent from one lot to
another; and the books take the Canadian cost out of a pool, one lot after another. The margin
is meant to cover both, and the check of the finished basket refuses a loss it misses.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice
open books.broker_cash (Charges)
open books.basket (Sale HeldLot Bought Related check_losses)
open Merrillfront.BrokerCash.Native (UsLoss CaLoss Cleared Near check_losses_iff)

namespace Merrillfront.OneBasket

/-! ## The flag -/

/-- The worth of `cents` at the exchange rate `rate`, to the nearest cent. -/
def worthAt (cents rate : ℕ) : ℕ := nearest (cents * 10 ^ 12) rate

/-- **A sale out of the lot clears its cost** (S6): `piece` units of `h`, which alone bring
`cents`, bring their part of its cost and the margin. -/
def Clears (cents rate piece : ℕ) (h : books.choice.Holding) : Prop :=
  0 < h.units.val ∧ 7 ≤ cents ∧
    h.cost.val * piece + h.lots.val.size * h.units.val ≤ worthAt (cents - 7) rate * h.units.val

private theorem doublings_spec (n : U64) : doublings n ⦃ r => r.val = n.val.size ⦄ := by
  have small : n.val.size ≤ 64 := Nat.size_le.mpr (by scalar_tac)
  unfold doublings doublings_loop
  apply loop.spec_decr_nat (measure := fun (x : U64 × U64) => x.1.val)
    (inv := fun (x : U64 × U64) => x.2.val + x.1.val.size = n.val.size)
  · rintro ⟨left, digits⟩ inv
    simp only at inv
    simp only [doublings_loop.body]
    split
    · rename_i pos
      have pos : 0 < left.val := by scalar_tac
      have half : (left.val / 2).size + 1 = left.val.size := by
        conv_rhs => rw [← Nat.bit_bodd_div2 left.val]
        rw [Nat.size_bit (by rw [Nat.bit_bodd_div2]; omega), Nat.div2_val]
      split
      · step as ⟨l, hl⟩
        step as ⟨d, hd⟩
        refine ⟨?_, ?_⟩
        · rw [hd, hl]; omega
        · rw [hl]; exact Nat.div_lt_self pos (by omega)
      · rename_i full
        have : 64 ≤ digits.val := by scalar_tac
        have : 0 < left.val.size := Nat.size_pos.mpr pos
        omega
    · rename_i zero
      have z : left.val = 0 := by scalar_tac
      simp only [z, Nat.size_zero] at inv
      simpa using inv
  · simp

private theorem up_spec (figure per : U128) (pos : 0 < per.val) :
    up figure per ⦃ r => figure.val ≤ r.val * per.val ⦄ := by
  unfold up
  have split_ := Nat.div_add_mod figure.val per.val
  have rest_ := Nat.mod_lt figure.val pos
  step as ⟨whole, hw⟩
  step as ⟨left, hl⟩
  split
  · rename_i z
    have z : left.val = 0 := by simp [z]
    simp only [WP.spec_ok]
    rw [hw, Nat.mul_comm]
    omega
  · rename_i z
    have z : left.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq (by simpa using h))
    have two : 2 ≤ per.val := by omega
    have half : whole.val * 2 ≤ figure.val := by
      rw [hw]
      exact (Nat.mul_le_mul_left _ two).trans (Nat.div_mul_le_self _ _)
    step as ⟨k, hk⟩
    rw [hk, hw, Nat.add_mul, Nat.one_mul, Nat.mul_comm _ per.val]
    omega

/-- **A smallest sale that brings what the lot needs clears its cost.** -/
theorem needs_spec (rate piece : U64) (h : books.choice.Holding) :
    needs rate piece h ⦃ r => ∀ n, r = some n → 0 < rate.val ∧ 0 < n.val ∧
      ∀ cents, n.val ≤ cents → Clears cents rate.val piece.val h ⦄ := by
  have seven : ROUNDING.val = 7 := by simp [ROUNDING]
  have big : books.postings.RATE.val = 10 ^ 12 := by simp [books.postings.RATE]
  unfold needs
  split
  · simp
  rename_i r0
  split
  · simp
  rename_i u0
  have r0 : 0 < rate.val := by
    have : rate.val ≠ 0 := fun z => r0 (UScalar.eq_of_val_eq (by simpa using z))
    omega
  have u0 : 0 < h.units.val := by
    have : h.units.val ≠ 0 := fun z => u0 (UScalar.eq_of_val_eq (by simpa using z))
    omega
  simp only [lift, bind_ok]
  have c1 : (UScalar.cast .U128 h.cost).val = h.cost.val := by simp
  have c2 : (UScalar.cast .U128 piece).val = piece.val := by simp
  have c3 : (UScalar.cast .U128 h.units).val = h.units.val := by simp
  have fits : (UScalar.cast .U128 h.cost).val * (UScalar.cast .U128 piece).val ≤ U128.max := by
    have := Nat.mul_le_mul (show h.cost.val ≤ 2 ^ 64 - 1 by scalar_tac)
      (show piece.val ≤ 2 ^ 64 - 1 by scalar_tac)
    rw [c1, c2]
    scalar_tac
  step as ⟨part, hpart⟩
  rw [c1, c2] at hpart
  apply WP.spec_bind (up_spec part _ (by rw [c3]; exact u0))
  intro whole hwhole
  rw [c3, hpart] at hwhole
  apply WP.spec_bind (Merrillfront.BrokerCash.Native.narrow_spec whole)
  rintro (_ | cost) hcost
  · simp
  have hcost : cost.val = whole.val := by simpa using hcost
  apply WP.spec_bind (doublings_spec h.lots)
  intro d hd
  have c4 : (UScalar.cast .U128 cost).val = cost.val := by simp
  have c5 : (UScalar.cast .U128 d).val = d.val := by simp
  step as ⟨all, hall⟩
  rw [c4, c5] at hall
  have s1 := U128.checked_mul_bv_spec all (UScalar.cast .U128 rate)
  cases e1 : U128.checked_mul all (UScalar.cast .U128 rate) with
  | none => simp
  | some converted =>
  rw [e1] at s1
  have c6 : (UScalar.cast .U128 rate).val = rate.val := by simp
  simp only
  apply WP.spec_bind (Pₘ := fun dearer : U128 => 10 ^ 12 ≤ dearer.val ∧ dearer.val < 2 ^ 64)
  · split
    · rename_i h
      have h : books.postings.RATE.val < rate.val := by rw [← c6]; exact h
      rw [WP.spec_ok, c6]
      exact ⟨by omega, by scalar_tac⟩
    · rw [WP.spec_ok, big]; norm_num
  rintro dearer ⟨least, small⟩
  have c7 : (UScalar.cast .U128 ROUNDING).val = 7 := by simpa using seven
  step as ⟨margin, hmargin⟩
  rw [c7] at hmargin
  have s2 := U128.checked_add_bv_spec converted margin
  cases e2 : converted.checked_add margin with
  | none => simp
  | some total =>
  rw [e2] at s2
  have htotal := s2.2.1
  simp only
  apply WP.spec_bind (up_spec total _ (by rw [big]; norm_num))
  intro us hus
  rw [big] at hus
  apply WP.spec_mono (Merrillfront.BrokerCash.Native.narrow_spec us)
  intro x hx n e
  subst e
  have total : n.val = us.val := by simpa using hx
  refine ⟨r0, by omega, fun c le => ⟨u0, by omega, ?_⟩⟩
  have value : converted.val = all.val * rate.val := by rw [← c6]; exact s1.2.1
  have enough : all.val * rate.val ≤ (c - 7) * 10 ^ 12 := by
    rw [← value]
    omega
  have exact_ : nearest (all.val * rate.val) rate.val = all.val := by
    simp [nearest, Nat.mul_div_cancel _ r0, r0.ne']
  have worth : all.val ≤ worthAt (c - 7) rate.val := by
    rw [← exact_]; exact nearest_mono r0 enough
  have := Nat.mul_le_mul_right h.units.val worth
  rw [hall, hcost, hd, Nat.add_mul] at this
  omega

/-- The charges of a part of an order: `c`, but for the minimum commission. -/
def PartOf (own c : Charges) : Prop :=
  own.per_share = c.per_share ∧ own.fee_scale = c.fee_scale ∧ own.spread = c.spread ∧
    own.spread_scale = c.spread_scale ∧ own.unit = c.unit

private theorem borne_spec (c : Charges) (pieces : Option U64) :
    borne c pieces ⦃ r => ∀ own, r = some own → PartOf own c ∧
      ∀ k, pieces = some k → 0 < k.val ∧ c.minimum.val ≤ own.minimum.val * k.val ⦄ := by
  unfold borne
  rcases pieces with _ | k
  · simp [PartOf]
  simp only
  split
  · simp
  rename_i k0
  have k0 : 0 < k.val := by
    have : k.val ≠ 0 := fun z => k0 (UScalar.eq_of_val_eq (by simpa using z))
    omega
  have c1 : (UScalar.cast .U128 k).val = k.val := by simp
  simp only [lift, bind_ok]
  apply WP.spec_bind (up_spec c.minimum _ (by rw [c1]; exact k0))
  intro m hm
  rw [c1] at hm
  rw [WP.spec_ok]
  rintro own e
  cases e
  refine ⟨by simp [PartOf], ?_⟩
  rintro _ ⟨⟩
  exact ⟨k0, hm⟩

/-! ## The finished basket -/

/-- What a sale alone brings after its charges, in cents. -/
theorem brings_spec (sold : Sold) (c : Charges) :
    brings sold c ⦃ r => ∀ v, r = some v →
      v.val + charge c sold.units.val sold.worth.val = gross sold.worth.val ⦄ := by
  unfold brings
  apply WP.spec_bind (order_spec sold c)
  rintro (_ | ⟨g, m, s⟩) h
  · simp
  obtain ⟨hg, hc⟩ := h g m s rfl
  simp only [lift, bind_ok]
  have s1 := U64.checked_sub_bv_spec g m
  show (match g.checked_sub m with
    | none => ok none
    | some rest => ok (rest.checked_sub s)) ⦃ _ ⦄
  cases e1 : g.checked_sub m with
  | none => simp
  | some rest =>
  rw [e1] at s1
  have s2 := U64.checked_sub_bv_spec rest s
  rw [WP.spec_ok]
  intro v e2
  rw [e2] at s2
  have a := s1.2.1
  have b := s2.2.1
  omega

/-- **What a lot that could not lose brings**: its smallest sale, bearing its part of the
minimum, brings what the lot needs in each country. -/
theorem could_lose_spec (piece : Sold) (pieces : Option U64) (c : Charges) (need : U64 × U64) :
    could_lose piece pieces c need ⦃ r =>
      ∀ n, 0 < n.val → (r.1 = false ∧ n = need.1 ∨ r.2 = false ∧ n = need.2) →
        ∃ (own : Charges) (cents : ℕ), PartOf own c ∧
          (∀ k, pieces = some k → 0 < k.val ∧ c.minimum.val ≤ own.minimum.val * k.val) ∧
          n.val ≤ cents ∧ cents + charge own piece.units.val piece.worth.val = gross piece.worth.val ⦄ := by
  have fin : ∀ cents : U64, (0 < cents.val → ∃ own : Charges, PartOf own c ∧
      (∀ k, pieces = some k → 0 < k.val ∧ c.minimum.val ≤ own.minimum.val * k.val) ∧
      cents.val + charge own piece.units.val piece.worth.val = gross piece.worth.val) →
      ∀ n : U64, 0 < n.val → (decide (cents < need.1) = false ∧ n = need.1 ∨
        decide (cents < need.2) = false ∧ n = need.2) →
        ∃ (own : Charges) (cents : ℕ), PartOf own c ∧
          (∀ k, pieces = some k → 0 < k.val ∧ c.minimum.val ≤ own.minimum.val * k.val) ∧
          n.val ≤ cents ∧
          cents + charge own piece.units.val piece.worth.val = gross piece.worth.val := by
    intro cents h n pos which
    simp only [decide_eq_false_iff_not] at which
    have le : n.val ≤ cents.val := by
      rcases which with ⟨no, rfl⟩ | ⟨no, rfl⟩ <;> scalar_tac
    obtain ⟨own, a, b, d⟩ := h (by omega)
    exact ⟨own, cents.val, a, b, le, d⟩
  obtain ⟨u, k⟩ := need
  unfold could_lose
  apply WP.spec_bind (borne_spec c pieces)
  intro o h
  apply WP.spec_bind (Pₘ := fun cents : U64 => 0 < cents.val → ∃ own : Charges, PartOf own c ∧
      (∀ k, pieces = some k → 0 < k.val ∧ c.minimum.val ≤ own.minimum.val * k.val) ∧
      cents.val + charge own piece.units.val piece.worth.val = gross piece.worth.val)
  · rcases o with _ | own
    · simp
    simp only
    apply WP.spec_bind (brings_spec piece own)
    rintro (_ | v) hv
    · simp
    simp only [WP.spec_ok]
    exact fun _ => ⟨own, (h own rfl).1, (h own rfl).2, hv v rfl⟩
  · intro cents mid
    show ok (decide (cents < u), decide (cents < k)) ⦃ _ ⦄
    rw [WP.spec_ok]
    exact fin cents mid

end Merrillfront.OneBasket
