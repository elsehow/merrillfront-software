module

public import Merrillfront.Household.OneBasketCash
public import Merrillfront.Household.BrokerSaleRows
public import Merrillfront.Household.BrokerLossCheck
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# One basket: the lots held back because a sale could be a loss

The translated Rust is `needs` and `could_lose` of `shared/spec/rust/src/choice.rs`. They read
only the smallest sale of a lot: one share, or the whole lot when it holds less. The lot could
lose unless that sale brings (`brings`) its cost, seven cents (or more, when the cost is in
money dearer than the US dollar), and a cent for each doubling of the lots that share the cost
(`Clears`), after its part of the order's minimum commission. The
rule (`books::answer`, `Simulator/Funding/HouseholdAnswer.lean`) asks three times: before its first
choice with no part of the minimum; of that finished basket with the part the order leaves each
such sale; and, only when one of those could be at a barred loss, before a second choice with the
whole minimum.

**What this proves.** The lots a basket sells of one security are one order, valued once and
charged once, and rounding can move a cent from one lot to another. `order_clears`: when no
lot of the order could lose, each one's part of the proceeds, less its part of the charge,
is at least its part of the cost, however many shares of each are sold. So the check of the
finished basket finds a loss only among the lots it was already asked about, and
`never_refused` says that it then refuses none.

**What is not proved here.** The ledger's own records, which split each sale between two
owners and take the Canadian cost out of a pool, one lot after another. The margin is meant to
cover those too; the simulator checks each order it carries out.
`Household/OneBasketHoldBackExample.lean` works an invented order through it.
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

/-! ## The lots of one order -/

/-- What a basket sells of one lot, in share units, and in cents the cost of the lot and
what the sale takes out of it. -/
structure Taken where
  held : ℕ
  units : ℕ
  cost : ℕ
  released : ℕ

/-- The smallest sale of a lot: one share, or all of it when it holds less. -/
def Taken.piece (c : Charges) (t : Taken) : ℕ := min c.unit.val t.held

/-- A sale is of at least the smallest, and takes out no more than its part of the cost,
to the cent. -/
def Taken.Sound (c : Charges) (t : Taken) : Prop :=
  0 < t.held ∧ t.piece c ≤ t.units ∧ t.released * t.held ≤ t.cost * t.units + t.held

/-- In an order of `all` units the smallest sale brings its charges, the margin and its part of
the cost, bearing at least the minimum commission's part by units. -/
def Taken.CannotLose (c : Charges) (price all : ℕ) (t : Taken) : Prop :=
  ∃ own : Charges, PartOf own c ∧ c.minimum.val * t.piece c ≤ own.minimum.val * all ∧
    (charge own (t.piece c) (t.piece c * price) + 8) * t.held + t.cost * t.piece c ≤
      gross (t.piece c * price) * t.held

/-- What each part of an order is paid: the worth through it to the nearest cent, less the
worth before it to the nearest cent (`books::rounding::part_cents`). -/
def paid : ℕ → List ℕ → List ℕ
  | _, [] => []
  | before, w :: rest => (gross (before + w) - gross before) :: paid (before + w) rest

private theorem near (n d : ℕ) (pos : 0 < d) :
    (nearest n d : ℚ) ≤ n / d + 1 / 2 ∧ (n : ℚ) / d ≤ nearest n d + 1 / 2 := by
  have h := Nat.div_add_mod n d
  have r := Nat.mod_lt n pos
  have dp : (0 : ℚ) < d := by exact_mod_cast pos
  have key : 2 * (nearest n d * d) ≤ 2 * n + d ∧ 2 * n ≤ 2 * (nearest n d * d) + d := by
    unfold nearest
    simp only
    rw [Nat.mul_comm] at h
    split <;> (try rw [Nat.add_mul, Nat.one_mul]) <;> generalize n / d * d = q at * <;> omega
  have k1 : (2 : ℚ) * (nearest n d * d) ≤ 2 * n + d := by exact_mod_cast key.1
  have k2 : (2 : ℚ) * n ≤ 2 * (nearest n d * d) + d := by exact_mod_cast key.2
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ dp]; linarith
  · rw [div_le_iff₀ dp]; linarith

private theorem cent_pos : 0 < cent := by simp [cent]

private theorem gross_mono {a b : ℕ} (h : a ≤ b) : gross a ≤ gross b := nearest_mono cent_pos h

private theorem paid_sum : ∀ (ws : List ℕ) (b : ℕ), (paid b ws).sum + gross b = gross (b + ws.sum)
  | [], b => by simp [paid]
  | w :: ws, b => by
    have := paid_sum ws (b + w)
    have := gross_mono (Nat.le_add_right b w)
    simp only [paid, List.sum_cons, ← Nat.add_assoc]
    omega

private theorem paid_near : ∀ (ws : List ℕ) (b i w g : ℕ), ws[i]? = some w →
    (paid b ws)[i]? = some g → (g : ℚ) ≤ w / cent + 1 ∧ (w : ℚ) / cent ≤ g + 1
  | [], _, _, _, _, h, _ => by simp at h
  | v :: ws, b, 0, w, g, h, k => by
    simp only [paid, List.getElem?_cons_zero, Option.some.injEq] at h k
    subst h k
    have m := gross_mono (Nat.le_add_right b v)
    have n1 := near b cent cent_pos
    have n2 := near (b + v) cent cent_pos
    rw [Nat.cast_sub m]
    simp only [gross] at *
    push_cast at *
    rw [add_div] at n2
    constructor <;> linarith [n1.1, n1.2, n2.1, n2.2]
  | v :: ws, b, i + 1, w, g, h, k => by
    simp only [paid, List.getElem?_cons_succ] at h k
    exact paid_near ws _ i w g h k

private theorem part_le (C G : ℕ) (pos : 0 < G) : ∀ (ws : List ℕ) (b i w m : ℕ),
    ws[i]? = some w → (Shares.divide C G b ws)[i]? = some m → (m : ℚ) ≤ C * w / G + 1
  | [], _, _, _, _, h, _ => by simp at h
  | v :: ws, b, 0, w, m, h, k => by
    simp only [Shares.divide, List.getElem?_cons_zero, Option.some.injEq] at h k
    subst h k
    have gp : (0 : ℚ) < G := by exact_mod_cast pos
    have le : C * b / G ≤ C * (b + v) / G := Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
    rw [Nat.cast_sub le]
    have a : ((C * (b + v) / G : ℕ) : ℚ) ≤ ((C * (b + v) : ℕ) : ℚ) / G := Nat.cast_div_le
    have z : C * b < (C * b / G + 1) * G := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    have z : ((C * b : ℕ) : ℚ) / G < ((C * b / G : ℕ) : ℚ) + 1 := by
      rw [div_lt_iff₀ gp]; exact_mod_cast z
    push_cast at a z ⊢
    have e : (C : ℚ) * (b + v) / G = C * b / G + C * v / G := by ring
    rw [e] at a
    linarith
  | v :: ws, b, i + 1, w, m, h, k => by
    simp only [Shares.divide, List.getElem?_cons_succ] at h k
    exact part_le C G pos ws _ i w m h k

/-- The commission before rounding, in cents. -/
private def fee (c : Charges) (u : ℕ) : ℚ :=
  max (c.minimum.val * c.unit.val : ℚ) (c.per_share.val * u) * (100 / (10 ^ c.fee_scale.val * c.unit.val))

private def rate (c : Charges) : ℚ := c.spread.val / 10 ^ c.spread_scale.val

private theorem charge_near (c : Charges) (unit : 0 < c.unit.val) (u w : ℕ) (pos : 0 < u) :
    (charge c u w : ℚ) ≤ fee c u + rate c * (w / cent) + 1 ∧
      fee c u + rate c * (w / cent) ≤ charge c u w + 1 := by
  have a := near (max (c.minimum.val * c.unit.val) (c.per_share.val * u) * 100)
    (10 ^ c.fee_scale.val * c.unit.val) (by positivity)
  have b := near (c.spread.val * w) (10 ^ c.spread_scale.val * cent)
    (Nat.mul_pos (by positivity) cent_pos)
  have e1 : (((max (c.minimum.val * c.unit.val) (c.per_share.val * u) * 100 : ℕ) : ℚ) /
      ((10 ^ c.fee_scale.val * c.unit.val : ℕ) : ℚ)) = fee c u := by
    unfold fee; push_cast; ring
  have e2 : (((c.spread.val * w : ℕ) : ℚ) / ((10 ^ c.spread_scale.val * cent : ℕ) : ℚ)) =
      rate c * (w / cent) := by
    unfold rate; push_cast; rw [mul_div_mul_comm]
  rw [e1] at a
  rw [e2] at b
  simp only [charge, show ¬ u = 0 by omega, ↓reduceIte]
  push_cast
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- A lot's part by units of the order's fee, against what its smallest sale bears. -/
private theorem fee_part {c own : Charges} (same : PartOf own c) {s u U : ℕ} (s0 : 0 < s)
    (U0 : 0 < U) (le : c.minimum.val * s ≤ own.minimum.val * U) :
    fee c U * (u / U) ≤ fee own s * (u / s) := by
  obtain ⟨h1, h2, -, -, h3⟩ := same
  have sp : (0 : ℚ) < s := by exact_mod_cast s0
  have Up : (0 : ℚ) < U := by exact_mod_cast U0
  have le : (c.minimum.val : ℚ) * s ≤ own.minimum.val * U := by exact_mod_cast le
  unfold fee
  rw [h1, h2, h3, mul_right_comm, mul_right_comm _ _ ((u : ℚ) / s)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [max_mul_of_nonneg _ _ (by positivity), max_mul_of_nonneg _ _ (by positivity)]
  apply max_le_max
  · have key : (c.minimum.val : ℚ) / U ≤ own.minimum.val / s := by
      rw [div_le_div_iff₀ Up sp]; exact le
    have := mul_le_mul_of_nonneg_right key
      (show (0 : ℚ) ≤ c.unit.val * u by positivity)
    calc (c.minimum.val : ℚ) * c.unit.val * (u / U) = c.minimum.val / U * (c.unit.val * u) := by ring
      _ ≤ own.minimum.val / s * (c.unit.val * u) := this
      _ = own.minimum.val * c.unit.val * (u / s) := by ring
  · rw [mul_assoc, mul_div_cancel₀ _ Up.ne', mul_assoc, mul_div_cancel₀ _ sp.ne']

/-- What a lot's sale is worth, against its part of the charge and its cost. -/
private theorem lot_clears (c : Charges) (unit : 0 < c.unit.val) (price U : ℕ) (t : Taken)
    (sound : t.Sound c) (safe : t.CannotLose c price U) (le : t.units ≤ U) :
    fee c U * (t.units / U) + rate c * ((t.units * price : ℕ) / cent) + 11 / 2 + t.released ≤
      ((t.units * price : ℕ) : ℚ) / cent := by
  obtain ⟨held, least, out⟩ := sound
  have sp : 0 < t.piece c := by unfold Taken.piece; omega
  obtain ⟨own, same, bears, safe⟩ := safe
  have rates : rate own = rate c := by simp [rate, same.2.2.1, same.2.2.2.1]
  have unit : 0 < own.unit.val := by rw [same.2.2.2.2]; exact unit
  generalize t.piece c = s at *
  have hp : (0 : ℚ) < t.held := by exact_mod_cast held
  have sq : (0 : ℚ) < s := by exact_mod_cast sp
  have q1 : 1 ≤ (t.units : ℚ) / s := by rw [one_le_div sq]; exact_mod_cast least
  have safe : ((charge own s (s * price) : ℚ) + 8) * t.held + t.cost * s ≤
      gross (s * price) * t.held := by exact_mod_cast safe
  have safe : (charge own s (s * price) : ℚ) + 8 + t.cost * s / t.held ≤ gross (s * price) := by
    rw [← mul_le_mul_iff_left₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']; exact safe
  have g := (near (s * price) cent cent_pos).1
  have k := (charge_near own unit s (s * price) sp).2
  have out : (t.released : ℚ) * t.held ≤ t.cost * t.units + t.held := by exact_mod_cast out
  have out : (t.released : ℚ) ≤ t.cost * t.units / t.held + 1 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hp]; linarith
  rw [rates] at k
  have f := fee_part (u := t.units) same sp (by omega) bears
  have one : fee own s + rate c * ((s * price : ℕ) / cent) + 13 / 2 + t.cost * s / t.held ≤
      ((s * price : ℕ) : ℚ) / cent := by
    simp only [gross] at safe; linarith
  have all := mul_le_mul_of_nonneg_right one (show (0 : ℚ) ≤ t.units / s by positivity)
  have e1 : ((s * price : ℕ) : ℚ) / cent * (t.units / s) = ((t.units * price : ℕ) : ℚ) / cent := by
    push_cast; field_simp
  have e2 : (t.cost : ℚ) * s / t.held * (t.units / s) = t.cost * t.units / t.held := by field_simp
  rw [add_mul, add_mul, add_mul, mul_assoc (rate c), e1, e2] at all
  linarith

/-- **In an order of lots that could not lose, none does**: what each is paid is at least
its part of the charge and the cost its sale takes out. The charge `m` is the order's
(`charge`) or less, as when the spread is not counted, split by what the lots are paid. -/
theorem order_clears (c : Charges) (unit : 0 < c.unit.val) (price : ℕ) (lots : List Taken)
    (sound : ∀ t ∈ lots, t.Sound c)
    (safe : ∀ t ∈ lots, t.CannotLose c price (lots.map (·.units)).sum) (m : ℕ)
    (most : m ≤ charge c (lots.map (·.units)).sum (lots.map fun t => t.units * price).sum)
    {i : ℕ} {t : Taken} (ht : lots[i]? = some t) {g part : ℕ} :
    let grosses := paid 0 (lots.map fun t => t.units * price)
    grosses[i]? = some g → (Shares.divide m grosses.sum 0 grosses)[i]? = some part →
      part + t.released ≤ g := by
  intro grosses hg hpart
  have mem : t ∈ lots := List.mem_of_getElem? ht
  have total : grosses.sum = gross (lots.map fun t => t.units * price).sum := by
    have := paid_sum (lots.map fun t => t.units * price) 0
    simpa [gross, nearest] using this
  set U := (lots.map (·.units)).sum with hU
  set W := (lots.map fun t => t.units * price).sum with hW
  have within : ∀ t ∈ lots, t.units ≤ U := fun t h =>
    List.le_sum_of_mem (List.mem_map_of_mem h)
  have each := fun t h => lot_clears c unit price U t (sound t h) (safe t h) (within t h)
  have up : 0 < t.units := by
    have := (sound t mem).2.1
    have := (sound t mem).1
    unfold Taken.piece at *
    omega
  have Up : 0 < U := lt_of_lt_of_le up (within t mem)
  have Uq : (0 : ℚ) < U := by exact_mod_cast Up
  have WU : W = U * price := by rw [hW, hU, List.sum_map_mul_right]
  have cq : (0 : ℚ) < cent := by exact_mod_cast cent_pos
  -- the whole order is worth its charge and more
  have whole : fee c U + rate c * ((W : ℚ) / cent) + 11 / 2 ≤ (W : ℚ) / cent := by
    have key : ∀ l : List Taken, (∀ t ∈ l, t ∈ lots) →
        fee c U * ((l.map (·.units)).sum / U) + rate c * (((l.map fun t => t.units * price).sum : ℕ) / cent)
          + (if l = [] then 0 else 11 / 2) ≤ (((l.map fun t => t.units * price).sum : ℕ) : ℚ) / cent := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro sub
        have ha := each a (sub a (by simp))
        have hl := ih fun t h => sub t (by simp [h])
        have r0 : (0 : ℚ) ≤ a.released := by positivity
        have i0 : (0 : ℚ) ≤ if l = [] then 0 else 11 / 2 := by split <;> norm_num
        simp only [List.map_cons, List.sum_cons, reduceCtorEq, ↓reduceIte]
        push_cast at *
        rw [add_div, add_div, mul_add, mul_add]
        linarith
    have := key lots fun _ h => h
    rw [← hU, ← hW, div_self Uq.ne', mul_one] at this
    have ne : lots ≠ [] := by rintro rfl; simp at mem
    simpa [ne] using this
  have G := near W cent cent_pos
  have most : (m : ℚ) ≤ charge c U W := by exact_mod_cast most
  have cU := (charge_near c unit U W Up).1
  have mine := each t mem
  have g1 := paid_near (lots.map fun t => t.units * price) 0 i (t.units * price) g (by simp [ht]) hg
  have fee0 : 0 ≤ fee c U := by unfold fee; positivity
  have rate0 : 0 ≤ rate c := by unfold rate; positivity
  have total' : (grosses.sum : ℚ) = nearest W cent := by rw [total, gross]
  have r0 : 0 ≤ rate c * ((W : ℚ) / cent) := by positivity
  have bounds : (m : ℚ) ≤ grosses.sum ∧ (0 : ℚ) < grosses.sum ∧ (0 : ℚ) < W / cent := by
    have g2 := G.2
    have m1 := most.trans cU
    rw [total']
    generalize (W : ℚ) / cent = Q at *
    generalize (nearest W cent : ℚ) = N at *
    generalize rate c * Q = R at *
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨mG, Gp, Wq⟩ := bounds
  have p := part_le m grosses.sum (by exact_mod_cast Gp) grosses 0 i g part hg hpart
  -- its part of the charge, by what it is paid, against its part by units
  have X : ((t.units * price : ℕ) : ℚ) / cent = W / cent * (t.units / U) := by
    rw [WU]; push_cast; field_simp
  have q1 : (t.units : ℚ) / U ≤ 1 := by rw [div_le_one Uq]; exact_mod_cast within t mem
  have q0 : (0 : ℚ) ≤ t.units / U := by positivity
  have m0 : (0 : ℚ) ≤ m := by positivity
  have split : (m : ℚ) * g / grosses.sum ≤ m * (t.units / U) + 3 / 2 := by
    rw [div_le_iff₀ Gp]
    have a : (m : ℚ) * g ≤ m * (W / cent * (t.units / U) + 1) :=
      mul_le_mul_of_nonneg_left (by rw [← X]; exact g1.1) m0
    have b : (W : ℚ) / cent ≤ grosses.sum + 1 / 2 := by rw [total']; exact G.2
    have d : (m : ℚ) * (t.units / U) * (W / cent) ≤ m * (t.units / U) * (grosses.sum + 1 / 2) :=
      mul_le_mul_of_nonneg_left b (by positivity)
    have e : (m : ℚ) * (t.units / U) ≤ m := mul_le_of_le_one_right m0 q1
    linarith
  have last : (m : ℚ) * (t.units / U) ≤
      fee c U * (t.units / U) + rate c * ((t.units * price : ℕ) / cent) + 1 := by
    have := mul_le_mul_of_nonneg_right (most.trans cU) q0
    rw [X]
    linarith
  have : (part : ℚ) + t.released ≤ g := by linarith [g1.2]
  exact_mod_cast this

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

/-- A lot asked about its own cost in US dollars, that could not lose, is `CannotLose` in an
order of `all` units, at least `k` of its smallest sales. -/
theorem cannot_lose (c own : Charges) (price cents all k : ℕ) (t : Taken)
    (h : books.choice.Holding)
    (mine : h.units.val = t.held ∧ h.cost.val = t.cost ∧ h.lots.val = 1)
    (same : PartOf own c) (bears : c.minimum.val ≤ own.minimum.val * k)
    (order : k * t.piece c ≤ all)
    (alone : cents + charge own (t.piece c) (t.piece c * price) = gross (t.piece c * price))
    (clears : Clears cents (10 ^ 12) (t.piece c) h) : t.CannotLose c price all := by
  obtain ⟨_, seven, clears⟩ := clears
  obtain ⟨h1, h2, h3⟩ := mine
  have same_ : worthAt (cents - 7) (10 ^ 12) = cents - 7 := by
    have zero : (cents - 7) * 10 ^ 12 % 10 ^ 12 = 0 := Nat.mul_mod_left _ _
    unfold worthAt nearest
    simp only [zero, Nat.mul_div_cancel _ (show 0 < 10 ^ 12 by norm_num)]
    simp
  rw [same_, h1, h2, h3, Nat.size_one, Nat.one_mul] at clears
  refine ⟨own, same, ?_, ?_⟩
  · calc c.minimum.val * t.piece c ≤ own.minimum.val * k * t.piece c :=
          Nat.mul_le_mul_right _ bears
      _ = own.minimum.val * (k * t.piece c) := Nat.mul_assoc _ _ _
      _ ≤ own.minimum.val * all := Nat.mul_le_mul_left _ order
  rw [← alone]
  have e : cents = cents - 7 + 7 := by omega
  rw [e, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

/-- The sale is of one lot of an order none of whose lots could lose: it is paid, charged
and takes out what `order_clears` says. -/
def OfSafeOrder (c : Charges) (s : Sale) : Prop :=
  ∃ (price : ℕ) (lots : List Taken) (m i : ℕ) (t : Taken),
    (∀ t ∈ lots, t.Sound c ∧ t.CannotLose c price (lots.map (·.units)).sum) ∧
    m ≤ charge c (lots.map (·.units)).sum (lots.map fun t => t.units * price).sum ∧
    lots[i]? = some t ∧
    (paid 0 (lots.map fun t => t.units * price))[i]? = some s.gross.val ∧
    (Shares.divide m (paid 0 (lots.map fun t => t.units * price)).sum 0
      (paid 0 (lots.map fun t => t.units * price)))[i]? = some s.commission.val ∧
    t.released = s.cost.val

theorem OfSafeOrder.no_loss {c : Charges} (unit : 0 < c.unit.val) {s : Sale}
    (h : OfSafeOrder c s) : ¬ UsLoss s := by
  obtain ⟨price, lots, m, i, t, safe, most, ht, hg, hm, out⟩ := h
  have := order_clears c unit price lots (fun t h => (safe t h).1) (fun t h => (safe t h).2) m most
    ht hg hm
  unfold UsLoss
  omega

/-- **The loss check never refuses the basket of a second choice** (S18), nor one of a first
choice that it accepts by what could lose. Before anything is chosen the check is asked of each lot that could lose, beside `buyable`, all the run can buy, and
`near`, every lot acquired near the day; the lots it refuses are not sold. Then, whatever is
sold of the others and whichever of those funds are bought, it accepts: a sale is of an order
no lot of which could lose, or its security was asked about and let through; and a loss in
Canadian dollars was asked about for its security and pool. -/
theorem never_refused (c : Charges) (unit : 0 < c.unit.val) (sales : Slice Sale)
    (lots : Slice HeldLot) (buys : Slice Bought) (related : Slice Related) (today window : U64)
    (buyable : List Bought) (near : List HeldLot)
    (bought : ∀ b ∈ buys.val, b ∈ buyable)
    (acquired : ∀ l ∈ lots.val, Near l.day.val today.val window.val → l ∈ near)
    (asked : ∀ s ∈ sales.val, ∃ lot, lots.val[s.lot.val]? = some lot ∧
      (OfSafeOrder c s ∨ ∃ other : HeldLot, other.security.val = lot.security.val ∧
        Cleared near buyable related.val today.val window.val other False) ∧
      (CaLoss s → ∃ other : HeldLot, other.security.val = lot.security.val ∧
        other.pool.val = lot.pool.val ∧
        Cleared near buyable related.val today.val window.val other True)) :
    check_losses sales lots buys related today window ⦃ r => r.1.val = 0 ⦄ := by
  apply WP.spec_mono (check_losses_iff sales lots buys related today window)
  intro r iff
  apply iff.mpr
  intro s hs
  obtain ⟨lot, hl, us, ca⟩ := asked s hs
  refine ⟨lot, hl, fun loss => ?_⟩
  have clear : ∃ other : HeldLot, other.security.val = lot.security.val ∧
      (CaLoss s → other.pool.val = lot.pool.val) ∧
      Cleared near buyable related.val today.val window.val other (CaLoss s) := by
    by_cases h : CaLoss s
    · obtain ⟨other, e, p, k⟩ := ca h
      exact ⟨other, e, fun _ => p, by simpa [h] using k⟩
    · rcases us with safe | ⟨other, e, k⟩
      · exact absurd (loss.resolve_right h) (safe.no_loss unit)
      · exact ⟨other, e, fun y => absurd y h, by simpa [h] using k⟩
  obtain ⟨other, e, p, k1, k2, k3, k4⟩ := clear
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb; rw [← e]; exact k1 b (bought b hb)
  · intro b hb; rw [← e]; exact k2 b (bought b hb)
  · intro h b hb; rw [← p h]; exact k3 h b (bought b hb)
  · intro l hl hn
    have := k4 l (acquired l hl hn) hn
    rw [← e]
    exact ⟨this.1, this.2.1, fun h => by rw [← p h]; exact this.2.2 h⟩

end Merrillfront.OneBasket
