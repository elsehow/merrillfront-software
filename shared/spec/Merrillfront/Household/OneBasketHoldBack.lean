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

The translated Rust is `could_lose` of `shared/spec/rust/src/choice.rs`. It is asked of each
lot before anything is chosen, and reads only the smallest sale of the lot: one share, or
the whole lot when it holds less. The lot could lose unless that sale, alone, brings
(`brings`) its cost, seven cents, and a cent for each doubling of the lots that share the
cost (`Clears`).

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

private theorem convert_spec (cents rate : U64) :
    books.postings.convert cents rate ⦃ r => ∀ w, r = some w →
      0 < rate.val ∧ w.val = worthAt cents.val rate.val ⦄ := by
  unfold books.postings.convert books.postings.ratio
  have big : books.postings.RATE.val = 10 ^ 12 := by simp [books.postings.RATE]
  simp only [lift, bind_ok]
  step as ⟨p, hp⟩
  have hp : p.val = cents.val * 10 ^ 12 := by simp [hp, big]
  rcases Nat.eq_zero_or_pos rate.val with z | pos
  · have : UScalar.cast .U128 rate = 0#u128 := UScalar.eq_of_val_eq (by simp [z])
    simp [books.rounding.nearest, this]
  have same : (UScalar.cast .U128 rate).val = rate.val := by simp
  apply WP.spec_bind (Rounding.nearest_spec p _ (by rw [same]; exact pos))
  rintro _ ⟨v, rfl, hv⟩
  simp only
  unfold books.postings.to_u64
  simp only [lift, bind_ok]
  split
  · rename_i fits
    rw [WP.spec_ok]
    intro w e
    cases e
    refine ⟨pos, ?_⟩
    rw [worthAt, ← hp, ← same, ← hv, UScalar.cast_val_eq]
    have most : (UScalar.cast .U128 core.num.U64.MAX).val = 2 ^ 64 - 1 := by
      simp [core.num.U64.MAX, UScalar.cast_val_eq, U64.rMax]
    have fits : v.val ≤ 2 ^ 64 - 1 := by rw [← most]; scalar_tac
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  · simp

/-- **A lot that could not lose clears its cost.** `could_lose` answers yes also when a
figure does not fit. -/
theorem could_lose_spec (cents rate piece : U64) (h : books.choice.Holding) :
    could_lose cents rate piece h ⦃ r => r = false →
      0 < rate.val ∧ Clears cents.val rate.val piece.val h ⦄ := by
  have seven : ROUNDING.val = 7 := by simp [ROUNDING]
  unfold could_lose
  simp only [lift, bind_ok]
  have s1 := U64.checked_sub_bv_spec cents ROUNDING
  cases e1 : cents.checked_sub ROUNDING with
  | none => simp
  | some sure =>
  rw [e1] at s1
  simp only
  apply WP.spec_bind (convert_spec sure rate)
  rintro (_ | worth) hw
  · simp
  obtain ⟨pos, hw⟩ := hw worth rfl
  simp only
  split
  · simp
  rename_i some_
  have some_ : 0 < h.units.val := by
    have : h.units.val ≠ 0 := fun z => some_ (UScalar.eq_of_val_eq (by simpa using z))
    omega
  have fits : (UScalar.cast .U128 h.cost).val * (UScalar.cast .U128 piece).val ≤ U128.max := by
    have := Nat.mul_le_mul (show h.cost.val ≤ 2 ^ 64 - 1 by scalar_tac)
      (show piece.val ≤ 2 ^ 64 - 1 by scalar_tac)
    have c1 : (UScalar.cast .U128 h.cost).val = h.cost.val := by simp
    have c2 : (UScalar.cast .U128 piece).val = piece.val := by simp
    rw [c1, c2]
    scalar_tac
  step as ⟨part, hpart⟩
  have units : (UScalar.cast .U128 h.units).val = h.units.val := by simp
  have hpart : part.val = h.cost.val * piece.val := by simp [hpart]
  step as ⟨whole, hwhole⟩
  step as ⟨left, hleft⟩
  rw [units, hpart] at hwhole hleft
  have split_ := Nat.div_add_mod (h.cost.val * piece.val) h.units.val
  have rest_ := Nat.mod_lt (h.cost.val * piece.val) some_
  apply WP.spec_bind (Pₘ := fun k : U128 => h.cost.val * piece.val ≤ k.val * h.units.val)
  · split
    · rename_i z
      have z : left.val = 0 := by simp [z]
      simp only [WP.spec_ok]
      rw [hwhole, Nat.mul_comm _ h.units.val]
      omega
    · have : h.cost.val * piece.val / h.units.val ≤ h.cost.val * piece.val := Nat.div_le_self _ _
      have most : h.cost.val * piece.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
        Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
      step as ⟨k, hk⟩
      have one : k.val = h.cost.val * piece.val / h.units.val + 1 := by rw [hk, hwhole]
      rw [one, Nat.add_mul, Nat.one_mul, Nat.mul_comm _ h.units.val]
      omega
  intro cost hcost
  apply WP.spec_bind (doublings_spec h.lots)
  intro d hd
  have s2 := U64.checked_sub_bv_spec worth d
  cases e2 : worth.checked_sub d with
  | none => simp
  | some rest =>
  rw [e2] at s2
  simp only [WP.spec_ok, decide_eq_false_iff_not]
  intro no
  have no : cost.val ≤ rest.val := by
    have : (UScalar.cast .U128 rest).val = rest.val := by simp
    scalar_tac
  refine ⟨pos, some_, by rw [← seven]; exact s1.1, ?_⟩
  have e : cents.val - 7 = sure.val := by rw [← seven]; omega
  rw [e, ← hw, ← hd]
  have : cost.val + d.val ≤ worth.val := by omega
  have := Nat.mul_le_mul_right h.units.val this
  rw [Nat.add_mul] at this
  omega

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

/-- The smallest sale brings its charges, the margin and its part of the cost. -/
def Taken.CannotLose (c : Charges) (price : ℕ) (t : Taken) : Prop :=
  (charge c (t.piece c) (t.piece c * price) + 8) * t.held + t.cost * t.piece c ≤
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

private theorem fee_part (c : Charges) {u U : ℕ} (pos : 0 < U) (le : u ≤ U) :
    fee c U * (u / U) ≤ fee c u := by
  have Up : (0 : ℚ) < U := by exact_mod_cast pos
  have q0 : (0 : ℚ) ≤ u / U := by positivity
  have q1 : (u : ℚ) / U ≤ 1 := by rw [div_le_one Up]; exact_mod_cast le
  unfold fee
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [max_mul_of_nonneg _ _ q0]
  apply max_le_max
  · exact mul_le_of_le_one_right (by positivity) q1
  · rw [mul_assoc, mul_div_cancel₀ _ Up.ne']

private theorem fee_grows (c : Charges) {s u : ℕ} (pos : 0 < s) (le : s ≤ u) :
    fee c u ≤ fee c s * (u / s) := by
  have sp : (0 : ℚ) < s := by exact_mod_cast pos
  have q1 : 1 ≤ (u : ℚ) / s := by rw [one_le_div sp]; exact_mod_cast le
  unfold fee
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [max_mul_of_nonneg _ _ (by positivity)]
  apply max_le_max
  · exact le_mul_of_one_le_right (by positivity) q1
  · rw [mul_assoc, mul_div_cancel₀ _ sp.ne']

/-- What a lot's sale is worth, against its part of the charge and its cost. -/
private theorem lot_clears (c : Charges) (unit : 0 < c.unit.val) (price U : ℕ) (t : Taken)
    (sound : t.Sound c) (safe : t.CannotLose c price) (le : t.units ≤ U) :
    fee c U * (t.units / U) + rate c * ((t.units * price : ℕ) / cent) + 11 / 2 + t.released ≤
      ((t.units * price : ℕ) : ℚ) / cent := by
  obtain ⟨held, least, out⟩ := sound
  have sp : 0 < t.piece c := by unfold Taken.piece; omega
  unfold Taken.CannotLose at safe
  generalize t.piece c = s at *
  have hp : (0 : ℚ) < t.held := by exact_mod_cast held
  have sq : (0 : ℚ) < s := by exact_mod_cast sp
  have q1 : 1 ≤ (t.units : ℚ) / s := by rw [one_le_div sq]; exact_mod_cast least
  have safe : ((charge c s (s * price) : ℚ) + 8) * t.held + t.cost * s ≤
      gross (s * price) * t.held := by exact_mod_cast safe
  have safe : (charge c s (s * price) : ℚ) + 8 + t.cost * s / t.held ≤ gross (s * price) := by
    rw [← mul_le_mul_iff_left₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']; exact safe
  have g := (near (s * price) cent cent_pos).1
  have k := (charge_near c unit s (s * price) sp).2
  have out : (t.released : ℚ) * t.held ≤ t.cost * t.units + t.held := by exact_mod_cast out
  have out : (t.released : ℚ) ≤ t.cost * t.units / t.held + 1 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hp]; linarith
  have f := (fee_part c (by omega) le).trans (fee_grows c sp least)
  have one : fee c s + rate c * ((s * price : ℕ) / cent) + 13 / 2 + t.cost * s / t.held ≤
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
    (sound : ∀ t ∈ lots, t.Sound c) (safe : ∀ t ∈ lots, t.CannotLose c price) (m : ℕ)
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

/-- A lot asked about its own cost in US dollars, that could not lose, is `CannotLose`. -/
theorem cannot_lose (c : Charges) (price cents : ℕ) (t : Taken) (h : books.choice.Holding)
    (own : h.units.val = t.held ∧ h.cost.val = t.cost ∧ h.lots.val = 1)
    (alone : cents + charge c (t.piece c) (t.piece c * price) = gross (t.piece c * price))
    (clears : Clears cents (10 ^ 12) (t.piece c) h) : t.CannotLose c price := by
  obtain ⟨_, seven, clears⟩ := clears
  obtain ⟨h1, h2, h3⟩ := own
  have same : worthAt (cents - 7) (10 ^ 12) = cents - 7 := by
    have zero : (cents - 7) * 10 ^ 12 % 10 ^ 12 = 0 := Nat.mul_mod_left _ _
    unfold worthAt nearest
    simp only [zero, Nat.mul_div_cancel _ (show 0 < 10 ^ 12 by norm_num)]
    simp
  rw [same, h1, h2, h3, Nat.size_one, Nat.one_mul] at clears
  unfold Taken.CannotLose
  rw [← alone]
  have e : cents = cents - 7 + 7 := by omega
  rw [e, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

/-- The sale is of one lot of an order none of whose lots could lose: it is paid, charged
and takes out what `order_clears` says. -/
def OfSafeOrder (c : Charges) (s : Sale) : Prop :=
  ∃ (price : ℕ) (lots : List Taken) (m i : ℕ) (t : Taken),
    (∀ t ∈ lots, t.Sound c ∧ t.CannotLose c price) ∧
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

/-- **The loss check never refuses the finished basket** (S18). Before anything is chosen
the check is asked of each lot that could lose, beside `buyable`, all the run can buy, and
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
