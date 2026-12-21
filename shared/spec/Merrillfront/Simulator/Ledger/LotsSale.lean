module

public import Merrillfront.Simulator.Ledger.Lots
public import Merrillfront.Simulator.Run.Tickets
import all Aeneas.Std.Scalar.SaturatingOps

/-! # The sale of the taxable lots

A sale takes lots one ticket at a time, with the observer of `Effects` refreshing the cache and
recording gains after each lot. Each lot is paid its part of the sale's cash, and the parts add up to
it. -/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

variable {W : Type}

/-! ## What each lot of a sale is paid -/

/-- What `take` units are paid after `before` units of the same order at `quote`: the order's
worth through them rounded once less its worth before them (`partWorthV`); the largest amount when
that does not fit. -/
def partPaid (quote before take : ℕ) : ℕ :=
  (partWorthV quote before take).getD top

/-- **A lot's proceeds are its part of the order**, at an integer quote; the call never fails. -/
theorem cents_spec (quote before take : U64) :
    books.U64.Insts.BooksLotsProceeds.cents quote before take ⦃ c =>
      c.val = partPaid quote.val before.val take.val ⦄ := by
  unfold books.U64.Insts.BooksLotsProceeds.cents
  apply WP.spec_bind (part_worth_spec quote before take)
  intro o ho
  cases o with
  | none =>
    simp only [Option.map_none] at ho
    simp [WP.spec_ok, partPaid, ← ho, top, core.num.U64.MAX, U64.rMax]
  | some c =>
    simp only [Option.map_some] at ho
    simp [WP.spec_ok, partPaid, ← ho]

/-- The cents of an order's commission `c` a part of it bears, the order being `n` units at `quote`,
once `before` units of it are sold: the commission times the worth sold through the part, over the
order's worth, rounded down, less the same before it; nothing when the order is worth nothing; the
largest amount when a figure does not fit. -/
def commissionPartV (quote c n before take : ℕ) : ℕ :=
  match worthV n quote, worthV (soldThrough before take) quote, worthV before quote with
  | some all, some through, some earlier =>
    if all = 0 then 0
    else if c * through / all < c * earlier / all then top
    else if c * through / all - c * earlier / all ≤ top then c * through / all - c * earlier / all
    else top
  | _, _, _ => top

/-- What `take` units of an order are paid after `before` units of it: their part of its worth
(`partPaid`) less the part of its commission they bear, and nothing when that is larger. -/
def orderPaid (quote c n before take : ℕ) : ℕ :=
  partPaid quote before take - commissionPartV quote c n before take

/-- **`commission_part`**: the part of the order's commission `take` units bear after `before`. -/
theorem commission_part_spec (o : books.lots.Order) (before take : U64) :
    books.lots.commission_part o before take ⦃ c =>
      c.val = commissionPartV o.quote.val o.commission.val o.units.val before.val take.val ⦄ := by
  unfold books.lots.commission_part
  step with worth_spec o.units o.quote as ⟨wa, wa_eq⟩
  step with through_spec before take as ⟨t, t_eq⟩
  step with worth_spec t o.quote as ⟨wt, wt_eq⟩
  step with worth_spec before o.quote as ⟨wb, wb_eq⟩
  unfold commissionPartV
  rw [← t_eq, ← wa_eq, ← wt_eq, ← wb_eq]
  cases wa with
  | none => simp [top, core.num.U64.MAX, U64.rMax]
  | some all =>
    cases wt with
    | none => simp [top, core.num.U64.MAX, U64.rMax]
    | some through =>
      cases wb with
      | none => simp [top, core.num.U64.MAX, U64.rMax]
      | some earlier =>
        simp only [Option.map_some]
        by_cases zero : all = 0#u64
        · simp [zero]
        · have pos : all.val ≠ 0 := fun h => zero (by scalar_tac)
          simp only [zero, ↓reduceIte, pos]
          simp only [lift, bind_ok]
          have c_lt := o.commission.hBounds
          have t_lt := through.hBounds
          have e_lt := earlier.hBounds
          step as ⟨p1, p1_eq⟩
          step as ⟨q1, q1_eq⟩
          step as ⟨p2, p2_eq⟩
          step as ⟨q2, q2_eq⟩
          simp only [UScalar.cast_val_eq] at p1_eq q1_eq p2_eq q2_eq
          have m : ∀ x : U64, x.val % 340282366920938463463374607431768211456 = x.val := fun x =>
            Nat.mod_eq_of_lt (by have := x.hBounds; scalar_tac)
          have q1v : q1.val = o.commission.val * through.val / all.val := by
            rw [q1_eq, p1_eq]; simp [m]
          have q2v : q2.val = o.commission.val * earlier.val / all.val := by
            rw [q2_eq, p2_eq]; simp [m]
          split
          · rename_i lt
            have : o.commission.val * through.val / all.val < o.commission.val * earlier.val / all.val := by
              rw [← q1v, ← q2v]; scalar_tac
            simp [this, top, core.num.U64.MAX, U64.rMax]
          · rename_i ge
            have nlt : ¬ o.commission.val * through.val / all.val < o.commission.val * earlier.val / all.val := by
              rw [← q1v, ← q2v]; scalar_tac
            simp only [nlt, ↓reduceIte]
            step as ⟨d, d_eq⟩
            apply WP.spec_bind (to_u64_spec d)
            intro r hr
            rw [d_eq, q1v, q2v] at hr
            cases r with
            | none =>
              simp only [Option.map_none] at hr
              split at hr
              · contradiction
              · rename_i big
                simp only [big, ↓reduceIte]
                simp [top, core.num.U64.MAX, U64.rMax]
            | some part =>
              simp only [Option.map_some] at hr
              split at hr
              · rename_i small
                simp only [Option.some.injEq] at hr
                simp [small, hr]
              · contradiction

/-- **A lot's proceeds are its part of its order less the part of the order's commission it bears**;
the call never fails. -/
theorem order_cents_spec (o : books.lots.Order) (before take : U64) :
    books.lots.Order.Insts.BooksLotsProceeds.cents o before take ⦃ c =>
      c.val = orderPaid o.quote.val o.commission.val o.units.val before.val take.val ⦄ := by
  unfold books.lots.Order.Insts.BooksLotsProceeds.cents
  step with cents_spec o.quote before take as ⟨g, g_eq⟩
  step with commission_part_spec o before take as ⟨c, c_eq⟩
  have clipped : (core.num.U64.saturating_sub g c).val = g.val - c.val := by
    unfold core.num.U64.saturating_sub UScalar.saturating_sub
    simp only [UScalar.val]
    rw [BitVec.toNat_ofNat, Nat.max_eq_right (Nat.zero_le _)]
    apply Nat.mod_eq_of_lt
    exact lt_of_le_of_lt (Nat.sub_le _ _) g.bv.isLt
  rw [clipped, g_eq, c_eq]
  rfl

/-! ## Books that stand for the same Rust books read alike -/

end Merrillfront.Simulator.Ledger.Lots
