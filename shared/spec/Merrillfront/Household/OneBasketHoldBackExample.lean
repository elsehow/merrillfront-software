module

public import Merrillfront.Household.OneBasketHoldBack

/-!
# An invented basket the loss check cannot refuse

An order costs 80 cents at least, ten units to a share. The household holds two lots of one
security, a share each worth 10,000 cents that cost 9,930. A share sold alone brings 9,920, a
loss: a second choice would hold both back. In an order of the two each bears 40 cents and
brings 9,960, and 9,953 is more than the cost and a cent: neither could lose. It holds a third lot, of another security and at a loss in both countries, which
the check was asked about: the run buys neither that security nor its pool, so it may be sold.
The run buys a third security, and the check accepts the three sales.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice
open books.broker_cash (Charges)
open books.basket (Sale HeldLot Bought Related check_losses)
open Merrillfront.BrokerCash.Native (UsLoss CaLoss Cleared Near)

namespace Merrillfront.OneBasketHoldBackExample

open Merrillfront.OneBasket

/-- Eighty cents an order at least, ten units to a share. -/
def charges : Charges := ⟨80#u128, 0#u128, 2#u32, 0#u128, 0#u32, 10#u64⟩

/-- What one of two equal parts of an order bears. -/
def own : Charges := ⟨40#u128, 0#u128, 2#u32, 0#u128, 0#u32, 10#u64⟩

/-- The worth of a unit: 1,000 cents. -/
def price : ℕ := 1000 * cent

/-- A lot of one share, sold whole. -/
def lot : Taken := ⟨10, 10, 9930, 9930⟩

private theorem worth_gross (m : ℕ) : gross (m * cent) = m := by
  have pos : 0 < cent := by simp [cent]
  unfold gross
  generalize cent = C at pos
  simp [nearest, Nat.mul_div_cancel _ pos]
  omega

private theorem forty (units worth : ℕ) (h : 0 < units) : charge own units worth = 40 := by
  have free : ∀ d, nearest 0 d = 0 := fun d => by simp [nearest]
  have least : nearest 40000 1000 = 40 := by decide
  simp [charge, own, show units ≠ 0 by omega, free, least]

private theorem eighty (units worth : ℕ) (h : 0 < units) : charge charges units worth = 80 := by
  have free : ∀ d, nearest 0 d = 0 := fun d => by simp [nearest]
  have least : nearest 80000 1000 = 80 := by decide
  simp [charge, charges, show units ≠ 0 by omega, free, least]

theorem sound : lot.Sound charges := by simp [Taken.Sound, Taken.piece, lot, charges]

/-- What the rule is told of the lot, and that it clears. -/
theorem clears : Clears 9960 (10 ^ 12) (lot.piece charges) ⟨10#u64, 9930#u64, 1#u64⟩ := by
  have same : worthAt 9953 (10 ^ 12) = 9953 := by norm_num [worthAt, nearest]
  refine ⟨by simp, by omega, ?_⟩
  rw [show 9960 - 7 = 9953 from rfl, same]
  simp [lot, Taken.piece, charges]

theorem safe : lot.CannotLose charges price 20 := by
  refine cannot_lose charges own price 9960 20 2 lot ⟨10#u64, 9930#u64, 1#u64⟩ (by simp [lot])
    (by simp [PartOf, own, charges]) (by simp [own, charges])
    (by simp [Taken.piece, lot, charges]) ?_ clears
  have w : lot.piece charges * price = 10000 * cent := by
    simp only [Taken.piece, lot, charges, price]
    generalize cent = C
    simp
    ring
  rw [w, worth_gross, forty _ _ (by simp [Taken.piece, lot, charges])]

/-- One of the pair in the finished basket: paid 10,000 cents, charged 40. -/
def half (k : Usize) : Sale :=
  ⟨k, 10000#u64, 40#u64, 9930#u64, false, false, 0#u64, 0#u64, 0#u64, 0#u64⟩

/-- The lot at a loss in both countries. -/
def lost : Sale := ⟨2#usize, 500#u64, 80#u64, 900#u64, true, true, 0#u64, 0#u64, 0#u64, 0#u64⟩

theorem of_order (k : Usize) (i : ℕ) (h : i < 2) : OfSafeOrder charges (half k) := by
  have w : 10 * price = 10000 * cent := by unfold price; generalize cent = C; ring
  have both : gross (10000 * cent + 10000 * cent) = 20000 := by
    rw [← Nat.add_mul]; exact worth_gross 20000
  have none_ : gross 0 = 0 := by simpa using worth_gross 0
  have pays : paid 0 ([lot, lot].map fun t => t.units * price) = [10000, 10000] := by
    simp [paid, lot, w, both, worth_gross, none_]
  refine ⟨price, [lot, lot], 80, i, lot, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ht
    subst ht
    exact ⟨sound, by simpa [lot] using safe⟩
  · rw [eighty _ _ (by simp [lot])]
  · rcases i with _ | _ | i
    · rfl
    · rfl
    · omega
  · rw [pays]
    rcases i with _ | _ | i
    · simp [half]
    · simp [half]
    · omega
  · rw [pays]
    rcases i with _ | _ | i
    · simp [Shares.divide, half]
    · simp [Shares.divide, half]
    · omega
  · simp [lot, half]

def held : List HeldLot :=
  [⟨0#usize, 0#usize, 100#u64⟩, ⟨0#usize, 0#usize, 200#u64⟩, ⟨1#usize, 1#usize, 300#u64⟩]

/-- **The check accepts the basket**, on day 1,000 with a window of 30 days, beside a
purchase of a third security. -/
theorem accepted (sales : Slice Sale) (lots : Slice HeldLot) (buys : Slice Bought)
    (related : Slice Related) (hs : sales.val = [half 0#usize, half 1#usize, lost])
    (hl : lots.val = held) (hb : buys.val = [⟨2#usize, 2#usize⟩]) (hr : related.val = []) :
    check_losses sales lots buys related 1000#u64 30#u64 ⦃ r => r.1.val = 0 ⦄ := by
  refine never_refused charges (by simp [charges]) sales lots buys related 1000#u64 30#u64
    buys.val [] (fun _ h => h) ?_ ?_
  · intro l h near
    simp only [hl, held, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [Near] at near
  · have third : ∀ c, Cleared [] buys.val related.val 1000 30 ⟨1#usize, 1#usize, 300#u64⟩ c := by
      intro c
      simp [Cleared, hb, hr]
    intro s h
    simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨⟨0#usize, 0#usize, 100#u64⟩, by simp [half, hl, held],
        .inl (of_order _ 0 (by omega)), fun h => by simp [CaLoss, half] at h⟩
    · exact ⟨⟨0#usize, 0#usize, 200#u64⟩, by simp [half, hl, held],
        .inl (of_order _ 1 (by omega)), fun h => by simp [CaLoss, half] at h⟩
    · exact ⟨⟨1#usize, 1#usize, 300#u64⟩, by simp [lost, hl, held],
        .inr ⟨⟨1#usize, 1#usize, 300#u64⟩, rfl, third _⟩,
        fun _ => ⟨⟨1#usize, 1#usize, 300#u64⟩, rfl, rfl, third _⟩⟩

/-- The third sale is a loss in both countries: the check was asked about something. -/
theorem is_lost : UsLoss lost ∧ CaLoss lost := by simp [UsLoss, CaLoss, lost]

end Merrillfront.OneBasketHoldBackExample
