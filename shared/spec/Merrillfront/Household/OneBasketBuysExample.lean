module

public import Merrillfront.Household.OneBasketBuys

/-!
# An invented household buys

A household of 1,000,000 cents holds 540,000 of stock and aims at 60 percent. Of 90,000
spare cents, 60,000 go to stock and 30,000 to bonds. Its review sold 45,000 cents of
stock, 20,000 of them for bonds, and it has 120,000 of buying power, of which bonds
leave 25,000.

Bonds cost 3,000 cents a share and may spend 50,000: sixteen shares, and 2,000 left over
that pass to stock. Stock costs 4,000 a share and may spend 87,000, which is twenty-one
shares; but the buying power left covers only seventeen with their charges. So the
budget settles the one purchase and the buying power the other.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice
open books.broker_cash (Quote Charges)

namespace Merrillfront.OneBasketBuysExample

open Merrillfront.OneBasket

/-- The target is no more than the whole, as `split_spare_spec` asks. -/
theorem split : Splits 1000000 540000 600000 90000 True True 60000 30000 :=
  ⟨60000, ⟨Or.inr (by norm_num), by rintro n (h | h) <;> omega⟩, by norm_num⟩

theorem split_spare_answers :
    ∃ r, split_spare 1000000#u64 540000#u64 600000#u32 90000#u64 true true = ok r ∧
      r.1.val = 60000 ∧ r.2.val = 30000 := by
  have h := split_spare_spec 1000000#u64 540000#u64 600000#u32 90000#u64 true true (by simp)
  cases e : split_spare 1000000#u64 540000#u64 600000#u32 90000#u64 true true with
  | ret r =>
    rw [e, WP.spec_ok] at h
    exact ⟨r, rfl, splits_unique h (by simpa using split)⟩
  | vis e' k => rw [e] at h; simp at h
  | div => rw [e] at h; simp at h

def spend : Spend :=
  ⟨45000000000000000000000000#u128, 0#u128, 20000#u64, 60000#u64, 30000#u64, 120000#u64,
    25000#u64⟩

def bonds : Quote := ⟨1#usize, 3000#u128, 2#u32, 3010#u64, 0#u64⟩
def stock : Quote := ⟨0#usize, 4000#u128, 2#u32, 4010#u64, 0#u64⟩

/-- A dollar at least and a cent a share, and an allowance of a thousandth. -/
def charges : Charges := ⟨100#u128, 1#u128, 2#u32, 1#u128, 3#u32, 1000000000#u64⟩

private theorem bonds_mark : mark bonds = 3000 * cent := by
  simp [mark, inUnits, bonds, cent]

private theorem stock_mark : mark stock = 4000 * cent := by
  simp [mark, inUnits, stock, cent]

private theorem bonds_bill : bill bonds charges 16 = 48308 := by
  simp [bill, costs, inUnits, nearest, bonds, charges]

private theorem stock_bill : bill stock charges 17 = 68338 := by
  simp [bill, costs, inUnits, nearest, stock, charges]

private theorem dear {n : ℕ} (h : 18 ≤ n) : 71692 < bill stock charges n := by
  have : n * 4010 ≤ costs stock charges n := by
    unfold costs
    simp only [stock]
    simp
    omega
  rw [bill, ite_eq_right (by omega)]
  omega

/-- Sixteen shares of bonds, seventeen of stock, and 3,354 cents left. -/
theorem buys : Purchased spend (some bonds) (some stock) charges 16 17 3354 := by
  refine ⟨48308, 2000 * cent, 68338, 19000 * cent, ⟨by simp, ?_⟩, ⟨by simp, ?_⟩, by simp [spend]⟩
  · rintro q h
    cases h
    rw [bonds_mark, bonds_bill]
    refine ⟨⟨⟨by simp [forBonds, spend, cent], by rw [bonds_bill]; simp [spend]⟩, ?_⟩, rfl,
      by simp [forBonds, spend, cent]⟩
    rintro n ⟨h, -⟩
    simp [forBonds, spend, cent] at h
    omega
  · rintro q h
    cases h
    rw [stock_mark, stock_bill]
    refine ⟨⟨⟨by simp [forBonds, spend, cent], by rw [stock_bill]; simp [spend]⟩, ?_⟩, rfl,
      by simp [forBonds, spend, cent]⟩
    rintro n ⟨-, h⟩
    by_contra more
    have := dear (n := n) (by simp at more; omega)
    simp [spend] at h
    omega

/-- Whatever the translated function answers for this household, it is that. -/
theorem purchases_answers {x : Bills}
    (h : purchases spend (some bonds) (some stock) charges = ok (some x)) :
    sharesOf x.bonds = 16 ∧ sharesOf x.stock = 17 ∧ x.left.val = 3354 := by
  have right := purchases_spec spend (some bonds) (some stock) charges
  rw [h, WP.spec_ok] at right
  obtain ⟨a, b, c⟩ := (right x rfl).2 _ _ _ buys
  exact ⟨a.symm, b.symm, c.symm⟩

end Merrillfront.OneBasketBuysExample
