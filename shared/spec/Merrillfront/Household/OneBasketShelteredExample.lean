module

public import Merrillfront.Household.OneBasketSheltered

/-!
# Three invented accounts invest and exchange

A household of 100,000 cents holds 60,000 of stock, less than its target of 61 percent.
The first account's 700 of cash buys stock; the second may not buy its stock fund, so of
its 500 the 300 still wanted stays cash and 200 buys bonds; the third holds no cash.
Asked then for 2,000 of stock, the first gives the 900 of bonds it holds, the second is
passed over, and the third gives the 1,100 left.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice

namespace Merrillfront.OneBasketShelteredExample

open Merrillfront.OneBasket

def accounts : List Sheltered :=
  [⟨700#u64, 5000#u64, 900#u64, 0#u64, true, true⟩,
    ⟨500#u64, 4000#u64, 3000#u64, 0#u64, false, true⟩,
    ⟨0#u64, 0#u64, 4000#u64, 0#u64, true, true⟩]

/-- What their cash buys. -/
def bought : List (U64 × U64) := [(700#u64, 0#u64), (0#u64, 200#u64), (0#u64, 0#u64)]

/-- **Their cash buys that**: 700 of stock and 200 of bonds. -/
theorem invests : Invests 100000 610000 accounts 60000 bought 60700 := by
  refine ⟨60700, ⟨rfl, 700, ⟨Or.inl rfl, ?_⟩, le_rfl, by simp, by simp, by simp,
    by simp⟩, 60700, ⟨rfl, 300, ⟨Or.inr (by norm_num), ?_⟩, by simp, by simp,
    by simp, by simp, by simp⟩, 60700, ⟨rfl, 0, ⟨Or.inl rfl, ?_⟩, le_rfl, by simp,
    by simp, by simp, by simp⟩, rfl⟩
  · rintro n (rfl | h)
    · simp
    · omega
  · rintro n (rfl | h)
    · simp
    · omega
  · intro n _
    exact Nat.zero_le n

/-- **They exchange 2,000 of bonds for stock**: 900 and 1,100, none by the second. -/
theorem exchanges : Exchanges accounts bought false [0#usize, 1#usize, 2#usize] 2000
    [900#u64, 0#u64, 1100#u64] 0 :=
  ⟨1100, ⟨_, _, rfl, rfl, by simp [reaches], by simp⟩,
    1100, ⟨_, _, rfl, rfl, by simp [reaches], by simp⟩,
    0, ⟨_, _, rfl, rfl, by simp [reaches], by simp⟩, rfl⟩

theorem invest_answers {b : alloc.vec.Vec (U64 × U64)} {after : U64} (xs : Slice Sheltered)
    (h : xs.val = accounts)
    (run : invest xs 100000#u64 60000#u64 610000#u32 = ok (some (b, after))) :
    b.val = bought ∧ after.val = 60700 := by
  have right := invest_spec xs 100000#u64 60000#u64 610000#u32 (by simp)
  rw [run, WP.spec_ok] at right
  exact invests_unique (h ▸ right b after rfl) invests

theorem exchange_answers {g : alloc.vec.Vec U64} {rest : U64} (xs : Slice Sheltered)
    (bs : Slice (U64 × U64)) (order : Slice Usize) (h : xs.val = accounts) (hb : bs.val = bought)
    (ho : order.val = [0#usize, 1#usize, 2#usize])
    (run : exchange xs bs order false 2000#u64 = ok (some (g, rest))) :
    g.val = [900#u64, 0#u64, 1100#u64] ∧ rest.val = 0 := by
  have right := exchange_spec xs bs order false 2000#u64
  rw [run, WP.spec_ok] at right
  exact exchanges_unique (h ▸ hb ▸ ho ▸ right g rest rfl) exchanges

end Merrillfront.OneBasketShelteredExample
