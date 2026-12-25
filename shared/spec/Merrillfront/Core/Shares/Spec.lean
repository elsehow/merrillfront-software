module

public import Mathlib.Data.Nat.Notation
public import Batteries.Data.List.Basic
public import Mathlib.Data.List.Forall2

/-!
# An amount divided among owners

An amount is divided among owners by weights. What is proved, for every set of
weights and every amount:

1. **The parts add up to the whole** (`sum_parts`). Nothing is lost to rounding
   or invented.
2. **Each part is that owner's share, to the unit** (`divide_near`). Without this,
   giving everything to one owner would add up too.

Amounts are whole cents, or whole units of a security, `ℕ`, so no part can be
negative.
-/

@[expose] public section

namespace Merrillfront

/-! ## Income divided among owners -/

/-- How an account's income is divided among its owners: one weight per owner,
in a fixed order. A weight can be what that owner contributed, or a percentage;
only the proportions matter. The weights cannot all be zero (`someWeight` is a
proof that they are not), so there is always an owner to divide among. -/
structure Shares where
  weights : List ℕ
  someWeight : 0 < weights.sum

namespace Shares

/-- Divide `income` cents among owners with these `weights`, when the owners
before them have weights adding up to `before` and all the weights add up to
`total`. Each owner gets the income up to the end of their weight, rounded
down, less the income up to its start, rounded down. So a fraction of a cent
that one owner's part rounds away is carried into the next owner's, and none
is lost. -/
def divide (income total : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | before, weight :: rest =>
    (income * (before + weight) / total - income * before / total) ::
      divide income total (before + weight) rest

/-- One part for each weight. -/
theorem length_divide (income total : ℕ) :
    ∀ (before : ℕ) (weights : List ℕ), (divide income total before weights).length = weights.length
  | _, [] => rfl
  | before, weight :: rest => by
    simp [divide, length_divide income total (before + weight) rest]

/-- Each owner's part of `income` cents, in the order of the weights. -/
def parts (s : Shares) (income : ℕ) : List ℕ := divide income s.weights.sum 0 s.weights

theorem sum_divide (income total : ℕ) :
    ∀ (before : ℕ) (weights : List ℕ), (divide income total before weights).sum
      = income * (before + weights.sum) / total - income * before / total
  | before, [] => by simp [divide]
  | before, weight :: rest => by
    have := sum_divide income total (before + weight) rest
    have := Nat.div_le_div_right (c := total)
      (Nat.mul_le_mul_left income (show before ≤ before + weight by omega))
    have := Nat.div_le_div_right (c := total)
      (Nat.mul_le_mul_left income (show before + weight ≤ before + weight + rest.sum by omega))
    simp only [divide, List.sum_cons, ← Nat.add_assoc]
    omega

/-- **The parts add up to the whole.** -/
theorem sum_parts (s : Shares) (income : ℕ) : (s.parts income).sum = income := by
  simp [parts, sum_divide, Nat.mul_div_cancel _ s.someWeight]

theorem divide_near (income total : ℕ) (positive : 0 < total) :
    ∀ (before : ℕ) (weights : List ℕ),
      List.Forall₂ (fun weight part =>
          part * total < income * weight + total ∧ income * weight < part * total + total)
        weights (divide income total before weights)
  | _, [] => .nil
  | before, weight :: rest => by
    refine .cons ?_ (divide_near income total positive (before + weight) rest)
    have := Nat.div_add_mod' (income * before) total
    have := Nat.div_add_mod' (income * (before + weight)) total
    have := Nat.mod_lt (income * before) positive
    have := Nat.mod_lt (income * (before + weight)) positive
    have := Nat.div_le_div_right (c := total)
      (Nat.mul_le_mul_left income (show before ≤ before + weight by omega))
    have : income * (before + weight) = income * before + income * weight := Nat.mul_add _ _ _
    rw [Nat.sub_mul]
    omega

/-- **No part is more than its weight**, when what is divided is no more than
all the weights: shares taken out of what owners hold, each owner giving their
part, never take more from an owner than they hold. -/
theorem divide_le (income total : ℕ) (le : income ≤ total) (positive : 0 < total) (before : ℕ)
    (weights : List ℕ) :
    List.Forall₂ (fun weight part => part ≤ weight) weights (divide income total before weights) := by
  refine (divide_near income total positive before weights).imp fun weight part near => ?_
  have : income * weight ≤ total * weight := Nat.mul_le_mul_right weight le
  have : part * total < (weight + 1) * total := by
    rw [Nat.succ_mul, Nat.mul_comm weight]
    omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right this)

end Shares
/-! ## One rounding, and the fine unit -/

/-- **The nearest whole number to `n / d`**, half to the even one: the one
rounding of the specification. -/
def nearest (n d : ℕ) : ℕ :=
  let q := n / d
  let r := n % d
  if 2 * r > d ∨ (2 * r = d ∧ q % 2 = 1) then q + 1 else q

/-- **Rounding keeps order**: a larger amount is never rounded to a smaller whole
number. -/
theorem nearest_mono {d : ℕ} (positive : 0 < d) {n m : ℕ} (le : n ≤ m) : nearest n d ≤ nearest m d := by
  have hn := Nat.div_add_mod n d
  have hm := Nat.div_add_mod m d
  have rn : n % d < d := Nat.mod_lt _ positive
  have rm : m % d < d := Nat.mod_lt _ positive
  have q : n / d ≤ m / d := Nat.div_le_div_right le
  unfold nearest
  generalize n / d = a at *
  generalize m / d = b at *
  generalize n % d = r at *
  generalize m % d = t at *
  rcases Nat.lt_or_eq_of_le q with lt | rfl
  · have : d * (a + 1) ≤ d * b := Nat.mul_le_mul_left d lt
    rw [Nat.mul_add] at this
    dsimp only
    split_ifs <;> omega
  · have : r ≤ t := by omega
    dsimp only
    split_ifs <;> omega

end Merrillfront
