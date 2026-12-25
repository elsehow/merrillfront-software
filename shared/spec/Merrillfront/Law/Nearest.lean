module

public import Mathlib.Data.Nat.Notation

@[expose] public section

/-- **The nearest whole number to `n / d`**, half to the even one: the one
rounding of the specification. -/
def Merrillfront.nearest (n d : ℕ) : ℕ :=
  let q := n / d
  let r := n % d
  if 2 * r > d ∨ (2 * r = d ∧ q % 2 = 1) then q + 1 else q
