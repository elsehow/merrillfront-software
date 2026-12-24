module

public import Mathlib.Tactic.Ring

/-!
# A quote between two currencies

Every amount in the spec is a whole number of cents. A quote (`Quote c d`) is
how many units of `d` one unit of `c` fetches, a positive fraction, so a quote
of nothing cannot be written down. It comes from outside.
-/

@[expose] public section

namespace Merrillfront

/-- A quote for exchanging currency `c` for `d`: `num / den` units of `d` for
one of `c`, both positive. -/
structure Quote {Currency : Type} (c d : Currency) where
  num : ℕ
  den : ℕ
  num_pos : 0 < num := by decide
  den_pos : 0 < den := by decide
deriving DecidableEq, Repr

end Merrillfront
