module

public import Mathlib.Tactic.Ring

/-!
# Money in a currency

An amount of money is a number of hundredths of one currency (`Money c`): its
cents. The currency is part of the amount's type, so an amount of US dollars
and one of Canadian dollars are of two types, and adding one to the other, or
paying one where the other is owed, cannot be written down. Which currencies
there are is the household's; the spec looks inside none.

A quote (`Quote c d`) is how many units of `d` one unit of `c` fetches, a
positive fraction, so a quote of nothing cannot be written down. Where it comes
from is not the core's: a bank's price for an exchange, or the rate the law
names for translating an amount (`../../Law/Currency.lean`). The proceeds
of an exchange (`Quote.proceeds`) round down so exchanging back at the
reciprocal rate cannot create money. For reporting, conversion at a quote
(`Quote.convert`) rounds to the nearest cent, half a cent up. Translating an
amount into its own currency changes nothing (`Quotes.translate`).

What is proved, for every quote and amount:

1. **A conversion is within half a cent of the amount at the quote**
   (`convert_near`), and **a larger amount never converts to less**
   (`convert_mono`).
2. **An amount translated into its own currency is itself**
   (`translate_self`), and into another it is its conversion at the day's quote
   between the two (`translate_other`).
3. **A round trip at reciprocal quotes cannot increase the amount**
   (`proceeds_round_trip`).
-/

@[expose] public section

namespace Merrillfront

/-- An amount of the currency `c`, in its hundredths: money tagged by its
currency. -/
@[ext] structure Money {Currency : Type} (c : Currency) where
  cents : ℕ
deriving DecidableEq, Repr

namespace Money

variable {Currency : Type} {c : Currency}

instance : Zero (Money c) := ⟨⟨0⟩⟩
instance : Add (Money c) := ⟨fun a b => ⟨a.cents + b.cents⟩⟩
instance : LE (Money c) := ⟨fun a b => a.cents ≤ b.cents⟩

@[simp] theorem cents_zero : (0 : Money c).cents = 0 := rfl
@[simp] theorem cents_add (a b : Money c) : (a + b).cents = a.cents + b.cents := rfl
theorem le_iff (a b : Money c) : a ≤ b ↔ a.cents ≤ b.cents := Iff.rfl

end Money

/-- A quote for exchanging currency `c` for `d`: `num / den` units of `d` for
one of `c`, both positive. -/
structure Quote {Currency : Type} (c d : Currency) where
  num : ℕ
  den : ℕ
  num_pos : 0 < num := by decide
  den_pos : 0 < den := by decide
deriving DecidableEq, Repr

namespace Quote

variable {Currency : Type} {c d : Currency}

/-- How much of `d` an exchange of `m` delivers, rounded down to whole cents. -/
def proceeds (r : Quote c d) (m : Money c) : Money d := ⟨m.cents * r.num / r.den⟩

/-- The same price quoted in the opposite direction. -/
def reciprocal (r : Quote c d) : Quote d c := ⟨r.den, r.num, r.den_pos, r.num_pos⟩

/-- Exchanging the proceeds back at the reciprocal rate never creates money. -/
theorem proceeds_round_trip (r : Quote c d) (m : Money c) :
    r.reciprocal.proceeds (r.proceeds m) ≤ m := by
  simp only [Money.le_iff, proceeds, reciprocal]
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm r.num]
  exact Nat.div_mul_le_self _ _

/-- The value of `m` in `d` for reporting, to the nearest cent, half a cent up. -/
def convert (r : Quote c d) (m : Money c) : Money d := ⟨(2 * m.cents * r.num + r.den) / (2 * r.den)⟩

/-- An integral upper bound on a quote survives rounding to cents. -/
theorem convert_le_mul (r : Quote c d) (k : ℕ) (bound : r.num ≤ k * r.den) (m : Money c) :
    (r.convert m).cents ≤ k * m.cents := by
  have pos := r.den_pos
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * r.den)).2
  calc
    2 * m.cents * r.num + r.den ≤ 2 * m.cents * (k * r.den) + r.den :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _
    _ < 2 * m.cents * (k * r.den) + 2 * r.den := by omega
    _ = (k * m.cents + 1) * (2 * r.den) := by ring

/-- **A conversion is within half a cent of the amount at the quote**: twice
its cents, times the quote's denominator, are no more than half a denominator
from twice the amount times the numerator. -/
theorem convert_near (r : Quote c d) (m : Money c) :
    2 * (r.convert m).cents * r.den ≤ 2 * m.cents * r.num + r.den ∧
      2 * m.cents * r.num < 2 * (r.convert m).cents * r.den + r.den := by
  have pos := r.den_pos
  have lower := Nat.div_mul_le_self (2 * m.cents * r.num + r.den) (2 * r.den)
  have upper := Nat.lt_div_mul_add (a := 2 * m.cents * r.num + r.den) (b := 2 * r.den) (by omega)
  simp only [convert]
  constructor
  · calc 2 * ((2 * m.cents * r.num + r.den) / (2 * r.den)) * r.den
        = (2 * m.cents * r.num + r.den) / (2 * r.den) * (2 * r.den) := by ring
      _ ≤ _ := lower
  · have : 2 * m.cents * r.num + r.den < (2 * m.cents * r.num + r.den) / (2 * r.den) * (2 * r.den) + 2 * r.den :=
      upper
    have eq : (2 * m.cents * r.num + r.den) / (2 * r.den) * (2 * r.den)
        = 2 * ((2 * m.cents * r.num + r.den) / (2 * r.den)) * r.den := by ring
    omega

/-- **A larger amount never converts to less.** -/
theorem convert_mono (r : Quote c d) {m m' : Money c} (le : m ≤ m') : r.convert m ≤ r.convert m' := by
  simp only [convert, Money.le_iff] at *
  exact Nat.div_le_div_right (by have := Nat.mul_le_mul_right r.num (Nat.mul_le_mul_left 2 le); omega)

/-- Nothing converts to nothing. -/
@[simp] theorem convert_zero (r : Quote c d) : r.convert 0 = 0 := by
  have := r.den_pos
  ext
  simp only [convert, Money.cents_zero, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
  exact Nat.div_eq_of_lt (by omega)

end Quote

/-- A day's quotes: for each two currencies, how many units of the second one
unit of the first fetches. -/
def Quotes (Currency : Type) := (c d : Currency) → Quote c d

namespace Quotes

variable {Currency : Type} [DecidableEq Currency]

/-- `m`, of `c`, in `d` at the day's quotes: itself if `d` is `c`, and its
conversion at the quote between them otherwise. -/
def translate (q : Quotes Currency) {c : Currency} (m : Money c) (d : Currency) : Money d :=
  if same : c = d then same ▸ m else (q c d).convert m

/-- **An amount translated into its own currency is itself**, whatever the
quotes. -/
@[simp] theorem translate_self (q : Quotes Currency) {c : Currency} (m : Money c) : q.translate m c = m := by
  simp [translate]

/-- Into another currency, an amount is its conversion at the quote. -/
theorem translate_other (q : Quotes Currency) {c d : Currency} (m : Money c) (other : c ≠ d) :
    q.translate m d = (q c d).convert m := by
  simp [translate, other]

end Quotes

end Merrillfront
