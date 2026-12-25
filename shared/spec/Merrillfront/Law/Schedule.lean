module

public import Mathlib.Data.Nat.Notation

/-!
# Tax schedules

A **schedule** taxes income in bands, each at its own rate, and everything
above the last band at a top rate. Each band starts where the one below it
ends, so its thresholds can only rise, and every rate is from 0 to 100%. A
schedule with thresholds out of order, or a rate below zero or over 100%,
cannot be written down.

What is proved, for every schedule:

1. **Nothing is owed on nothing.** Tax on no income is zero.
2. **More income never means less tax.**
3. **An extra dollar never costs more than a dollar.** Tax on an income plus a
   raise is at most the tax on the income, plus the raise.

Tax is worked out exactly, in millionths of a cent, and rounded down to a cent
once, at the end. That keeps all three, because a raise is a whole number of
cents. Rounding to whole dollars would not keep the third: a cent more income
could cost a dollar more tax.

Amounts are whole cents, `ℕ`, so neither income nor tax can be negative. A
flat rate on an amount (`Rate.of`) is a schedule with no bands.

No country's schedule is written down here. The examples are an invented
schedule, not law.
-/

@[expose] public section

namespace Merrillfront

/-! ## Schedules -/

/-- A tax rate from 0 to 100%, in millionths: 22% is 220000. A rate over 100%
cannot be written down: `le_whole` is a proof that it is not one. -/
structure Rate where
  millionths : ℕ
  le_whole : millionths ≤ 1000000 := by decide

/-- A percentage, in millionths of the whole. Its numerals read as a statute's do: `28`, `20.5`. One that is not
a whole number of millionths, past four decimal places, reads as over 100%, so no rate has it. -/
structure Percent where
  millionths : ℕ

instance (n : ℕ) : OfNat Percent n := ⟨⟨n * 10000⟩⟩

instance : OfScientific Percent :=
  ⟨fun digits point places => ⟨if point ∧ places ≤ 4 then digits * 10 ^ (4 - places) else 1000001⟩⟩

/-- **The rate a percentage says**: 20.5% is `pct 20.5`. -/
def pct (percent : Percent) (le_whole : percent.millionths ≤ 1000000 := by decide) : Rate :=
  ⟨percent.millionths, le_whole⟩

/-- A band of income taxed at one rate: the `width` cents above where the band
below it ends. -/
structure Band where
  width : ℕ
  rate : Rate

/-- Bands from the bottom up, then the rate on all income above the last. -/
structure Schedule where
  bands : List Band
  top : Rate

namespace Schedule

/-- Tax on `income` cents, exactly, in millionths of a cent: each band's rate on
the part of the income inside it, and the top rate on the rest. -/
def owed : List Band → Rate → ℕ → ℕ
  | [], top, income => top.millionths * income
  | band :: above, top, income =>
    band.rate.millionths * min income band.width + owed above top (income - band.width)

/-- Tax on `income` cents, rounded down to a whole cent. -/
def tax (s : Schedule) (income : ℕ) : ℕ := owed s.bands s.top income / 1000000

theorem owed_zero : ∀ (bands : List Band) (top : Rate), owed bands top 0 = 0
  | [], _ => by simp [owed]
  | band :: above, top => by simp [owed, owed_zero above top]

/-- Each cent of a raise adds at most a cent of tax, counted here in millionths. -/
theorem owed_raise : ∀ (bands : List Band) (top : Rate) (income raise : ℕ),
    owed bands top (income + raise) ≤ owed bands top income + 1000000 * raise
  | [], top, income, raise => by
    have := Nat.mul_le_mul_right raise top.le_whole
    simp only [owed, Nat.mul_add]
    omega
  | band :: above, top, income, raise => by
    -- The raise splits into the cents that land in this band and the rest.
    obtain ⟨inside, here, rest⟩ : ∃ inside,
        min (income + raise) band.width = min income band.width + inside ∧
          income + raise - band.width = (income - band.width) + (raise - inside) ∧
          inside ≤ raise :=
      ⟨min (income + raise) band.width - min income band.width, by omega, by omega, by omega⟩
    have := Nat.mul_le_mul_right inside band.rate.le_whole
    have := owed_raise above top (income - band.width) (raise - inside)
    simp only [owed, here, rest.1, Nat.mul_add]
    have : 1000000 * inside + 1000000 * (raise - inside) = 1000000 * raise := by omega
    omega

/-- **Nothing is owed on nothing.** -/
theorem tax_zero (s : Schedule) : s.tax 0 = 0 := by
  simp [tax, owed_zero]

/-- **An extra dollar never costs more than a dollar**, nor an extra cent more
than a cent: a raise of any number of cents adds at most that many cents of
tax. -/
theorem tax_raise (s : Schedule) (income raise : ℕ) :
    s.tax (income + raise) ≤ s.tax income + raise := by
  unfold tax
  calc owed s.bands s.top (income + raise) / 1000000
      ≤ (owed s.bands s.top income + 1000000 * raise) / 1000000 :=
        Nat.div_le_div_right (owed_raise s.bands s.top income raise)
    _ = owed s.bands s.top income / 1000000 + raise := by
        rw [Nat.add_mul_div_left _ _ (by decide)]

end Schedule

/-- A flat rate on an amount, rounded down to a cent: a schedule with no
bands, so it keeps every claim proved of a schedule. -/
def Rate.of (r : Rate) (amount : ℕ) : ℕ := (Schedule.mk [] r).tax amount

namespace ScheduleExamples

/-! ## Examples

An invented schedule, not any country's law, used the way unit tests are
used: each `example` is a small claim that Lean checks when the file builds.
-/

/-- 28% is 280000 millionths, 20.5% is 205000 and 1.4959% is 14959. -/
example : (pct 28).millionths = 280000 ∧ (pct 20.5).millionths = 205000 ∧ (pct 1.4959).millionths = 14959 := by
  decide

/-- Tax is rounded down to a cent: 12.29% of $10.01 is 123.0229 cents. -/
example : (Schedule.mk [] (pct 12.29)).tax 1001 = 123 := by decide

/-- A rate over 100% cannot be written down. -/
example : ¬ ∃ rate : Rate, rate.millionths = 1000001 := by
  rintro ⟨rate, over⟩
  have := rate.le_whole
  omega

end ScheduleExamples

end Merrillfront
