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

theorem owed_mono : ∀ (bands : List Band) (top : Rate) {income more : ℕ},
    income ≤ more → owed bands top income ≤ owed bands top more
  | [], top, _, _, rises => Nat.mul_le_mul_left top.millionths rises
  | band :: above, top, income, more, rises => by
    have := owed_mono above top (Nat.sub_le_sub_right rises band.width)
    have := Nat.mul_le_mul_left band.rate.millionths
      (show min income band.width ≤ min more band.width by omega)
    simp only [owed]
    omega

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

/-- **More income never means less tax.** -/
theorem tax_mono (s : Schedule) {income more : ℕ} (rises : income ≤ more) :
    s.tax income ≤ s.tax more :=
  Nat.div_le_div_right (owed_mono s.bands s.top rises)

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

/-- An invented schedule: 10% on the first $20,000, 25% on the next $60,000,
and 40% on everything above $80,000. Amounts in cents, rates in millionths. -/
def invented : Schedule where
  bands := [⟨2000000, ⟨100000, by decide⟩⟩, ⟨6000000, ⟨250000, by decide⟩⟩]
  top := ⟨400000, by decide⟩

/-- $50,000 pays 10% of $20,000 and 25% of $30,000: $2,000 plus $7,500. -/
example : invented.tax 5000000 = 950000 := by decide

/-- $100,000 pays $2,000, plus $15,000, plus 40% of $20,000. -/
example : invented.tax 10000000 = 2500000 := by decide

/-- At $100,000 an extra dollar costs 40 cents. -/
example : invented.tax 10000100 = invented.tax 10000000 + 40 := by decide

/-- 10% of 15 cents is a cent and a half. Tax is rounded down to the cent, so
it is one cent. -/
example : invented.tax 15 = 1 := by decide

/-- So is tax on a rate with more digits: 12.29% of $10.01 is 123.0229 cents. -/
example : (Schedule.mk [] ⟨122900, by decide⟩).tax 1001 = 123 := by decide

/-- A rate need not rise. Half of the first $1,000 and nothing above it, the
way a contribution with a ceiling works, is still a schedule, and still never
falls or takes more than a raise. -/
def capped : Schedule := ⟨[⟨100000, ⟨500000, by decide⟩⟩], ⟨0, by decide⟩⟩

example : capped.tax 100000 = 50000 ∧ capped.tax 200000 = 50000 := by decide

/-- A rate over 100% cannot be written down. -/
example : ¬ ∃ rate : Rate, rate.millionths = 1000001 := by
  rintro ⟨rate, over⟩
  have := rate.le_whole
  omega

/-- A false claim fails. On this schedule an extra dollar can cost more than
30 cents. -/
example : ¬ ∀ income, invented.tax (income + 100) ≤ invented.tax income + 30 :=
  fun claim => absurd (claim 10000000) (by decide)

/-- Rounding to whole dollars instead of cents would break the third claim:
earning one more cent, $10.00 instead of $9.99, would cost a whole dollar. -/
example : invented.tax 1000 / 100 * 100 = invented.tax 999 / 100 * 100 + 100 := by decide

end ScheduleExamples

end Merrillfront
