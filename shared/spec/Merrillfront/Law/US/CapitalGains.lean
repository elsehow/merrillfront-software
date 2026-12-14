module

public import Merrillfront.Law.US.Rates

/-!
# Tax on a gain stacked on other income

IRC §1(h)(1), as amended through Pub. L. 119-21, and §55(b)(3), for a
household's income: adjusted net capital gain (§1(h)(3)), with qualified
dividends counted in it (§1(h)(11)), and no unrecaptured §1250 gain or
28-percent rate gain ((h)(4), (h)(6)), which come from property the household
does not hold. Then §1(h)(1)(A) taxes taxable income less the gain at §1's
rates, and (B) to (D) tax the gain at 0, 15 and 20 percent, the 0% and 15%
bands measured from taxable income less the gain: the gain is stacked on the
rest (`Rates.capitalGains`). The gain taxed is at most taxable income ("or, if
less, taxable income"). And "the tax ... shall not exceed" the sum, so the tax
is the lesser of it and §1's rates on all of taxable income.

§55(b)(3) has the same shape: the tentative minimum tax is at most §55(b)(1)'s
rates on the taxable excess less the gain, plus the gain at 0, 15 and 20
percent, whose bands are measured from the *regular* taxable income less the
gain ("the excess described in section 1(h)(1)(B)", (C)(ii)). So the base the
gain's bands start from is an argument of its own (`stacked`).

* `owed_succ`: the tax on one more cent is the rate on it (`rateAt`). §1(h)'s
  rates rise (`Rising`, `Rates.lean`): 0, 15, 20 percent.
* `stacked`: the shape of §1(h)(1) and §55(b)(3): one schedule on a base, and
  a gain on top at another's rates, its bands measured from a second base.

What is proved:

1. **On a schedule whose rate never falls, the same income costs no less
   stacked higher** (`owed_add_le`).
2. **The stacked tax never falls when the base, the gain or the gain's base
   rises** (`stacked_mono`), for a gain schedule whose rate never falls. A
   rise in other income can move the gain into a higher band; it never lowers
   the tax. This is what makes a return's tax monotone in each kind of income
   (`Return.lean`).

§1(h)'s rate is not always below §1's: in 2026, between $98,900 and $100,800
of a joint return's taxable income, §1(h)'s rate is 15% and §1's 12%
(`rates2026`). There the stacked sum can exceed §1's rates on all of the
income, and the lesser of the two is the tax.
-/

@[expose] public section

namespace Merrillfront.Law.US

theorem owed_succ : ∀ (bands : List Band) (top : Rate) (income : ℕ),
    Schedule.owed bands top (income + 1) = Schedule.owed bands top income + rateAt bands top income
  | [], top, income => by simp [Schedule.owed, rateAt, Nat.mul_succ]
  | band :: above, top, income => by
    simp only [Schedule.owed, rateAt]
    split
    · rename_i below
      have : income + 1 - band.width = income - band.width := by omega
      rw [this, Nat.min_eq_left (by omega : income + 1 ≤ band.width), Nat.min_eq_left (by omega : income ≤ band.width),
        Nat.mul_succ]
      omega
    · rename_i over
      have : income + 1 - band.width = (income - band.width) + 1 := by omega
      rw [this, owed_succ above top (income - band.width), Nat.min_eq_right (by omega : band.width ≤ income + 1),
        Nat.min_eq_right (by omega : band.width ≤ income)]
      omega

/-- **On a schedule whose rate never falls, the same income costs no less
stacked higher**: `gain` on top of `base` is taxed no more than on top of a
higher base. -/
theorem owed_add_le {s : Schedule} (rising : Rising s) {base higher : ℕ} (le : base ≤ higher) :
    ∀ gain, Schedule.owed s.bands s.top (base + gain) + Schedule.owed s.bands s.top higher
      ≤ Schedule.owed s.bands s.top (higher + gain) + Schedule.owed s.bands s.top base
  | 0 => by simp; omega
  | gain + 1 => by
    have := owed_add_le rising le gain
    have := rising (base + gain) (higher + gain) (by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc, owed_succ, owed_succ]
    omega

/-- **The shape of §1(h)(1) and §55(b)(3)**, in millionths of a cent: `base` at
the rates of `s`, and `gain` at the rates of `c`, stacked on `gainBase`. -/
def stacked (s c : Schedule) (base gain gainBase : ℕ) : ℕ :=
  Schedule.owed s.bands s.top base +
    (Schedule.owed c.bands c.top (gainBase + gain) - Schedule.owed c.bands c.top gainBase)

/-- **The stacked tax never falls when the base, the gain or the gain's base
rises**, for gain rates that never fall. -/
theorem stacked_mono (s : Schedule) {c : Schedule} (rising : Rising c) {base base' gain gain' gainBase gainBase' : ℕ}
    (hb : base ≤ base') (hg : gain ≤ gain') (hc : gainBase ≤ gainBase') :
    stacked s c base gain gainBase ≤ stacked s c base' gain' gainBase' := by
  have := Schedule.owed_mono s.bands s.top hb
  have := owed_add_le rising hc gain
  have := Schedule.owed_mono c.bands c.top (show gainBase' + gain ≤ gainBase' + gain' by omega)
  have := Schedule.owed_mono c.bands c.top (show gainBase ≤ gainBase + gain by omega)
  have := Schedule.owed_mono c.bands c.top (show gainBase' ≤ gainBase' + gain by omega)
  unfold stacked
  omega

/-- **§1(h)(1): the regular tax on `taxable` income of which `gain` is adjusted
net capital gain**, rounded down to a cent: the lesser of §1's rates `s` on all
of it, and §1's rates on the rest with the gain, up to the taxable income, at
§1(h)'s rates `c` on top. -/
def gainsTax (s c : Schedule) (taxable gain : ℕ) : ℕ :=
  min (Schedule.owed s.bands s.top taxable)
    (stacked s c (taxable - min gain taxable) (min gain taxable) (taxable - min gain taxable)) / 1000000

/-- **The regular tax never falls when the taxable income rises without the
part of it that is not gain falling**, nor the gain falling: more income of
either kind never lowers it. -/
theorem gainsTax_mono (s : Schedule) {c : Schedule} (rising : Rising c) {taxable taxable' gain gain' : ℕ}
    (ht : taxable ≤ taxable') (hg : min gain taxable ≤ min gain' taxable')
    (hb : taxable - min gain taxable ≤ taxable' - min gain' taxable') :
    gainsTax s c taxable gain ≤ gainsTax s c taxable' gain' := by
  have := Schedule.owed_mono s.bands s.top ht
  have := stacked_mono s rising hb hg hb
  unfold gainsTax
  exact Nat.div_le_div_right (by omega)

/-- With no gain, it is §1's schedule. -/
theorem gainsTax_zero (s c : Schedule) (taxable : ℕ) : gainsTax s c taxable 0 = s.tax taxable := by
  simp [gainsTax, stacked, Schedule.tax]

/-! ## Examples, from the statute text and Rev. Proc. 2025-32 -/

/-- §4.03 of Rev. Proc. 2025-32, on invented figures: a 2026 joint return with
$110,000 of taxable income, $20,000 of it gain. The other $90,000 bears §1's
$10,304 ($2,480 plus 12% of $65,200); $8,900 of the gain is taxed at 0%, up to
the maximum zero rate amount of $98,900, and $11,100 at 15%: $1,665. All
$110,000 at §1's rates would be $13,624. -/
example : gainsTax (rates2026.ordinary .joint) (rates2026.capitalGains .joint) 11000000 2000000 = 1030400 + 166500 ∧
    (rates2026.ordinary .joint).tax 11000000 = 1362400 := by decide

/-- The gain taxed is at most the taxable income: with $30,000 of gain and
$20,000 of taxable income (a deduction took the rest), all $20,000 is taxed at
0%. -/
example : gainsTax (rates2026.ordinary .joint) (rates2026.capitalGains .joint) 2000000 3000000 = 0 := by decide

/-- Between $98,900 and $100,800 of a 2026 joint return's taxable income,
§1(h)'s rate is above §1's, and the lesser of the two sums is the tax: $100,000
of which $1,000 is gain would be $11,384 on the $99,000 and $150 on the gain,
$11,534, but §1's rates on all of it are $11,504, and "shall not exceed" makes
that the tax. Claiming every rate of §1 is at least §1(h)'s fails. -/
example : stacked (rates2026.ordinary .joint) (rates2026.capitalGains .joint) 9900000 100000 9900000 / 1000000 =
      1138400 + 15000 ∧
    gainsTax (rates2026.ordinary .joint) (rates2026.capitalGains .joint) 10000000 100000 = 1150400 ∧
    rateAt (rates2026.ordinary .joint).bands (rates2026.ordinary .joint).top 9900000 <
      rateAt (rates2026.capitalGains .joint).bands (rates2026.capitalGains .joint).top 9900000 := by decide

end Merrillfront.Law.US
