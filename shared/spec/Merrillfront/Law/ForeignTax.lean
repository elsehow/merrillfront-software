module

public import Merrillfront.Law.Schedule
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# A return's income, and a credit for foreign tax

When two countries tax the same income, each relieves some of it with a credit
for the other's tax. This module is what the US's and Canada's credits share:
the income a return reads, and the arithmetic of a credit, the same for every
country. The US's rules are in `US/ForeignTaxCredit.lean` and
`US/NetInvestmentIncome.lean`, Canada's in `Canada/ForeignTaxCredit.lean`, and
the treaty's ordering of the two in `Treaty/CanadaUS.lean`.

* `Income`: a year's income on one return, in cents of each `Kind` by where it
  arises (`Source`): as Article XXIV(3) of the treaty deems it, with what the
  US's own rules source at home set apart. Tax is figured per return: each country partitions the members it
  taxes into returns (the US: a married couple files one joint return or two
  separate ones, as the household elects; Canada: one return per person), and
  a return's income is the sum of its members'. Each country reads its own
  books, so its income is measured from its own basis, in its own currency.
* `share`: the part of an amount that part of the income bears, at the
  return's average rate: the proportion of §904(a) and s. 126(1)(b), and of
  allocating one tax among several kinds of income (Treas. Reg.
  §1.861-20(f)).
* `credit`: a credit for foreign tax paid on part of the income, up to the
  share of the tax that part bears. §904(a) and s. 126(1) both have this
  shape.

Amounts are whole cents, `ℕ`, so no income and no tax is negative; a share
is rounded down to a cent, so a limit is never more than the exact proportion.
A return has no deductions here: its income is its taxable income (the Law
README, "A whole return is more than a schedule").

What is proved, for every tax and every income:

1. **A share is never more than the whole amount, and the shares of parts that
   make up no more than the whole add up to no more than it** (`share_le`,
   `sum_share_le`).
2. **A credit never exceeds the foreign tax paid, nor the share of the tax
   its income bears, nor the tax** (`credit_le`).
3. **Credits on separate parts of the income never make the tax negative, and
   leave the tax that the rest of the income bears** (`sum_credit_le`): the
   tax less every credit is at least the share of it borne by the income no
   credit is for, such as a country's own-source income.
4. **Splitting a basket never raises its credit** (`credit_split_le`): two
   parts each credited up to their own limit get no more than the two
   together, up to one.
-/

@[expose] public section

namespace Merrillfront

namespace Law

/-- The kinds of income the credits and the treaty tell apart: the US's
categories (§904(d)), Canada's income from property (s. 20(11)), the treaty's
dividends and interest (Art. XXIV(5)), its pensions (Art. XVIII(1), (2)) and
social security benefits (XVIII(5)), and the US's net investment income
(§1411(c)). A pension includes a payment from a US IRA or a Canadian RRSP or
RRIF (XVIII(3)(a); Treasury's Technical Explanation of the 2007 Protocol,
Article 13), and no social security benefit. -/
inductive Kind where
  | wages
  | interest
  | dividends
  | gains
  | pensions
  | benefits
deriving DecidableEq, Repr

/-- Every kind. -/
def Kind.all : List Kind := [.wages, .interest, .dividends, .gains, .pensions, .benefits]

/-- Where income arises, as the two countries read it. Article XXIV(3) of the
treaty deems income the other country may tax under the treaty to arise there,
and income it may not tax to arise in the country of residence; for a resident
of Canada, that is `us` or one of the other two. The US's own source rules
(§§861 to 865) agree, except on income the treaty deems to arise in Canada
that they source in the US, such as a citizen's gain on which Canada's tax is
under 10% (§865(g)(2)) or interest from a US payer (Art. XI(1); Pub. 514,
Table 2): that is `resourced`. Canada reads it as arising in Canada; the US
limits its credit on it separately (§904(d)(6); Treas. Reg. §1.904-4(k)).
Given with the income; `Treaty/CanadaUS.lean` derives it from an item's facts
(`CanadaUS.source`). -/
inductive Source where
  /-- Arises in the US under XXIV(3)(a), and is sourced there by the US. -/
  | us
  /-- Arises in Canada under XXIV(3)(b), and is sourced outside the US by the US. -/
  | canada
  /-- Arises in Canada under XXIV(3)(b), but is sourced in the US by the US's own rules. -/
  | resourced
deriving DecidableEq, Repr

/-- Every source. -/
def Source.all : List Source := [.us, .canada, .resourced]

/-- A year's income on one return: cents of each kind arising in each
country, as the return's country includes it. -/
structure Income where
  amount : Kind → Source → ℕ

namespace Income

/-- The income of the kinds and sources `counts` picks. -/
def sum (i : Income) (counts : Kind → Source → Bool) : ℕ :=
  (Kind.all.map fun k => (Source.all.map fun s => if counts k s then i.amount k s else 0).sum).sum

/-- All of the return's income. -/
def total (i : Income) : ℕ := i.sum fun _ _ => true

end Income
end Law

/-! ## The arithmetic of a credit -/

/-- `share amount part whole`: the part of `amount` that `part` of `whole`
bears, amount × part / whole, rounded down to a cent. A part is counted at
most at the whole, and nothing is borne of an amount over no whole. -/
def share (amount part whole : ℕ) : ℕ := amount * min part whole / whole

/-- A credit against `tax` for `paid` foreign tax on `part` of `whole`
income: the tax paid, up to the share of the tax that the part bears. -/
def credit (tax whole part paid : ℕ) : ℕ := min paid (share tax part whole)

/-- **A share is never more than the whole amount.** -/
theorem share_le (amount part whole : ℕ) : share amount part whole ≤ amount := by
  unfold share
  rcases Nat.eq_zero_or_pos whole with none | some
  · simp [none]
  · calc amount * min part whole / whole ≤ amount * whole / whole :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
      _ = amount := Nat.mul_div_cancel _ some

theorem div_add_div_le (a b c : ℕ) : a / c + b / c ≤ (a + b) / c := by
  rcases Nat.eq_zero_or_pos c with none | some
  · simp [none]
  · rw [Nat.le_div_iff_mul_le some, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a c) (Nat.div_mul_le_self b c)

theorem share_add_le {amount p q whole : ℕ} (fits : p + q ≤ whole) :
    share amount p whole + share amount q whole ≤ share amount (p + q) whole := by
  unfold share
  rw [Nat.min_eq_left (by omega : p ≤ whole), Nat.min_eq_left (by omega : q ≤ whole),
    Nat.min_eq_left fits, Nat.mul_add]
  exact div_add_div_le _ _ _

/-- **The shares of parts add up to no more than the share of their sum**, so
to no more than the whole amount (`share_le`), when the parts make up no more
than the whole. -/
theorem sum_share_le {ι : Type} (amount whole : ℕ) (part : ι → ℕ) :
    ∀ (parts : List ι), (parts.map part).sum ≤ whole →
      (parts.map fun b => share amount (part b) whole).sum ≤ share amount (parts.map part).sum whole
  | [], _ => by simp [share]
  | b :: rest, fits => by
    simp only [List.map_cons, List.sum_cons] at fits ⊢
    have := sum_share_le amount whole part rest (by omega)
    have := share_add_le (amount := amount) fits
    omega

/-- **A credit never exceeds the foreign tax paid, nor the share of the tax
its income bears, nor the tax.** -/
theorem credit_le (tax whole part paid : ℕ) :
    credit tax whole part paid ≤ paid ∧ credit tax whole part paid ≤ share tax part whole ∧
      credit tax whole part paid ≤ tax :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _, Nat.le_trans (Nat.min_le_right _ _) (share_le _ _ _)⟩

theorem sum_credit_le_share {ι : Type} (tax whole : ℕ) (part paid : ι → ℕ) :
    ∀ parts : List ι, (parts.map fun b => credit tax whole (part b) (paid b)).sum
      ≤ (parts.map fun b => share tax (part b) whole).sum
  | [] => by simp
  | b :: rest => by
    have := sum_credit_le_share tax whole part paid rest
    have := (credit_le tax whole (part b) (paid b)).2.1
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Credits on separate parts never make the tax negative, and leave the tax
the rest bears.** For parts of the income that, with the rest (`home`), make
up no more than all of it, the credits on the parts, with the share of the tax
that the rest bears, add up to no more than the tax. -/
theorem sum_credit_le {ι : Type} (tax whole home : ℕ) (part paid : ι → ℕ) (parts : List ι)
    (fits : home + (parts.map part).sum ≤ whole) :
    (parts.map fun b => credit tax whole (part b) (paid b)).sum + share tax home whole ≤ tax := by
  have := sum_credit_le_share tax whole part paid parts
  have := sum_share_le tax whole part parts (by omega)
  have := share_add_le (amount := tax) fits
  have := share_le tax (home + (parts.map part).sum) whole
  omega

/-- **Splitting a basket never raises its credit.** The credits on two parts of
the income, each up to its own limit, add up to no more than the credit on the
two together, up to one limit: a separate limitation (§904(d)) can only keep
the tax on one part from being credited against the room left by the other. -/
theorem credit_split_le {tax whole p q paidP paidQ : ℕ} (fits : p + q ≤ whole) :
    credit tax whole p paidP + credit tax whole q paidQ ≤ credit tax whole (p + q) (paidP + paidQ) := by
  have := share_add_le (amount := tax) fits
  unfold credit
  omega

end Merrillfront
