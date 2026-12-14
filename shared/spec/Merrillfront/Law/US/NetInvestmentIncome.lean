module

public import Merrillfront.Law.US.ForeignTaxCredit

/-!
# The US's net investment income tax

IRC §1411, encoded from the statute text, with Treas. Reg. §1.1411-1(e).
§1411(a)(1): an individual owes "(in addition to any other tax imposed by this
subtitle)" 3.8 percent of the lesser of their net investment income and the
excess of their modified adjusted gross income over a threshold. §1411(b): the
threshold is $250,000 on a joint return or for a surviving spouse, half of it
for a married person filing separately, and $200,000 in any other case; the
amounts are not indexed. Treas. Reg. §1.1411-1(e): a foreign tax credit (§27(a),
§901) "[is] not allowed as a credit against the section 1411 tax". The Form 1116
instructions (2025), "Line 20", say the same of the credit's limit: "Regular
tax liability does not include the section 1411 net investment income tax".

* `threshold`: §1411(b), for each `Filing` (`Rates.lean`).
* `netInvestmentIncome`: §1411(c)(1)(A)(i), (iii): interest, dividends and
  gain; not wages. A return nets the gains with its capital losses, and
  takes the loss §1211(b) allows against other income off the rest, as the
  Form 8960 instructions' line 5a does (`Return.lean`, `niitOn`).
* `niit`: §1411(a)(1), told the return's modified adjusted gross income and
  net investment income. Modified adjusted gross income is adjusted gross
  income plus any §911 exclusion (§1411(d)); the spec has no exclusion, so it
  is adjusted gross income (`Return.lean`).

What is proved, for every filing and income:

1. **Nothing is owed at or below the threshold** (`niit_zero`), and never more
   than 3.8% of the net investment income (`niit_le`).
2. **More income never lowers it** (`niit_mono`).

That no foreign tax credit reaches it is proved of a whole return
(`Return.owed_ge`).

The NIIT does not apply to a nonresident alien (§1411(e)(1)); whom the US taxes
is given, as each return's members are.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **The threshold, from §1411(b)**, in cents. -/
def threshold : Filing → ℕ
  | .joint => 25000000
  | .separate => 25000000 / 2
  | .other => 20000000

/-- §1411(a)(1): 3.8 percent. -/
def niitRate : Rate := ⟨38000, by decide⟩

/-- **Net investment income, from §1411(c)(1)(A)(i) and (iii)**: interest,
dividends and net gain, from whatever source. Wages are not, nor pensions and
benefits, which (c)(1)(A)(i) does not name (`Return.lean` adds a Canadian
plan's distribution, which (c)(5) does not exclude). -/
def netInvestmentIncome (i : Income) : ℕ := i.sum fun k _ => k == .interest || k == .dividends || k == .gains

/-- **The NIIT, from §1411(a)(1)**: 3.8% of the lesser of the net investment
income `nii` and the modified adjusted gross income `magi` over the
threshold. -/
def niit (filing : Filing) (magi nii : ℕ) : ℕ := niitRate.of (min nii (magi - threshold filing))

/-- **Nothing is owed at or below the threshold.** -/
theorem niit_zero (filing : Filing) {magi : ℕ} (nii : ℕ) (below : magi ≤ threshold filing) :
    niit filing magi nii = 0 := by
  simp [niit, Nat.sub_eq_zero_of_le below, Rate.of, Schedule.tax_zero]

/-- **Never more than 3.8% of the net investment income.** -/
theorem niit_le (filing : Filing) (magi nii : ℕ) : niit filing magi nii ≤ niitRate.of nii :=
  Schedule.tax_mono _ (Nat.min_le_left _ _)

/-- **More income never lowers it.** -/
theorem niit_mono (filing : Filing) {magi magi' nii nii' : ℕ} (hm : magi ≤ magi') (hn : nii ≤ nii') :
    niit filing magi nii ≤ niit filing magi' nii' :=
  Schedule.tax_mono _ (by omega)

/-! ## Examples, from the statute text and official guidance -/

/-- §1411(b), and the Form 8960 instructions (2025), "Line 14": $250,000 for a
joint return or a qualifying surviving spouse, $125,000 married filing
separately, $200,000 single or head of household. -/
example : threshold .joint = 25000000 ∧ threshold .separate = 12500000 ∧ threshold .other = 20000000 := by
  decide

/-- An invented joint return: $220,000 of wages and $80,000 of Canadian
interest. 3.8% of the lesser of $80,000 and $50,000 over the threshold: $1,900. -/
example : let i : Income := ⟨fun | .wages, .canada => 22000000 | .interest, .canada => 8000000 | _, _ => 0⟩
    niit .joint i.total (netInvestmentIncome i) = 190000 := by
  decide

/-- The same income on a single return is $100,000 over its threshold, so all
$80,000 of the interest is taxed: $3,040. -/
example : let i : Income := ⟨fun | .wages, .canada => 22000000 | .interest, .canada => 8000000 | _, _ => 0⟩
    niit .other i.total (netInvestmentIncome i) = 304000 := by
  decide

/-- At $240,000 a joint return owes none; claiming it owes some fails. -/
example : let i : Income := ⟨fun | .wages, .canada => 16000000 | .gains, .canada => 8000000 | _, _ => 0⟩
    niit .joint i.total (netInvestmentIncome i) = 0 ∧ niit .joint i.total (netInvestmentIncome i) ≠ 304000 := by
  decide

end Merrillfront.Law.US
