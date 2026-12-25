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

/-! ## Examples, from the statute text and official guidance -/

/-- $220,000 of wages and $80,000 of interest on a single return are $100,000
over its threshold, so all $80,000 of the interest is taxed: $3,040. -/
example : let i : Income := ⟨fun | .wages, .canada => 22000000 | .interest, .canada => 8000000 | _, _ => 0⟩
    niit .other i.total (netInvestmentIncome i) = 304000 := by
  decide

/-- $160,000 of wages and $80,000 of gains on a joint return are under its
threshold, so it owes none; claiming it owes some fails. -/
example : let i : Income := ⟨fun | .wages, .canada => 16000000 | .gains, .canada => 8000000 | _, _ => 0⟩
    niit .joint i.total (netInvestmentIncome i) = 0 ∧ niit .joint i.total (netInvestmentIncome i) ≠ 304000 := by
  decide

end Merrillfront.Law.US
