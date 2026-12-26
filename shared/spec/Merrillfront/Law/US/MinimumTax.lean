module

public import Merrillfront.Law.US.CapitalGains
public import Merrillfront.Law.ForeignTax

/-!
# The alternative minimum tax

IRC §§55 to 59, as amended through Pub. L. 119-21, encoded from the statute
text as far as they reach a household's return, with the amounts of Rev. Proc.
2025-32 for 2026 and the Form 6251 instructions (2025).

§55(a) imposes the excess of the tentative minimum tax over the regular tax,
which is the regular tax liability less the foreign tax credit ((c)(1)). The
regular tax liability is "the tax imposed by this chapter", but for the
taxes §26(b)(2) lists, among them §55's own and §72(t)'s ((A), (C)): so
§72(t)'s tax is compared with nothing and added in full (`Return.lean`).
§55(b)(1)(A): 26 percent of the taxable excess up to $175,000, indexed
($244,500 in 2026), and 28 percent above it, less the alternative minimum tax
foreign tax credit. The taxable excess is alternative minimum taxable income
over the exemption amount ((B)). §55(b)(3) taxes adjusted net capital gain in
it at §1(h)'s rates, with §1(h)'s bands (`CapitalGains.lean`). §55(d)(1): the
exemption, $140,200 on a joint return and $90,100 for an unmarried individual
in 2026, is reduced by a share of alternative minimum taxable income over a
threshold ((d)(2)): 25 percent before 2026, and 50 percent for years after 2025
((d)(4)(A)(ii)(IV), as amended); the 2026 thresholds are $1,000,000 and
$500,000.

Alternative minimum taxable income is taxable income with §56's and §58's
adjustments and §57's preferences ((b)(1)(D)). For a household taking the
standard deduction, the one that applies to the income the spec states is
§56(b)(1)(D): "The standard deduction under section 63(c), the deduction for
personal exemptions under section 151 ... shall not be allowed", and from
2018 the only deduction §151 allows is the one for seniors (§151(d)(5)(A),
(C); the Form 6251 instructions (2025), "Enhanced deduction for seniors",
add it back on line 1). So it is adjusted gross income (`Return.lean`). The
alternative minimum tax foreign tax credit (§59(a)) is the foreign tax credit
figured with the pre-credit tentative minimum tax as the tax it is taken
against ((a)(1)(A), (2)), and §904 applied to alternative minimum taxable
income ((a)(1)(B)).

* `Exemption.allowed`: §55(d)(1), (2), for an `Exemption` (`Rates.lean`).
* `tentative`: §55(b)(1)(A) and (b)(3), before the credit.

Nothing is proved of when it binds. The exemption is several times the
standard deduction; where it phases out on a large gain, the tax on the rest of
the income rises by 26 or 28 percent of the exemption lost.

**Open:** the adjustments and
preferences the spec does not state: itemized deductions (§56(b)(1)(A)),
incentive stock options (§56(b)(3)), private activity bond interest
(§57(a)(5)). §59(a)(3)'s election to use the regular foreign-source income
is not stated.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **The exemption allowed, from §55(d)(2)**: the amount, less `rate` of the
alternative minimum taxable income `amti` over the threshold, but not below
zero. -/
def Exemption.allowed (e : Exemption) (rate : Rate) (amti : ℕ) : ℕ := e.amount - rate.of (amti - e.phaseOutFrom)

/-- **The tentative minimum tax before the credit, from §55(b)(1)(A) and
(b)(3)**, rounded down to a cent: the lesser of §55(b)(1)(A)'s rates `m` on
the taxable excess `excess`, and those rates on it less the adjusted net
capital gain `gain` (up to the excess), with the gain at §1(h)'s rates `c`,
whose bands start from `regularBase`, the regular taxable income less the
gain. -/
def tentative (m c : Schedule) (excess gain regularBase : ℕ) : ℕ :=
  min (Schedule.owed m.bands m.top excess)
    (stacked m c (excess - min gain excess) (min gain excess) regularBase) / 1000000

/-! ## Examples, from the Form 6251 instructions (2025) and Rev. Proc. 2025-32 -/

/-- The 2025 exemptions, from the Form 6251 instructions (2025), "Line 5":
$88,100 single and $137,000 joint, phasing out at 25% above $626,350 and
$1,252,700: the figures of `rates2025`. -/
example :
    let r := rates2025
    r.exemption .other = ⟨8810000, 62635000⟩ ∧ r.exemption .joint = ⟨13700000, 125270000⟩ ∧
      r.phaseOut.millionths = 250000 := by
  decide

/-- Exemption Worksheet, Note: "If Form 6251, line 4, is equal to or more than
$978,750 if single ..., $1,800,700 if married filing jointly ..., your exemption
is zero"; a dollar less and it is 25 cents. -/
example :
    let r := rates2025
    (r.exemption .other).allowed r.phaseOut 97875000 = 0 ∧ (r.exemption .other).allowed r.phaseOut 97874900 = 25 ∧
      (r.exemption .joint).allowed r.phaseOut 180070000 = 0 ∧ (r.exemption .joint).allowed r.phaseOut 180069900 = 25 := by
  decide

/-- Rev. Proc. 2025-32, §4.10, for 2026: at 50%, the exemptions of $140,200 and
$90,100, phasing out above $1,000,000 and $500,000, are nil at the "Complete
Phaseout Amount", $1,280,400 and $680,200; a dollar less and they are 50 cents. -/
example :
    let r := rates2026
    (r.exemption .joint).allowed r.phaseOut 128040000 = 0 ∧ (r.exemption .joint).allowed r.phaseOut 128039900 = 50 ∧
      (r.exemption .other).allowed r.phaseOut 68020000 = 0 ∧ (r.exemption .other).allowed r.phaseOut 68019900 = 50 := by
  decide

/-- §55(b)(1)(A) for 2026 (Rev. Proc. 2025-32, §4.10): 26% up to $244,500 and
28% above it; on $300,000, $63,570 plus $15,540. -/
example : (minimumRates 24450000).tax 30000000 = 6357000 + 1554000 := by decide

end Merrillfront.Law.US
