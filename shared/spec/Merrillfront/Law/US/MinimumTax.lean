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
§55(b)(1)(A): 26 percent of the taxable excess up to $175,000 (half that on a
separate return, (C)), indexed ($244,500 and $122,250 in 2026), and 28
percent above it, less the alternative minimum tax foreign tax credit. The
taxable excess is alternative minimum taxable income over the exemption
amount ((B)). §55(b)(3) taxes adjusted net capital gain in it at §1(h)'s rates,
with §1(h)'s bands (`CapitalGains.lean`). §55(d)(1): the exemption, $140,200
on a joint return, $90,100 for an unmarried individual and $70,100 on a
separate return in 2026, is reduced by a share of alternative minimum taxable
income over a threshold ((d)(2)): 25 percent before 2026, and 50 percent for
years after 2025 ((d)(4)(A)(ii)(IV), as amended); the 2026 thresholds are
$1,000,000, $500,000 and $500,000. On a separate return, alternative minimum
taxable income is increased by the lesser of that share of its excess over
the income at which the exemption is nil, and the exemption ((d)(2), last
sentence).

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
* `Exemption.separate`: the increase on a separate return.
* `tentative`: §55(b)(1)(A) and (b)(3), before the credit.

What is proved:

1. **The exemption never rises with income** (`allowed_anti`), and **a
   separate return's increase never falls** (`separate_mono`).
2. **The tentative minimum tax never falls as the taxable excess, the gain in
   it or the regular base of the gain rises** (`tentative_mono`).

**When it binds.** With only the standard deduction added back, ordinary
income alone never makes the tentative minimum tax exceed the regular tax in
2026 on the examples tried (below): the exemption is several times the
standard deduction. It binds where the exemption phases out on a large gain,
which raises the tax on the rest of the income by 26 or 28 percent of the
exemption lost (the examples). **Open:** a proof that it never binds without
a gain, which needs every 2026 schedule compared; and the adjustments and
preferences the spec does not state: itemized deductions (§56(b)(1)(A)),
incentive stock options (§56(b)(3)), private activity bond interest
(§57(a)(5)). §59(a)(3)'s election to use the regular foreign-source income
is not stated.
-/

@[expose] public section

namespace Merrillfront.Law.US

namespace Exemption

/-- **The exemption allowed, from §55(d)(2)**: the amount, less `rate` of the
alternative minimum taxable income `amti` over the threshold, but not below
zero. -/
def allowed (e : Exemption) (rate : Rate) (amti : ℕ) : ℕ := e.amount - rate.of (amti - e.phaseOutFrom)

/-- The least alternative minimum taxable income at which the exemption is
nil, where `rate` divides it exactly, as 25% and 50% do every amount in
cents. -/
def nilFrom (e : Exemption) (rate : Rate) : ℕ := e.phaseOutFrom + e.amount * 1000000 / rate.millionths

/-- **A separate return's increase, from §55(d)(2), last sentence**: the lesser
of `rate` of its alternative minimum taxable income over the least at which
the exemption is nil, and the exemption amount. -/
def separate (e : Exemption) (rate : Rate) (amti : ℕ) : ℕ := min (rate.of (amti - e.nilFrom rate)) e.amount

/-- **The exemption never rises with income.** -/
theorem allowed_anti (e : Exemption) (rate : Rate) {amti amti' : ℕ} (le : amti ≤ amti') :
    e.allowed rate amti' ≤ e.allowed rate amti := by
  have := Schedule.tax_mono (Schedule.mk [] rate) (show amti - e.phaseOutFrom ≤ amti' - e.phaseOutFrom by omega)
  unfold allowed Rate.of
  omega

/-- **A separate return's increase never falls.** -/
theorem separate_mono (e : Exemption) (rate : Rate) {amti amti' : ℕ} (le : amti ≤ amti') :
    e.separate rate amti ≤ e.separate rate amti' := by
  have := Schedule.tax_mono (Schedule.mk [] rate) (show amti - e.nilFrom rate ≤ amti' - e.nilFrom rate by omega)
  unfold separate Rate.of
  omega

end Exemption

/-- **The tentative minimum tax before the credit, from §55(b)(1)(A) and
(b)(3)**, rounded down to a cent: the lesser of §55(b)(1)(A)'s rates `m` on
the taxable excess `excess`, and those rates on it less the adjusted net
capital gain `gain` (up to the excess), with the gain at §1(h)'s rates `c`,
whose bands start from `regularBase`, the regular taxable income less the
gain. -/
def tentative (m c : Schedule) (excess gain regularBase : ℕ) : ℕ :=
  min (Schedule.owed m.bands m.top excess)
    (stacked m c (excess - min gain excess) (min gain excess) regularBase) / 1000000

/-- **The tentative minimum tax never falls as the taxable excess, the gain in
it or the regular base of the gain rises**, while the excess less the gain
does not fall. -/
theorem tentative_mono (m : Schedule) {c : Schedule} (rising : Rising c) {excess excess' gain gain' base base' : ℕ}
    (he : excess ≤ excess') (hg : min gain excess ≤ min gain' excess')
    (hr : excess - min gain excess ≤ excess' - min gain' excess') (hb : base ≤ base') :
    tentative m c excess gain base ≤ tentative m c excess' gain' base' := by
  have := Schedule.owed_mono m.bands m.top he
  have := stacked_mono m rising hr hg hb
  unfold tentative
  exact Nat.div_le_div_right (by omega)

/-! ## Examples, from the Form 6251 instructions (2025) and Rev. Proc. 2025-32 -/

/-- The 2025 exemptions, from the Form 6251 instructions (2025), "Line 5": $88,100
single, $137,000 joint and $68,500 separate, phasing out at 25% above
$626,350, $1,252,700 and $626,350: the figures of `rates2025`. -/
example :
    let r := rates2025 ⟨0, 0, 0, 0, 0, 0⟩
    r.exemption .other = ⟨8810000, 62635000⟩ ∧ r.exemption .joint = ⟨13700000, 125270000⟩ ∧
      r.exemption .separate = ⟨6850000, 62635000⟩ ∧ r.phaseOut.millionths = 250000 := by
  decide

/-- Exemption Worksheet, Note: "If Form 6251, line 4, is equal to or more than
$978,750 if single ..., $1,800,700 if married filing jointly ..., or $900,350
if married filing separately, your exemption is zero"; a dollar less and it is
25 cents. -/
example :
    let r := rates2025 ⟨0, 0, 0, 0, 0, 0⟩
    (r.exemption .other).allowed r.phaseOut 97875000 = 0 ∧ (r.exemption .other).allowed r.phaseOut 97874900 = 25 ∧
      (r.exemption .joint).allowed r.phaseOut 180070000 = 0 ∧
      (r.exemption .separate).allowed r.phaseOut 90035000 = 0 ∧
      (r.exemption .other).nilFrom r.phaseOut = 97875000 ∧ (r.exemption .joint).nilFrom r.phaseOut = 180070000 ∧
      (r.exemption .separate).nilFrom r.phaseOut = 90035000 := by
  decide

/-- "Line 4—Alternative Minimum Taxable Income": on a separate return, "if the
amount on line 4 is $920,350, enter $925,350 instead—the additional $5,000 is
25% of $20,000"; "If line 4 is $1,174,350 or more, include an additional
$68,500." -/
example :
    let r := rates2025 ⟨0, 0, 0, 0, 0, 0⟩
    (r.exemption .separate).separate r.phaseOut 92035000 = 500000 ∧
      (r.exemption .separate).separate r.phaseOut 117435000 = 6850000 ∧
      (r.exemption .separate).separate r.phaseOut 117434900 = 6849975 := by
  decide

/-- Rev. Proc. 2025-32, §4.10, for 2026: at 50%, the exemptions of $140,200,
$90,100 and $70,100, phasing out above $1,000,000, $500,000 and $500,000, are
nil at the "Complete Phaseout Amount", $1,280,400, $680,200 and $640,200. -/
example : (Exemption.mk 14020000 100000000).nilFrom (pct 50) = 128040000 ∧
    (Exemption.mk 9010000 50000000).nilFrom (pct 50) = 68020000 ∧
    (Exemption.mk 7010000 50000000).nilFrom (pct 50) = 64020000 ∧
    (Exemption.mk 14020000 100000000).allowed (pct 50) 128040000 = 0 := by decide

/-- §55(b)(1)(A) for 2026 (Rev. Proc. 2025-32, §4.10): 26% up to $244,500 and
28% above it; on $300,000, $63,570 plus $15,540. -/
example : (minimumRates 24450000).tax 30000000 = 6357000 + 1554000 := by decide

/-- Rev. Proc. 2026-35, §3.11, for 2027: the exemptions of `rates2027`,
$144,700 joint, $93,000 unmarried and $72,350 separate, phasing out at 50%
above $1,031,900, $515,950 and $515,950, are nil at the "Complete Phaseout
Amount", $1,321,300, $701,950 and $660,650; and 28% applies above $252,500
($126,250 separate). -/
example :
    let r := rates2027
    (r.exemption .joint).nilFrom r.phaseOut = 132130000 ∧ (r.exemption .other).nilFrom r.phaseOut = 70195000 ∧
      (r.exemption .separate).nilFrom r.phaseOut = 66065000 ∧
      (r.exemption .joint).allowed r.phaseOut 132130000 = 0 ∧
      r.minimum .joint = minimumRates 25250000 ∧ r.minimum .separate = minimumRates 12625000 := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩ <;> decide

end Merrillfront.Law.US
