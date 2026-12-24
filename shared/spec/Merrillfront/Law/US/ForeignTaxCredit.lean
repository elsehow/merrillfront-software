module

public import Merrillfront.Law.ForeignTax
public import Merrillfront.Law.US.Rates

/-!
# The US's foreign tax credit

IRC §901 and §904, for a US citizen's return, encoded from the statute text.
§901(a), (b)(1): a citizen who chooses the credit is credited with the income
taxes paid or accrued during the year to a foreign country, subject to the
limit of §904. §904(a): the credit is at most "the same proportion of the tax
against which such credit is taken which the taxpayer's taxable income from
sources without the United States (but not in excess of the taxpayer's entire
taxable income) bears to his entire taxable income". §904(d)(1): the limit is
applied separately to passive category and to general category income, and
§904(d)(6) applies it separately again to income a treaty re-sources. The
limit is figured per return (Form 1116), on the return's regular tax.

* `Category`, `category`: §904(d)(1)(C), (D) and (d)(2)(A), (B)(i). Passive
  income is income "of a kind which would be foreign personal holding company
  income" (§954(c), not supplied; Treas. Reg. §1.904-4(b)(2)(i)(A)). Pub. 514
  (2025), "Passive Category Income", lists dividends, interest and "net gain
  from the sale of ... property that generates passive income", and "General
  Category Income" wages. So wages are general, and the rest passive.
* `baskets`, `foreignIn`: the separate limitations. In each category, income
  arising in Canada, and apart from it income the treaty re-sources there
  (`Source.resourced`): §904(d)(6)(A) applies §904(a) to it separately, and
  Treas. Reg. §1.904-4(k)(1)(ii) puts all of a category's income re-sourced by
  one treaty in one separate category.
* `taxOn`: the part of a foreign tax that falls on each category's income from
  each source, from Treas. Reg. §1.904-6(a) and §1.861-20.
* `creditOn`, `credit`: the credit for the year: in each basket, the foreign
  taxes on it, up to its limit (`Merrillfront.credit`); `creditOn` is told the
  return's taxable income in each basket and in all, as a whole return
  (`Return.lean`) figures them. A category's taxes include those on
  its income arising in the US (§1.904-6(a)).
* `saleAtHome`: where §865 sources a gain: in the US if the seller is a United
  States resident for the sale.
* `counted`: how much of a capital gain the limit counts (§904(b)(2)(B)), in
  each basket's part of it (Treas. Reg. §1.904(b)-1).
* `Relief`: the household's election to credit the year's foreign income
  taxes or deduct them (§901(a); §164(a)(3); §275(a)(4)).

The tax is what is legally owed: a tax withheld beyond a treaty's rate is not
paid tax (Form 1116 instructions, "Foreign Taxes Not Eligible for a Credit",
item 1).

What is proved, for every tax, every income and every foreign tax paid:

1. **Each basket's credit is at most its limit** (`Merrillfront.credit_le`).

Carryovers (§904(c)) are in `Carryover.lean`. **Open** points are in the Law
README: high-taxed income (§904(d)(2)(F)), and the choice of the treaty's
re-sourcing, which the spec takes as made.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- The separate categories of §904(d)(1) a household's income falls in. The
others (§951A category, foreign branch category) need a business abroad or a
controlled foreign corporation. -/
inductive Category where
  /-- §904(d)(2)(A)(i), (B)(i): passive income. -/
  | passive
  /-- §904(d)(2)(A)(ii): income in no other category. -/
  | general
deriving DecidableEq, Repr

/-- **The category of a kind of income** (§904(d)(2); Treas. Reg.
§1.904-4(b)(2)(i)(A); Pub. 514). Wages are general category income; interest,
dividends and gains on property that yields them are passive. So are
pensions and benefits, as annuities: Pub. 514 (2025), "Passive income
generally includes ... Annuities", and the Form 1116 instructions (2025),
"Passive income generally includes dividends, interest, royalties, rents,
annuities"; a distribution from a retirement plan is included "under section
72" (`US/Retirement.lean`), and a Canadian benefit as an annuity (Pub. 915).
**Open:** no supplied text says whether a pension paid for services is
general category income, as wages are.

**Open:** high-taxed income (§904(d)(2)(F); Treas. Reg. §1.904-4(c)) is not
passive: income on which the foreign tax exceeds the highest rate of §1 times
the income. Which income is grouped with which (§1.904-4(c)(3) to (5)), and so
the foreign tax on each group (Treas. Reg. §1.904-6(d), by `taxOn`'s rule), are
not encoded. -/
def category : Kind → Category
  | .wages => .general
  | .interest | .dividends | .gains | .pensions | .benefits => .passive

/-- The return's taxable income in category `c` arising in `s`. -/
def foreignIn (i : Income) (c : Category) (s : Source) : ℕ :=
  i.sum fun k s' => category k == c && s' == s

/-- Every category's income from every source: where a foreign tax can fall. -/
def groupings : List (Category × Source) :=
  [(.passive, .us), (.passive, .canada), (.passive, .resourced),
    (.general, .us), (.general, .canada), (.general, .resourced)]

/-- **The separate limitations**, from §904(a), (d)(1) and (d)(6): each
category's income from sources outside the US, which arises in Canada, and
apart from it the category's income the treaty re-sources there (Treas. Reg.
§1.904-4(k)(1)(ii), (m)). Income arising in the US is in none: no limit counts
it, though its foreign tax is the category's (`credit`). -/
def baskets : List (Category × Source) :=
  [(.passive, .canada), (.passive, .resourced), (.general, .canada), (.general, .resourced)]

/-! ## The foreign tax on each basket -/

/-- **The part of a foreign tax that falls on a category's income from a
source**, from Treas. Reg. §1.904-6(a) and §1.861-20(c), (d)(1), (e) and (f):
of one levy `tax`, before any credit the foreign country gives against it,
the share that the foreign taxable income in the basket bears of all the
foreign taxable income the levy is imposed on. `base` is that income: each
item at its amount under the foreign country's law ((d)(1)), less the
deductions its law allocates to it ((e)(1)), so for Canada half a gain (s.
38(a)) and income from property less its s. 20(11) and 20(12) deductions; and
each item in the category, and from the source, of the US item from the same
sale or payment, even where the two amounts differ ((d)(1); where Canada's gain
on shares exceeds the US's, the excess goes where the shares' earnings would,
(d)(3)(i)(D): passive either way). A foreign credit allowed only against the
tax on some of the income, such as Canada's for US tax on income arising in
the US, comes off the tax on that income ((f), last sentence): the treaty's
`canada` is this tax before it, and its `credited` the credit
(`Treaty/CanadaUS.lean`). Each levy, and each member's tax, is allocated on
its own ((c)). -/
def taxOn (tax : ℕ) (base : Income) (c : Category) (s : Source) : ℕ :=
  share tax (foreignIn base c s) base.total

/-! ## The credit -/

/-- **The US's credit for the year, from §901(a) and §904(a), (d)**, on a
return whose entire taxable income is `whole` and whose taxable income in each
category from each source is `foreign`: in each basket, the foreign taxes on
it, up to the share of the regular tax `tax` that the basket's income bears of
the whole. A category's taxes include those on its income arising in the US
(Treas. Reg. §1.904-6(a): "including U.S. source income assigned to the
separate category"), so the limit on its income arising in Canada credits them
too; `paid c .us` is what is left of them once the treaty has credited them
(`CanadaUS.leftover`), as Form 1116 reduces its taxes by the treaty's credit
(line 12; Pub. 514, worksheet line 21). -/
def creditOn (tax whole : ℕ) (foreign : Category → Source → ℕ) (paid : Category → Source → ℕ) : ℕ :=
  (baskets.map fun b => Merrillfront.credit tax whole (foreign b.1 b.2)
    (paid b.1 b.2 + if b.2 = .canada then paid b.1 .us else 0)).sum

/-! ## The source of a sale -/

/-- **Whether §865 sources income from a sale of personal property in the
US** (§865(a)): whether the seller is a United States resident for the sale.
An individual is one if they are a US citizen or resident alien (`usPerson`)
without a tax home (§911(d)(3)) in a foreign country, or a nonresident alien
with a tax home in the US ((g)(1)(A)(i)); `homeAbroad` says whether the tax
home is in a foreign country. A citizen or resident alien is not treated as a
nonresident for a sale unless a foreign country actually charges an income tax
of at least 10% of the gain on it ((g)(2)), `paid`. Otherwise the income is
sourced outside the US ((a)(2)).

Shares held as an investment are none of the property (b) to (f) source
otherwise: inventory, depreciable property, an intangible, a sale through an
office abroad, or stock of an affiliate. -/
def saleAtHome (usPerson homeAbroad : Bool) (gain paid : ℕ) : Bool :=
  !homeAbroad || (usPerson && 10 * paid < gain)

/-! ## Capital gains in the limit -/

/-- **How much of a basket's part of the return's capital gain the limit
counts, from §904(b)(2)(B), (b)(3)(E) and Treas. Reg. §1.904(b)-1(c), (e) and
(f).** The return's adjusted net capital gain `gain`, its net capital gain
with its qualified dividends ((e)(1)), is taxed at the rates `rates` stacked
on `below` of other taxable income. A basket's part of it, `part`, falls in
each rate group ratably, in the proportions in which the gain is taxed at each
rate ((f)(4)(ii)), and each rate group counts less its rate differential
portion, (top − rate)/top of it ((c)(1)(i), (f)(3)), `top` being the highest
rate of the return's §1 schedule (§904(b)(3)(E)(i)(I)). In all, the part
times the gain's tax over the gain, divided by the top rate: the income that,
taxed at the top rate, would bear the part's share of the gain's tax. The
return's entire taxable income counts the whole gain so ((c)(2)): `counted top
rates below gain gain`. Rounded down to a cent once.

This holds in a year with a capital gain rate differential ((b)(1), (2)): the
return has taxable income besides the gain, and §1(h) lowers the tax on it.
Otherwise, or if the household elects out where (b)(3) lets it, the gain
counts whole (§904(b)(2)(A)). -/
def counted (top : Rate) (rates : Schedule) (below gain part : ℕ) : ℕ :=
  share (Schedule.owed rates.bands rates.top (below + gain) - Schedule.owed rates.bands rates.top below) part gain /
    top.millionths

/-- Each cent of a raise adds at most `r` millionths of a cent to a schedule
whose rates are all at most `r`. -/
theorem owed_raise_le {r : ℕ} : ∀ (bands : List Band) (top : Rate), (∀ b ∈ bands, b.rate.millionths ≤ r) →
    top.millionths ≤ r → ∀ income raise,
      Schedule.owed bands top (income + raise) ≤ Schedule.owed bands top income + r * raise
  | [], top, _, topLe, income, raise => by
    have := Nat.mul_le_mul_right raise topLe
    simp only [Schedule.owed, Nat.mul_add]
    omega
  | band :: above, top, bandsLe, topLe, income, raise => by
    obtain ⟨inside, here, rest⟩ : ∃ inside,
        min (income + raise) band.width = min income band.width + inside ∧
          income + raise - band.width = (income - band.width) + (raise - inside) ∧
          inside ≤ raise :=
      ⟨min (income + raise) band.width - min income band.width, by omega, by omega, by omega⟩
    have := Nat.mul_le_mul_right inside (bandsLe band (List.mem_cons_self ..))
    have := owed_raise_le above top (fun b mem => bandsLe b (List.mem_cons_of_mem _ mem)) topLe
      (income - band.width) (raise - inside)
    simp only [Schedule.owed, here, rest.1, Nat.mul_add]
    have : r * inside + r * (raise - inside) = r * raise := by rw [← Nat.mul_add]; congr 1; omega
    omega

/-! ## The credit or a deduction -/

/-- **How a return takes the foreign income taxes it paid for a year**: as a
credit (§901(a)) or as a deduction (§164(a)(3)). Not both: no deduction is
allowed for them if the taxpayer chooses to take the credit "to any extent"
(§275(a)(4)), and the choice is for all of them (Pub. 514, "Choice Applies to
All Qualified Foreign Taxes"). The household's election, for each return and
year. -/
inductive Relief where
  | credit
  | deduction
deriving DecidableEq, Repr

/-! ## Examples, from the statute text and official guidance -/

/-- Form 1116 instructions (2025), "Line 4b", Example: $2,000 of investment
interest apportioned by the assets that yield US-source ($40,000) and
foreign-source ($60,000) income: $800 and $1,200. -/
example : share 200000 4000000 10000000 = 80000 ∧ share 200000 6000000 10000000 = 120000 := by decide

/-- Form 1116 instructions (2025), "Line 19": the proportion is "1" if the
foreign-source income is more than the whole, and "0" if the whole is zero. -/
example : share 51800 600000 515000 = 51800 ∧ share 51800 600000 0 = 0 := by decide

/-! ### Allocating a foreign tax: Treas. Reg. §1.861-20(g)

The examples are a corporation's, in "$x"; where they turn on a category or a
kind of income the household has, they are run on it. -/

/-- §1.861-20(g)(4), Example 3: interest the US excludes from gross income is
assigned to the category it would be in if included, passive, and the $10x
of tax on it is all passive. -/
example : category .interest = .passive ∧
    taxOn 1000 ⟨fun | .interest, .canada => 20000 | _, _ => 0⟩ .passive .canada = 1000 := by decide

/-- §1.861-20(g)(7), Example 6: $150x of tax on $400x of interest, passive, and
$200x of royalties, general: "$100x ($150x × $400x/$600x) ... is apportioned to
the passive category and $50x ($150x × $200x/$600x) ... to the general
category". The spec has no royalties; run on wages, which are general too. -/
example :
    let base : Income := ⟨fun | .interest, .canada => 40000 | .wages, .canada => 20000 | _, _ => 0⟩
    taxOn 15000 base .passive .canada = 10000 ∧ taxOn 15000 base .general .canada = 5000 := by decide

/-- §1.861-20(g)(10), Example 9: Country A taxes an $800x gain on shares at $80x,
where the US's gain is $600x; the gain is assigned "based on the
characterization of the gain under Federal income tax law", $350x general (a
corporation's §1248 dividend, with the $200x Country A's gain exceeds the US's,
which goes with the shares' earnings) and $450x passive; "$35x ($80x ×
$350x/$800x)" and "$45x ($80x × $450x/$800x)". A household's gain on
shares is passive all through; the apportionment is `share`. -/
example : share 8000 35000 80000 = 3500 ∧ share 8000 45000 80000 = 4500 := by decide

/-! ### The source of a sale

On invented figures. A US citizen whose tax home is in Canada sells shares at a
$1,000 gain. If Canada charges $100 or more on it, §865 sources the gain outside
the US; if $99.99, in the US ((g)(2)). With a tax home in the US, the gain is
sourced in the US whatever Canada charges; a nonresident alien with a tax home
in Canada sells outside the US whatever it charges. -/

example : saleAtHome true true 100000 10000 = false ∧ saleAtHome true true 100000 9999 = true ∧
    saleAtHome true false 100000 50000 = true ∧ saleAtHome false true 100000 0 = false := by decide

/-! ### Capital gains in the limit

Pub. 514 (2025), "Capital Gains and Losses", "Capital gain rate differential
adjustment for net capital gains", and the Form 1116 instructions (2025),
"Foreign Qualified Dividends and Capital Gains (Losses)", multiply a gain in
the 15%, 20%, 25% and 28% rate groups by 0.4054, 0.5405, 0.6757 and 0.7568,
and leave a gain in the 0% group out. Those are rate/37% to four places: §1's
highest rate, 37% in 2025 and in 2026 (`rates2026`). The spec counts rate/top
of the gain exactly and rounds down once, so where the four-place factor
rounds up, as 0.7568 does, Pub. 514's amount is a cent above the spec's.
Treas. Reg. §1.904(b)-1's examples assume a top rate of 35% and multiply by
four-place factors too. -/

/-- Pub. 514, Example 5: Mary includes "$90.54 of the 15% capital gain ($100 ×
0.4054) + $50", which the spec reproduces, and "$251.36 of the 28% capital
gain ($200 × 0.7568) + $100", where it counts $251.35. Which $50 and $100 she
includes unadjusted comes from the US capital loss adjustment; losses are not
stated, so the split is taken from the example. -/
example :
    let top : Rate := ⟨370000, by decide⟩
    counted top ⟨[], pct 15⟩ 0 10000 10000 + 5000 = 9054 ∧
      counted top ⟨[], pct 28⟩ 0 20000 20000 + 10000 = 25135 := by
  decide

/-- Pub. 514, Example 6: Dennis includes "$92.97 (($180 × 0.4054) + $20)" of
15% gain, which the spec reproduces, and "$104.15 (($120 × 0.7568) + $13.33)"
of 28% gain, where it counts $104.14. The split is taken, as for Mary. -/
example :
    let top : Rate := ⟨370000, by decide⟩
    counted top ⟨[], pct 15⟩ 0 18000 18000 + 2000 = 9297 ∧
      counted top ⟨[], pct 28⟩ 0 12000 12000 + 1333 = 10414 := by
  decide

/-- Treas. Reg. §1.904(b)-1(g), Example 2: BB's passive fraction is
"$542.86/$2222.86": $500 of ordinary income and $100 of 15% gain, over $2,000
of ordinary income, $100 of net capital gain at 28% and $200 at 25%. The spec
counts $542.85 over $2,222.85, where the four-place factors round 15/35 and
25/35 up. Example 3: CC's denominator, $2,500 of ordinary income and $100 at
25%, is "$2571.42", which the spec reproduces. -/
example :
    let top : Rate := ⟨350000, by decide⟩
    50000 + counted top ⟨[], pct 15⟩ 0 10000 10000 = 54285 ∧
      200000 + counted top ⟨[], pct 28⟩ 0 10000 10000 + counted top ⟨[], pct 25⟩ 0 20000 20000 = 222285 ∧
      250000 + counted top ⟨[], pct 25⟩ 0 10000 10000 = 257142 := by
  decide

end Merrillfront.Law.US
