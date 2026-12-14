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

1. **No foreign tax is allocated twice** (`sum_taxOn_le`): a tax's parts on
   every category's income from every source add up to no more than it.
2. **The credit never exceeds the foreign tax paid, never makes the tax
   negative, and never reaches the tax the US-source income bears**
   (`creditOn_le`, `credit_le`): the credit plus the share of the tax that
   US-source income bears is at most the tax. Each basket's credit is at most its limit
   (`Merrillfront.credit_le`), and a basket split in two never credits more
   (`Merrillfront.credit_split_le`).
3. **The limit never counts more of a capital gain than the gain**
   (`counted_le`), when no rate §1(h) puts on it is above §1's highest, **and
   the baskets never count more of the return's gain than the return does**
   (`sum_counted_le`), so the limits' fractions stay within the whole.
4. **Nothing is both credited and deducted** (`Relief.split`).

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

/-- **No foreign tax is allocated twice**: a levy's parts on every category's
income from every source add up to no more than it. -/
theorem sum_taxOn_le (tax : ℕ) (base : Income) : (groupings.map fun g => taxOn tax base g.1 g.2).sum ≤ tax := by
  refine le_trans (sum_share_le tax base.total (fun g : Category × Source => foreignIn base g.1 g.2) groupings ?_)
    (share_le _ _ _)
  simp only [Income.total, Income.sum, foreignIn, groupings, Kind.all, Source.all, category,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp
  omega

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

/-- The credit on a return whose income is `i`, all of it taxable. -/
def credit (tax : ℕ) (i : Income) (paid : Category → Source → ℕ) : ℕ := creditOn tax i.total (foreignIn i) paid

/-- The income in a category arising in the US: in no basket. -/
def home (foreign : Category → Source → ℕ) : ℕ := foreign .passive .us + foreign .general .us

/-- **The credit never exceeds the foreign tax paid, never makes the tax
negative, and never reaches the tax the US-source income bears**, for income
by basket and at home that makes up no more than the whole. -/
theorem creditOn_le (tax whole : ℕ) (foreign paid : Category → Source → ℕ)
    (fits : home foreign + (baskets.map fun b => foreign b.1 b.2).sum ≤ whole) :
    creditOn tax whole foreign paid ≤ (groupings.map fun g => paid g.1 g.2).sum ∧
      creditOn tax whole foreign paid + share tax (home foreign) whole ≤ tax := by
  refine ⟨?_, ?_⟩
  · have := (Merrillfront.credit_le tax whole (foreign .passive .canada) (paid .passive .canada + paid .passive .us)).1
    have := (Merrillfront.credit_le tax whole (foreign .passive .resourced) (paid .passive .resourced)).1
    have := (Merrillfront.credit_le tax whole (foreign .general .canada) (paid .general .canada + paid .general .us)).1
    have := (Merrillfront.credit_le tax whole (foreign .general .resourced) (paid .general .resourced)).1
    simp only [creditOn, baskets, groupings, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    simp
    omega
  · exact sum_credit_le tax whole (home foreign) (fun b : Category × Source => foreign b.1 b.2)
      (fun b => paid b.1 b.2 + if b.2 = .canada then paid b.1 .us else 0) baskets fits

/-- **The credit never exceeds the foreign tax paid, never makes the tax
negative, and never reaches the tax the US-source income bears.** -/
theorem credit_le (tax : ℕ) (i : Income) (paid : Category → Source → ℕ) :
    credit tax i paid ≤ (groupings.map fun g => paid g.1 g.2).sum ∧
      credit tax i paid + share tax (i.sum fun _ s => s == .us) i.total ≤ tax := by
  have fits : home (foreignIn i) + (baskets.map fun b => foreignIn i b.1 b.2).sum ≤ i.total := by
    simp only [home, Income.total, Income.sum, foreignIn, baskets, Kind.all, Source.all, category,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    simp
    omega
  have same : home (foreignIn i) = i.sum fun _ s => s == .us := by
    simp only [home, Income.sum, foreignIn, Kind.all, Source.all, category,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    simp
    omega
  rw [← same]
  exact creditOn_le tax i.total (foreignIn i) paid fits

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

/-- **The limit never counts more of a gain than the gain**, when no rate on
it is above the top rate. -/
theorem counted_le (top : Rate) (rates : Schedule) (below gain part : ℕ)
    (bandsLe : ∀ b ∈ rates.bands, b.rate.millionths ≤ top.millionths)
    (topLe : rates.top.millionths ≤ top.millionths) : counted top rates below gain part ≤ part := by
  have := owed_raise_le rates.bands rates.top bandsLe topLe below gain
  unfold counted share
  rcases Nat.eq_zero_or_pos top.millionths with none | some
  · simp [none]
  rcases Nat.eq_zero_or_pos gain with zero | pos
  · simp [zero]
  calc _ ≤ top.millionths * gain * min part gain / gain / top.millionths :=
        Nat.div_le_div_right (Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega)))
    _ = top.millionths * min part gain / top.millionths := by
        rw [Nat.mul_right_comm, Nat.mul_div_cancel _ pos]
    _ ≤ part := by rw [Nat.mul_div_cancel_left _ some]; exact Nat.min_le_left _ _

/-- So for §1(h)'s rates, whenever §1's highest rate is at least 20%. -/
theorem counted_capitalGain_le (top : Rate) (atLeast : 200000 ≤ top.millionths)
    (zeroTop fifteenWidth below gain part : ℕ) :
    counted top (capitalGainRates zeroTop fifteenWidth) below gain part ≤ part :=
  counted_le top _ below gain part (by simp [capitalGainRates]; omega) atLeast

theorem sum_div_le {ι : Type} (f : ι → ℕ) (c : ℕ) :
    ∀ l : List ι, (l.map fun b => f b / c).sum ≤ (l.map f).sum / c
  | [] => by simp
  | b :: rest => by
    have := sum_div_le f c rest
    have := div_add_div_le (f b) (rest.map f).sum c
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **The baskets never count more of the return's gain than the return
does**: the counts of parts that make up no more than the gain add up to no
more than the count of the whole, so the limits' numerators stay within their
denominator. -/
theorem sum_counted_le {ι : Type} (top : Rate) (rates : Schedule) (below gain : ℕ) (part : ι → ℕ)
    (parts : List ι) (fits : (parts.map part).sum ≤ gain) :
    (parts.map fun b => counted top rates below gain (part b)).sum ≤ counted top rates below gain gain := by
  unfold counted
  generalize Schedule.owed rates.bands rates.top (below + gain) - Schedule.owed rates.bands rates.top below = tax
  have := sum_share_le tax gain part parts fits
  have : share tax (parts.map part).sum gain ≤ share tax gain gain :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  exact le_trans (sum_div_le (fun b => share tax (part b) gain) top.millionths parts)
    (Nat.div_le_div_right (by omega))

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

/-- What a return credits of a credit `c`: all of it if it takes the credit. -/
def Relief.credited : Relief → ℕ → ℕ
  | .credit, c => c
  | .deduction, _ => 0

/-- What a return deducts of the foreign income taxes `paid`: all of them if it
deducts them (§164(a)(3)), and none if it takes the credit (§275(a)(4)). -/
def Relief.deducted : Relief → ℕ → ℕ
  | .credit, _ => 0
  | .deduction, paid => paid

/-- **Nothing is both credited and deducted.** For a credit no more than the
taxes paid, as `credit_le` proves the US's is, a return credits nothing or
deducts nothing, and the two add up to no more than the taxes paid. -/
theorem Relief.split (r : Relief) {c paid : ℕ} (within : c ≤ paid) :
    (r.credited c = 0 ∨ r.deducted paid = 0) ∧ r.credited c + r.deducted paid ≤ paid := by
  cases r <;> simp [Relief.credited, Relief.deducted, within]

/-! ## Examples, from the statute text and official guidance -/

/-- Form 1116 instructions (2025), "Lines 1a and 1b", Example: dividends are
passive category income, and wages general category income, each on its own
Form 1116. -/
example : category .dividends = .passive ∧ category .wages = .general := by decide

/-- Pub. 514 (2025), "Why Choose the Credit?", Example 2. A single taxpayer has
$5,000 of foreign investment income, taxed $1,500 abroad, $56,000 of US wages,
and a $40,000 loss from a US partnership whose gross income is $25,000. Their
taxable income is $5,150 and their tax before the credit $518, from the 2025
tax table, given. "You can take a credit of only $410", and $1,090 of the
foreign tax is unused.

The example does not show how its $410 is figured. Apportioning the other
itemized deductions, $15,850, to the foreign income by gross income ($5,000 of
$86,000; Pub. 514, "Determining Taxable Income From Sources Outside the United
States"), leaves $4,078.49 of foreign-source taxable income, and the credit is
$410.22: $410 to the dollar. -/
example :
    let foreign := 500000 - share 1585000 500000 8600000
    let income : Income := ⟨fun | .interest, .canada => foreign | .wages, .us => 515000 - foreign | _, _ => 0⟩
    let paid : Category → Source → ℕ := fun | .passive, .canada => 150000 | _, _ => 0
    foreign = 407849 ∧ income.total = 515000 ∧ credit 51800 income paid = 41022 ∧
      (credit 51800 income paid + 50) / 100 = 410 ∧ (150000 - credit 51800 income paid + 50) / 100 = 1090 := by
  decide

/-- Without the limit the whole $1,500 would be credited; claiming so fails. -/
example : credit 51800 ⟨fun | .interest, .canada => 407849 | .wages, .us => 107151 | _, _ => 0⟩
    (fun | .passive, .canada => 150000 | _, _ => 0) ≠ 150000 := by decide

/-- Example 2, continued: deducting the $1,500 instead leaves taxable income of
$3,650, $5,150 less the tax (§164(a)(3)), and a tax of $368, from the table,
given. The credit leaves $518 − $410 = $108, "$260 ... less". -/
example : 515000 - Relief.deduction.deducted 150000 = 365000 ∧ 515000 - Relief.credit.deducted 150000 = 515000 ∧
    36800 - (51800 - 41000) = 26000 := by decide

/-- Pub. 514 (2025), "Why Choose the Credit?", Example 1. A joint return with
$20,000 of foreign dividends, taxed $1,900 abroad. Deducting the tax leaves
taxable income of $88,000, taxed $10,086; taking the credit leaves $89,900,
taxed $10,314 (from the table, given), less a credit of $1,900: $8,414, "$1,672
lower". The example does not apportion deductions to the dividends; with all
$20,000 taken as foreign-source taxable income, the limit, $2,294.54, does not
bind. -/
example :
    let income : Income := ⟨fun | .dividends, .canada => 2000000 | .wages, .us => 6990000 | _, _ => 0⟩
    let paid : Category → Source → ℕ := fun | .passive, .canada => 190000 | _, _ => 0
    8990000 - Relief.deduction.deducted 190000 = 8800000 ∧
      Relief.credit.credited (credit 1031400 income paid) = 190000 ∧
      1031400 - Relief.credit.credited (credit 1031400 income paid) = 841400 ∧ 1008600 - 841400 = 167200 := by
  decide

/-- Pub. 514 (2025), "Allocation of Foreign Taxes", Example: $3,200 of foreign
tax on $80,000 of wages and $3,000 of interest, with $4,400 of deductions
related to neither. The deductions are apportioned by gross income, $4,241 to
the wages and $159 to the interest, leaving $75,759 and $2,841 of net income
((e)(2) of §1.861-20 applies the US's rules where the foreign law has none),
and the tax by net income ((f)), $3,084 to the wages (general category) and
$116 to the interest (passive category). To the dollar, as the publication
rounds. -/
example :
    let wages := 8000000 - share 440000 8000000 8300000
    let interest := 300000 - share 440000 300000 8300000
    let base : Income := ⟨fun | .wages, .canada => wages | .interest, .canada => interest | _, _ => 0⟩
    (share 440000 8000000 8300000 + 50) / 100 = 4241 ∧ (share 440000 300000 8300000 + 50) / 100 = 159 ∧
      (wages + 50) / 100 = 75759 ∧ (interest + 50) / 100 = 2841 ∧
      (taxOn 320000 base .general .canada + 50) / 100 = 3084 ∧
      (taxOn 320000 base .passive .canada + 50) / 100 = 116 := by
  decide

/-- Form 1116 instructions (2025), "Line 4b", Example: $2,000 of investment
interest apportioned by the assets that yield US-source ($40,000) and
foreign-source ($60,000) income: $800 and $1,200. -/
example : share 200000 4000000 10000000 = 80000 ∧ share 200000 6000000 10000000 = 120000 := by decide

/-- Form 1116 instructions (2025), "Line 19": the proportion is "1" if the
foreign-source income is more than the whole, and "0" if the whole is zero. -/
example : share 51800 600000 515000 = 51800 ∧ share 51800 600000 0 = 0 := by decide

/-- A separate limitation for re-sourced income (§904(d)(6)), on invented
figures: a tax of $3,000 on $10,000 of income, $4,000 of it Canadian interest
taxed $1,800 by Canada, and $1,000 of US interest re-sourced, taxed $100. The
Canadian interest's limit is $1,200 and the re-sourced interest's $300, so the
credit is $1,300; pooled in one limit of $1,500, the $1,900 would credit
$1,500 (`credit_split_le`). -/
example :
    let income : Income :=
      ⟨fun | .interest, .canada => 400000 | .interest, .resourced => 100000 | .wages, .us => 500000 | _, _ => 0⟩
    let paid : Category → Source → ℕ := fun | .passive, .canada => 180000 | .passive, .resourced => 10000 | _, _ => 0
    credit 300000 income paid = 130000 ∧ Merrillfront.credit 300000 1000000 500000 190000 = 150000 := by
  decide

/-- A category's taxes on its US-source income, on invented figures: the same
return, with $1,000 of its US income dividends, and $90 of Canada's tax on
them left once the treaty has credited them. The Canadian interest is taxed
$900, so its passive limit of $1,200 has room for the $90: the credit is $990,
and $100 on the re-sourced interest. -/
example :
    let income : Income := ⟨fun
      | .interest, .canada => 400000 | .interest, .resourced => 100000
      | .dividends, .us => 100000 | .wages, .us => 400000 | _, _ => 0⟩
    let paid : Category → Source → ℕ :=
      fun | .passive, .canada => 90000 | .passive, .resourced => 10000 | .passive, .us => 9000 | _, _ => 0
    credit 300000 income paid = 109000 := by
  decide

/-! ### Allocating a foreign tax: Treas. Reg. §1.861-20(g)

The examples are a corporation's, in "$x"; where they turn on a category or a
kind of income the household has, they are run on it. -/

/-- §1.861-20(g)(2), Example 1: the item of foreign gross income is assigned
to the category of the US item from the same sale "even though the amount of
gross income recognized for Federal income tax purposes differs": all of the
$80x of tax on Country A's $600x of gain goes to the category of the US's
$800x. Run on a gain, which is passive (the example's is a foreign branch's):
whatever Canada counts of it, half under s. 38(a), all its tax is passive. -/
example : taxOn 8000 ⟨fun | .gains, .canada => 60000 | _, _ => 0⟩ .passive .canada = 8000 := by decide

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

/-- On invented figures: Canada's $2,000 of tax on a member's $10,000 of
Canadian interest and $5,000 of Canadian wages falls $1,333.33 on the
interest, passive, and $666.66 on the wages, general; a cent is lost to
rounding down. -/
example :
    let base : Income := ⟨fun | .interest, .canada => 1000000 | .wages, .canada => 500000 | _, _ => 0⟩
    taxOn 200000 base .passive .canada = 133333 ∧ taxOn 200000 base .general .canada = 66666 := by decide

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

/-- The factors, to four places, are rate/37%, §1's highest rate on every 2026
return, so they hold for 2026. -/
example : ∀ f, let top := (rates2026.ordinary f).top.millionths
    let factor := fun rate : ℕ => (2 * 10000 * rate + top) / (2 * top)
    factor 150000 = 4054 ∧ factor 200000 = 5405 ∧ factor 250000 = 6757 ∧ factor 280000 = 7568 ∧ factor 0 = 0 := by
  intro f; cases f <;> decide

/-- Pub. 514, Example 4: Beth's $200 of gain in the 28% rate group: "$200 ×
0.7568 = $151.36". The spec counts $151.35, $200 × 28/37 = $151.351… rounded
down. A gain taxed at the top rate is counted whole, and one taxed at 0% not
at all. -/
example :
    let top : Rate := ⟨370000, by decide⟩
    counted top ⟨[], pct 28⟩ 0 20000 20000 = 15135 ∧ 20000 * 7568 / 10000 = 15136 ∧
      counted top ⟨[], top⟩ 0 20000 20000 = 20000 ∧ counted top ⟨[], pct 0⟩ 0 20000 20000 = 0 := by
  decide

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

/-- Treas. Reg. §1.904(b)-1(g), Example 1. AA's passive category has $300 of
foreign capital gain net income in the 15% rate group, after its own losses;
the return's net capital gain is $200 in the 15% group and $800 in the 28%,
and its ordinary income $500. At a top rate of 35%, the limit's fraction is
"$128.58/$1225.72": $300 × 15/35 over $500 + $200 × 15/35 + $800 × 28/35. The
regulation multiplies by 0.4286, which rounds 15/35 up; the spec counts
$128.57 over $1,225.71. Losses are not stated, so the netted amounts are taken
from the example, and each rate group is run on its own rate. -/
example :
    let top : Rate := ⟨350000, by decide⟩
    counted top ⟨[], pct 15⟩ 0 30000 30000 = 12857 ∧
      50000 + counted top ⟨[], pct 15⟩ 0 20000 20000 + counted top ⟨[], pct 28⟩ 0 80000 80000 = 122571 ∧
      30000 * 4286 / 10000 = 12858 ∧ 50000 + 20000 * 4286 / 10000 + 64000 = 122572 := by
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

/-- **Each basket's part of the gain falls in the rate groups ratably**
(§1.904(b)-1(f)(4)(ii)), on invented figures: a 2026 joint return with $80,000
of other taxable income and $40,000 of adjusted net capital gain, $18,900 of
it at 0% and $21,100 at 15%, $3,165. Of the gain, $10,000 arises in Canada,
$10,000 is re-sourced and $20,000 arises in the US: each is counted at the
whole gain's average rate, 7.9125%, over 37%, so $2,138.51, $2,138.51 and
$4,277.02 (the last in no limit's numerator). The whole counts $8,554.05 in
the return's income, a cent more than its parts after rounding. -/
example :
    let rates := rates2026.capitalGains .joint
    let top := (rates2026.ordinary .joint).top
    Schedule.owed rates.bands rates.top (8000000 + 4000000) - Schedule.owed rates.bands rates.top 8000000 =
        150000 * 2110000 ∧
      counted top rates 8000000 4000000 1000000 = 213851 ∧ counted top rates 8000000 4000000 2000000 = 427702 ∧
      counted top rates 8000000 4000000 4000000 = 855405 := by
  decide

/-- §1(h)(1)(B) and (C) with §1(j)(5)(B)'s amounts for a joint return, as
§1(j)(3)(A) applies them in 2018: $77,200 and $479,000. On invented figures, a
joint return with $70,000 of other taxable income and $20,000 of adjusted net
capital gain: $7,200 of the gain is taxed at 0% and $12,800 at 15%, $1,920. At
a top rate of 37% the limit counts $5,189.18 of the gain. -/
example :
    let rates := capitalGainRates 7720000 (47900000 - 7720000)
    Schedule.owed rates.bands rates.top (7000000 + 2000000) - Schedule.owed rates.bands rates.top 7000000 =
        150000 * 1280000 ∧
      counted ⟨370000, by decide⟩ rates 7000000 2000000 2000000 = 518918 := by
  decide

end Merrillfront.Law.US
