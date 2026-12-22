module

public import Merrillfront.Law.US.Rates

/-!
# When the US's tax is paid

The US's schedule of payments for a tax year (`Paying`): four required
installments of estimated tax, and the balance on the return's due date. From
IRC §6654 (Office of the Law Revision Counsel, through Pub. L. 119-154), with
Pub. 505 (2026) and, for the balance, Pub. 54 (12/2025):

* "There shall be 4 required installments for each taxable year"
  (§6654(c)(1)), due April 15, June 15, September 15 and "January 15 of the
  following taxable year" ((c)(2)); each "25 percent of the required annual
  payment" ((d)(1)(A)).
* The required annual payment is the lesser of 90 percent of the year's own
  tax and 100 percent of the tax shown on the return for the preceding year
  ((d)(1)(B)), 110 percent if that return's adjusted gross income exceeds
  $150,000, $75,000 for a married individual filing a separate return
  ((d)(1)(C)). "Tax" is the income tax and the tax of chapter 2A (the NIIT),
  less the credits but for §31's ((f)). The year's own tax is known only once
  the year is over, so the household pays on the year before's
  (`priorYear`, which `Assessment.base` carries), which is never less than
  the lesser of the two.
* "the amount of the credit allowed under section 31 for the taxable year
  shall be deemed a payment of estimated tax", in equal parts on the due
  dates "unless the taxpayer establishes the dates on which all amounts were
  actually withheld, in which case the amounts so withheld shall be deemed
  payments of estimated tax on the dates on which such amounts were actually
  withheld" ((g)(1)). The household reports each date, so tax withheld
  toward the US counts on the day it is withheld (`countsWithheld`); the
  equal parts would read the whole year's withholding at its first
  installment.
* Payments are "credited against unpaid required installments in the order
  in which such installments are required to be paid" ((b)(3)), so each
  installment is the required installments to its day less what was paid on
  account by then (`Paying.owing`), as Pub. 505's Worksheet 2-12 figures the
  "next required payment".
* **The household's reduced installments, its behaviour and not the law.**
  The household pays no more by a due date than its estimate of the year's
  tax so far: the tax on the year's records through the end of the month
  before, withholding counting as paid (`Paying.owing`'s `cap`,
  `Laws.instalments`). Section 6654 has no such election: each required
  installment is a quarter of the lesser of the two parts of (d)(1)(B), and
  the estimate can be under both, since under progressive rates the tax on
  part of a year is less than that part's share of the year's tax. So the
  household pays later than (d) asks, and owes the addition of (a), which is
  not stated.
* The return is due, and its tax paid, on April 15 of the next year (Pub. 54;
  §§6072 and 6151 were not supplied).

**Not stated.** The annualized income installment ((d)(2)); (e)(1)'s $1,000,
below which no addition is imposed, read of the year's own tax, unknown when
the installments fall due; (e)(2), no tax for a preceding year of 12 months,
which a base of nothing already pays; (h), a return filed by January 31; the
addition itself, at §6621's rate (not supplied), so an installment left
unpaid, or reduced to the household's estimate, is made up at the next
without it; and the rules for farmers, nonresident aliens
and estates ((i), (j), (l)).
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **The US's payments for a tax year**: a quarter of the base on April 15,
June 15 and September 15 of the year and January 15 of the next
(§6654(c)(2), (d)(1)(A)), tax withheld counting on the day it is withheld
(§6654(g)(1)), and the balance on April 15 of the next (Pub. 54). -/
def paying : Paying where
  instalments := [(.mk false 4 15, pct 25), (.mk false 6 15, pct 25), (.mk false 9 15, pct 25), (.mk true 1 15, pct 25)]
  due := .mk true 4 15
  countsWithheld := true

/-- The adjusted gross income above which the year before's tax counts at 110
percent (§6654(d)(1)(C)(i), (ii)): $150,000, or $75,000 for a married
individual filing a separate return. -/
def priorThreshold (separate : Bool) : ℕ := if separate then 75_000_00 else 150_000_00

/-- **The year before's part of the required annual payment**
(§6654(d)(1)(B)(ii), (C)): 100 percent of the tax shown on that year's
return, or 110 percent if its adjusted gross income `agi` exceeds the
threshold, rounded down to a cent. -/
def priorYear (tax agi : ℕ) (separate : Bool) : ℕ :=
  if priorThreshold separate < agi then tax * 110 / 100 else tax

/-- **The required annual payment** (§6654(d)(1)(B)): the lesser of 90 percent
of the year's own tax and the year before's part. -/
def requiredAnnual (tax priorTax priorAGI : ℕ) (separate : Bool) : ℕ :=
  min (tax * 90 / 100) (priorYear priorTax priorAGI separate)

/-! ## Examples -/

/-- §6654(c)(2) and Pub. 54: for 2026, the first installment is due on April
15, 2026, and the balance on April 15, 2027. Every installment of 2026 falls
before the balance. Four equal payments of a quarter make the whole of the
base. -/
example : paying.instalments.head?.map (·.1.on 2026) = some (Date.mk 2026 4 15) ∧
    paying.due.on 2026 = Date.mk 2027 4 15 ∧
    paying.instalments.all (fun i => (i.1.on 2026).days < (paying.due.on 2026).days) ∧
    (paying.instalments.map (·.2.millionths)).sum = 1000000 := by
  decide

/-- Pub. 505 (2026), "Required Annual Payment—Line 12c", Example: the 2025
tax was $42,581 and the 2026 tax is expected to be $71,253; the 2025 adjusted
gross income was $180,000, over $150,000. 90% of $71,253 is $64,128 and 110%
of $42,581 is $46,839, to the dollar, and the required annual payment is
$46,839, the smaller. -/
example : 71_253_00 * 90 / 100 = 64_127_70 ∧ priorYear 42_581_00 180_000_00 false = 46_839_10 ∧
    requiredAnnual 71_253_00 42_581_00 180_000_00 false = 46_839_10 := by
  decide

/-- The same 2025 return, filed by a married individual who files separately
for 2026, is over $75,000 too; under $150,000 of adjusted gross income on a
joint return, the year before's tax counts at 100 percent. -/
example : priorYear 42_581_00 100_000_00 true = 46_839_10 ∧ priorYear 42_581_00 100_000_00 false = 42_581_00 := by
  decide

/-- Pub. 505 (2026), "Regular Installment Method", Example: an estimated tax of
$1,800, paid $450 on April 15 and on June 15, is refigured at $4,100 after a
gain in July. The third payment is $2,175, 75% of $4,100 less the $900 paid
(Worksheet 2-12), and the fourth $1,025, if nothing changes again. -/
example : (Paying.owing 2026 4_100_00 (fun _ => 4_100_00)
      (fun d => if d = Date.mk 2026 9 15 then 900_00 else if d = Date.mk 2027 1 15 then 900_00 + 2_175_00 else 0)
      paying.instalments 0).drop 2 = [(Date.mk 2026 9 15, 2_175_00), (Date.mk 2027 1 15, 1_025_00)] := by
  decide

/-- Pub. 505 (2026), "Estimated Tax Payments Not Required": none is due if
"your withholding in each payment period is at least as much as one-fourth
of your required annual payment". Of $46,839.10 required, a quarter is
$11,709.77; with that much more withheld by each due date, nothing is left to
pay, and a cent less by April 15 leaves a cent. -/
example : (Paying.owing 2026 46_839_10 (fun _ => 46_839_10) (fun d => if d = Date.mk 2026 4 15 then 11_709_77 else
      if d = Date.mk 2026 6 15 then 23_419_54 else if d = Date.mk 2026 9 15 then 35_129_31 else 46_839_08)
      paying.instalments 0).map (·.2) = [0, 0, 0, 0] ∧
    (Paying.owing 2026 46_839_10 (fun _ => 46_839_10) (fun d => if d = Date.mk 2026 4 15 then 11_709_76 else
      if d = Date.mk 2026 6 15 then 23_419_54 else if d = Date.mk 2026 9 15 then 35_129_31 else 46_839_08)
      paying.instalments 0).map (·.2) = [1, 0, 0, 0] := by
  decide

/-- **The household's reduced installments**, invented: a base of $4,000,
and the household's estimate of the year's tax by each due date $500,
$1,500, $3,500 and $4,500, nothing withheld. Each installment pays up to the
lesser of the quarters to its day and the estimate, less what was paid: $500,
$1,000, then $1,500, catching up to three quarters, and the last $1,000. -/
example : (Paying.owing 2026 4_000_00
      (fun d => if d = Date.mk 2026 4 15 then 500_00 else if d = Date.mk 2026 6 15 then 1_500_00 else
        if d = Date.mk 2026 9 15 then 3_500_00 else 4_500_00)
      (fun d => if d = Date.mk 2026 4 15 then 0 else if d = Date.mk 2026 6 15 then 500_00 else
        if d = Date.mk 2026 9 15 then 1_500_00 else 3_000_00)
      paying.instalments 0).map (·.2) = [500_00, 1_000_00, 1_500_00, 1_000_00] := by
  decide

end Merrillfront.Law.US
