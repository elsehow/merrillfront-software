module

public import Merrillfront.Law.Facts

/-!
# What a plan's payer must withhold

The least each country requires the payer of a withdrawal from a plan to
withhold toward its tax, from the text of IRC §3405, ITA s. 153(1) and Income
Tax Regulations ss. 100 to 103. What a payer withholds is the household's to
give (`Withdrawal.withheld`, as a pay's is), as it elects; the step refuses a
withdrawal whose withholding is below the minimum (`Simulator/Step/Spec.lean`).

**The US** (§3405). A withdrawal the household orders is a "designated
distribution" from an "employer deferred compensation plan" or an
"individual retirement plan" ((e)(1)(A)(i), (ii)), and not periodic, so a
"nonperiodic distribution" ((e)(3)). Out of a 401(k), a 403(b) or a
governmental §457(b) plan it is an "eligible rollover distribution", and "the
payor of such distribution shall withhold from such distribution an amount
equal to 20 percent of such distribution" ((c)(1)(B)), with no election out
but a direct rollover ((c)(2)). Out of an IRA "the payor of any nonperiodic
distribution ... shall withhold from such distribution an amount equal to 10
percent of such distribution" ((b)(1)). An RRSP is neither plan, so the US
requires nothing withheld from it.

**Canada** (s. 153(1)(j); Regs. 101, 103(4), (6)(c)). The issuer of an RRSP
paying out of it "must deduct or withhold from the payment the amount
determined in accordance with prescribed rules" (s. 153(1)); a payment out of
an RRSP during the annuitant's lifetime, not a periodic annuity payment, is a
"lump sum payment" (Reg. 103(6)(c)), from which the payer "shall deduct or
withhold" 7 per cent up to $5,000, 13 per cent up to $15,000 and 20 per cent
above, in a province other than Quebec; 5, 10 and 15 per cent in Quebec; and
10, 20 and 30 per cent "in Canada beyond the limits of any province or outside
Canada" (Reg. 103(4)). The payee, who reports for work at no establishment of
the issuer, is deemed to report "at the establishment of the employer in the
province where the employee resides" (Reg. 100(4)(b)). Canada requires
nothing withheld here from a US plan.

**Our reading**, where the text supplied stops: an IRA's distribution is not
an "eligible rollover distribution" (§3405(c)(3) refers to §402(f)(2)(A),
which was not supplied), so its 10 percent is (b)'s; and an RRSP is not an
"employer deferred compensation plan" (§3405(e)(5)). What each minimum leaves
open is in `README.md`, "Withholding from plans".
-/

@[expose] public section

namespace Merrillfront.Law

/-- `rate` percent of `amount` cents, rounded down to a cent: what a payer
withholding "an amount equal to" `rate` percent withholds at least. -/
def percentOf (rate amount : ℕ) : ℕ := amount * rate / 100

theorem percentOf_le {rate : ℕ} (amount : ℕ) (le : rate ≤ 100) : percentOf rate amount ≤ amount := by
  unfold percentOf
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 100 amount]; exact Nat.mul_le_mul (Nat.le_refl amount) le)

namespace US

/-- **The least the US requires withheld** from a withdrawal of `amount`
cents the household orders from a plan with this wrapper (§3405): 20 percent
from a 401(k), a 403(b) or a governmental §457(b) plan ((c)(1)(B)); 10
percent from an IRA ((b)(1)); nothing from any other account. A Roth IRA is
not an IRA here: the part of a distribution it is reasonable to believe is not
includible in gross income is no designated distribution ((e)(1)(B)(ii)), and
only an IRA other than a Roth IRA has all of its distributions treated as
includible, so a qualified distribution, which is not includible (§408A(d)(1),
(2)), withholds nothing. What a nonqualified one withholds, (b)(1)'s rate on
the part reasonably believed includible, is not read (`Law/README.md`,
"Withholding from plans"). -/
def minimumWithheld : Wrapper → ℕ → ℕ
  | .elective, amount | .governmental, amount => percentOf 20 amount
  | .ira, amount => percentOf 10 amount
  | .ordinary, _ | .rrsp, _ | .tfsa, _ | .plan529, _ | .hsa, _ | .rothIra _ _ _, _ => 0

end US

namespace Canada

/-- Where the payee of a withdrawal from an RRSP resides, as Reg. 103(4)
reads it through Reg. 100(4)(b): in Quebec, in any other province, or in
Canada beyond the limits of any province or outside Canada. -/
inductive Residence where
  | quebec
  | otherProvince
  | outside
deriving DecidableEq, Repr

/-- The rate Reg. 103(4) sets on a lump sum of `amount` cents, for a payee
residing in `residence`: up to $5,000 ((a)), up to $15,000 ((b)), and above
((c)). -/
def lumpSumRate (residence : Residence) (amount : ℕ) : ℕ :=
  let bracket : ℕ × ℕ × ℕ := match residence with
    | .quebec => (5, 10, 15)
    | .otherProvince => (7, 13, 20)
    | .outside => (10, 20, 30)
  if amount ≤ 5_000_00 then bracket.1 else if amount ≤ 15_000_00 then bracket.2.1 else bracket.2.2

theorem lumpSumRate_le (residence : Residence) (amount : ℕ) : lumpSumRate residence amount ≤ 30 := by
  unfold lumpSumRate
  cases residence <;> simp only <;> split <;> (try split) <;> decide

/-- **The least Canada requires withheld** from a withdrawal of `amount`
cents the household orders from a plan with this wrapper, its payee residing
in `residence`: from an RRSP, a lump sum, Reg. 103(4)'s rate (s. 153(1)(j);
Reg. 103(6)(c)); nothing from any other account. -/
def minimumWithheld (residence : Residence) : Wrapper → ℕ → ℕ
  | .rrsp, amount => percentOf (lumpSumRate residence amount) amount
  | .ordinary, _ | .tfsa, _ | .ira, _ | .plan529, _ | .hsa, _ | .elective, _ | .governmental, _
  | .rothIra _ _ _, _ => 0

end Canada

/-- **What both countries require never exceeds the withdrawal**, so every
withdrawal can be made with what each requires withheld (§3405(e)(8): what
is withheld "shall not exceed" what the distribution pays). -/
theorem minimumWithheld_le (residence : Canada.Residence) (wrapper : Wrapper) (amount : ℕ) :
    US.minimumWithheld wrapper amount + Canada.minimumWithheld residence wrapper amount ≤ amount := by
  cases wrapper <;>
    simp only [US.minimumWithheld, Canada.minimumWithheld, Nat.add_zero, Nat.zero_add, Nat.zero_le]
  · exact percentOf_le amount (Nat.le_trans (Canada.lumpSumRate_le residence amount) (by decide))
  all_goals exact percentOf_le amount (by decide)

/-! ## Examples -/

/-- From an RRSP, for a payee in British Columbia: $350 of $5,000 (7%),
$1,300 of $10,000 (13%) and $4,000 of $20,000 (20%). -/
example : Canada.minimumWithheld .otherProvince .rrsp 5_000_00 = 350_00 ∧
    Canada.minimumWithheld .otherProvince .rrsp 10_000_00 = 1_300_00 ∧
    Canada.minimumWithheld .otherProvince .rrsp 20_000_00 = 4_000_00 := by
  decide

/-- In Quebec, where the province's own tax is withheld beside it, $3,000 of
$20,000 (15%); outside any province, $6,000 (30%). The US requires nothing
from an RRSP. -/
example : Canada.minimumWithheld .quebec .rrsp 20_000_00 = 3_000_00 ∧
    Canada.minimumWithheld .outside .rrsp 20_000_00 = 6_000_00 ∧ US.minimumWithheld .rrsp 20_000_00 = 0 := by
  decide

/-- $10,000 out of a 401(k): $2,000 (20%); out of an IRA, $1,000 (10%);
nothing out of a TFSA. -/
example : US.minimumWithheld .elective 10_000_00 = 2_000_00 ∧ US.minimumWithheld .ira 10_000_00 = 1_000_00 ∧
    US.minimumWithheld .tfsa 10_000_00 = 0 ∧ Canada.minimumWithheld .otherProvince .tfsa 10_000_00 = 0 := by
  decide

/-- Claiming an RRSP's $5,000.01 still takes 7%, as if the first bracket
included it, fails: it is 13%. -/
example : Canada.minimumWithheld .otherProvince .rrsp 5_000_01 ≠ percentOf 7 5_000_01 := by decide

end Merrillfront.Law
