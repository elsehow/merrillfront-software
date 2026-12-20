module

public import Merrillfront.Law.Canada.Death
public import Merrillfront.Law.Canada.Rates
public import Merrillfront.Law.Taxed

/-!
# A Canadian estate's separate return

ITA consolidation of November 13, 2026. Sections 104(1), (2) treat an
estate under the trust rules and deem the trust an individual in respect
of its property, separate from the legal representative's own income
tax. For a Canadian resident estate that retains ordinary investment
interest and securities gains, read its own recognized interest and net
taxable capital gain under ss. 12(1)(c), 3(b) and 38(a), (b).
Use the ordinary graduated federal schedule under s. 117(2) for an
estate that qualifies under s. 248(1), and the highest percentage under
s. 122(1)(a) for an ordinary estate that does not. Section 122(1.1)
excludes the personal credits from a trust's tax.

The estate's legal accounting period is supplied, including a fiscal
period of a graduated rate estate under s. 249(1)(b), (5). The sources
supply recognized Canadian-dollar amounts for ordinary accounts. The
rate decision takes the estate's established status for that period.
The computation gives regular federal tax before credits. It covers
retained income of an ordinary estate without other deductions, a SIFT
tax, qualified disability trust treatment or recapture. Beneficiary
distributions, credits, minimum tax and the provincial return require
their own treatment. If a return is required, s. 150(1)(c) supplies the
statutory filing interval before deadline extensions.

[ITA s. 3](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-3.html).
[ITA s. 12](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-12.html).
[ITA s. 38](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-38.html).
[ITA s. 104](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-104.html).
[ITA s. 117](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-117.html).
[ITA s. 122](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-122.html).
[ITA s. 150](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-150.html).
[ITA s. 248](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-248.html).
[ITA s. 249](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-249.html).
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- First and last included dates of the estate's taxation year. -/
structure EstatePeriod where
  first : Date
  last : Date
  ordered : first ≤ last

namespace EstatePeriod

/-- The s. 150(1)(c) date for a required return on this period. -/
def filingDate (period : EstatePeriod) : Date := period.last.addDays 90

theorem filingDate_days (period : EstatePeriod) : period.filingDate.days = period.last.days + 90 :=
  period.last.days_addDays 90

end EstatePeriod

/-- The established state of the estate for the period under s. 248(1). -/
inductive EstateRate where
  | graduated
  | highest

/-- Own retained Canadian-dollar income. An estate has a distinct identity
from any person, including the deceased and the representative. Only
ordinary accounts and the supplied estate period enter this calculation. -/
def estateIncome {Person Estate Account : Type} [DecidableEq Person] [DecidableEq Estate]
    (estate : Estate) (period : EstatePeriod) (wrapper : Account → Wrapper)
    (payments : List (Payment (Person ⊕ Estate) Account Item))
    (realized : Person ⊕ Estate → List (Realized Account)) : Income :=
  let sold := (realized (.inr estate)).filter fun r =>
    wrapper r.account = .ordinary ∧ period.first ≤ r.date ∧ r.date ≤ period.last
  { interest := (payments.map fun p =>
      if p.person = .inr estate ∧ wrapper p.account = .ordinary ∧ period.first ≤ p.date ∧ p.date ≤ period.last then
        match p.flow with
        | .income (.interest _) _ | .earned (.interest _) => p.amount
        | _ => 0
      else 0).sum
    gains := (sold.map fun r => r.gain.toNat).sum
    losses := (sold.map fun r => (-r.gain).toNat).sum }

/-- An individual's payment and realized record are separate from the
estate's income, even where an account and a day coincide. -/
theorem estateIncome_individual {Person Estate Account : Type} [DecidableEq Person] [DecidableEq Estate]
    (estate : Estate) (period : EstatePeriod) (wrapper : Account → Wrapper)
    (payments : List (Payment (Person ⊕ Estate) Account Item))
    (realized : Person ⊕ Estate → List (Realized Account)) (person : Person)
    (receipt : Payment (Person ⊕ Estate) Account Item) (own : receipt.person = .inl person)
    (newRecord : List (Realized Account)) :
    estateIncome estate period wrapper (payments ++ [receipt]) (Function.update realized (.inl person) newRecord) =
      estateIncome estate period wrapper payments realized := by
  simp [estateIncome, own]

/-- Regular federal tax on the narrow retained income base. Credits specific
to individuals are not part of this calculation. -/
def EstateRate.federalBeforeCredits (regime : EstateRate) (rates : Rates) (income : Income) : ℕ :=
  let taxable := income.interest + income.capital
  match regime with
  | .graduated => rates.federal.schedule.tax taxable
  | .highest => rates.federal.schedule.top.of taxable

namespace EstateExamples

inductive Person where
  | deceased
  | executor
deriving DecidableEq, Repr

/-- The estate has an identity separate from the deceased and the executor. -/
abbrev Owner := Person ⊕ Unit

/-- One recorded share cost the deceased $70,000. It passes to the estate
at $100,000 under s. 70(5). The estate subsequently sells for $120,000. -/
def stockGains : Option (ℤ × ℤ) :=
  let start : Books Unit Owner Unit Unit Wrapper :=
    .opening (fun _ => .ordinary) (fun _ => .inCommon (.sole (.inl .deceased))) (fun _ => 0) (fun _ => pools)
  let inherited := Ownership.sole (Sum.inr () : Owner)
  (start.acquire () () (Date.mk 2020 1 1) 1 0 (fun _ => 70_000_00)).bind fun (b, _) =>
    let rule := atDeath nonCitizenInCanada none
    let (passed, death) := b.pass () 0 (.inl .deceased) inherited (fun _ => rule.valued 1 100_000_00)
    let estateBooks := passed.retitle (fun _ => .inCommon inherited)
    (estateBooks.sell () 0 1 120_000_00 fun _ => 120_000_00).map fun (_, sale) =>
      ((death () (.inl .deceased)).gain, (sale () (.inr ())).gain)

def firstReturn : EstatePeriod := ⟨Date.mk 2026 6 1, Date.mk 2026 12 31, by decide⟩

/-- The executor's own interest is recorded on the same day. The estate's
first return has $30,000 of interest and $10,000 of taxable capital gain
after the estate's sale. Neither the $30,000 deemed gain on the final
individual return nor the executor's interest enters it. -/
example : (stockGains.map fun (atDeath, afterDeath) =>
    let day := Date.mk 2026 11 1
    let receipts : List (Payment Owner Unit Item) :=
      [⟨.inr (), day, (), 30_000_00, .earned (.interest false)⟩,
       ⟨.inl .executor, day, (), 20_000_00, .earned (.interest false)⟩]
    let record : Owner → List (Realized Unit)
      | .inl .deceased => [⟨Date.mk 2026 6 1, (), atDeath⟩]
      | .inl .executor => []
      | .inr () => [⟨day, (), afterDeath⟩]
    let income := estateIncome () firstReturn (fun _ => .ordinary) receipts record
    ((atDeath, afterDeath), (income.interest, income.capital),
      EstateRate.graduated.federalBeforeCredits rates2026 income,
      EstateRate.highest.federalBeforeCredits rates2026 income)) =
    some ((30_000_00, 20_000_00), (30_000_00, 10_000_00), 5_600_00, 13_200_00) := by decide

/-- The resident estate disposed of capital property, so it files under
s. 150(1.1)(b)(ii) and (1)(c). For its December 31 year-end the statutory
90-day date is March 31, 2027. -/
example : firstReturn.filingDate = Date.mk 2027 3 31 := by
  apply Date.days_injective
  rw [EstatePeriod.filingDate_days]
  decide

end EstateExamples

end Merrillfront.Law.Canada
