module

public import Merrillfront.Law.Canada.Death
public import Merrillfront.Law.Canada.Rates

/-!
# Leaving Canada

ITA s. 128.1(4)(b) and (c), the deemed disposition when an individual ceases
to be resident in Canada, and s. 220(4.5) to (4.52), the election to post
security for the tax on it instead of paying, encoded from the statute text,
with the CRA's pages "Dispositions of property for emigrants of Canada"
(modified 2026-01-20) and "Leaving Canada (emigrants)" (modified 2026-09-17).

**The deemed disposition.** s. 128.1(4)(b): the taxpayer "is deemed to have
disposed ... of each property owned by the taxpayer" for "proceeds equal to its
fair market value", other than, for an individual, (i) real property in
Canada, (ii) a business's property in Canada, (iii) "an excluded right or
interest", (iv) for one resident in Canada no more than 60 months of the 120
before, the property they owned when they last became resident or inherited
since, and (v) property elected on a return. (c): it is reacquired "at a cost
equal to the proceeds". So on the books it is what a death does when it
deems a share sold (s. 70(5)): each of the person's shares in an account
Canada does not shelter given its value, the gain realized (`departure`).
The excluded rights of s. 128.1(10) include rights under an RRSP ((a)(i)), a
RRIF ((a)(ii)), a TFSA ((a)(iii.2)) and a foreign retirement arrangement
((a)(x)), such as a US IRA: exactly the accounts Canada shelters
(`Canada.shelters`), so the shares in them are not deemed sold. A 529 plan
and an HSA are not among them, and Canada does not shelter them: their
shares are. Whether a Roth IRA is an excluded right, a pension fund or plan
((a)(viii)) or a foreign retirement arrangement ((a)(x)), the supplied texts do
not settle: it is read as any account is, its shares deemed sold exactly when
Canada does not shelter it, which is a gap (`Law/README.md`). The household holds
no real property or business; (iv) and (v) are not stated.

**The election.** s. 220(4.5)(a): the Minister accepts security, instead of
payment, for "A − B − [((A − B)/A) × C]", where A is the year's tax and B the
tax if no property had been deemed disposed of, and C what is deemed paid on
account of the year's tax; (4.51) deems security accepted for the tax a trust
would pay on $50,000 of taxable income, which the CRA's page states as
"$16,500" of federal tax; (4.52) caps it at A − B. The election defers the
tax; it does not change it.

**The year of departure** is a part-year return (s. 114): taxable income is
the income "if the individual had no income or losses, for the part of the
year throughout which the individual was non-resident", other than what s.
115(1)(a) to (c) would tax a non-resident on, less the deductions that relate
to it. So the return reads the income while resident, the deemed gains with
it (s. 128.1(4)(b): "immediately before" ceasing to be resident), and the
day of departure (`Return.departed`), which limits the basic personal
amount, the age amount and BC's tax reduction to the days resident (s.
118.91(b)(ii); BC ITA s. 4.76; `Return.applicable`). Of the rest of the year,
s. 115(1)(a) to (c) reach incomes from employment performed in Canada, or
performed while resident ((a)(i)), from a business carried on in Canada
((a)(ii)), and gains on taxable Canadian property other than treaty-protected
property ((b)). The household has no business or real property in Canada,
and once resident in the US a gain on its other property is taxable only
there (treaty Art. XIII(4)): so the rest of the year adds only pay for work
done in Canada or while resident. Pensions, benefits, withdrawals, interest
and dividends paid after the departure are none of these (Part XIII's
withholding, not stated, takes them).

What is proved:

1. **A departure is never refused** (`departure_setsCost`): it gives no
   member more shares than they hold under a key.
2. **A departure only deems shares sold** (`departure_deemSale`), and a deemed
   sale realizes exactly the shares' value less their cost (`deemSale_gain`):
   no step-up, no carryover.
3. **The security never exceeds the tax the departure adds**
   (`security_le`), nor the deemed security the security.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

variable {year : TaxYear} {Rates Jurisdiction Person Account Security : Type} [DecidableEq Person]
  [DecidableEq Account] [DecidableEq Security] [Fintype Account] [FinEnum Person] [FinEnum Account]

/-- **s. 128.1(4)(b), (c) as a treatment's rule**: each of the person's own
shares (`counts`) deemed sold at its value and reacquired at it, in every
account the treatment does not shelter. -/
def departing (t : TaxTreatment year Person Wrapper Status Rates) : TaxTreatment year Person Wrapper Status Rates :=
  { t with counts := counts, atDeath := fun _ _ => .deemSale }

/-- **What `member`'s departure does on the books** in country `j`, whose
treatment is `t`: the departing rule at their shares, at `price` a share, the value counted in `j`'s currency by `count`.
Nothing passes: each account stays with its owners, here named as the member
alone, which the departing rule does not read. -/
def departure (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (member : Person) (price : Security → ℕ) (count : ℕ → ℕ) :
    List (Books.Op Jurisdiction Person Account Security × Account) :=
  (departing t).atDeathOn b j facts member (fun _ => Ownership.sole member) price count (FinEnum.toList Person)

/-- **A departure is never refused.** -/
theorem departure_setsCost (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (member : Person) (price : Security → ℕ) (count : ℕ → ℕ) :
    ∀ x ∈ departure t b j facts member price count, x.1.SetsCost fun j member => (b.records j member).sharesAt :=
  (departing t).atDeathOn_setsCost b j facts member _ price count _

omit [DecidableEq Person] [DecidableEq Security] [FinEnum Person] in
theorem slotsSum_nil (first : ℕ) (slots : List (Option (Block Person Security))) :
    Holdings.slotsSum (fun _ _ => 0) first slots = 0 := by
  induction slots generalizing first with
  | nil => rfl
  | cons slot rest ih => cases slot <;> simp [Holdings.slotsSum, ih]

/-- **A departure only deems shares sold.** -/
theorem departure_deemSale (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (member : Person) (price : Security → ℕ) (count : ℕ → ℕ) :
    ∀ x ∈ departure t b j facts member price count, ∃ m key shares value, x.1 = .deemSale j m key shares value := by
  intro x mem
  simp only [departure, TaxTreatment.atDeathOn, List.mem_flatMap, List.mem_filterMap, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at mem
  obtain ⟨m, -, key, -, rule, inRules, account, found, op, is_op, rfl⟩ := mem
  cases rule with
  | deemSale => exact ⟨m, key, _, _, by simpa [Passing.op] using is_op.symm⟩
  | carryOver => simp at inRules
  | stepUp =>
    have nothing : ∀ (w : Security → ℕ) (a : Account),
        (departing t).reached b j facts member (fun _ => Ownership.sole member) .stepUp m key w a = fun _ _ => 0 := by
      intro w a; funext s block
      simp [TaxTreatment.reached, TaxTreatment.passing, departing]
    have := List.find?_some found
    rw [nothing] at this
    simp [slotsSum_nil] at this

omit [FinEnum Person] [FinEnum Account] in
/-- **A deemed sale realizes exactly the shares' value less their cost**, and
leaves the value as their cost (`Books.rebase`). -/
theorem deemSale_gain [DecidableEq Jurisdiction] (b : Books Jurisdiction Person Account Security Wrapper) (j : Jurisdiction) (m : Person)
    (key : Key Account Security) (shares value : ℕ) (after : Books Jurisdiction Person Account Security Wrapper)
    (cost : ℕ) (rebased : b.rebase j m key shares value = some (after, cost)) :
    b.step (.deemSale j m key shares value) = some (after, Books.only j m { gain := (value : ℤ) - cost }) := by
  simp only [Books.step, rebased, Option.map_some]

/-! ## The election to post security -/

/-- **s. 220(4.5)(a)(i)**: the tax for which security is accepted:
A − B − ((A − B)/A) × C, rounded down to a cent on the fraction, where A is
the year's tax, B the tax without the deemed dispositions, and C what is
deemed paid on account of the year's tax. -/
def security (withDeparture without paid : ℕ) : ℕ :=
  withDeparture - without - (withDeparture - without) * paid / withDeparture

/-- **s. 220(4.51)**: the security deemed accepted: the lesser of the tax a
trust would pay on $50,000 of taxable income, given (the CRA's page:
$16,500), and the security. -/
def deemedSecurity (trustTax withDeparture without paid : ℕ) : ℕ := min trustTax (security withDeparture without paid)

/-- **The security never exceeds the tax the departure adds** (s. 220(4.52)),
nor the deemed security the security. -/
theorem security_le (trustTax withDeparture without paid : ℕ) :
    security withDeparture without paid ≤ withDeparture - without ∧
      deemedSecurity trustTax withDeparture without paid ≤ security withDeparture without paid :=
  ⟨Nat.sub_le _ _, Nat.min_le_right _ _⟩

/-! ## Examples -/

/-- s. 128.1(10), "excluded right or interest", (a)(i), (ii), (iii.2), (viii)
and (x): an RRSP, a TFSA, a US IRA, and a 401(k), 403(b) or governmental
§457(b) plan, each "a superannuation or pension fund or plan", are excluded,
and Canada shelters exactly them; a 529 plan and an HSA are not, and their
shares are deemed sold. A Roth IRA is not settled here. -/
example : ∀ w : Wrapper, (∀ d c q, w ≠ .rothIra d c q) → (shelters w = true ↔
    w = .rrsp ∨ w = .tfsa ∨ w = .ira ∨ w = .elective ∨ w = .governmental) := by
  intro w notRoth; cases w <;> first | decide | exact absurd rfl (notRoth _ _ _)

/-- The CRA's page, "Deferring the tax owing": security is needed only where
the federal tax on the deemed disposition is "more than $16,500". On invented
figures: a departure that adds $12,000 of tax is covered by the deemed
security, $12,000; one that adds $40,000, with nothing paid on account, needs
security for $40,000, $16,500 of it deemed; with $10,000 of the year's $80,000
paid on account, half of the tax being the departure's, $35,000. -/
example : deemedSecurity 1650000 5000000 3800000 0 = 1200000 ∧ security 8000000 4000000 0 = 4000000 ∧
    deemedSecurity 1650000 8000000 4000000 0 = 1650000 ∧ security 8000000 4000000 1000000 = 3500000 := by
  decide

/-- **s. 114, the year of departure**, on an invented return: leaving on July 1,
2026, after the 181 of the year's 365 days before it, with $40,000 of wages
earned while resident and a $100,000 gain deemed realized on leaving. The
federal basic personal amount applicable is $8,158.38 of $16,452, and the
federal credit amounts $12,118.13 instead of $20,411.75; the year's Canadian
tax is $18,214.21, against $16,680.01 had the person been resident all year
on the same income. -/
example :
    let leaving : Return :=
      { income := { employment := 4000000, gains := 10000000 }, departed := some ⟨2026, 7, 1, by decide, by decide⟩ }
    let staying : Return := { leaving with departed := none }
    leaving.applicable 1645200 = 815838 ∧ leaving.amounts rates2026 rates2026.federal = 1211813 ∧
      staying.amounts rates2026 rates2026.federal = 2041175 ∧ leaving.tax rates2026 = 1821421 ∧
      staying.tax rates2026 = 1668001 := by
  decide

/-- The $16,500 is the trust's 33% on $50,000 (s. 122(1), not supplied): the
federal schedule's top rate for 2026. -/
example : (Schedule.mk [] (pct 3300)).tax 5000000 = 1650000 := by decide

end Merrillfront.Law.Canada
