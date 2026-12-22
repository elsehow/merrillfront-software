module

public import Merrillfront.Simulator.Life.Spec
public import Merrillfront.Simulator.Run.Spec
public import Merrillfront.Simulator.Funding.Proportional
public import Merrillfront.Law.ForeignTax
public import Merrillfront.Core.Money.Spec

/-!
# The step: a month of the household

The trusted step of a run (`Run/Spec.lean`). Given a month, the law of its tax
year, the household at its start, its actions and what comes from outside, it
gives the household at the month's end and what it reports. A policy, and any
optimizer that searches for one, stays outside what is proved: it reads only
what has happened so far (`SoFar`), and chooses the actions.

* `Outside`: what comes from outside in a month: the quote of each security on
  each day, the life events: who is born, dies or marries when
  (`LifeEvent`), the enactments announced: a country's law for a tax year
  (`Enactment`), in force from the next month (`Outside.enact`), and what is
  paid from outside, with what its payer withholds toward each country's
  tax (`Pay`).
* `Action`: what the household chooses at the start of a month: a basket
  traded on one day, sales by slot (`Sell`) and then purchases by security
  (`Buy`), each at that day's quote; its contributions to its plans
  (`Contribution`) and withdrawals from them, with what is withheld from each
  toward each country's tax (`Withdrawal`); and its flexible spending, paid
  with the month's essentials, which its plan sets (`Plan.essentials`), from a
  funding order.
* `Reported`: what the step reports: for each country and member, what the
  month did to their record (`Change`) and each gain realized, where and when;
  each kind of spending, paid and left unpaid (`Spent`); whether the
  basket was refused; each payment, each tax payment and each amount
  withheld at source (`Withheld`).
* `step`: within the month, the year before's assessment first, if every loss
  of it is decided by the month's start, on the household as the month
  begins; then the basket, through the books and the
  register beside them (`Household.trade`); then the contributions and the
  withdrawals, net of what is withheld (`Household.contribute`,
  `Household.withdraw`); then the income dated on or before the spending's
  day, net of what is deferred and withheld (`Household.receive`); then the
  tax carried unpaid from the months before and the tax due by that day, each
  country's instalments and each balance (`Household.payTaxes`); then the
  spending (`Household.spend`); then the rest of the income; then the rest of
  the month's tax; then each life event, in date order (`Household.liveAll`);
  then the settling of the matches whose period has closed, on the first day
  of the next month (`Household.settle`). What a payment leaves unpaid is
  carried, and demanded again first the next month.

The step is never refused. A basket dated outside its month, or one the books
refuse, is refused as a whole: it changes nothing, and the report says so.
So are the contributions and withdrawals of an action dated outside its
month, and a withdrawal from an account that is neither a plan nor a payout
withholding nothing (`Plans.payout`); a plan a funding order names is skipped
(`Plans`, `step_plans`).
Spending the accounts cannot pay is left unpaid and reported, essentials
paid first. A life event and a settling are never refused.

Whose acquisitions count against whose losses is read from the facts as they
stand when a loss is matched: a taxpayer's own, and their spouse's
(`Household.matching`). Which securities are identical, and which wrappers
are plans, are given once for the run.

What is proved, for every month, law, household, actions and outside events:

1. **The books move by one history, as reported** (`step_books`): it
   counts in each country what its purchases and sales are beyond the cash
   they moved (`Reported.translated`), deposits the income reported and each withdrawal from a
   plan less what was withheld from it (`Pay.gross`, `Withdrawal.gross`),
   withdraws the spending, basket fee and tax paid, but for what was withheld, which
   left with its payer, and reports what the step reports, member by
   member; each member's record
   grows by exactly the gains reported. So each country's books balance
   (`step_balances`), month by month and over a run (`Run.balances`), and
   what each country taxes of each member for a year is read from what each
   month reported (`Run.recorded`, `Run.taxed`).
2. **Every refused action is reported, and changes nothing** (`step_refused`,
   `step_refused_unchanged`).
3. **The household changes only as its parts change it** (`step_household`):
   facts change only by life events, no heirs and no account's wrapper
   change, and a month with no death leaves every account's holding as it
   was.
4. **What is due is paid or reported unpaid, essentials first**
   (`step_paid`): of each kind of spending, what was paid and what was left
   unpaid add up to what was due, the essentials the plan sets and the
   flexible spending the action sets out; and nothing flexible is paid while
   an essential is unpaid. So no policy can change the essentials due
   (`Run.essentials`).
5. **Each tax payment is paid or reported unpaid, as the law schedules it**
   (`step_tax`), and **a year's withholding, instalments and balance make its
   tax, less what it refunds** (`step_balance`).

The step takes the law of its month's tax year by its type, and a basket's day
lies in its month, so each trade, and each loss a sale records, is under the
law of its own tax year (`Date.taxYear_toMonth`).
-/

@[expose] public section

namespace Merrillfront

structure CashMove (Account : Type) where
  source : Account
  target : Account
  amount : ℕ

structure Permissions (Account Security : Type) where
  sell : Account → ℕ → Bool := fun _ _ => true
  buy : Account → Security → Bool := fun _ _ => true
  transfer : Account → Account → Bool := fun _ _ => false
  /-- Outside evidence of a qualifying direct plan-to-plan cash transfer.
  Both systems must treat this route as neutral for this month. -/
  rollover : Account → Account → Bool := fun _ _ => false


/-! ## What comes from outside, what the household does, what the step reports -/

/-- A change of law a month announces: country `jurisdiction`'s treatment for
tax year `year`, rates and all. -/
structure Enactment (Jurisdiction Person Wrapper Status : Type) (Rates : Jurisdiction → Type) where
  jurisdiction : Jurisdiction
  year : TaxYear
  treatment : TaxTreatment year Person Wrapper Status (Rates jurisdiction)

/-- Income paid to `person` from outside the household on `date`, such as
wages, a pension or a benefit: `amount` cents, gross, and what it is. Of it,
what the person defers before tax into a plan of the employer that pays it,
if anything (`deferral`), is deposited in the plan; what the payer withholds
toward each country's tax (`withheld`) is paid to that country, on account
of the person's tax for the year; and the rest is deposited in `account`.
Together they are never more than it pays (`within`). What is withheld is
given, as the amount is: payers figure it by their tables and the payee's
elections, which the spec does not encode. -/
structure Pay (Jurisdiction Person Account Item : Type) where
  person : Person
  date : Date
  account : Account
  amount : ℕ
  item : Item
  deferral : Option (Deferral Account) := none
  withheld : List (Jurisdiction × ℕ) := []
  within : deferral.elim 0 (·.amount) + (withheld.map (·.2)).sum ≤ amount := by decide

namespace Pay

variable {Jurisdiction Person Account Security Item : Type} (p : Pay Jurisdiction Person Account Item)

/-- What a pay is reported as: a payment to its person of its whole amount,
with its deferral. -/
def payment : Payment Person Account Item := ⟨p.person, p.date, p.account, p.amount, .income p.item p.deferral⟩

/-- What a pay withholds: each amount, toward its country, from its person on
its day. -/
def withholdings : List (Withheld Jurisdiction Person) := p.withheld.map fun w => ⟨p.person, w.1, p.date, w.2⟩

/-- What a pay deposits: the amount but for what is deferred and what is
withheld, in its account, and what is deferred, in the plan. -/
def deposits : List (Books.Op Jurisdiction Person Account Security) :=
  .deposit p.account (p.amount - p.deferral.elim 0 (·.amount) - (p.withheld.map (·.2)).sum) ::
    p.deferral.toList.map fun d => .deposit d.plan d.amount

/-- **A pay's gross is what it deposits and what is withheld from it**: what
is deferred, in the plan, and the rest but what is withheld, in its account,
both deposits; and the amounts withheld, each toward its country. -/
theorem gross :
    ((p.deposits (Security := Security)).map Books.Op.deposited).sum + (p.withholdings.map (·.amount)).sum = p.amount ∧
      ∀ op ∈ p.deposits (Security := Security), ∃ account amount, op = .deposit account amount := by
  have within := p.within
  refine ⟨?_, fun op mem => ?_⟩
  · cases deferral : p.deferral <;>
      simp [Pay.deposits, Pay.withholdings, deferral, Books.Op.deposited, Function.comp_def] at within ⊢ <;> omega
  · simp only [Pay.deposits, List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | ⟨_, -, rfl⟩ <;> exact ⟨_, _, rfl⟩

end Pay

/-- What `security` pays on `date`: `perShare` cents on each share then held,
kept in the account that holds the share, and what it is, such as interest or
a dividend. -/
structure Payout (Security Item : Type) where
  date : Date
  security : Security
  perShare : ℕ
  item : Item

/-- What comes from outside in one month: the quote of each security on each
day, in cents a share, which every trade and every value at a death read, so
a policy cannot invent a price; the life events, in date order; the
enactments announced, in the order announced; the income paid to each person
from outside, such as wages and benefits, with what is withheld from it; and
what each security pays on the shares held, such as interest and dividends.
What each payment is (`Item`) is given with it, as a quote is. -/
structure Outside (Jurisdiction Person Account Security Wrapper Status : Type) (Rates : Jurisdiction → Type)
    (Item : Type) where
  quote : Date → Security → ℕ
  /-- How many cents of country `j`'s currency a cent of the household's cash
  fetches on each day: what `j` counts a purchase's cost and a sale's
  proceeds in. Nothing converts the cash itself, so a country's tax on the
  currency gain of cash held is outside the step. -/
  exchange : Date → (j : Jurisdiction) → Quote (Currency := Option Jurisdiction) none (some j) :=
    fun _ _ => ⟨1, 1, by decide, by decide⟩
  events : List (LifeEvent Person Status)
  permissions : Permissions Account Security := {}
  enactments : List (Enactment Jurisdiction Person Wrapper Status Rates) := []
  pays : List (Pay Jurisdiction Person Account Item) := []
  payouts : List (Payout Security Item) := []

/-- What `cents` of cash are in the currency of the rate `r`, to the nearest cent,
half to the even one (`nearest`, the one rounding of the specification). -/
def Quote.count {Currency : Type} {c d : Currency} (r : Quote c d) (cents : ℕ) : ℕ :=
  nearest (cents * r.num) r.den

/-- What each country counts of `cents` of cash on `day`, at its rate. -/
def Outside.counted {Jurisdiction Person Account Security Wrapper Status : Type} {Rates : Jurisdiction → Type}
    {Item : Type} (o : Outside Jurisdiction Person Account Security Wrapper Status Rates Item)
    (day : Date) (j : Jurisdiction) (cents : ℕ) : ℕ :=
  (o.exchange day j).count cents

/-- The law with `e` in force: `e`'s treatment for its country and tax year,
and every other as it was. -/
def Enactment.amend {Jurisdiction Person Wrapper Status : Type} {Rates : Jurisdiction → Type} [DecidableEq Jurisdiction]
    (e : Enactment Jurisdiction Person Wrapper Status Rates)
    (law : (year : TaxYear) → Laws Jurisdiction Person Wrapper Status Rates year) :
    (year : TaxYear) → Laws Jurisdiction Person Wrapper Status Rates year := fun year j =>
  if same : e.jurisdiction = j ∧ e.year = year then by obtain ⟨rfl, rfl⟩ := same; exact e.treatment
  else law year j

namespace Enactment

variable {Jurisdiction Person Wrapper Status : Type} {Rates : Jurisdiction → Type} [DecidableEq Jurisdiction]
  (e : Enactment Jurisdiction Person Wrapper Status Rates)
  (law : (year : TaxYear) → Laws Jurisdiction Person Wrapper Status Rates year)

/-- **An enactment is the law for its country and year**, once in force. -/
theorem amend_self : e.amend law e.year e.jurisdiction = e.treatment := by
  simp [amend]

/-- **And changes no other.** The law of every other country and year is as it
was, so where nothing is enacted for a year the opening's law stands. -/
theorem amend_other (year : TaxYear) (j : Jurisdiction) (other : ¬ (e.jurisdiction = j ∧ e.year = year)) :
    e.amend law year j = law year j := by
  simp [amend, other]

end Enactment

/-- **The law in force after a month**: the law at its start, amended by each
enactment it announced, in turn, so of two for one country and year the later
stands. It is in force from the next month: the law a month runs under was
announced before it began (`Run.soFar_law`). -/
def Outside.enact {Jurisdiction Person Account Security Wrapper Status Item : Type} {Rates : Jurisdiction → Type}
    [DecidableEq Jurisdiction] : Enact (Laws Jurisdiction Person Wrapper Status Rates)
      (Outside Jurisdiction Person Account Security Wrapper Status Rates Item) :=
  fun o law => o.enactments.foldl (fun law e => e.amend law) law

/-- A sale a household orders: `shares` out of the block in slot `slot` of
`account`. -/
structure Sell (Account : Type) where
  account : Account
  slot : ℕ
  shares : ℕ

/-- A purchase a household orders: `shares` of `security`, in a new block of
`account`, and the `charge` on it, part of what it costs: what its fill costs
against the price, the broker's commission and the spread. -/
structure Buy (Account Security : Type) where
  account : Account
  security : Security
  shares : ℕ
  charge : ℕ := 0

/-- A contribution a household orders: `amount` cents out of `source` into
`plan`, by the plan's owners: a premium to an RRSP, a contribution to an
IRA. -/
structure Contribution (Account : Type) where
  source : Account
  plan : Account
  amount : ℕ

/-- A withdrawal a household orders from one of its own plans, an RRSP, an
IRA, a 401(k) or a governmental §457(b) plan: `amount` cents, gross, out of
`plan`, to its owners. Of it the payer withholds what `withheld` says toward
each country's tax, paid to that country on account of the owners' tax for
the year, and deposits the rest in `account`. Together they are never more
than the gross (`within`). What is withheld is the household's to give, as a
pay's is (`Pay.withheld`): what it elects on Form W-4R, or asks an RRSP's
issuer to withhold, figured outside the spec. A withdrawal may also be a
payout from a shelter that is not a plan, a TFSA say (`Plans.payout`): its
owners take their own cash out, nothing withheld, and put it in `account`,
whoever holds that. -/
structure Withdrawal (Jurisdiction Account : Type) where
  plan : Account
  account : Account
  amount : ℕ
  withheld : List (Jurisdiction × ℕ) := []
  within : (withheld.map (·.2)).sum ≤ amount := by decide

namespace Withdrawal

variable {Jurisdiction Person Account : Type} (w : Withdrawal Jurisdiction Account)

/-- What a withdrawal deposits: its gross but for what is withheld. -/
def net : ℕ := w.amount - (w.withheld.map (·.2)).sum

/-- What a withdrawal withholds, on `date`: each amount, toward its country,
from the plan's owners `owners`, each their part (`Ownership.divide`). -/
def withholdings (owners : Ownership Person) (date : Date) : List (Withheld Jurisdiction Person) :=
  w.withheld.flatMap fun x => (owners.divide x.2).map fun o => ⟨o.1, x.1, date, o.2⟩

/-- **A withdrawal's gross is what it deposits and what is withheld from
it**, each amount toward its country. -/
theorem gross (owners : Ownership Person) (date : Date) :
    w.net + ((w.withholdings owners date).map (·.amount)).sum = w.amount := by
  have each : ((w.withholdings owners date).map (·.amount)).sum = (w.withheld.map (·.2)).sum := by
    unfold withholdings
    induction w.withheld with
    | nil => rfl
    | cons x rest ih =>
      have := (owners.divide_whole x.2).2.2
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map, List.map_cons, List.sum_cons, ih]
      exact congrArg (· + _) this
  have := w.within
  simp only [net, each]
  omega

/-- What `w` withholds toward country `j`. -/
def toward [DecidableEq Jurisdiction] (j : Jurisdiction) : ℕ := ((w.withheld.filter (·.1 = j)).map (·.2)).sum

/-- Whether `w` withholds toward each country at least what `minimum`
requires of its gross. -/
def meets [DecidableEq Jurisdiction] [FinEnum Jurisdiction] (minimum : ℕ → Jurisdiction → ℕ) : Bool :=
  (FinEnum.toList Jurisdiction).all fun j => decide (minimum w.amount j ≤ w.toward j)

theorem meets_iff [DecidableEq Jurisdiction] [FinEnum Jurisdiction] (minimum : ℕ → Jurisdiction → ℕ) :
    w.meets minimum = true ↔ ∀ j, minimum w.amount j ≤ w.toward j := by
  simp [meets, FinEnum.mem_toList]

end Withdrawal

/-- What the step is told of the household's plans, once for the run, as it
is told which securities are identical: which wrappers are plans (`plan`),
such as an RRSP, an IRA, a 401(k) or a governmental §457(b) plan; and the
least each country requires the payer of a withdrawal of an amount from a
plan with each wrapper to withhold toward its tax (`minimum`; for the US and
Canada, `Law.US.minimumWithheld`, `Law.Canada.minimumWithheld`). A plan pays
out only by a withdrawal the household orders, which its payer withholds from
(`Withdrawal`): the step skips a plan a funding order names, and refuses a
withdrawal that withholds less than its minimum. Which other wrappers pay out
by a withdrawal the household orders, nothing withheld (`payout`): a shelter
that is not a plan, such as a TFSA, whose owners may take their cash out into
any account, as no transfer between accounts may (`Household.routeAllowed`).
The step refuses a withdrawal from any other account. -/
structure Plans (Jurisdiction Wrapper : Type) where
  plan : Wrapper → Bool
  minimum : Wrapper → ℕ → Jurisdiction → ℕ
  payout : Wrapper → Bool := fun _ => false

/-- What a household chooses at the start of a month: a basket traded on
`date`, its sales and then its purchases, each at that day's quote; its
`flexible` spending, paid with the month's essentials from the accounts
`funding` lists, in order, essentials first; its contributions and its
withdrawals from its plans, made on `date`; and its elections on the returns
of the year the month assesses, if it assesses one (`Assess`): for the US and
Canada, what it chooses of each person's gifts in Canada
(`Law.Canada.GiftClaim`). The essentials are the plan's, not the action's
(`Plan.essentials`). -/
structure Action (Jurisdiction Account Security Election : Type) where
  date : Date
  sells : List (Sell Account) := []
  buys : List (Buy Account Security) := []
  flexible : ℕ := 0
  funding : FundingOrder Account
  contributions : List (Contribution Account) := []
  withdrawals : List (Withdrawal Jurisdiction Account) := []
  elections : Election
  transfers : List (CashMove Account) := []
  fee : ℕ := 0
  /-- The charge on each order of the sells, those of one security from one account: what its
  fill costs against the price, the broker's commission and the spread. -/
  charges : Account → Security → ℕ := fun _ _ => 0
  spending : FundingMethod := .ordered
  /-- First dollars of paid flexible spending given to a qualified charity. -/
  charity : ℕ := 0

/-- What of a month's action the step refused, and so did not make: whether
it refused the basket, as a whole, and each contribution and each withdrawal
it refused, in the action's order. -/
structure Refused (Jurisdiction Account : Type) where
  basket : Bool
  contributions : List (Contribution Account)
  withdrawals : List (Withdrawal Jurisdiction Account)

/-- **The first of a month is in it.** -/
theorem Month.first_toMonth (m : Month) : m.first.toMonth = m := by
  cases m
  simp only [Month.first, Date.toMonth, Month.year, Month.mk.injEq]
  omega

/-- The day the step dates `a`'s spending on in `month`: the action's own day,
if it lies in the month, as its basket, contributions and withdrawals are,
and otherwise the first of the month. -/
def Action.day {Jurisdiction Account Security Election : Type} (a : Action Jurisdiction Account Security Election) (month : Month) :
    Date :=
  if a.date.toMonth = month then a.date else month.first

/-- **An action's day is in its month**, and is its own day when that is. -/
theorem Action.day_toMonth {Jurisdiction Account Security Election : Type} (a : Action Jurisdiction Account Security Election)
    (month : Month) : (a.day month).toMonth = month ∧ (a.date.toMonth = month → a.day month = a.date) := by
  unfold Action.day
  split
  · exact ⟨by assumption, fun _ => rfl⟩
  · exact ⟨Month.first_toMonth month, fun dated => absurd dated (by assumption)⟩

/-- The contributions the step makes of `a` in `month`: all of them if `a` is
dated in the month, and otherwise none. -/
def Action.contributionsIn {Jurisdiction Account Security Election : Type} (a : Action Jurisdiction Account Security Election)
    (month : Month) : List (Contribution Account) :=
  if a.date.toMonth = month then a.contributions else []

/-- What the step reports of a month, all a consumer needs without working out
tax or cash again: for each country and member, what the month did to their
record (the gain realized, the cost stepped up, the loss denied, and the cost
in and out) and each gain realized, where and when; essentials and flexible
spending, each paid and left unpaid; what of the action was refused
(`Refused`); each payment to or from each person (`Payment`): income from outside, what each
account earned on their shares, and each withdrawal, with its date, account
and what it is; each payment toward each country's tax (`TaxPaid`): an
instalment or a year's balance, what was due, paid, left unpaid and refunded,
the month's fresh dues in `taxes`, and in `arrears` each payment of what was
carried unpaid from the months before;
what the household contributed to its plans and withdrew from them, gross, in
all; and each amount withheld at source toward each country's tax
(`Withheld`), from pay and from withdrawals. A payment is the same in every country, so it is reported once, and each
country reads it through its own law, as it reads a gain through its
shelters. -/
structure Reported (Jurisdiction Person Account Item : Type) where
  changes : Jurisdiction → Person → Change
  realized : Jurisdiction → Person → List (Realized Account)
  essentials : Spent
  flexible : Spent
  refused : Refused Jurisdiction Account
  paid : List (Payment Person Account Item)
  taxes : List (TaxPaid Jurisdiction)
  contributed : ℕ
  withdrawn : ℕ
  fee : ℕ
  withheld : List (Withheld Jurisdiction Person)
  arrears : List (TaxPaid Jurisdiction)
  /-- What each country counted of the month's purchases beyond the cash they
  moved: the cost it took in less what was paid (`Books.Op.received`). Zero
  while a country's currency is the household's. A sale's is each member's
  (`Books.translated` of the changes). -/
  translated : Jurisdiction → ℤ

namespace Reported

variable {Jurisdiction Person Account Item : Type} (r : Reported Jurisdiction Person Account Item)

/-- The tax a month paid, toward every country: its tax payments, and what
was withheld at source, which left the household with its payer. -/
def taxPaid : ℕ := ((r.arrears ++ r.taxes).map (·.spent.paid)).sum + (r.withheld.map (·.amount)).sum

/-- The tax a month had refunded, by every country. -/
def refunded : ℕ := ((r.arrears ++ r.taxes).map (·.refunded)).sum

/-- What a month moved country `j`'s cash plus cost by, as reported: what it
stepped up and realized and the income paid in, gross, less what it denied
and the spending, basket fee and tax paid, withheld included, the tax refunded
counted in, and what the country counted of its purchases beyond their cash
(`translated`) and what its sales paid beyond what it counted
(`Books.translated`). -/
def net [Fintype Person] (j : Jurisdiction) : ℤ :=
  Books.realized r.changes j + ((r.paid.map Payment.paidIn).sum + r.refunded : ℕ) -
    (r.essentials.paid + r.flexible.paid + r.fee + r.taxPaid : ℕ) + r.translated j + Books.translated r.changes j

end Reported

namespace Household

variable {Jurisdiction Person Account Security Wrapper Status Item Carry Election : Type} {Rates : Jurisdiction → Type}
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]
  {year : TaxYear}

/-! ## A month's parts -/

/-- Whether `account` is one of `h`'s plans: its wrapper is one `plans` says
is a plan. -/
def isPlan (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (plans : Plans Jurisdiction Wrapper)
    (account : Account) : Bool :=
  plans.plan (h.books.holdings.wrapper account)

/-- Whether `account` pays out by a withdrawal with nothing withheld: its wrapper is one `plans`
says does (`Plans.payout`). -/
def paysOut (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (plans : Plans Jurisdiction Wrapper) (account : Account) : Bool :=
  plans.payout (h.books.holdings.wrapper account)

/-- Whether the step makes withdrawal `w` of action `a` in `month` from `h`'s
accounts: only if `a` is dated in the month, `w` is from a plan or is a payout
that withholds nothing (`Plans.payout`), and it withholds toward each country
at least what that country requires (`Plans.minimum`). -/
def makes [FinEnum Jurisdiction] (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (plans : Plans Jurisdiction Wrapper) (month : Month) (a : Action Jurisdiction Account Security Election)
    (w : Withdrawal Jurisdiction Account) : Bool :=
  decide (a.date.toMonth = month) &&
    (h.isPlan plans w.plan || h.paysOut plans w.plan && decide ((w.withheld.map (·.2)).sum = 0)) &&
    w.meets (plans.minimum (h.books.holdings.wrapper w.plan))

/-- **What the step makes of a withdrawal**: exactly one dated in the month,
from a plan or a payout withholding nothing, withholding toward each country at
least its minimum. -/
theorem makes_iff [FinEnum Jurisdiction] (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (plans : Plans Jurisdiction Wrapper) (month : Month) (a : Action Jurisdiction Account Security Election)
    (w : Withdrawal Jurisdiction Account) :
    h.makes plans month a w = true ↔ a.date.toMonth = month ∧
      (h.isPlan plans w.plan = true ∨ h.paysOut plans w.plan = true ∧ (w.withheld.map (·.2)).sum = 0) ∧
      ∀ j, plans.minimum (h.books.holdings.wrapper w.plan) w.amount j ≤ w.toward j := by
  simp [makes, Withdrawal.meets_iff, Bool.and_eq_true, and_assoc]

/-- **What the step makes of a withdrawal from an account that pays out only as a plan**:
exactly one dated in the month, from a plan, withholding toward each country at
least its minimum. -/
theorem makes_plan_iff [FinEnum Jurisdiction] (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (plans : Plans Jurisdiction Wrapper) (month : Month) (a : Action Jurisdiction Account Security Election)
    (w : Withdrawal Jurisdiction Account) (only : h.paysOut plans w.plan = false) :
    h.makes plans month a w = true ↔ a.date.toMonth = month ∧ h.isPlan plans w.plan = true ∧
      ∀ j, plans.minimum (h.books.holdings.wrapper w.plan) w.amount j ≤ w.toward j := by
  simp [makes, Withdrawal.meets_iff, Bool.and_eq_true, and_assoc, only]

/-- The funding order the step pays by from `h`'s accounts: `order` without
the plans it names. -/
def funding (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (plans : Plans Jurisdiction Wrapper)
    (order : FundingOrder Account) : FundingOrder Account :=
  order.skip (h.isPlan plans)

/-- `h` moved to `h'` by the history `ops` on the books: the register records
exactly the gains it reports each person realizing (`Books.Recorded`); it
acquires no security `h` forbids; it deposits `paidIn`
and withdraws `paidOut`; and the plan is as it was. -/
def Moved (h h' : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (ops : List (Books.Op Jurisdiction Person Account Security)) (paidIn paidOut : ℕ) : Prop :=
  Books.Recorded h.books h'.books h.register h'.register ops ∧
    (∀ op ∈ ops, op.acquires h.plan.forbidden = false) ∧
    (ops.map Books.Op.deposited).sum = paidIn ∧ (ops.map Books.Op.withdrawn).sum = paidOut ∧ h'.plan = h.plan

theorem Moved.trans {h₁ h₂ h₃ : Household Jurisdiction Person Account Security Wrapper Status Item Carry}
    {ops₁ ops₂ : List (Books.Op Jurisdiction Person Account Security)} {i₁ i₂ o₁ o₂ : ℕ}
    (first : Moved h₁ h₂ ops₁ i₁ o₁) (later : Moved h₂ h₃ ops₂ i₂ o₂) :
    Moved h₁ h₃ (ops₁ ++ ops₂) (i₁ + i₂) (o₁ + o₂) :=
  ⟨first.1.trans later.1, fun op mem => (List.mem_append.mp mem).elim (first.2.1 op) fun mem =>
      first.2.2.2.2 ▸ later.2.1 op mem, by simp [first.2.2.1, later.2.2.1], by simp [first.2.2.2.1, later.2.2.2.1],
    later.2.2.2.2.trans first.2.2.2.2⟩

theorem Moved.refl (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) : Moved h h [] 0 0 :=
  ⟨Books.Recorded.of_run h.register rfl fun _ _ => rfl, by simp, rfl, rfl, rfl⟩

theorem Moved.congr {h h' : Household Jurisdiction Person Account Security Wrapper Status Item Carry}
    {ops : List (Books.Op Jurisdiction Person Account Security)} {i o i' o' : ℕ} (moved : Moved h h' ops i o)
    (paidIn : i = i') (paidOut : o = o') : Moved h h' ops i' o' := by
  subst paidIn paidOut; exact moved

/-- How a household moved is read from its books, its register and what it
forbids alone. -/
theorem Moved.books {h h₁ h₂ : Household Jurisdiction Person Account Security Wrapper Status Item Carry}
    {ops : List (Books.Op Jurisdiction Person Account Security)} {paidIn paidOut : ℕ}
    (moved : Moved h h₁ ops paidIn paidOut)
    (books : h₂.books = h₁.books) (register : h₂.register = h₁.register) (plan : h₂.plan = h₁.plan) :
    Moved h h₂ ops paidIn paidOut := by
  unfold Moved at moved ⊢
  rwa [books, register, plan]

/-- What each country is told about matching a loss in `h` under `law`: which
securities it takes as identical, and whose acquisitions count: a taxpayer's
own, and their spouse's for its purposes, as the facts stand
(`TaxTreatment.view`). -/
def matching (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (identical : Jurisdiction → Security → Security → Bool) :
    Jurisdiction → Matching (Books.Holder Person Account Security) Security :=
  fun j => .ofSpouses (identical j) fun person => ((law j).view (h.facts person)).spouse

/-- The security of the block in the slot a sale sells from, if it holds one. -/
def sold (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (s : Sell Account) : Option Security :=
  ((h.books.holdings.lots s.account)[s.slot]?.join).map (·.security)

/-- The shares among `sells` that sell `security` from `account`. -/
def soldOf (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (account : Account)
    (security : Security) (sells : List (Sell Account)) : ℕ :=
  ((sells.filter fun e => e.account = account ∧ h.sold e = some security).map (·.shares)).sum

/-- The part of a charge `c` on an order of `n` shares at `price` that its
first `x` shares bear: the charge times what they are worth over what the
order is worth, rounded down; nothing of an order worth nothing. -/
def borne (c n x price : ℕ) : ℕ :=
  if Share.value n price = 0 then 0 else c * Share.value x price / Share.value n price

/-- What sale `s` is paid, once the `earlier` sells of its basket are made, the
whole basket selling `sells` and each order bearing its `charge`:
the value of the shares sold of its security from its account so far, `s`'s
included, less the value of those before it, each at the price of the security
(`Share.value`), less the part of the order's charge its shares bear, and
nothing when that part is more. -/
def sale (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (price : Security → ℕ)
    (charge : Account → Security → ℕ) (sells earlier : List (Sell Account)) (s : Sell Account) : ℕ :=
  match h.sold s with
  | none => 0
  | some security =>
    let before := h.soldOf s.account security earlier
    let order := h.soldOf s.account security sells
    let c := charge s.account security
    (Share.value (before + s.shares) (price security) - Share.value before (price security)) -
      (borne c order (before + s.shares) (price security) - borne c order before (price security))

/-- What each of `sells` is paid, in order, once the `earlier` sells are made,
the whole basket selling `all`. -/
def proceeds (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (price : Security → ℕ)
    (charge : Account → Security → ℕ) (all : List (Sell Account)) :
    List (Sell Account) → List (Sell Account) → List ℕ
  | _, [] => []
  | earlier, s :: rest => h.sale price charge all earlier s :: h.proceeds price charge all (earlier ++ [s]) rest

/-- A basket's trades at `price`: each sale out of the block in its slot; then
each purchase, paid for at the price of its security. Each country counts a
sale's proceeds and a purchase's cost in its own currency, the cash converted
at its rate (`exchange`). An order's charge, what its fill costs against the
price (the broker's commission and the spread), is part of the trade: a sale
is paid what the broker pays, and a purchase costs its charge too. The sells
of one security from one account are one order. Its cash is the value of all
the shares they sell, rounded once, less the charge on it (`charge`), divided
among them in order: each is paid what the shares sold through it are worth
less what those sold before it were, less the part of the charge it bears,
which is divided the same way by what the shares are worth (`borne`,
`proceeds`). A charge more than its order is worth leaves every sale paid
nothing; the rest of it is part of the basket's fee. A purchase is paid the
value of its shares and its charge. -/
def priced (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (price : Security → ℕ)
    (charge : Account → Security → ℕ) (exchange : Jurisdiction → ℕ → ℕ) (sells : List (Sell Account))
    (buys : List (Buy Account Security)) : List (Books.Trade Jurisdiction Account Security) :=
  (sells.zip (h.proceeds price charge sells [] sells)).map
      (fun (s, cash) => .sell s.account s.slot s.shares cash exchange) ++
    buys.map fun b => .acquire b.account b.security b.shares (Share.value b.shares (price b.security) + b.charge)
      fun j => exchange j (Share.value b.shares (price b.security) + b.charge)

omit [DecidableEq Jurisdiction] in
theorem soldOf_append (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (account : Account)
    (security : Security) (l m : List (Sell Account)) :
    h.soldOf account security (l ++ m) = h.soldOf account security l + h.soldOf account security m := by
  simp [soldOf, List.filter_append]

/-- More shares bear no less of a charge. -/
theorem borne_mono (c n : ℕ) {x y : ℕ} (le : x ≤ y) (price : ℕ) : borne c n x price ≤ borne c n y price := by
  unfold borne
  split
  · exact le_rfl
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left c (Share.value_mono le price))

/-- **No sale bears more of a charge than it is worth**, while the charge is no more than
its order is worth: the charge's part of shares grows by no more than their value. -/
theorem borne_step {c n x y price : ℕ} (fits : c ≤ Share.value n price) (le : x ≤ y) :
    borne c n y price - borne c n x price ≤ Share.value y price - Share.value x price := by
  unfold borne
  split
  · omega
  · rename_i ne
    have pos : 0 < Share.value n price := Nat.pos_of_ne_zero ne
    have vle := Share.value_mono le price
    have bound : c * Share.value y price ≤
        c * Share.value x price + Share.value n price * (Share.value y price - Share.value x price) := by
      have : c * (Share.value y price - Share.value x price) ≤
          Share.value n price * (Share.value y price - Share.value x price) := Nat.mul_le_mul_right _ fits
      rw [Nat.mul_sub] at this
      have : c * Share.value x price ≤ c * Share.value y price := Nat.mul_le_mul_left c vle
      omega
    have := Nat.div_le_div_right (c := Share.value n price) bound
    rw [Nat.add_mul_div_left _ _ pos] at this
    omega

omit [DecidableEq Jurisdiction] in
/-- **A sale's parts add up to the value of what it sells, less its part of the charge.** Of
the sells that sell the one security from the one account, each is paid what all sold so far are
worth less what those before it were, less its part of the charge; while the charge is no
more than the order is worth, no part is cut off, so together they are paid what the shares of all
of them are worth less what the `earlier` ones were, less their part of the charge. -/
theorem proceeds_sum (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (price : Security → ℕ)
    (charge : Account → Security → ℕ) (all : List (Sell Account)) (account : Account) (security : Security)
    (fits : charge account security ≤ Share.value (h.soldOf account security all) (price security)) :
    ∀ (earlier sells : List (Sell Account)),
      (((sells.zip (h.proceeds price charge all earlier sells)).filter
          fun p => p.1.account = account ∧ h.sold p.1 = some security).map (·.2)).sum
        = (Share.value (h.soldOf account security (earlier ++ sells)) (price security)
            - Share.value (h.soldOf account security earlier) (price security))
          - (borne (charge account security) (h.soldOf account security all)
              (h.soldOf account security (earlier ++ sells)) (price security)
            - borne (charge account security) (h.soldOf account security all)
              (h.soldOf account security earlier) (price security))
  | earlier, [] => by simp [proceeds]
  | earlier, s :: rest => by
    have ih := proceeds_sum h price charge all account security fits (earlier ++ [s]) rest
    have split : earlier ++ s :: rest = (earlier ++ [s]) ++ rest := by simp
    have one : h.soldOf account security [s] = if s.account = account ∧ h.sold s = some security then s.shares else 0 := by
      by_cases hs : s.account = account ∧ h.sold s = some security <;> simp [soldOf, hs]
    rw [split]
    by_cases hs : s.account = account ∧ h.sold s = some security
    · have part : h.sale price charge all earlier s =
          (Share.value (h.soldOf account security earlier + s.shares) (price security) -
            Share.value (h.soldOf account security earlier) (price security)) -
          (borne (charge account security) (h.soldOf account security all)
              (h.soldOf account security earlier + s.shares) (price security) -
            borne (charge account security) (h.soldOf account security all)
              (h.soldOf account security earlier) (price security)) := by
        unfold sale
        rw [hs.2]
        simp only [hs.1]
      simp only [proceeds, List.zip_cons_cons, List.filter_cons, hs, and_self, decide_true, ite_true, List.map_cons,
        List.sum_cons, part]
      have n : h.soldOf account security [s] = s.shares := by rw [one]; simp [hs]
      have e₁ : h.soldOf account security (earlier ++ [s]) = h.soldOf account security earlier + s.shares := by
        rw [soldOf_append, n]
      rw [soldOf_append, e₁] at ih ⊢
      have m₁ := Share.value_mono (a := h.soldOf account security earlier)
        (b := h.soldOf account security earlier + s.shares) (by omega) (price security)
      have m₂ := Share.value_mono (a := h.soldOf account security earlier + s.shares)
        (b := h.soldOf account security earlier + s.shares + h.soldOf account security rest) (by omega) (price security)
      have b₁ := borne_mono (charge account security) (h.soldOf account security all)
        (x := h.soldOf account security earlier) (y := h.soldOf account security earlier + s.shares) (by omega)
        (price security)
      have b₂ := borne_mono (charge account security) (h.soldOf account security all)
        (x := h.soldOf account security earlier + s.shares)
        (y := h.soldOf account security earlier + s.shares + h.soldOf account security rest) (by omega)
        (price security)
      have s₁ := borne_step fits (x := h.soldOf account security earlier)
        (y := h.soldOf account security earlier + s.shares) (by omega)
      have s₂ := borne_step fits (x := h.soldOf account security earlier + s.shares)
        (y := h.soldOf account security earlier + s.shares + h.soldOf account security rest) (by omega)
      omega
    · have part : h.soldOf account security [s] = 0 := by rw [one]; simp [hs]
      simp only [proceeds, List.zip_cons_cons, List.filter_cons, hs, decide_false, Bool.false_eq_true, ite_false]
      rw [soldOf_append, soldOf_append, part] at ih ⊢
      simpa using ih

omit [DecidableEq Jurisdiction] in
/-- **An order is paid what it is worth less its charge**, while the charge is no more than
that: the cash of the sells of one security from one account adds up to the value of all the shares
they sell, less the charge on them. -/
theorem order_paid (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (price : Security → ℕ)
    (charge : Account → Security → ℕ) (sells : List (Sell Account)) (account : Account) (security : Security)
    (fits : charge account security ≤ Share.value (h.soldOf account security sells) (price security)) :
    (((sells.zip (h.proceeds price charge sells [] sells)).filter
        fun p => p.1.account = account ∧ h.sold p.1 = some security).map (·.2)).sum
      = Share.value (h.soldOf account security sells) (price security) - charge account security := by
  rw [proceeds_sum h price charge sells account security fits [] sells]
  have zero : h.soldOf account security [] = 0 := by simp [soldOf]
  have v0 : Share.value 0 (price security) = 0 := by simp [Share.value, Share.cents, nearest]
  simp only [List.nil_append, zero, v0]
  unfold borne
  split
  · omega
  · rename_i ne
    rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero ne)]
    simp [v0]

/-- Who holds shares of `security` in `account`, and how many each: the
owners of its blocks of the security, in the order they first appear, each's
shares added up. -/
def holders (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (account : Account)
    (security : Security) : List (Person × ℕ) :=
  let entries := (h.books.holdings.lots account).flatMap fun slot =>
    slot.elim [] fun block => if block.security = security then block.owners.owners else []
  (entries.map (·.1)).eraseDups.map fun person => (person, ((entries.filter (·.1 = person)).map (·.2)).sum)

/-- What the owners of `h`'s shares are paid by `x`: in each account, what all
its shares of the security are worth at `x.perShare` a share (`Share.value`),
rounded once and divided among its holders by their shares, each part rounded
down and what that loses carried into the next (`Shares.divide`); each holder
is paid it in the account. -/
def earnings [FinEnum Account] (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (x : Payout Security Item) : List (Payment Person Account Item) :=
  (FinEnum.toList Account).flatMap fun account =>
    let holders := h.holders account x.security
    let units := (holders.map (·.2)).sum
    (holders.zip (Shares.divide (Share.value units x.perShare) units 0 (holders.map (·.2)))).map fun (holder, cents) =>
      ⟨holder.1, x.date, account, cents, .earned x.item⟩

/-- Receive the month's income from outside, `pays`, and what each security
pays on the shares held, `payouts`: each a deposit in its account, but for
what a pay defers and what is withheld from it (`Pay.deposits`). Never
refused. Gives the household after, the deposits, each payment, to whom it
was paid, and what was withheld. -/
def receive [FinEnum Account] (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (pays : List (Pay Jurisdiction Person Account Item)) (payouts : List (Payout Security Item)) :
    Household Jurisdiction Person Account Security Wrapper Status Item Carry × List (Books.Op Jurisdiction Person Account Security) ×
      List (Payment Person Account Item) × List (Withheld Jurisdiction Person) :=
  let earned := payouts.flatMap h.earnings
  let ops := pays.flatMap Pay.deposits ++ earned.map fun x => .deposit x.account x.paidIn
  ({ h with books := ((h.books.run ops).map (·.1)).getD h.books }, ops, pays.map Pay.payment ++ earned,
    pays.flatMap Pay.withholdings)

/-- What `account` is worth at `price`: its cash, and, of each security it
holds, all its shares of it at the price of the security, rounded once
(`Share.cents`). -/
def worth (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (price : Security → ℕ)
    (account : Account) : ℕ :=
  let blocks := (h.books.holdings.lots account).filterMap id
  h.books.holdings.cash account +
    ((blocks.map (·.security)).eraseDups.map fun security =>
      Share.cents ((blocks.filter (·.security = security)).map fun block => block.shares * price security).sum).sum

/-- The payments a history's withdrawals make on `date`: each withdrawal
divided among its account's owners (`Ownership.divide`), each told what the
account was worth at `price` just before. -/
def drawn (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (price : Security → ℕ) (date : Date) :
    List (Books.Op Jurisdiction Person Account Security) → List (Payment Person Account Item) :=
  List.flatMap fun
    | .withdraw account amount => ((h.books.holdings.holding account).ownership.divide amount).map fun owner =>
        ⟨owner.1, date, account, owner.2, .withdrawn (h.worth price account)⟩
    | _ => []

/-- Trade a basket on `date` under `law`, at `price`, each order of the sells
bearing its `charge`: its trades as one dated history on
the books, settling before each (`Books.runTrades`). Refused if it
would acquire a security the household forbids, or the books refuse any
trade. -/
def trade [FinEnum Jurisdiction] (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (identical : Jurisdiction → Security → Security → Bool) (date : Date)
    (price : Security → ℕ) (exchange : Date → Jurisdiction → ℕ → ℕ) (sells : List (Sell Account))
    (charge : Account → Security → ℕ) (buys : List (Buy Account Security)) :
    Option (Household Jurisdiction Person Account Security Wrapper Status Item Carry × List (Books.Op Jurisdiction Person Account Security)) :=
  if buys.any fun b => h.plan.forbidden b.security then none else
  (Books.runTrades law (h.matching law identical)
      ((h.priced price charge (exchange date) sells buys).map (date, ·)) h.books h.register).map
    fun (books, register, ops) => ({ h with books, register }, ops)

/-- Pay `due` from the accounts `order` lists, in turn (`Books.fund`). Never
refused. Gives the household after, the withdrawals and what is left
unpaid. -/
def spend (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (order : FundingOrder Account) (due : ℕ)
    (method : FundingMethod := .ordered) :
    Household Jurisdiction Person Account Security Wrapper Status Item Carry × List (Books.Op Jurisdiction Person Account Security) × ℕ :=
  let draw := h.books.fundBy method order due
  ({ h with books := ((h.books.run draw.1).map (·.1)).getD h.books }, draw)

variable [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account]

/-- Each life event in turn, in date order, under `law`, each lot valued at
its security's quote on the day. Never refused. -/
def liveAll (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (quote : Date → Security → ℕ) (exchange : Date → Jurisdiction → ℕ → ℕ) :
    List (LifeEvent Person Status) →
      Household Jurisdiction Person Account Security Wrapper Status Item Carry × List (Books.Op Jurisdiction Person Account Security)
  | [] => (h, [])
  | e :: rest =>
    let lived := h.live law quote exchange e
    let later := lived.1.liveAll law quote exchange rest
    (later.1, lived.2 ++ later.2)

omit [FinEnum Person] [FinEnum Account] in
/-- Every country settles on `date` (`Books.settleAll`). Never refused. -/
def settle (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (identical : Jurisdiction → Security → Security → Bool) (date : Date) :
    Household Jurisdiction Person Account Security Wrapper Status Item Carry × List (Books.Op Jurisdiction Person Account Security) :=
  ((Books.settleAll (h.matching law identical) date (FinEnum.toList Jurisdiction) h.books h.register).map
    fun (books, register, ops) => ({ h with books, register }, ops)).getD (h, [])

/-! ### What each part does -/

omit [FinEnum Person] [FinEnum Account] in
/-- A basket the books accept moves them by its trades and matches, which pay
for what they acquire and bring nothing in. Facts, heirs and holdings stay. -/
theorem trade_moved (h h' : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (identical : Jurisdiction → Security → Security → Bool) (date : Date)
    (price : Security → ℕ) (exchange : Date → Jurisdiction → ℕ → ℕ) (sells : List (Sell Account))
    (charge : Account → Security → ℕ) (buys : List (Buy Account Security))
    (ops : List (Books.Op Jurisdiction Person Account Security))
    (traded : h.trade law identical date price exchange sells charge buys = some (h', ops)) :
    Moved h h' ops 0 0 ∧ h'.facts = h.facts ∧ h'.heirs = h.heirs ∧ h'.books.holdings.holding = h.books.holdings.holding := by
  unfold trade at traded
  split at traded
  · cases traded
  rename_i allowed
  simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at allowed
  simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at traded
  obtain ⟨books, register, history, ran, rfl, rfl⟩ := traded
  have recorded := Books.runTrades_recorded law (h.matching law identical) _ _ _ _ _ _ ran
  have shapes := Books.runTrades_ops law (h.matching law identical) _ _ _ _ _ _ ran
  have inside : ∀ op ∈ history, op.deposited = 0 ∧ op.withdrawn = 0 ∧
      op.acquires h.plan.forbidden = false ∧ ∀ holding, op ≠ .retitle holding := by
    intro op mem
    rcases shapes op mem with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨t, found, rfl⟩
    · exact ⟨rfl, rfl, rfl, fun _ => by simp⟩
    · exact ⟨rfl, rfl, rfl, fun _ => by simp⟩
    · simp only [List.mem_map, priced, List.mem_append] at found
      obtain ⟨t, (⟨⟨s, cash⟩, -, rfl⟩ | ⟨b, bought, rfl⟩), rfl⟩ := found
      · exact ⟨rfl, rfl, rfl, fun _ => by simp [Books.Trade.op]⟩
      · exact ⟨rfl, rfl,
          by simpa [Books.Trade.op, Books.Op.acquires] using allowed b bought, fun _ => by simp [Books.Trade.op]⟩
  obtain ⟨changes, ran', -⟩ := id recorded
  have none : ∀ f : Books.Op Jurisdiction Person Account Security → ℕ, (∀ op ∈ history, f op = 0) →
      (history.map f).sum = 0 := fun f each => List.sum_eq_zero fun x mem => by
    obtain ⟨op, op_mem, rfl⟩ := List.mem_map.mp mem
    exact each op op_mem
  exact ⟨⟨recorded, fun op mem => (inside op mem).2.2.1,
      none _ fun op mem => (inside op mem).1, none _ fun op mem => (inside op mem).2.1, rfl⟩,
    rfl, rfl, Books.holding_run _ _ _ _ ran' fun op mem => (inside op mem).2.2.2⟩

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- Deposits are never refused, and realize nothing. -/
theorem run_deposits : ∀ (ops : List (Books.Op Jurisdiction Person Account Security)),
    (∀ op ∈ ops, ∃ account amount, op = .deposit account amount) → ∀ b : Books Jurisdiction Person Account Security Wrapper,
      ∃ after, b.run ops = some (after, 0) ∧ after.holdings.holding = b.holdings.holding
  | [], _, b => ⟨b, rfl, rfl⟩
  | op :: rest, each, b => by
    obtain ⟨account, amount, rfl⟩ := each op List.mem_cons_self
    obtain ⟨after, ran, holding⟩ :=
      run_deposits rest (fun op mem => each op (List.mem_cons_of_mem _ mem)) (b.deposit account amount)
    refine ⟨after, ?_, holding⟩
    simp [Books.run, Books.step, ran, Change.zero_add']

omit [FinEnum Jurisdiction] [FinEnum Person] in
/-- Receiving income deposits what it reports paid in less what was withheld,
and realizes nothing. Facts, heirs and holdings stay. -/
theorem receive_moved (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (pays : List (Pay Jurisdiction Person Account Item)) (payouts : List (Payout Security Item)) :
    let received := h.receive pays payouts
    Moved h received.1 received.2.1 (received.2.1.map Books.Op.deposited).sum 0 ∧
      (received.2.1.map Books.Op.deposited).sum + (received.2.2.2.map (·.amount)).sum =
        (received.2.2.1.map Payment.paidIn).sum ∧
      received.1.facts = h.facts ∧ received.1.heirs = h.heirs ∧ received.1.books.holdings.holding = h.books.holdings.holding := by
  intro received
  have shape : ∀ op ∈ received.2.1, ∃ account amount, op = Books.Op.deposit account amount := by
    intro op mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨p, -, mem⟩ := List.mem_flatMap.mp mem
      exact p.gross.2 op mem
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp mem
      exact ⟨_, _, rfl⟩
  obtain ⟨after, ran, holding⟩ := run_deposits _ shape h.books (Wrapper := Wrapper)
  have books : received.1.books = after := by
    show ((h.books.run received.2.1).map (·.1)).getD h.books = after
    rw [ran]; rfl
  have inside : ∀ op ∈ received.2.1, (∀ j, op.received j = 0) ∧ op.acquires h.plan.forbidden = false ∧ op.withdrawn = 0 := by
    intro op mem
    obtain ⟨_, _, rfl⟩ := shape op mem
    exact ⟨fun _ => rfl, rfl, rfl⟩
  have gross : ∀ ps : List (Pay Jurisdiction Person Account Item),
      ((ps.flatMap (Pay.deposits (Security := Security))).map Books.Op.deposited).sum +
        ((ps.flatMap Pay.withholdings).map (·.amount)).sum = ((ps.map Pay.payment).map Payment.paidIn).sum := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      have := p.gross (Security := Security)
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
      simp only [Payment.paidIn, Pay.payment]
      omega
  refine ⟨⟨?_, fun op mem => (inside op mem).2.1, rfl,
    List.sum_eq_zero fun x mem => ?_, rfl⟩, ?_, rfl, rfl, by rw [books, holding]⟩
  · rw [books]
    exact Books.Recorded.of_run h.register ran fun _ _ => rfl
  · obtain ⟨op, op_mem, rfl⟩ := List.mem_map.mp mem
    exact (inside op op_mem).2.2
  · have earned : ((payouts.flatMap h.earnings).map fun x =>
        (Books.Op.deposit x.account x.paidIn : Books.Op Jurisdiction Person Account Security)).map Books.Op.deposited =
          (payouts.flatMap h.earnings).map Payment.paidIn := by
      simp [Books.Op.deposited]
    have := gross pays
    simp only [received, receive, List.map_append, List.sum_append, earned]
    omega

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] [DecidableEq Jurisdiction] in
/-- A withdrawal pays nothing in. -/
theorem drawn_paidIn (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (price : Security → ℕ)
    (date : Date) (ops : List (Books.Op Jurisdiction Person Account Security)) :
    ((h.drawn (Item := Item) price date ops).map Payment.paidIn).sum = 0 := by
  refine List.sum_eq_zero fun x mem => ?_
  obtain ⟨p, found, rfl⟩ := List.mem_map.mp mem
  obtain ⟨op, -, found⟩ := List.mem_flatMap.mp found
  cases op <;> simp only [List.not_mem_nil, List.mem_map] at found
  obtain ⟨_, -, rfl⟩ := found
  rfl

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- Spending withdraws what was due less what is left unpaid, never more than
was due, and realizes nothing. Facts, heirs and holdings stay. -/
theorem spend_moved (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (order : FundingOrder Account)
    (due : ℕ) (method : FundingMethod := .ordered) :
    let spent := h.spend order due method
    Moved h spent.1 spent.2.1 0 (due - spent.2.2) ∧ spent.2.2 ≤ due ∧ spent.1.facts = h.facts ∧
      spent.1.heirs = h.heirs ∧ spent.1.books.holdings.holding = h.books.holdings.holding := by
  intro spent
  obtain ⟨after, ran, _, withdraws, paid⟩ := h.books.run_fundBy method order due
  have books : spent.1.books = after := by simp [spent, spend, ran]
  refine ⟨⟨?_, fun op mem => ?_, List.sum_eq_zero fun x mem => ?_, by simp only [spent, spend]; omega, rfl⟩,
    by simp only [spent, spend]; omega, rfl, rfl, ?_⟩
  · rw [books]
    exact Books.Recorded.of_run h.register ran fun _ _ => rfl
  · obtain ⟨_, _, rfl⟩ := withdraws op mem
    exact rfl
  · obtain ⟨op, op_mem, rfl⟩ := List.mem_map.mp mem
    obtain ⟨_, _, rfl⟩ := withdraws op op_mem
    rfl
  · rw [books]
    refine Books.holding_run _ _ _ _ ran fun op mem holding is => ?_
    obtain ⟨_, _, rfl⟩ := withdraws op mem
    cases is

/-- Deposit `amount`, such as tax refunded, in the first account `order` lists, if it
lists one. Never refused. Gives the household after and the deposit. -/
def depositIn (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (order : FundingOrder Account)
    (amount : ℕ) :
    Household Jurisdiction Person Account Security Wrapper Status Item Carry × List (Books.Op Jurisdiction Person Account Security) :=
  let ops := order.accounts.head?.toList.map fun account => Books.Op.deposit account amount
  ({ h with books := ((h.books.run ops).map (·.1)).getD h.books }, ops)

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- A deposit puts what it says, into the funding order's first account if
it lists one, and changes no record, no share and no holding. -/
theorem depositIn_moved (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (order : FundingOrder Account) (amount : ℕ) :
    let refunded := h.depositIn order amount
    Moved h refunded.1 refunded.2 (refunded.2.map Books.Op.deposited).sum 0 ∧
      refunded.1.books.records = h.books.records ∧ refunded.1.books.holdings.lots = h.books.holdings.lots ∧
      refunded.1.books.holdings.holding = h.books.holdings.holding ∧ refunded.1.register = h.register ∧
      refunded.1.facts = h.facts ∧ refunded.1.heirs = h.heirs := by
  intro refunded
  cases first : order.accounts.head? with
  | none =>
    have is : refunded = (h, []) := by simp [refunded, depositIn, first, Books.run]
    rw [is]
    exact ⟨Moved.refl h, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some account =>
    have ran : h.books.run [.deposit account amount] = some (h.books.deposit account amount, 0) := by
      simp [Books.run, Books.step, Change.zero_add']
    have is : refunded = ({ h with books := h.books.deposit account amount }, [.deposit account amount]) := by
      simp [refunded, depositIn, first, ran]
    rw [is]
    exact ⟨⟨Books.Recorded.of_run h.register ran fun _ _ => rfl, by simp [Books.Op.acquires],
      by simp [Books.Op.deposited], by simp [Books.Op.withdrawn], rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- What spending leaves unpaid is never more than was due. -/
theorem spend_unpaid_le (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (order : FundingOrder Account) (due : ℕ) : (h.spend order due).2.2 ≤ due :=
  (h.spend_moved order due).2.1

/-- The accounts a history deposits into, each once, in the order first deposited into. -/
def sourcesOf (ops : List (Books.Op Jurisdiction Person Account Security)) : List Account :=
  (ops.filterMap fun
    | .deposit account _ => some account
    | _ => none).dedup

/-- **Pay `due` first from the month's income, then from the accounts `order` lists** (`spend`): each
of the accounts `sources` (those the income was deposited into, in the order it was paid, but for
those the order does not list) gives what it holds above `floor`, its cash before the income, or what is
still due, whichever is less; the order pays what is left. What is left of the income stays in the
account it was paid into. Gives the household after, the withdrawals and what is left unpaid. With no
income (`sources = []`) this is `spend`. -/
def spendFrom (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (order : FundingOrder Account)
    (floor : Account → ℕ) (sources : List Account) (due : ℕ) (method : FundingMethod := .ordered) :
    Household Jurisdiction Person Account Security Wrapper Status Item Carry × List (Books.Op Jurisdiction Person Account Security) × ℕ :=
  let draw := h.books.fundAbove floor (sources.filter fun account => decide (account ∈ order.accounts)) due
  let income : Household Jurisdiction Person Account Security Wrapper Status Item Carry :=
    { h with books := ((h.books.run draw.1).map (·.1)).getD h.books }
  let rest := income.spend order draw.2 method
  (rest.1, draw.1 ++ rest.2.1, rest.2.2)

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- **With no income, spending is as it was.** -/
theorem spendFrom_nil (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (order : FundingOrder Account)
    (floor : Account → ℕ) (due : ℕ) (method : FundingMethod := .ordered) :
    h.spendFrom order floor [] due method = h.spend order due method := by
  simp [spendFrom, Books.fundAbove, Books.run]

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
theorem sourcesOf_nodup (ops : List (Books.Op Jurisdiction Person Account Security)) :
    (sourcesOf ops).Nodup := List.nodup_dedup _

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- Spending from the income first withdraws what was due less what is left unpaid, never more than
was due, and realizes nothing. Facts, heirs and holdings stay. The income's accounts are each listed once. -/
theorem spendFrom_moved (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (order : FundingOrder Account)
    (floor : Account → ℕ) (sources : List Account) (once : sources.Nodup) (due : ℕ) (method : FundingMethod := .ordered) :
    let spent := h.spendFrom order floor sources due method
    Moved h spent.1 spent.2.1 0 (due - spent.2.2) ∧ spent.2.2 ≤ due ∧ spent.1.facts = h.facts ∧
      spent.1.heirs = h.heirs ∧ spent.1.books.holdings.holding = h.books.holdings.holding := by
  intro spent
  set xs := sources.filter fun account => decide (account ∈ order.accounts) with xs_def
  obtain ⟨after, ran, -, -, -, -⟩ := h.books.run_fundAbove floor xs (once.filter _) due
  have paid := h.books.fundAbove_paid floor xs due
  have withdraws := h.books.fundAbove_withdraws floor xs due
  let income : Household Jurisdiction Person Account Security Wrapper Status Item Carry :=
    { h with books := ((h.books.run (h.books.fundAbove floor xs due).1).map (·.1)).getD h.books }
  have books : income.books = after := by simp [income, ran]
  have moved₁ : Moved h income (h.books.fundAbove floor xs due).1 0 ((h.books.fundAbove floor xs due).1.map Books.Op.withdrawn).sum := by
    refine ⟨?_, fun op mem => ?_, List.sum_eq_zero fun x mem => ?_, rfl, rfl⟩
    · rw [books]
      exact Books.Recorded.of_run h.register ran fun _ _ => rfl
    · obtain ⟨_, _, rfl⟩ := withdraws op mem
      exact rfl
    · obtain ⟨op, op_mem, rfl⟩ := List.mem_map.mp mem
      obtain ⟨_, _, rfl⟩ := withdraws op op_mem
      rfl
  have holding₁ : income.books.holdings.holding = h.books.holdings.holding := by
    rw [books]
    refine Books.holding_run _ _ _ _ ran fun op mem holding is => ?_
    obtain ⟨_, _, rfl⟩ := withdraws op mem
    cases is
  obtain ⟨moved₂, le, facts₂, heirs₂, holding₂⟩ := income.spend_moved order (h.books.fundAbove floor xs due).2 method
  have is : spent = ((income.spend order (h.books.fundAbove floor xs due).2 method).1,
      (h.books.fundAbove floor xs due).1 ++ (income.spend order (h.books.fundAbove floor xs due).2 method).2.1,
      (income.spend order (h.books.fundAbove floor xs due).2 method).2.2) := rfl
  rw [is]
  dsimp only
  refine ⟨(moved₁.trans moved₂).congr (by omega) (by omega), by omega, facts₂, heirs₂, holding₂.trans holding₁⟩

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- Spending from the income first, in the order, changes no record, no register and no share, and
touches no account the order does not list. -/
theorem spendFrom_books (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (order : FundingOrder Account)
    (floor : Account → ℕ) (sources : List Account) (once : sources.Nodup) (due : ℕ) :
    let spent := h.spendFrom order floor sources due
    spent.1.books.records = h.books.records ∧ spent.1.books.holdings.lots = h.books.holdings.lots ∧
      spent.1.register = h.register ∧
      ∀ account ∉ order.accounts, spent.1.books.holdings.cash account = h.books.holdings.cash account := by
  intro spent
  set xs := sources.filter fun account => decide (account ∈ order.accounts) with xs_def
  obtain ⟨after, ran, lots, records, kept, -⟩ := h.books.run_fundAbove floor xs (once.filter _) due
  let income : Household Jurisdiction Person Account Security Wrapper Status Item Carry :=
    { h with books := ((h.books.run (h.books.fundAbove floor xs due).1).map (·.1)).getD h.books }
  have books : income.books = after := by simp [income, ran]
  obtain ⟨funded, ran₂, lots₂, records₂, kept₂, -⟩ :=
    Books.run_fund income.books order.accounts order.once (h.books.fundAbove floor xs due).2
  have spent_books : spent.1.books = funded := by simp [spent, spendFrom, Household.spend, Books.fundBy, ran₂, income, xs]
  refine ⟨?_, ?_, rfl, fun account out => ?_⟩
  · rw [spent_books, records₂, books, records]
  · rw [spent_books, lots₂, books, lots]
  · rw [spent_books, kept₂ account out, books, kept account (fun found => out (by
      have := (List.mem_filter.mp found).2
      simpa using this))]

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- Spending from the income first, by any method, touches no account the order does not list. -/
theorem spendFrom_reserved (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (order : FundingOrder Account)
    (floor : Account → ℕ) (sources : List Account) (once : sources.Nodup) (due : ℕ) (method : FundingMethod) :
    ∀ account ∉ order.accounts, (h.spendFrom order floor sources due method).1.books.holdings.cash account =
      h.books.holdings.cash account := by
  intro account out
  set xs := sources.filter fun account => decide (account ∈ order.accounts) with xs_def
  obtain ⟨after, ran, -, -, kept, -⟩ := h.books.run_fundAbove floor xs (once.filter _) due
  let income : Household Jurisdiction Person Account Security Wrapper Status Item Carry :=
    { h with books := ((h.books.run (h.books.fundAbove floor xs due).1).map (·.1)).getD h.books }
  have books : income.books = after := by simp [income, ran]
  obtain ⟨funded, ran₂, kept₂, -⟩ := income.books.run_fundBy method order (h.books.fundAbove floor xs due).2
  have spent_books : (h.spendFrom order floor sources due method).1.books = funded := by
    simp [spendFrom, Household.spend, ran₂, income, xs]
  rw [spent_books, kept₂ account out, books, kept account (fun found => out (by
    have := (List.mem_filter.mp found).2
    simpa using this))]

/-- **Make the contributions `cs` on `date`**: each moves as much of its amount
as its source holds into its plan, never refused, reported to the plan's
owners. Gives the household after, the history, the payments and what was
moved in all. -/
def contribute (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (date : Date) :
    List (Contribution Account) →
      Household Jurisdiction Person Account Security Wrapper Status Item Carry ×
        List (Books.Op Jurisdiction Person Account Security) × List (Payment Person Account Item) × ℕ
  | [] => (h, [], [], 0)
  | c :: rest =>
    let drawn := h.spend ⟨[c.source], List.nodup_singleton _⟩ c.amount
    let moved := c.amount - drawn.2.2
    let put := drawn.1.depositIn ⟨[c.plan], List.nodup_singleton _⟩ moved
    let later := put.1.contribute date rest
    (later.1, drawn.2.1 ++ put.2 ++ later.2.1,
      ((h.books.holdings.holding c.plan).ownership.divide moved).map (fun o => ⟨o.1, date, c.plan, o.2, .contributed⟩) ++
        later.2.2.1, moved + later.2.2.2)

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- **Contributions move cash between the household's accounts**: they
deposit and withdraw exactly what they moved, realize nothing and pay nothing
in; facts, heirs and holdings stay. -/
theorem contribute_moved (date : Date) : ∀ (cs : List (Contribution Account))
    (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry),
    let given := h.contribute date cs
    Moved h given.1 given.2.1 given.2.2.2 given.2.2.2 ∧ (given.2.2.1.map Payment.paidIn).sum = 0 ∧
      given.1.facts = h.facts ∧ given.1.heirs = h.heirs ∧ given.1.books.holdings.holding = h.books.holdings.holding
  | [], h => ⟨Moved.refl h, rfl, rfl, rfl, rfl⟩
  | c :: rest, h => by
    obtain ⟨moved₁, -, facts₁, heirs₁, holding₁⟩ := h.spend_moved ⟨[c.source], List.nodup_singleton _⟩ c.amount
    obtain ⟨moved₂, -, -, holding₂, -, facts₂, heirs₂⟩ :=
      (h.spend ⟨[c.source], List.nodup_singleton _⟩ c.amount).1.depositIn_moved ⟨[c.plan], List.nodup_singleton _⟩
        (c.amount - (h.spend ⟨[c.source], List.nodup_singleton _⟩ c.amount).2.2)
    obtain ⟨moved₃, paidIn, facts₃, heirs₃, holding₃⟩ := contribute_moved date rest
      ((h.spend ⟨[c.source], List.nodup_singleton _⟩ c.amount).1.depositIn ⟨[c.plan], List.nodup_singleton _⟩
        (c.amount - (h.spend ⟨[c.source], List.nodup_singleton _⟩ c.amount).2.2)).1
    have deposited : ((Household.depositIn (h.spend ⟨[c.source], List.nodup_singleton _⟩ c.amount).1
        ⟨[c.plan], List.nodup_singleton _⟩ (c.amount - (h.spend ⟨[c.source], List.nodup_singleton _⟩ c.amount).2.2)).2.map
          Books.Op.deposited).sum = c.amount - (h.spend ⟨[c.source], List.nodup_singleton _⟩ c.amount).2.2 := by
      simp [Household.depositIn, Books.Op.deposited]
    rw [deposited] at moved₂
    refine ⟨by simpa [contribute, Nat.add_comm] using (moved₁.trans moved₂).trans moved₃, ?_, ?_, ?_, ?_⟩
    · simp only [contribute, List.map_append, List.sum_append, paidIn, Nat.add_zero]
      refine List.sum_eq_zero fun x mem => ?_
      obtain ⟨p, found, rfl⟩ := List.mem_map.mp mem
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp found
      rfl
    · simp only [contribute]; rw [facts₃, facts₂, facts₁]
    · simp only [contribute]; rw [heirs₃, heirs₂, heirs₁]
    · simp only [contribute]; rw [holding₃, holding₂, holding₁]

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- The payments a history's withdrawals make pay out what it withdraws. -/
theorem drawn_amount (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (price : Security → ℕ) (date : Date) :
    ∀ ops : List (Books.Op Jurisdiction Person Account Security),
      ((h.drawn (Item := Item) price date ops).map (·.amount)).sum = (ops.map Books.Op.withdrawn).sum
  | [] => rfl
  | op :: rest => by
    have later := drawn_amount h price date rest
    simp only [drawn, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at later ⊢
    rw [later]
    cases op with
    | withdraw account amount =>
      have := ((h.books.holdings.holding account).ownership.divide_whole amount).2.2
      simp only [List.map_map, Books.Op.withdrawn]
      exact congrArg (· + _) this
    | _ => simp [Books.Op.withdrawn]

/-- **Make the withdrawals `ws` on `date`**, at `price`: each whose plan holds
its gross in cash is paid out of it whole to the plan's owners, each reported
a withdrawal of their part (`drawn`); of it the payer withholds what it says
toward each country (`Withdrawal.withholdings`), which leaves the household,
and deposits the rest in its account (`Withdrawal.net`). One its plan cannot
pay in full is not made, as the payer pays a gross or nothing. Never refused.
Gives the household after, the history, the payments, what was withheld and
what was withdrawn, gross, in all. -/
def withdraw (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (price : Security → ℕ)
    (date : Date) :
    List (Withdrawal Jurisdiction Account) →
      Household Jurisdiction Person Account Security Wrapper Status Item Carry ×
        List (Books.Op Jurisdiction Person Account Security) × List (Payment Person Account Item) ×
          List (Withheld Jurisdiction Person) × ℕ
  | [] => (h, [], [], [], 0)
  | w :: rest =>
    if w.amount ≤ h.books.holdings.cash w.plan then
      let drawn := h.spend ⟨[w.plan], List.nodup_singleton _⟩ w.amount
      let put := drawn.1.depositIn ⟨[w.account], List.nodup_singleton _⟩ w.net
      let later := put.1.withdraw price date rest
      (later.1, drawn.2.1 ++ put.2 ++ later.2.1, h.drawn price date drawn.2.1 ++ later.2.2.1,
        w.withholdings (h.books.holdings.holding w.plan).ownership date ++ later.2.2.2.1, w.amount + later.2.2.2.2)
    else h.withdraw price date rest

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- **A withdrawal's gross is what it deposits and what is withheld from it.**
The withdrawals withdraw exactly what they paid out, gross, and report it
paid to the plans' owners, paying nothing in; they deposit it but for what was
withheld; they realize nothing; facts, heirs and holdings stay. -/
theorem withdraw_moved (price : Security → ℕ) (date : Date) : ∀ (ws : List (Withdrawal Jurisdiction Account))
    (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry),
    let taken := h.withdraw price date ws
    Moved h taken.1 taken.2.1 (taken.2.1.map Books.Op.deposited).sum taken.2.2.2.2 ∧
      (taken.2.1.map Books.Op.deposited).sum + (taken.2.2.2.1.map (·.amount)).sum = taken.2.2.2.2 ∧
      (taken.2.2.1.map (·.amount)).sum = taken.2.2.2.2 ∧ (taken.2.2.1.map Payment.paidIn).sum = 0 ∧
      taken.1.facts = h.facts ∧ taken.1.heirs = h.heirs ∧ taken.1.books.holdings.holding = h.books.holdings.holding
  | [], h => ⟨Moved.refl h, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | w :: rest, h => by
    by_cases held : w.amount ≤ h.books.holdings.cash w.plan
    · have unpaid : (h.spend ⟨[w.plan], List.nodup_singleton _⟩ w.amount).2.2 = 0 := by
        simp only [spend, Books.fundBy, Books.fund_unpaid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      obtain ⟨moved₁, -, facts₁, heirs₁, holding₁⟩ := h.spend_moved ⟨[w.plan], List.nodup_singleton _⟩ w.amount
      rw [unpaid, Nat.sub_zero] at moved₁
      obtain ⟨moved₂, -, -, holding₂, -, facts₂, heirs₂⟩ :=
        (h.spend ⟨[w.plan], List.nodup_singleton _⟩ w.amount).1.depositIn_moved ⟨[w.account], List.nodup_singleton _⟩
          w.net
      obtain ⟨moved₃, net₃, gross₃, paidIn₃, facts₃, heirs₃, holding₃⟩ := withdraw_moved price date rest
        ((h.spend ⟨[w.plan], List.nodup_singleton _⟩ w.amount).1.depositIn ⟨[w.account], List.nodup_singleton _⟩
          w.net).1
      have deposited : ((Household.depositIn (h.spend ⟨[w.plan], List.nodup_singleton _⟩ w.amount).1
          ⟨[w.account], List.nodup_singleton _⟩ w.net).2.map Books.Op.deposited).sum = w.net := by
        simp [Household.depositIn, Books.Op.deposited]
      have paid := h.drawn_amount (Item := Item) price date (h.spend ⟨[w.plan], List.nodup_singleton _⟩ w.amount).2.1
      rw [moved₁.2.2.2.1] at paid
      have split := w.gross (h.books.holdings.holding w.plan).ownership date
      have whole := (moved₁.trans moved₂).trans moved₃
      simp only [withdraw, held, ↓reduceIte]
      refine ⟨whole.congr whole.2.2.1.symm (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have spent : ((h.spend ⟨[w.plan], List.nodup_singleton _⟩ w.amount).2.1.map Books.Op.deposited).sum = 0 :=
          moved₁.2.2.1
        simp only [List.map_append, List.sum_append, spent, deposited]
        omega
      · simp only [List.map_append, List.sum_append, paid]
        omega
      · simp only [List.map_append, List.sum_append, drawn_paidIn, paidIn₃]
      · rw [facts₃, facts₂, facts₁]
      · rw [heirs₃, heirs₂, heirs₁]
      · rw [holding₃, holding₂, holding₁]
    · simp only [withdraw, held, ↓reduceIte]
      exact withdraw_moved price date rest h

/-- **Pay each of `dues` in turn**, from the accounts `order` lists, on its
day, at `quote`: what is due is withdrawn as spending is (`spend`), and what is
left unpaid is reported; a balance the country refunds is deposited in the
order's first account (`depositIn`). Never refused. Gives the household after,
the history, the withdrawals as payments to the accounts' owners, and each
payment as made. -/
def payTaxes (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (order : FundingOrder Account)
    (quote : Date → Security → ℕ) :
    List (TaxDue Jurisdiction) →
      Household Jurisdiction Person Account Security Wrapper Status Item Carry ×
        List (Books.Op Jurisdiction Person Account Security) × List (Payment Person Account Item) × List (TaxPaid Jurisdiction)
  | [] => (h, [], [], [])
  | d :: rest =>
    let spent := h.spend order d.amount.toNat
    let refunded := spent.1.depositIn order (-d.amount).toNat
    let later := refunded.1.payTaxes order quote rest
    (later.1, spent.2.1 ++ refunded.2 ++ later.2.1, h.drawn (quote d.date) d.date spent.2.1 ++ later.2.2.1,
      ⟨d, ⟨d.amount.toNat - spent.2.2, spent.2.2⟩, (refunded.2.map Books.Op.deposited).sum⟩ :: later.2.2.2)

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- **Paying tax moves only cash.** The history withdraws what was paid and
deposits what was refunded, and changes no record, no share, no holding, the
register, facts and heirs. Each payment is what was due, in order: what was
paid and left unpaid add up to it, and a balance refunded is deposited whole
if the order names an account. -/
theorem payTaxes_moved (order : FundingOrder Account) (quote : Date → Security → ℕ) :
    ∀ (dues : List (TaxDue Jurisdiction)) (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry),
      let paid := h.payTaxes order quote dues
      Moved h paid.1 paid.2.1 (paid.2.2.2.map (·.refunded)).sum (paid.2.2.2.map (·.spent.paid)).sum ∧
        paid.1.books.records = h.books.records ∧ paid.1.books.holdings.lots = h.books.holdings.lots ∧
        paid.1.books.holdings.holding = h.books.holdings.holding ∧ paid.1.register = h.register ∧
        paid.1.facts = h.facts ∧ paid.1.heirs = h.heirs ∧ paid.2.2.2.map (·.owed) = dues ∧
        ∀ p ∈ paid.2.2.2, p.spent.due = p.owed.amount.toNat ∧
          (order.accounts ≠ [] → p.refunded = (-p.owed.amount).toNat)
  | [], h => ⟨Moved.refl h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [payTaxes]⟩
  | d :: rest, h => by
    obtain ⟨moved₁, unpaid, facts₁, heirs₁, holding₁⟩ := h.spend_moved order d.amount.toNat
    obtain ⟨funded, ran, lots₁, records₁, -⟩ := Books.run_fund h.books order.accounts order.once d.amount.toNat
    have books₁ : (h.spend order d.amount.toNat).1.books = funded := by simp [Household.spend, Books.fundBy, ran]
    obtain ⟨moved₂, records₂, lots₂, holding₂, register₂, facts₂, heirs₂⟩ :=
      (h.spend order d.amount.toNat).1.depositIn_moved order (-d.amount).toNat
    obtain ⟨moved₃, records₃, lots₃, holding₃, register₃, facts₃, heirs₃, owed₃, each₃⟩ :=
      payTaxes_moved order quote rest ((h.spend order d.amount.toNat).1.depositIn order (-d.amount).toNat).1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ((moved₁.trans moved₂).trans moved₃).congr ?_ ?_ <;>
        simp only [payTaxes, List.map_cons, List.sum_cons] <;> omega
    · simp only [payTaxes]; rw [records₃, records₂, books₁, records₁]
    · simp only [payTaxes]; rw [lots₃, lots₂, books₁, lots₁]
    · simp only [payTaxes]; rw [holding₃, holding₂, holding₁]
    · simp only [payTaxes]; rw [register₃, register₂]; rfl
    · simp only [payTaxes]; rw [facts₃, facts₂, facts₁]
    · simp only [payTaxes]; rw [heirs₃, heirs₂, heirs₁]
    · simp only [payTaxes, List.map_cons, owed₃]
    · intro p mem
      simp only [payTaxes, List.mem_cons] at mem
      rcases mem with rfl | mem
      · refine ⟨by simp only [Spent.due]; omega, fun named => ?_⟩
        obtain ⟨first, others, is⟩ := List.exists_cons_of_ne_nil named
        simp [Household.depositIn, is, Books.Op.deposited]
      · exact each₃ p mem

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- Paying tax pays nothing in to anyone: its payments are withdrawals. -/
theorem payTaxes_paidIn (order : FundingOrder Account) (quote : Date → Security → ℕ) :
    ∀ (dues : List (TaxDue Jurisdiction)) (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry),
      ((h.payTaxes order quote dues).2.2.1.map Payment.paidIn).sum = 0
  | [], h => rfl
  | d :: rest, h => by
    simp only [payTaxes, List.map_append, List.sum_append, drawn_paidIn, payTaxes_paidIn order quote rest, Nat.add_zero]

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- **Paying tax touches no account the order does not list**: each keeps its
cash. -/
theorem payTaxes_reserved (order : FundingOrder Account) (quote : Date → Security → ℕ) :
    ∀ (dues : List (TaxDue Jurisdiction)) (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
      (account : Account), account ∉ order.accounts →
        (h.payTaxes order quote dues).1.books.holdings.cash account = h.books.holdings.cash account
  | [], _, _, _ => rfl
  | d :: rest, h, account, out => by
    obtain ⟨funded, ran, -, -, kept, -⟩ := Books.run_fund h.books order.accounts order.once d.amount.toNat
    have spent : (h.spend order d.amount.toNat).1.books = funded := by simp [Household.spend, Books.fundBy, ran]
    have deposited : ((h.spend order d.amount.toNat).1.depositIn order (-d.amount).toNat).1.books.holdings.cash account =
        (h.spend order d.amount.toNat).1.books.holdings.cash account := by
      cases first : order.accounts.head? with
      | none => simp [Household.depositIn, first, Books.run]
      | some other =>
        have : account ≠ other := fun same => out (same ▸ List.mem_of_mem_head? first)
        simp [Household.depositIn, first, Books.run, Books.step, Books.deposit, Holdings.deposit, this]
    simp only [payTaxes]
    rw [payTaxes_reserved order quote rest _ account out, deposited, spent, kept account out]

/-- **Pay each of `dues` in turn, first from the month's income** (`spendFrom`), then as `payTaxes`: what
is due is withdrawn from the accounts `sources` above `floor`, then from the order; what is left unpaid
is reported; a balance the country refunds is deposited in the order's first account, and counts as
that account's income if it is one of the `sources`. With no income this is `payTaxes`. -/
def payTaxesFrom (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (order : FundingOrder Account)
    (quote : Date → Security → ℕ) (floor : Account → ℕ) (sources : List Account) :
    List (TaxDue Jurisdiction) →
      Household Jurisdiction Person Account Security Wrapper Status Item Carry ×
        List (Books.Op Jurisdiction Person Account Security) × List (Payment Person Account Item) × List (TaxPaid Jurisdiction)
  | [] => (h, [], [], [])
  | d :: rest =>
    let spent := h.spendFrom order floor sources d.amount.toNat
    let refunded := spent.1.depositIn order (-d.amount).toNat
    let later := refunded.1.payTaxesFrom order quote floor sources rest
    (later.1, spent.2.1 ++ refunded.2 ++ later.2.1, h.drawn (quote d.date) d.date spent.2.1 ++ later.2.2.1,
      ⟨d, ⟨d.amount.toNat - spent.2.2, spent.2.2⟩, (refunded.2.map Books.Op.deposited).sum⟩ :: later.2.2.2)

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- **With no income, paying tax is as it was.** -/
theorem payTaxesFrom_nil (order : FundingOrder Account) (quote : Date → Security → ℕ) (floor : Account → ℕ) :
    ∀ (dues : List (TaxDue Jurisdiction)) (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry),
      h.payTaxesFrom order quote floor [] dues = h.payTaxes order quote dues
  | [], h => rfl
  | d :: rest, h => by
    simp only [payTaxesFrom, payTaxes, spendFrom_nil, payTaxesFrom_nil order quote floor rest]

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- **Paying tax from the income first moves only cash**, as `payTaxes_moved` says of paying from the
order. -/
theorem payTaxesFrom_moved (order : FundingOrder Account) (quote : Date → Security → ℕ) (floor : Account → ℕ)
    (sources : List Account) (once : sources.Nodup) :
    ∀ (dues : List (TaxDue Jurisdiction)) (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry),
      let paid := h.payTaxesFrom order quote floor sources dues
      Moved h paid.1 paid.2.1 (paid.2.2.2.map (·.refunded)).sum (paid.2.2.2.map (·.spent.paid)).sum ∧
        paid.1.books.records = h.books.records ∧ paid.1.books.holdings.lots = h.books.holdings.lots ∧
        paid.1.books.holdings.holding = h.books.holdings.holding ∧ paid.1.register = h.register ∧
        paid.1.facts = h.facts ∧ paid.1.heirs = h.heirs ∧ paid.2.2.2.map (·.owed) = dues ∧
        (∀ p ∈ paid.2.2.2, p.spent.due = p.owed.amount.toNat ∧
          (order.accounts ≠ [] → p.refunded = (-p.owed.amount).toNat)) ∧
        ∀ account ∉ order.accounts, paid.1.books.holdings.cash account = h.books.holdings.cash account
  | [], h => ⟨Moved.refl h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [payTaxesFrom], fun _ _ => rfl⟩
  | d :: rest, h => by
    obtain ⟨moved₁, unpaid, facts₁, heirs₁, holding₁⟩ := h.spendFrom_moved order floor sources once d.amount.toNat
    obtain ⟨records₁, lots₁, register₁, kept₁⟩ := h.spendFrom_books order floor sources once d.amount.toNat
    obtain ⟨moved₂, records₂, lots₂, holding₂, register₂, facts₂, heirs₂⟩ :=
      (h.spendFrom order floor sources d.amount.toNat).1.depositIn_moved order (-d.amount).toNat
    obtain ⟨moved₃, records₃, lots₃, holding₃, register₃, facts₃, heirs₃, owed₃, each₃, kept₃⟩ :=
      payTaxesFrom_moved order quote floor sources once rest
        ((h.spendFrom order floor sources d.amount.toNat).1.depositIn order (-d.amount).toNat).1
    have deposited : ∀ account ∉ order.accounts,
        ((h.spendFrom order floor sources d.amount.toNat).1.depositIn order (-d.amount).toNat).1.books.holdings.cash account =
          (h.spendFrom order floor sources d.amount.toNat).1.books.holdings.cash account := by
      intro account out
      cases first : order.accounts.head? with
      | none => simp [Household.depositIn, first, Books.run]
      | some other =>
        have : account ≠ other := fun same => out (same ▸ List.mem_of_mem_head? first)
        simp [Household.depositIn, first, Books.run, Books.step, Books.deposit, Holdings.deposit, this]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ((moved₁.trans moved₂).trans moved₃).congr ?_ ?_ <;>
        simp only [payTaxesFrom, List.map_cons, List.sum_cons] <;> omega
    · simp only [payTaxesFrom]; rw [records₃, records₂, records₁]
    · simp only [payTaxesFrom]; rw [lots₃, lots₂, lots₁]
    · simp only [payTaxesFrom]; rw [holding₃, holding₂, holding₁]
    · simp only [payTaxesFrom]; rw [register₃, register₂, register₁]
    · simp only [payTaxesFrom]; rw [facts₃, facts₂, facts₁]
    · simp only [payTaxesFrom]; rw [heirs₃, heirs₂, heirs₁]
    · simp only [payTaxesFrom, List.map_cons, owed₃]
    · intro p mem
      simp only [payTaxesFrom, List.mem_cons] at mem
      rcases mem with rfl | mem
      · refine ⟨by simp only [Spent.due]; omega, fun named => ?_⟩
        obtain ⟨first, others, is⟩ := List.exists_cons_of_ne_nil named
        simp [Household.depositIn, is, Books.Op.deposited]
      · exact each₃ p mem
    · intro account out
      simp only [payTaxesFrom]
      rw [kept₃ account out, deposited account out, kept₁ account out]

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- Paying tax from the income first pays nothing in to anyone. -/
theorem payTaxesFrom_paidIn (order : FundingOrder Account) (quote : Date → Security → ℕ) (floor : Account → ℕ)
    (sources : List Account) :
    ∀ (dues : List (TaxDue Jurisdiction)) (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry),
      ((h.payTaxesFrom order quote floor sources dues).2.2.1.map Payment.paidIn).sum = 0
  | [], h => rfl
  | d :: rest, h => by
    simp only [payTaxesFrom, List.map_append, List.sum_append, drawn_paidIn, payTaxesFrom_paidIn order quote floor sources rest, Nat.add_zero]

omit [FinEnum Person] [FinEnum Account] in
/-- Settling moves the books by its matches, which bring nothing in. Facts,
heirs and holdings stay. -/
theorem settle_moved (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (identical : Jurisdiction → Security → Security → Bool)
    (date : Date) :
    let settled := h.settle law identical date
    Moved h settled.1 settled.2 0 0 ∧ settled.1.facts = h.facts ∧ settled.1.heirs = h.heirs ∧
      settled.1.books.holdings.holding = h.books.holdings.holding := by
  intro settled
  obtain ⟨⟨books, register, ops⟩, ran⟩ :=
    Option.isSome_iff_exists.mp (Books.settleAll_isSome (h.matching law identical) date (FinEnum.toList Jurisdiction) h.books h.register)
  have is : settled = ({ h with books, register }, ops) := by simp [settled, settle, ran]
  obtain ⟨recorded, holdings⟩ := Books.settleAll_recorded (h.matching law identical) date _ _ _ _ _ _ ran
  have shapes := Books.settleAll_ops (h.matching law identical) date _ _ _ _ _ _ ran
  rw [is]
  refine ⟨⟨recorded, fun op mem => ?_, List.sum_eq_zero fun x mem => ?_, List.sum_eq_zero fun x mem => ?_, rfl⟩, rfl,
    rfl, by simp [holdings]⟩
  · rcases shapes op mem with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact rfl
  · obtain ⟨op, op_mem, rfl⟩ := List.mem_map.mp mem
    rcases shapes op op_mem with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> rfl
  · obtain ⟨op, op_mem, rfl⟩ := List.mem_map.mp mem
    rcases shapes op op_mem with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> rfl

/-- A life event moves the books by its history, which brings nothing in and
sends nothing out. The facts are as it leaves them, the heirs stay, and only
a death changes how an account is held. -/
theorem live_moved (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (quote : Date → Security → ℕ) (exchange : Date → Jurisdiction → ℕ → ℕ) (e : LifeEvent Person Status) :
    let lived := h.live law quote exchange e
    Moved h lived.1 lived.2 0 0 ∧ lived.1.facts = e.apply h.facts ∧ lived.1.heirs = h.heirs ∧
      (e.kind ≠ .died → lived.1.books.holdings.holding = h.books.holdings.holding) := by
  intro lived
  obtain ⟨-, opsNot, recorded, facts, heirs, forbidden, -⟩ := h.live_spec law quote exchange e
  have inside : ∀ op ∈ lived.2, op.deposited = 0 ∧ op.withdrawn = 0 ∧ (∀ j, op.received j = 0) ∧
      ∀ of, op.acquires of = false := by
    intro op mem
    by_cases died : e.kind = .died
    · obtain ⟨after, ops', is, -, each, -⟩ := h.die_spec law (quote e.date) (exchange e.date) e.date e.person
      have same : lived.2 = ops' := by simp [lived, live, died, is]
      rw [same] at mem
      exact each op mem
    · rw [opsNot died] at mem
      simp at mem
  have none : ∀ f : Books.Op Jurisdiction Person Account Security → ℕ, (∀ op ∈ lived.2, f op = 0) →
      (lived.2.map f).sum = 0 := fun f each => List.sum_eq_zero fun x mem => by
    obtain ⟨op, op_mem, rfl⟩ := List.mem_map.mp mem
    exact each op op_mem
  refine ⟨⟨recorded, fun op mem => (inside op mem).2.2.2 _,
    none _ fun op mem => (inside op mem).1, none _ fun op mem => (inside op mem).2.1, forbidden⟩, facts, heirs,
    fun not => ?_⟩
  rw [opsNot not] at recorded
  obtain ⟨_, ran, -⟩ := recorded
  simp only [Books.run, Option.some.injEq, Prod.mk.injEq] at ran
  rw [← ran.1]

/-- Each life event in turn moves the books by its history, which brings
nothing in and sends nothing out. The facts are as the events leave them, one
after another, the heirs stay, and a month with no death leaves every
account's holding as it was. -/
theorem liveAll_moved (law : Laws Jurisdiction Person Wrapper Status Rates year) (quote : Date → Security → ℕ) (exchange : Date → Jurisdiction → ℕ → ℕ) :
    ∀ (events : List (LifeEvent Person Status)) (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry),
      let lived := h.liveAll law quote exchange events
      Moved h lived.1 lived.2 0 0 ∧ lived.1.facts = events.foldl (fun facts e => e.apply facts) h.facts ∧
        lived.1.heirs = h.heirs ∧
        ((∀ e ∈ events, e.kind ≠ .died) → lived.1.books.holdings.holding = h.books.holdings.holding)
  | [], h => ⟨Moved.refl h, rfl, rfl, fun _ => rfl⟩
  | e :: rest, h => by
    obtain ⟨moved₁, facts₁, heirs₁, holding₁⟩ := h.live_moved law quote exchange e
    obtain ⟨moved₂, facts₂, heirs₂, holding₂⟩ := liveAll_moved law quote exchange rest (h.live law quote exchange e).1
    simp only [liveAll, List.foldl_cons]
    refine ⟨by simpa using moved₁.trans moved₂, by rw [facts₂, facts₁], heirs₂.trans heirs₁, fun none => ?_⟩
    rw [holding₂ fun e' mem => none e' (List.mem_cons_of_mem _ mem), holding₁ (none e List.mem_cons_self)]

end Household

end Merrillfront
