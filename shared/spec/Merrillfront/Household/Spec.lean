module

public import Merrillfront.Household.Register
public import Merrillfront.Law.Life
public import Merrillfront.Law.Treatment
public import Merrillfront.Law.TaxYear

/-!
# A household

Everything the spec knows about a household at a moment, as given and as its
life events and books have run since: each person's facts (whether they are a
member, whom they married, and what each country's law reads of them), whom
each person's share passes to when no spouse survives them, the books (the
holdings, with each account's wrapper and how it is held, and each country's
record of each person), and what each country keeps beside them
(`Register`). Nothing here checks the facts against the law or works them out
from families, wills or estates.

What a person's status and an account's wrapper are is the law's business
(`Law/Facts.lean` for the US and Canada), so a household takes their types as
parameters and looks inside neither.

A household is well formed by construction:

* Everyone a run can involve, and its accounts, are types, `Person` and
  `Account`, so a child not yet born is a person from the start. So every
  owner a holding names, and every heir, is a person of the run, and each
  person and each account is there once. Which persons are the household's
  members its facts say (`Facts.member`).
* An account's ownership names each owner once, and its weights are not all
  zero; a joint holding has at least two owners (`Ownership`, `Holding`).
* No one is their own heir (`heirs_alive`), nor their own spouse
  (`spouse_other`).
* Each country's record of each person agrees with the holdings
  (`Books.agrees`).

It also carries its plan (`Plan`): the essentials due each month, which the
step pays first and no policy can change, and the securities it never holds,
which the step never buys (`Simulator/Step/Spec.lean`); every payment to or
from each person (`Payment`), kept as the register keeps each gain realized,
which a year's returns read; what each person carries from one year's
returns to the next (`Carry`, whatever the tax engine carries: for the US
and Canada, `Law.Carry`); and each country's tax for each year it has
assessed (`Assessment`), with every payment toward it (`TaxPaid`) and every
amount withheld toward it at source (`Withheld`), which the next year's
instalments and the year's balance read.

So a household that breaks any of these cannot be written down, and no
theorem is needed to say it does not.
-/

@[expose] public section

namespace Merrillfront

/-- What a household has set for itself, which no step changes: the essentials
due each month, and the securities it never holds, such as a fund the US
would tax as a passive foreign investment company (whether a fund is one is
data about the fund, given). -/
structure Plan (Security : Type) where
  essentials : Month → ℕ := fun _ => 0
  forbidden : Security → Bool := fun _ => false

/-- What was due of one kind of spending, or of one payment: what was paid
and what was left unpaid. -/
structure Spent where
  paid : ℕ
  unpaid : ℕ
deriving DecidableEq, Repr

/-- What was due: what was paid and what was left unpaid. -/
def Spent.due (s : Spent) : ℕ := s.paid + s.unpaid

/-- **A country's tax for a year, as assessed**: what the year's returns owe,
the tax of the year before they refund, by what the year carries back, and
the base the next year's instalments are shares of, as the law reads the
year's returns (`Paying`). -/
structure Assessment where
  due : ℕ
  refund : ℕ
  base : ℕ
deriving DecidableEq, Repr

/-- **A payment due toward country `jurisdiction`'s tax for `year`**, on
`date`: an instalment on account, or the year's `balance`; `amount` is what is
due, negative for a balance the country refunds. -/
structure TaxDue (Jurisdiction : Type) where
  jurisdiction : Jurisdiction
  year : TaxYear
  date : Date
  balance : Bool
  amount : ℤ
deriving DecidableEq, Repr

/-- **A payment toward a tax, as made**: what was due, what was paid and left
unpaid of it, and what was refunded. -/
structure TaxPaid (Jurisdiction : Type) where
  owed : TaxDue Jurisdiction
  spent : Spent
  refunded : ℕ
deriving DecidableEq, Repr

/-- **What was paid on account of country `j`'s tax for `year`**, by the
payments `ps`: the instalments paid. -/
def TaxPaid.onAccount {Jurisdiction : Type} [DecidableEq Jurisdiction] (ps : List (TaxPaid Jurisdiction))
    (j : Jurisdiction) (year : TaxYear) : ℕ :=
  ((ps.filter fun p => p.owed.jurisdiction = j ∧ p.owed.year = year ∧ p.owed.balance = false).map (·.spent.paid)).sum

/-- **What is still owed on account of country `j`'s tax for `year`**, of
the payments `owed`: the instalments carried. -/
def TaxDue.onAccount {Jurisdiction : Type} [DecidableEq Jurisdiction] (owed : List (TaxDue Jurisdiction))
    (j : Jurisdiction) (year : TaxYear) : ℕ :=
  ((owed.filter fun d => d.jurisdiction = j ∧ d.year = year ∧ d.balance = false).map (·.amount.toNat)).sum

/-- What of a payment is still owed once made: what was left unpaid of it,
due again on `next`. -/
def TaxPaid.left {Jurisdiction : Type} (next : Date) (p : TaxPaid Jurisdiction) : Option (TaxDue Jurisdiction) :=
  if p.spent.unpaid = 0 then none else some { p.owed with amount := p.spent.unpaid, date := next }

/-- **Tax withheld at source** from a payment to `person` on `date`, `amount`
cents paid by the payer toward country `jurisdiction`'s tax for the year of
the date, on account of it. -/
structure Withheld (Jurisdiction Person : Type) where
  person : Person
  jurisdiction : Jurisdiction
  date : Date
  amount : ℕ
deriving DecidableEq, Repr

/-- **What was withheld toward country `j`'s tax for `year`**, by the
withholdings `ws`: those dated in the year. -/
def Withheld.toward {Jurisdiction Person : Type} [DecidableEq Jurisdiction] (ws : List (Withheld Jurisdiction Person))
    (j : Jurisdiction) (year : TaxYear) : ℕ :=
  ((ws.filter fun w => w.jurisdiction = j ∧ w.date.taxYear = year).map (·.amount)).sum

/-- **What was paid on account of country `j`'s tax for `year`**: the
instalments `paid` (`TaxPaid.onAccount`) and the amounts `withheld` toward
it. -/
def paidOnAccount {Jurisdiction Person : Type} [DecidableEq Jurisdiction] (paid : List (TaxPaid Jurisdiction))
    (withheld : List (Withheld Jurisdiction Person)) (j : Jurisdiction) (year : TaxYear) : ℕ :=
  TaxPaid.onAccount paid j year + Withheld.toward withheld j year

/-- A household: each person's facts and heirs, the books, what each country
keeps beside them, its plan, every payment to or from each person, of
payments described by `Item`, and what each person carries between years'
returns, `Carry`. -/
structure Household (Jurisdiction Person Account Security Wrapper Status Item Carry : Type) [DecidableEq Person]
    [DecidableEq Account] [DecidableEq Security] [Fintype Account] where
  /-- Each person's facts: whether they are a member, whom they married, and
  what each country's law reads of them. Only a life event changes them. -/
  facts : Person → Facts Person Status
  /-- Whom each person's share of an account held alone or in common passes
  to, and in what shares, when no spouse survives them: those of them who are
  members. A share held jointly passes to the surviving joint owners instead. -/
  heirs : Person → Ownership Person
  /-- No one is their own heir. -/
  heirs_alive : ∀ person, person ∉ (heirs person).members := by decide
  /-- No one is their own spouse. -/
  spouse_other : ∀ person, (facts person).spouse ≠ some person := by decide
  /-- The holdings, with each account's wrapper and holding, and each
  country's record of each person. -/
  books : Books Jurisdiction Person Account Security Wrapper
  /-- What each country keeps beside its records: acquisitions and losses
  still to be matched, and each person's gains realized. -/
  register : Books.Register Jurisdiction Person Account Security Wrapper
  /-- The essentials due each month, and the securities it never holds. -/
  plan : Plan Security := {}
  /-- Every payment to or from each person, in the order made. -/
  paid : List (Payment Person Account Item) := []
  /-- What each person carries from one year's returns to the next. Only the
  year's tax engine changes it. -/
  carried : Carry
  /-- Each country's tax for each year it has assessed; the opening gives the
  years before it. -/
  assessed : Jurisdiction → TaxYear → Option Assessment := fun _ _ => none
  /-- Every payment toward each country's tax, in the order made. -/
  taxPaid : List (TaxPaid Jurisdiction) := []
  /-- Each payment toward a country's tax that fell due and is still owed,
  what is left of it, in the order left: demanded again, first, the next month,
  each dated the first day of the month in which it is demanded again. -/
  owed : List (TaxDue Jurisdiction) := []
  /-- Every amount withheld at source toward each country's tax, in the order
  withheld. -/
  withheld : List (Withheld Jurisdiction Person) := []

end Merrillfront
