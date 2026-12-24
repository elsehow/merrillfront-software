module

public import Merrillfront.Simulator.Step.Rebalance
public import Merrillfront.Simulator.Tax.Spec
public import Merrillfront.Simulator.Death.Examples

/-!
# Worked examples

The invented household of `Household/Examples.lean`, Ada and Ben, spouses, US
citizens resident in Canada, and their children, run a month at a time from
November 2026, its books kept by the US and by Canada. Checking and the
brokerage are ordinary accounts Ada and Ben hold jointly, a quarter and three
quarters, the RRSP is Ada's and the TFSA Ben's. They hold one index fund. All
amounts are in cents.

* November: they buy 20 shares in the brokerage at $100.00, Ada 5 and Ben 15,
  and spend $1,000 on essentials.
* December: they sell 10 of them at $80.00, Ada 2.5 and Ben 7.5, for losses of
  $50 and $150, and spend $1,000.
* January: Ben buys 10 back in his TFSA at $85.00, inside the losses' period,
  and they spend $1,000. Settled at the month's end, the US defers both
  spouses' losses into Ben's TFSA shares, and Canada, which shelters a TFSA,
  denies them.
* February: their plan sets $3,000 of essentials, and they set out $500 of flexible
  spending from checking, which holds $3,000; and Ada dies on February 10,
  when a share is worth $120.00. The US steps up half of the brokerage's
  block; Canada rolls Ada's shares over to Ben.
-/

@[expose] public section

namespace Merrillfront.StepExamples

open Merrillfront Merrillfront.Law Merrillfront.HouseholdExamples Merrillfront.DeathExamples Merrillfront.Cast

set_option maxRecDepth 4000

/-- What comes from outside in a month, for this household. -/
abbrev Out := Outside Country Person Acct Fund Wrapper Status Rates Item

/-- What a policy chooses from, for this household. -/
abbrev Plan := Policy (Laws Country Person Wrapper Status Rates) (House) Out
  (Action Country Acct Fund (Person → Canada.GiftClaim Person)) (Reported Country Person Acct Item)

/-- Each country's law at the opening: 2026's as enacted, and any other year's
assumed to keep 2026's rules. -/
def law (year : TaxYear) : Laws Country Person Wrapper Status Rates year := fun
  | .us => if same : year = 2026 then same ▸ US.y2026 else US.y2026.assume year "2026 rules continue"
  | .canada => if same : year = 2026 then same ▸ Canada.y2026 else Canada.y2026.assume year "2026 rules continue"

/-- Which funds each country takes as identical: each only to itself. Whose
acquisitions count against a loss is read from the facts: Ada and Ben are
married, so each one's counts against the other's (s. 251.1(1)(a); Pub. 550). -/
def identical : Country → Fund → Fund → Bool := fun _ _ _ => false

/-- Which wrappers are plans, paying out only by a withdrawal the household
orders: an RRSP, an IRA, a 401(k) or 403(b), and a governmental §457(b) plan.
A TFSA or a Roth IRA is not one: each pays out by a withdrawal with nothing
withheld (`Plans.payout`). What each country requires withheld from a withdrawal is
its law's, Ada and Ben residing in British Columbia (`Plans.usCanada`). -/
def plans : Plans Country Wrapper :=
  { Plans.usCanada .us .canada (fun
      | .rrsp | .ira | .elective | .governmental => true
      | _ => false) .otherProvince with
    payout := fun
      | .tfsa | .rothIra _ _ _ => true
      | _ => false }

/-- When each was born: Ada on January 15, 1970, Ben on July 1, 1968, and their
children in 2010 and 2012; Eve, not yet born, in 2030. -/
def born : Person → Date
  | .ada => Date.mk 1970 1 15
  | .ben => Date.mk 1968 7 1
  | .cy => Date.mk 2010 3 1
  | .di => Date.mk 2012 9 1
  | .eve => Date.mk 2030 1 1

/-- The year's tax engine: the US's and Canada's returns, Ada and Ben filing
jointly every year (`Household.assess`). -/
def engine : Assess Country Person Acct Fund Wrapper Status Item (Person → Carry Acct)
    (Person → Canada.GiftClaim Person) Rates :=
  Household.assess .us .canada (fun _ law => law .us) (fun _ law => law .canada) born fun _ => true

/-- The essentials the household's plan sets: $1,000 a month from November
2026 to January 2027, and $3,000 in February. -/
def essentials (m : Month) : ℕ :=
  if m = (Date.mk 2027 2 1).toMonth then 3_000_00
  else if (Date.mk 2026 11 1).toMonth.index ≤ m.index ∧ m.index ≤ (Date.mk 2027 1 1).toMonth.index then 1_000_00
  else 0

/-- The household when the plan begins: $6,000 in checking, $3,000 in the
brokerage, $1,000 in the TFSA, and no shares. Its plan sets the essentials
above, and it never holds the growth fund, taken here to be a Canadian fund
the US would tax as a passive foreign investment company. -/
def opening : House :=
  { household inCanada held fun
      | .checking => 6_000_00
      | .brokerage => 3_000_00
      | .tfsa => 1_000_00
      | .rrsp => 0
    with plan := { essentials, forbidden := (· == .growth) } }

/-- November 2026, the plan's first month. -/
def november : Month := (Date.mk 2026 11 1).toMonth

/-- December 2026. -/
def december : Month := (Date.mk 2026 12 1).toMonth

/-- Spending is paid from checking alone. -/
def checkingOnly : FundingOrder Acct := ⟨[.checking], by decide⟩

/-- Paid from checking, then the brokerage. -/
def checkingThenBrokerage : FundingOrder Acct := ⟨[.checking, .brokerage], by decide⟩

/-- What the household does in month `t` of the plan: a basket, flexible
spending, and the funding order. The essentials are the plan's. -/
def plan : ℕ → Action Country Acct Fund (Person → Canada.GiftClaim Person)
  | 0 => { date := Date.mk 2026 11 2, buys := [{ account := .brokerage, security := .index, shares := 20 * Share.unit }], refundTo := .checking, feeFrom := .brokerage, funding := checkingOnly, elections := fun _ => {} }
  | 1 => { date := Date.mk 2026 12 14, sells := [⟨.brokerage, 0, 10 * Share.unit⟩], refundTo := .checking, feeFrom := .brokerage, funding := checkingOnly, elections := fun _ => {} }
  | 2 => { date := Date.mk 2027 1 4, buys := [{ account := .tfsa, security := .index, shares := 10 * Share.unit }], refundTo := .checking, feeFrom := .brokerage, funding := checkingOnly, elections := fun _ => {} }
  | 3 => { date := Date.mk 2027 2 1, flexible := 500_00, refundTo := .checking, feeFrom := .brokerage, funding := checkingOnly, elections := fun _ => {} }
  | 4 => { date := Date.mk 2027 3 1, flexible := 100_00, refundTo := .checking, feeFrom := .brokerage, funding := checkingThenBrokerage, elections := fun _ => {} }
  | _ => { date := Date.mk 2027 4 1, refundTo := .checking, feeFrom := .brokerage, funding := checkingOnly, elections := fun _ => {} }

/-- The policy follows the plan, by the month it is in. -/
def follow : Plan := fun soFar => plan soFar.past.length

/-- What comes from outside: a share's price each month, and Ada's death on
February 10, 2027. Ben, whom she married, survives her. In March he is paid
$4,000 of wages for work in Canada, into checking, and the index fund, a US
company's, pays a qualified dividend of 50 cents a share on the 20th. -/
def market : Scenario Out
  | 0 => { quote := fun _ _ => 100_00 * Share.unit, events := [] }
  | 1 => { quote := fun _ _ => 80_00 * Share.unit, events := [] }
  | 2 => { quote := fun _ _ => 85_00 * Share.unit, events := [] }
  | 3 => { quote := fun _ _ => 120_00 * Share.unit, events := [⟨.ada, Date.mk 2027 2 10, .died, by decide⟩] }
  | 4 => { quote := fun _ _ => 120_00 * Share.unit, events := [],
           pays := [{ person := .ben, date := Date.mk 2027 3 15, account := .checking, amount := 4_000_00, item := .wages false false }],
           payouts := [⟨Date.mk 2027 3 20, .index, 50 * Share.unit, .dividends true false true⟩] }
  | _ => { quote := fun _ _ => 120_00 * Share.unit, events := [] }

/-- Month `t` of the run, as it went. -/
abbrev month (t : ℕ) := Run.path (step plans identical engine) Outside.enact law follow november opening market t

/-- What month `t` reported. -/
abbrev report (t : ℕ) := (month t).report

/-- The household at the start of month `t`. -/
abbrev now (t : ℕ) := (Run.soFar (step plans identical engine) Outside.enact law follow november opening market t).household

/-- Each country's cash plus every member's cost there. -/
def worth (h : House) (j : Country) : ℕ :=
  h.books.holdings.totalCash + ((FinEnum.toList Person).map fun m => (h.books.records j m).basis).sum

/-! ## Month by month -/

/-- November: the purchase turns $2,000 of cash into cost, and realizes
nothing; $1,000 of essentials is paid. -/
example : (report 0).changes .us .ben = { entered := 1_500_00 } ∧ (report 0).essentials = ⟨1_000_00, 0⟩ ∧
    (report 0).refused.basket = false := by
  decide

/-- December: the sale realizes Ada's $50 loss and Ben's $150 in both
countries, each recorded on December 14 in the brokerage. -/
example : (report 1).realized .us .ada = [⟨Date.mk 2026 12 14, .brokerage, -50_00⟩] ∧
    (report 1).realized .us .ben = [⟨Date.mk 2026 12 14, .brokerage, -150_00⟩] ∧
    (report 1).realized .canada .ben = [⟨Date.mk 2026 12 14, .brokerage, -150_00⟩] := by
  decide

/-- 2026 is assessed at the start of February 2027, the first month start by
which every 2026 loss is decided, their 30-day periods ending by January 30:
its returns owe nothing, as the household had only its losses. No tax was
assessed for 2025, so 2026's instalments, Canada's on December 15 and the
US's on January 15, are nil, and nothing is paid in November, December or
January. -/
example : (report 0).taxes = [] ∧
    (report 1).taxes = [⟨.canada, 2026, Date.mk 2026 12 15, false, 0⟩] ∧ (report 1).tax = ⟨0, 0⟩ ∧
    (report 2).taxes = [⟨.us, 2026, Date.mk 2027 1 15, false, 0⟩] ∧ (report 2).tax = ⟨0, 0⟩ ∧
    (now 4).assessed .us 2026 = some ⟨0, 0, 0⟩ ∧ (now 4).assessed .canada 2026 = some ⟨0, 0, 0⟩ ∧
    Laws.assessing (Date.mk 2027 2 1).toMonth (law 2026) = true ∧
    Laws.assessing (Date.mk 2027 1 1).toMonth (law 2026) = false ∧ Laws.assessing december (law 2025) = false := by
  decide

/-- January: settled on February 1, each spouse's loss is matched to Ben's TFSA
shares in both countries and realized back on December 14 in the brokerage.
The US, which does not shelter a TFSA, adds both to Ben's TFSA cost: $850 +
$50 + $150. Canada, which does, denies them; Ben's record there takes in
the TFSA's shares at their $850 cost. -/
example : (report 2).changes .us .ada = { gain := 50_00, left := 50_00 } ∧
    (report 2).changes .canada .ben = { gain := 150_00, denied := 150_00, entered := 850_00 } ∧
    (report 2).realized .us .ada = [⟨Date.mk 2026 12 14, .brokerage, 50_00⟩] ∧
    ((now 3).books.records .us .ben).get (.lot .tfsa 0) = some ⟨10 * Share.unit, 1_050_00, by decide⟩ ∧
    ((now 3).books.records .canada .ben).get (.lot .tfsa 0) = some ⟨10 * Share.unit, 850_00, by decide⟩ := by
  decide

/-- February: checking's $3,000 pays the essentials in full, and the $500 of
flexible spending is left unpaid. At Ada's death the US counts half the
brokerage's 10 shares as hers: her 2.5 pass to Ben at their $250 cost, and the
lot's cost is stepped up by $100 on Ben's record, the heir's. Canada rolls her shares over at their $250 cost and realizes
nothing. Ben then holds
every share and every account alone: his US basis of the block is his
remaining $750 with $50 stepped up, and her $300. -/
example : (report 3).essentials = ⟨3_000_00, 0⟩ ∧ (report 3).flexible = ⟨0, 500_00⟩ ∧
    (report 3).changes .us .ada = { left := 250_00 } ∧
    (report 3).changes .us .ben = { stepped := 100_00, entered := 250_00 } ∧
    (report 3).changes .canada .ada = { left := 250_00 } ∧
    ((now 4).books.records .us .ben).get (.lot .brokerage 0) = some ⟨10 * Share.unit, 1_100_00, by decide⟩ := by
  decide

/-- March: checking, emptied by February, pays nothing of the $100 of flexible
spending, and the brokerage, now Ben's alone, all of it: a withdrawal of $100
to Ben, on the first, from an account worth its $1,800 of cash and its 10
shares at $120.00, $3,000. Then Ben's $4,000 of wages is deposited in checking, and the
dividend pays him $5.00 in the brokerage and $5.00 in his TFSA, 50 cents on
each of his 10 shares in each. -/
example : (report 4).flexible = ⟨100_00, 0⟩ ∧
    (report 4).paid = [⟨.ben, Date.mk 2027 3 1, .brokerage, 100_00, .withdrawn 3_000_00⟩,
      ⟨.ben, Date.mk 2027 3 15, .checking, 4_000_00, .income (.wages false false) none⟩,
      ⟨.ben, Date.mk 2027 3 20, .brokerage, 5_00, .earned (.dividends true false true)⟩,
      ⟨.ben, Date.mk 2027 3 20, .tfsa, 5_00, .earned (.dividends true false true)⟩] := by
  decide

/-! ## The books balance -/

/-- Each month moves the US books' cash plus cost by what it reported: $1,000
spent, then the $200 of losses and $1,000, then the $200 deferred back and
$1,000, then $3,000 paid and $100 stepped up. From $10,000, $4,100 is left.
Canada's lose the denied losses as well: $3,800. -/
example : (List.range 4).map (fun t => (report t).net .us) = [-1_000_00, -1_200_00, -800_00, -2_900_00] ∧
    worth (now 4) .us = 4_100_00 ∧ worth (now 4) .canada = 3_800_00 := by
  decide

/-! ## What each country taxes -/

/-- At the start of January each spouse's December loss counts against 2026 in
both countries. Matched in January, it is realized back in December's year,
and 2026's gain is nil. -/
example : (law 2026 .us).taxed wrapperOf ((now 2).register.realized .us .ben) = -150_00 ∧
    (law 2026 .us).taxed wrapperOf ((now 3).register.realized .us .ben) = 0 ∧
    (law 2026 .canada).taxed wrapperOf ((now 3).register.realized .canada .ada) = 0 := by
  decide

end Merrillfront.StepExamples
