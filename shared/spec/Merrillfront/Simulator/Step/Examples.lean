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

/-! ## A basket with a cash transfer and a single fee

The two ordinary accounts have the same owners. Checking holds $201 and
moves it to the brokerage, which buys two shares for $200 and pays the fee,
the last dollar, as the account the orders are placed in. -/

namespace Rebalancing

def opening := household inCanada
  (fun a => if a = .brokerage then held .checking else held a)
  (fun a => if a = .checking then 201_00 else 0)

def policy : Permissions Acct Fund where
  sell _ _ := false
  transfer a b := decide (a = .checking ∧ b = .brokerage)
  buy a fund := decide (a = .brokerage ∧ fund = .index)

def basket : Rebalance Acct Fund where
  date := Date.mk 2026 6 1
  sells := []
  transfers := [⟨.checking, .brokerage, 201_00⟩]
  buys := [{ account := .brokerage, security := .index, shares := 2 * Share.unit }]
  fee := 1_00
  funding := .only .brokerage

def preview (b : Rebalance Acct Fund) :=
  opening.rebalance law2026 identical basket.date.toMonth (fun _ _ => 100_00 * Share.unit) policy b fun _ _ c => c

example : (preview basket).map (fun r => (r.1.books.holdings.cash .checking,
    r.1.books.holdings.cash .brokerage, (r.1.books.holdings.lots .brokerage).length)) =
    some (0, 0, 1) := by decide

example : (preview { basket with fee := 1_01 }).isNone := by decide

/-- A purchase's charge (the broker's commission and the spread) is part of
what it costs: the last dollar pays the charge on the two shares instead of
the fee, and one cent more is refused. -/
def boughtWith (charge : ℕ) : Rebalance Acct Fund :=
  { basket with fee := 0, transfers := [⟨.checking, .brokerage, 201_00⟩],
                buys := [{ account := .brokerage, security := .index, shares := 2 * Share.unit, charge }] }

example : (preview (boughtWith 1_00)).map (fun r => (r.1.books.holdings.cash .checking,
    r.1.books.holdings.cash .brokerage, (r.1.books.holdings.lots .brokerage).length)) =
    some (0, 0, 1) := by decide
example : (preview (boughtWith 1_01)).isNone := by decide
example : (preview { basket with buys := [{ account := .brokerage, security := .index, shares := 3 * Share.unit }] }).isNone := by decide
example : (preview { basket with buys := [{ account := .brokerage, security := .growth, shares := 1 * Share.unit }] }).isNone := by decide

/-- The same candidate through the monthly step. The rejected fee leaves
all $201 in checking, including the proposed transfer. -/
def monthWithFee (fee : ℕ) :=
  step plans identical engine basket.date.toMonth (law 2026) (law 2025) opening
    { date := basket.date, sells := [], transfers := basket.transfers, buys := basket.buys,
      fee, refundTo := .checking, feeFrom := .brokerage, funding := checkingOnly, flexible := 0, elections := fun _ => {} }
    { quote := fun _ _ => 100_00 * Share.unit, events := [], permissions := policy }

example : (monthWithFee 1_00).2.fee = 1_00 ∧ (monthWithFee 1_00).2.refused.basket = false ∧
    (monthWithFee 1_00).1.books.holdings.cash .checking = 0 := by decide

example : (monthWithFee 1_01).2.fee = 0 ∧ (monthWithFee 1_01).2.refused.basket = true ∧
    (monthWithFee 1_01).1.books.holdings.cash .checking = 201_00 := by decide

/-- $151 of essentials leaves only $50 of the $100 requested as a gift.
The two owners get receipts for that $50, and no new income. -/
def donation :=
  let initial := { opening with plan := { essentials := fun _ => 151_00 } }
  step plans identical engine basket.date.toMonth (law 2026) (law 2025) initial
    { date := basket.date, refundTo := .checking, feeFrom := .brokerage, funding := checkingOnly, flexible := 100_00,
      charity := 100_00, elections := fun _ => {} }
    { quote := fun _ _ => 100_00 * Share.unit, events := [] }

example :
    donation.2.essentials.paid = 151_00 ∧ donation.2.flexible.paid = 50_00 ∧
    donation.1.books.holdings.cash .checking = 0 ∧
    (donation.2.paid.map Payment.paidIn).sum = 0 ∧
    ((donation.2.paid.filter fun p => p.flow == .given .cash).map Payment.amount).sum = 50_00 := by
  decide

/-- Two plan accounts belonging to Ada. Only the outside evidence permits
the direct transfer. There is no distribution, contribution or withholding. -/
def direct (eligible : Bool) :=
  let accounts := Books.opening (fun _ : Acct => Wrapper.rrsp) (fun _ => held .rrsp)
    (fun a => if a = .rrsp then 500_00 else 0) fun j => (law2026 j).pools
  step plans identical engine basket.date.toMonth (law 2026) (law 2025) { opening with books := accounts }
    { date := basket.date, refundTo := .checking, feeFrom := .brokerage, funding := checkingOnly, transfers := [⟨.rrsp, .brokerage, 300_00⟩],
      elections := fun _ => {} }
    { quote := fun _ _ => 100_00 * Share.unit, events := [],
      permissions := { rollover := fun s t => eligible && s == .rrsp && t == .brokerage } }

example :
    (direct true).1.books.holdings.cash .rrsp = 200_00 ∧
    (direct true).1.books.holdings.cash .brokerage = 300_00 ∧
    (direct true).2.paid = [] ∧ (direct true).2.withheld = [] ∧
    (direct false).2.refused.basket = true ∧
    (direct false).1.books.holdings.cash .rrsp = 500_00 := by decide

/-- **The fee is the brokerage's, not spending.** Ben's TFSA comes first in the funding order and
the brokerage after it, each holding $5; the basket trades nothing and bears a $1 fee. The
brokerage pays it and the TFSA keeps its $5. A fee of $5.01, more than the brokerage holds, is
refused, though the two together hold $10. -/
def feeFirst (fee : ℕ) :=
  let start := household inCanada held fun
    | .tfsa | .brokerage => 5_00
    | _ => 0
  step plans identical engine basket.date.toMonth (law 2026) (law 2025)
    { start with plan := { essentials := fun _ => 0 } }
    { date := basket.date, fee, refundTo := .checking, feeFrom := .brokerage,
      funding := ⟨[.tfsa, .brokerage], by decide⟩, elections := fun _ => {} }
    { quote := fun _ _ => 100_00 * Share.unit, events := [] }

example : (feeFirst 1_00).2.refused.basket = false ∧ (feeFirst 1_00).2.fee = 1_00 ∧
    (feeFirst 1_00).1.books.holdings.cash .tfsa = 5_00 ∧
    (feeFirst 1_00).1.books.holdings.cash .brokerage = 4_00 := by decide

example : (feeFirst 5_01).2.refused.basket = true ∧
    (feeFirst 5_01).1.books.holdings.cash .tfsa = 5_00 ∧
    (feeFirst 5_01).1.books.holdings.cash .brokerage = 5_00 := by decide

end Rebalancing


/-- Paid from checking, then the brokerage. -/
def checkingThenBrokerage : FundingOrder Acct := ⟨[.checking, .brokerage], by decide⟩

/-- With one quarter of the cash in checking, one quarter of a
$40 expense comes from checking. The plan accounts remain reserved. -/
example :
    let h := household inCanada held fun
      | .checking => 25_00
      | .brokerage => 75_00
      | _ => 100_00
    let a : Action Country Acct Fund (Person → Canada.GiftClaim Person) :=
      { date := Date.mk 2026 6 1, flexible := 40_00, spending := .proportional,
        refundTo := .checking, feeFrom := .brokerage, funding := ⟨[.checking, .rrsp, .brokerage], by decide⟩, elections := fun _ => {} }
    let next := step plans identical engine a.date.toMonth (law _) (law _) h a
      { quote := fun _ _ => 0, events := [] }
    let cash := next.1.books.holdings.cash
    cash .checking = 15_00 ∧ cash .brokerage = 45_00 ∧ cash .rrsp = 100_00 ∧
      next.2.flexible.paid = 40_00 := by decide

/-- Cash cases. Each row gives
three ordinary balances, the two needs, the closing balances and the
two amounts paid. Only the opening balances and needs are inputs. -/
private def spendingRow (x y z essential flexible : ℕ) : List (List ℕ) :=
  let cash : Acct → ℕ
    | .checking => x
    | .brokerage => y
    | .tfsa => z
    | .rrsp => 0
  let books := Books.opening (fun _ : Acct => Wrapper.ordinary) (fun _ => .inCommon (.sole Person.ada))
    cash fun j => (law2026 j).pools
  let h := { opening with books, plan := { essentials := fun _ => essential } }
  let a : Action Country Acct Fund (Person → Canada.GiftClaim Person) :=
    { date := Date.mk 2026 1 1, flexible, spending := .proportional,
      refundTo := .checking, feeFrom := .brokerage, funding := ⟨[.checking, .brokerage, .tfsa], by decide⟩, elections := fun _ => {} }
  let (after, report) := step plans identical engine a.date.toMonth (law _) (law _) h a
    { quote := fun _ _ => 0, events := [] }
  let left := after.books.holdings.cash
  [[x, y, z], [essential, flexible], [left .checking, left .brokerage, left .tfsa],
    [report.essentials.paid, report.flexible.paid]]

private def spendingRows : List (List (List ℕ)) := [
  [[100, 100, 0], [1, 1], [99, 99, 0], [1, 1]],
  [[1, 1, 1], [0, 2], [0, 1, 0], [0, 2]],
  [[31, 70, 0], [30, 21], [16, 34, 0], [30, 21]],
  [[2500, 7500, 0], [0, 4000], [1500, 4500, 0], [0, 4000]],
  [[2, 1, 3], [5, 3], [0, 0, 0], [5, 1]],
  [[0, 1, 0], [2, 1], [0, 0, 0], [1, 0]],
  [[0, 0, 0], [1, 1], [0, 0, 0], [0, 0]]]

example : spendingRows.all (fun row => match row with
    | [[x, y, z], [essential, flexible], _, _] => spendingRow x y z essential flexible == row
    | _ => false) = true := by decide

#guard String.intercalate "\n" (spendingRows.map toString) ++ "\n" == include_str "fixtures/Spending.jsonl"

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

/-- Shares are counted to the hundred-millionth, so a sale can be of part of a
share. Ada and Ben hold the 20 shares a quarter and three quarters. Selling 2½
of them at $80.00, which cost $100.00, realizes a $50.00 loss in all, $12.50
Ada's (0.625 of a share) and $37.50 Ben's. -/
example :
    let sell := { plan 1 with sells := [⟨.brokerage, 0, 5 * Share.unit / 2⟩] }
    let bought := step plans identical engine november (law _) (law _) opening (plan 0) (market 0)
    let sold := step plans identical engine december (law _) (law _) bought.1 sell (market 1)
    sold.2.realized .us .ada = [⟨Date.mk 2026 12 14, .brokerage, -12_50⟩] ∧
    sold.2.realized .us .ben = [⟨Date.mk 2026 12 14, .brokerage, -37_50⟩] := by
  decide

/-- An order's charge is part of the trade. Bought with a $10.00 charge, the
20 shares cost $2,010.00, Ben's three quarters $1,507.50. Bought without one
and sold 2½ of them at $80.00 with a $5.00 charge, the sale is paid
$195.00, and realizes a loss of the cost less that: $13.75 Ada's and $41.25
Ben's. -/
example :
    let buy := { plan 0 with
      buys := [{ account := .brokerage, security := .index, shares := 20 * Share.unit, charge := 10_00 }] }
    let sell := { plan 1 with sells := [⟨.brokerage, 0, 5 * Share.unit / 2⟩], charges := fun _ _ => 5_00 }
    let bought := step plans identical engine november (law _) (law _) opening buy (market 0)
    let sold := step plans identical engine december (law _) (law _)
      (step plans identical engine november (law _) (law _) opening (plan 0) (market 0)).1 sell (market 1)
    bought.2.changes .us .ben = { entered := 1_507_50 } ∧
    sold.2.realized .us .ada = [⟨Date.mk 2026 12 14, .brokerage, -13_75⟩] ∧
    sold.2.realized .us .ben = [⟨Date.mk 2026 12 14, .brokerage, -41_25⟩] := by
  decide

/-- Each country counts a purchase's cost and a sale's proceeds in its own
currency, at the rate of the trade's day. Ada and Ben buy 10 shares for $1,000
in November, when a US dollar fetches 1.25 Canadian dollars (a Canadian dollar
is 0.80 US), and sell them for $1,000 in December, at 1.1111 (0.90 US). The US
counts $1,000 both times and realizes nothing. Canada counts the cost as
$1,250.00 and the proceeds as $1,111.11 (Ada's quarter $277.78, Ben's three
quarters $833.33, each counted on its own), and realizes a loss of $138.89.
What Canada counted beyond the cash is reported: $250.00 of cost in November
and, of the owners' parts, $111.11 less than the cash in December, $138.89
together, which is its loss. The cash itself is not converted. -/
example :
    let rate : Date → (j : Country) → Quote (Currency := Option Country) none (some j) := fun d j =>
      if j = .canada then (if d.month = 11 then ⟨5, 4, by decide, by decide⟩ else ⟨10, 9, by decide, by decide⟩)
      else ⟨1, 1, by decide, by decide⟩
    let buy := { plan 0 with buys := [{ account := .brokerage, security := .index, shares := 10 * Share.unit }] }
    let sell := { plan 1 with sells := [⟨.brokerage, 0, 10 * Share.unit⟩] }
    let bought := step plans identical engine november (law _) (law _) opening buy
      { market 0 with exchange := rate }
    let sold := step plans identical engine december (law _) (law _) bought.1 sell
      { market 1 with quote := fun _ _ => 100_00 * Share.unit, exchange := rate }
    let gained := fun j => ((sold.2.realized j .ada).map (·.gain)).sum + ((sold.2.realized j .ben).map (·.gain)).sum
    bought.2.translated .canada = 250_00 ∧ bought.2.translated .us = 0 ∧
    Books.translated sold.2.changes .canada = -111_11 ∧ Books.translated sold.2.changes .us = 0 ∧
    gained .canada = -138_89 ∧ gained .us = 0 := by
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

/-- Claiming Canada defers the loss into the TFSA's shares, as the US does,
fails. -/
example : ((now 3).books.records .canada .ben).get (.lot .tfsa 0) ≠ some ⟨10 * Share.unit, 1_050_00, by decide⟩ := by decide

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

example : (FinEnum.toList Acct).map (now 4).books.holdings.holding = (FinEnum.toList Acct).map heldAfterAda := by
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

/-- Claiming Canada's books balance without the denial, at the US's $4,100,
fails. -/
example : worth (now 4) .canada ≠ 4_100_00 := by decide

/-! ## What each country taxes -/

/-- At the start of January each spouse's December loss counts against 2026 in
both countries. Matched in January, it is realized back in December's year,
and 2026's gain is nil. -/
example : (law 2026 .us).taxed wrapperOf ((now 2).register.realized .us .ben) = -150_00 ∧
    (law 2026 .us).taxed wrapperOf ((now 3).register.realized .us .ben) = 0 ∧
    (law 2026 .canada).taxed wrapperOf ((now 3).register.realized .canada .ada) = 0 := by
  decide

/-- Claiming the loss realized back counts in 2027, when it was matched, fails. -/
example : (law 2027 .us).taxed wrapperOf ((now 3).register.realized .us .ben) ≠ 150_00 := by decide

/-! ## A refused basket -/

/-- In December, an order to sell 30 shares out of a block of 20 is refused. -/
def oversold : Action Country Acct Fund (Person → Canada.GiftClaim Person) :=
  { date := Date.mk 2026 12 14, sells := [⟨.brokerage, 0, 30 * Share.unit⟩], refundTo := .checking, feeFrom := .brokerage, funding := checkingOnly, elections := fun _ => {} }

/-- The step reports it refused, and the month goes as it would with no basket:
the spending is paid, and the block is still whole. -/
example : (step plans identical engine december (law 2026) (law 2025) (now 1) oversold (market 1)).2.refused.basket = true ∧
    ((step plans identical engine december (law 2026) (law 2025) (now 1) oversold (market 1)).1.books.records .us .ben).get
      (.lot .brokerage 0) = some ⟨15 * Share.unit, 1_500_00, by decide⟩ := by
  decide

/-- A basket dated in another month is refused too. -/
example : (step plans identical engine december (law 2026) (law 2025) (now 1) (plan 2) (market 1)).2.refused.basket = true := by
  decide

/-- So is one that would buy the growth fund, which the household forbids,
though checking could pay for it: nothing of it is bought. -/
def buysGrowth : Action Country Acct Fund (Person → Canada.GiftClaim Person) :=
  { date := Date.mk 2026 12 14, buys := [{ account := .checking, security := .growth, shares := 5 * Share.unit }], refundTo := .checking, feeFrom := .brokerage, funding := checkingOnly, elections := fun _ => {} }

example : (step plans identical engine december (law 2026) (law 2025) (now 1) buysGrowth (market 1)).2.refused.basket = true ∧
    (step plans identical engine december (law 2026) (law 2025) (now 1) buysGrowth (market 1)).1.books.holdings.sharesOf
      (· == .growth) = 0 := by
  decide

/-- The opening holds no growth fund, so no month of the run does, whatever
the policy and the market (`Run.forbidden`). -/
example : (now 4).books.holdings.sharesOf (now 4).plan.forbidden = 0 :=
  (Run.forbidden plans identical engine law follow november opening market 4 (by decide)).2

/-! ## Candidates on the same scenarios

Two policies run side by side on two scenarios, the market above and one in
which the price holds at $100.00 and no one dies: one pays spending from
checking alone, the other from checking, then the brokerage. -/

/-- The two candidates. -/
def candidates : Bool → Plan
  | false => follow
  | true => fun soFar => { plan soFar.past.length with funding := checkingThenBrokerage }

/-- The price holds at $100.00, and no one dies. -/
def flat : Scenario Out := fun _ => { quote := fun _ _ => 100_00 * Share.unit, events := [] }

/-- The step, how law is enacted, the law at the opening, November 2026, the
opening, and a scenario for each seed, fixed once for every candidate. -/
def paired : Paired (Laws Country Person Wrapper Status Rates) (House)
    Out (Action Country Acct Fund (Person → Canada.GiftClaim Person)) (Reported Country Person Acct Item) Bool where
  step := step plans identical engine
  enact := Outside.enact
  law := law
  start := november
  opening := opening
  scenarios
    | true => market
    | false => flat

/-- Flexible spending left unpaid over the four months. -/
def unpaid (c seed : Bool) : ℕ := ((List.range 4).map fun t => (paired.path candidates c seed t).report.flexible.unpaid).sum

/-- Drawing on checking alone leaves the $500 of February's flexible spending
unpaid on either seed; drawing on the brokerage too pays it. -/
example : unpaid false true = 500_00 ∧ unpaid false false = 500_00 ∧ unpaid true true = 0 := by decide

/-! ## Law enacted along the way

In December 2026 the US enacts its law for 2027: 2026's rules with invented
rates, a flat 30% on every filing. It is in force from January: at the start
of December the household knows 2027's law only as assumed, and at the start
of January as enacted, with its rates. Every candidate knows the same law at
every month, whatever it chooses (`Run.soFar_law`). -/

/-- The US's 2027 law as enacted in December 2026, with invented rates. -/
def us2027 : TaxTreatment 2027 Person Wrapper Status US.Rates :=
  { US.y2026.assume 2027 "" with standing := .enacted, rates := { US.rates2026 with ordinary := fun _ => ⟨[], US.pct 30⟩ } }

/-- The market, with the US's 2027 law enacted in December. -/
def enacting : Scenario Out := fun t => if t = 1 then { market 1 with enactments := [⟨.us, 2027, us2027⟩] } else market t

/-- The law in force at the start of month `t` for `candidate`. -/
abbrev lawAt (candidate : Bool) (t : ℕ) :=
  (Run.soFar (step plans identical engine) Outside.enact law (candidates candidate) november opening enacting t).law

example : (lawAt false 1 2027 .us).standing = .assumed "2026 rules continue" ∧
    (lawAt false 2 2027 .us).standing = .enacted ∧
    ((lawAt false 2 2027 .us).rates.ordinary .joint).top.millionths = 300000 ∧
    (lawAt false 2 2027 .canada).standing = .assumed "2026 rules continue" ∧
    (lawAt false 2 2026 .us).standing = .enacted := by
  decide

/-- Whatever the candidate, the law at January is the same. -/
example : (lawAt true 2 2027 .us).standing = .enacted ∧
    ((lawAt true 2 2027 .us).rates.ordinary .joint).top.millionths = 300000 := by
  decide

/-- Claiming the law of December already knows the enactment fails. -/
example : (lawAt false 1 2027 .us).standing ≠ .enacted := by decide

/-! ## Essentials the policy cannot change

The essentials are the plan's: whatever a policy chooses, the essentials due
each month are what the plan sets (`Run.essentials`). A policy that set out
no spending at all would still owe February's $3,000, paid first. -/

/-- A policy that spends nothing flexible and pays from checking. -/
def frugal : Plan := fun soFar => { plan soFar.past.length with flexible := 0 }

example : (List.range 4).map (fun t => (Run.path (step plans identical engine) Outside.enact law frugal november opening market t).report.essentials)
    = [⟨1_000_00, 0⟩, ⟨1_000_00, 0⟩, ⟨1_000_00, 0⟩, ⟨3_000_00, 0⟩] := by
  decide

example : ∀ t, (Run.path (step plans identical engine) Outside.enact law frugal november opening market t).report.essentials.due
    = essentials (november + t) :=
  Run.essentials plans identical engine law frugal november opening market

/-! ## At the end everything owed is owed

A run ends in March 2028. 2027 was assessed on February 1, the US owing
$100.00 for it with no instalments; its balance falls due on April 15,
after the horizon, and the end of the horizon counts it. 2028 is assessed
early, here by an engine owing nothing. -/

/-- An engine owing nothing, for this example. -/
def owesNothing : Assess Country Person Acct Fund Wrapper Status Item (Person → Carry Acct)
    (Person → Canada.GiftClaim Person) Rates :=
  fun _ _ h _ => ⟨fun _ => ⟨0, 0, 0⟩, h.carried⟩

/-- The household as the horizon ends: 2027 assessed, the US owing $100.00
for it. -/
def assessed2027 : House :=
  { house with assessed := fun j year => if year = 2027 then some ⟨if j = .us then 100_00 else 0, 0, 0⟩ else none }

/-- **The end of a horizon owes the balance not yet due**: 2027's balances,
due in April and April 30, after the last month, are owed with 2028's, all
dated April 1, 2028, and nothing held pays the $100.00. -/
theorem ending_owes_the_balance_not_yet_due :
    let e := ending owesNothing plans (Date.mk 2028 3 1).toMonth (law _) (law _) assessed2027 (fun _ => 0)
      (fun _ => {})
    e.assessed.map (·.1) = [2028] ∧
      e.balances = [⟨.us, 2028, Date.mk 2028 4 1, true, 0⟩, ⟨.canada, 2028, Date.mk 2028 4 1, true, 0⟩,
        ⟨.us, 2027, Date.mk 2028 4 1, true, 100_00⟩, ⟨.canada, 2027, Date.mk 2028 4 1, true, 0⟩] ∧
      e.unpaid = 100_00 := by
  decide

end Merrillfront.StepExamples
