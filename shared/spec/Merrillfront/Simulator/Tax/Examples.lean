module

public import Merrillfront.Simulator.Step.Examples

/-!
# A worked year

The invented household of `Household/Examples.lean`, Ada and Ben, spouses and
US citizens resident in Canada, through their 2026 tax year, run on the step
from November with the US and Canadian tax engine (`Household.assess`),
filing jointly. All amounts are in cents; every figure below is checked by
hand in the comments, from the year's amounts in `US.rates2026` and
`Canada.rates2026`, each share rounded down to a cent as `share` rounds.

* November: they buy 100 shares of the index fund at $100.00 in the
  brokerage, which they hold jointly, a quarter Ada's and three quarters
  Ben's: Ada 25 shares, Ben 75. Ada withdraws $10,000 from her RRSP, of which
  she has the issuer withhold $2,000 toward Canada, the rest into checking,
  which pays the month's $10,000 of essentials. Ada is paid $90,000 of wages
  for work in Canada, of which her employer withholds $17,000 toward Canada,
  the rest into checking, and the fund, a US company's, pays a qualified
  dividend of $20.00 a share: $500 to Ada and $1,500 to Ben.
* December: they sell 40 shares at $150.00, Ada 10 and Ben 30, for gains of
  $500 and $1,500 in both countries, short-term; checking pays $2,000 of
  essentials.
* Each country's 2026 tax is paid by instalments on account, a quarter of
  its base from 2025 each, as the opening gives them: the US's 2025 tax, $200,
  and Canada's net tax owing, $8,000 of its $26,000 net of what was withheld
  in 2025, each no more than the household's estimate of the year's tax so
  far (`Household.estimate`). Three of each are paid before November. Canada's
  fourth, on December 15, is nothing: the tax on the year's records through
  November, less what was withheld, is under the $6,000 already paid. The
  US's is paid on January 15, 2027. What was withheld in November, from the
  withdrawal and the wages, counts toward Canada's balance.
* January 2027: Ada contributes $5,000 from checking to her RRSP, a 2027
  premium. The month's settling on February 1 is the first by which every
  2026 loss is decided, so 2026 is assessed then, under 2026's law.
* March and April 2027: the first instalments toward 2027 fall due on 2026's
  tax, and are nothing, 2027 having no tax so far; on April 15 the US's
  balance for 2026, and on April 30 Canada's, both from checking, which a
  refund goes into.
-/

@[expose] public section

namespace Merrillfront.TaxExamples

open Merrillfront Merrillfront.Law Merrillfront.HouseholdExamples Merrillfront.Cast Merrillfront.StepExamples

set_option maxRecDepth 4000

/-- The essentials: $10,000 in November 2026, $2,000 in December. -/
def essentials (m : Month) : ℕ :=
  if m = november then 10_000_00 else if m = december then 2_000_00 else 0

/-- An instalment of `amount` toward `country`'s 2026 tax, due on `date`. -/
def instalment (country : Country) (date : Date) (amount : ℕ) : TaxDue Country :=
  ⟨country, 2026, date, false, amount⟩

/-- The household on November 1, 2026: $5,000 in checking, $10,000 in the
brokerage, $30,000 in Ada's RRSP, and no shares. Its 2025 tax was $200 to the
US, whose instalments are its whole 2025 tax (§6654(d)(1)(B)(ii)), and $26,000
to Canada, whose are Ada's 2025 net tax owing, $8,000 once what her employer
withheld is taken off (s. 156.1(1)), which she carries. Three of each
country's 2026 instalments fell due, a quarter of each base, and it paid them. -/
def opening : House :=
  { household inCanada held fun
      | .checking => 5_000_00
      | .brokerage => 10_000_00
      | .rrsp => 30_000_00
      | .tfsa => 0
    with plan := { essentials },
         assessed := fun j year =>
           if year = 2025 then some (if j = .us then ⟨200_00, 0, 200_00⟩ else ⟨26_000_00, 0, 8_000_00⟩) else none,
         demanded := [instalment .canada (Date.mk 2026 3 15) 2_000_00, instalment .us (Date.mk 2026 4 15) 50_00,
           instalment .canada (Date.mk 2026 6 15) 2_000_00, instalment .us (Date.mk 2026 6 15) 50_00,
           instalment .canada (Date.mk 2026 9 15) 2_000_00, instalment .us (Date.mk 2026 9 15) 50_00],
         carried := fun p => if p = .ada then { Carry.none with owing := 8_000_00 } else .none }

/-- Ada's withdrawal from her RRSP: $10,000 gross, of which the issuer
withholds $2,000 toward Canada, the rest into checking. -/
def fromRrsp : Withdrawal Country Acct :=
  { plan := .rrsp, account := .checking, amount := 10_000_00, withheld := [(.canada, 2_000_00)] }

/-- What the household does: in November buy 100 shares and withdraw from
Ada's RRSP; in December sell 40; the essentials and every tax payment from
checking. -/
def plan : ℕ → Action Country Acct Fund (Person → Canada.GiftClaim Person)
  | 0 => { date := Date.mk 2026 11 2, buys := [{ account := .brokerage, security := .index, shares := 100 * Share.unit }], refundTo := .checking, feeFrom := .brokerage, funding := checkingOnly, withdrawals := [fromRrsp], elections := fun _ => {} }
  | 1 => { date := Date.mk 2026 12 14, sells := [⟨.brokerage, 0, 40 * Share.unit⟩], refundTo := .checking, feeFrom := .brokerage, funding := checkingOnly, elections := fun _ => {} }
  | 2 => { date := Date.mk 2027 1 4, refundTo := .checking, feeFrom := .brokerage, funding := checkingOnly, contributions := [⟨.checking, .rrsp, 5_000_00⟩], elections := fun _ => {} }
  | t => { date := (november + t).first, refundTo := .checking, feeFrom := .brokerage, funding := checkingOnly, elections := fun _ => {} }

/-- The policy follows the plan. -/
def follow : StepExamples.Plan := fun soFar => plan soFar.past.length

/-- What comes from outside: a share at $100.00 in November and $150.00 after;
Ada's wages on November 15, $17,000 withheld toward Canada; the dividend on
November 20. -/
def outside : Scenario Out
  | 0 => { quote := fun _ _ => 100_00 * Share.unit, events := [],
           pays := [{ person := .ada, date := Date.mk 2026 11 15, account := .checking, amount := 90_000_00,
                      item := .wages false false, withheld := [(.canada, 17_000_00)] }],
           payouts := [⟨Date.mk 2026 11 20, .index, 20_00 * Share.unit, .dividends true false true⟩] }
  | _ => { quote := fun _ _ => 150_00 * Share.unit, events := [] }

/-- Month `t` of the run, as it went. -/
abbrev month (t : ℕ) := Run.path (step plans identical engine) Outside.enact law follow november opening outside t

/-- What month `t` reported. -/
abbrev report (t : ℕ) := (month t).report

/-- The household at the start of month `t`. -/
abbrev now (t : ℕ) := (Run.soFar (step plans identical engine) Outside.enact law follow november opening outside t).household

/-- The 2026 returns, as the engine read them on February 1, 2027: everyone's
facts and every payment and gain as they then stand, nothing carried in. The
tax payment changes no record (`step_records`). -/
def returns2026 : Returns Person Acct :=
  Returns.of ((now 3).given .us (law 2026 .us) born fun _ => true) (law 2026 .us) (law 2026 .canada) (now 3).paid
    ((now 3).longTerm .us) ((now 3).register.realized .canada) ((now 3).paired .us .canada (law 2026 .us) (law 2026 .canada))
    fun _ => .none

/-! ## What the year reported -/

/-- November: Ada's withdrawal is reported whole, $10,000 to her from an RRSP
worth $30,000 just before, of which $2,000 is withheld toward Canada and
$8,000 deposited in checking (`Withdrawal.gross`); checking, then worth
$13,000, pays the $10,000 of essentials on the same day, November 2, the
action's (`step_spending_day`), a withdrawal to each of its two owners of
half; then Ada's wages, reported whole, of which $17,000 is
withheld toward Canada and $73,000 deposited in checking; and the dividend,
$20.00 on each of Ada's 25 shares and Ben's 75. The month's tax paid is what
was withheld, $19,000. Checking holds $5,000 + $8,000 − $10,000 + $73,000 =
$76,000, and the RRSP $20,000. -/
example : (report 0).essentials = ⟨10_000_00, 0⟩ ∧ (report 0).withdrawn = 10_000_00 ∧
    fromRrsp.net = 8_000_00 ∧
    (report 0).withheld = [⟨.ada, .canada, Date.mk 2026 11 2, 2_000_00⟩, ⟨.ada, .canada, Date.mk 2026 11 15, 17_000_00⟩] ∧
    (report 0).taxPaid = 19_000_00 ∧
    (now 1).books.holdings.cash .checking = 76_000_00 ∧ (now 1).books.holdings.cash .rrsp = 20_000_00 ∧
    (report 0).paid = [⟨.ada, Date.mk 2026 11 2, .rrsp, 10_000_00, .withdrawn 30_000_00⟩,
      ⟨.ada, Date.mk 2026 11 2, .checking, 5_000_00, .withdrawn 13_000_00⟩,
      ⟨.ben, Date.mk 2026 11 2, .checking, 5_000_00, .withdrawn 13_000_00⟩,
      ⟨.ada, Date.mk 2026 11 15, .checking, 90_000_00, .income (.wages false false) none⟩,
      ⟨.ada, Date.mk 2026 11 20, .brokerage, 500_00, .earned (.dividends true false true)⟩,
      ⟨.ben, Date.mk 2026 11 20, .brokerage, 1_500_00, .earned (.dividends true false true)⟩] := by
  decide

/-- Withdrawing $40,000 from the RRSP, which holds $30,000, is not made: the
issuer pays a gross or nothing. Nothing is withdrawn from it or withheld
from it, and checking pays the essentials as far as its $5,000 goes, leaving
$5,000 unpaid. -/
example :
    let tooMuch : Withdrawal Country Acct :=
      { plan := .rrsp, account := .checking, amount := 40_000_00, withheld := [(.canada, 12_000_00)] }
    let month := step plans identical engine november (law _) (law _) opening
      { plan 0 with withdrawals := [tooMuch] } (outside 0)
    month.2.withdrawn = 0 ∧ month.2.withheld = [⟨.ada, .canada, Date.mk 2026 11 15, 17_000_00⟩] ∧
      month.1.books.holdings.cash .rrsp = 30_000_00 ∧ month.2.essentials = ⟨5_000_00, 5_000_00⟩ := by
  decide

/-- A funding order that names Ada's RRSP first skips it (`step_plans`):
checking pays the essentials, and the RRSP gives only the withdrawal she
orders, leaving $20,000. A withdrawal from checking, which is not a plan, is
refused and reported, and changes nothing: checking ends the month with its
$76,000. -/
example :
    let fromChecking : Withdrawal Country Acct := { plan := .checking, account := .brokerage, amount := 1_000_00 }
    let month := step plans identical engine november (law _) (law _) opening
      { plan 0 with funding := ⟨[.rrsp, .checking], by decide⟩, withdrawals := [fromRrsp, fromChecking] } (outside 0)
    month.2.essentials = ⟨10_000_00, 0⟩ ∧ month.1.books.holdings.cash .rrsp = 20_000_00 ∧
      month.2.withdrawn = 10_000_00 ∧ month.2.refused.withdrawals.map (·.plan) = [.checking] ∧
      month.1.books.holdings.cash .checking = 76_000_00 := by
  decide

/-- **A payout from a TFSA.** Ben's TFSA, his alone, holds $3.00 and the brokerage, which he holds
jointly with Ada, nothing; the household spends nothing this month. Ben takes $1.00 out of the TFSA
into the brokerage (`Plans.payout`): the step makes it, withholding nothing, and reports it paid to
him, a withdrawal that neither country reads as income (`Payment.read`: a TFSA holds no pension).
The TFSA ends with $2.00 and the brokerage with $1.00. The same move as a basket's transfer, though
transfers are permitted, is refused: the two accounts are not held alike
(`Household.routeAllowed`), and nothing moves. -/
example :
    let start : House := { household inCanada held (fun a => if a = .tfsa then 3_00 else 0) with
      plan := { essentials := fun _ => 0 } }
    let quiet : Out :=
      { quote := fun _ _ => 100_00 * Share.unit, events := [], permissions := { transfer := fun _ _ => true } }
    let action : Action Country Acct Fund (Person → Canada.GiftClaim Person) :=
      { date := Date.mk 2026 11 2, refundTo := .checking, feeFrom := .brokerage, funding := checkingOnly, elections := fun _ => {} }
    let fromTfsa : Withdrawal Country Acct := { plan := .tfsa, account := .brokerage, amount := 1_00 }
    let paidOut := step plans identical engine november (law _) (law _) start
      { action with withdrawals := [fromTfsa] } quiet
    let moved := step plans identical engine november (law _) (law _) start
      { action with transfers := [⟨.tfsa, .brokerage, 1_00⟩] } quiet
    paidOut.2.refused.withdrawals = [] ∧ paidOut.2.withdrawn = 1_00 ∧ paidOut.2.withheld = [] ∧
      paidOut.1.books.holdings.cash .tfsa = 2_00 ∧ paidOut.1.books.holdings.cash .brokerage = 1_00 ∧
      paidOut.2.paid = [⟨.ben, Date.mk 2026 11 2, .tfsa, 1_00, .withdrawn 3_00⟩] ∧
      paidOut.2.paid.all (fun x => (Payment.read wrapperOf Canada.shelters x).isNone) ∧
      paidOut.2.paid.all (fun x => (Payment.read wrapperOf US.shelters x).isNone) ∧
      moved.2.refused.basket = true ∧ moved.1.books.holdings.cash .tfsa = 3_00 ∧
      moved.1.books.holdings.cash .brokerage = 0 := by
  decide

/-- November's action dated December 2, with a contribution of $1,000 from
checking to the RRSP: the basket, the withdrawal and the contribution are each
refused and reported (`step_refused`). Nothing leaves the RRSP or is withheld
from it, and checking, with only its $5,000, pays half the essentials, on
November 1, as the action's day is not in the month (`Action.day`). -/
example :
    let late := { plan 0 with date := Date.mk 2026 12 2, contributions := [⟨.checking, .rrsp, 1_000_00⟩] }
    let month := step plans identical engine november (law _) (law _) opening late (outside 0)
    month.2.refused.basket = true ∧ month.2.refused.contributions.map (·.amount) = [1_000_00] ∧
      month.2.refused.withdrawals.map (·.amount) = [10_000_00] ∧ month.2.withdrawn = 0 ∧ month.2.contributed = 0 ∧
      month.1.books.holdings.cash .rrsp = 30_000_00 ∧ month.2.essentials = ⟨5_000_00, 5_000_00⟩ ∧
      (month.2.paid.take 2).map (·.date) = [Date.mk 2026 11 1, Date.mk 2026 11 1] := by
  decide

/-- Had Ada had the issuer withhold only $1,000 of the $10,000, under the
$1,300 Canada requires (13%, Reg. 103(4)(b)(ii)), the withdrawal would be
refused and reported (`step_minimum`): nothing leaves the RRSP, and checking,
with only its $5,000, pays half the essentials. -/
example :
    let short : Withdrawal Country Acct :=
      { plan := .rrsp, account := .checking, amount := 10_000_00, withheld := [(.canada, 1_000_00)] }
    let month := step plans identical engine november (law _) (law _) opening
      { plan 0 with withdrawals := [short] } (outside 0)
    month.2.refused.withdrawals.map (·.toward .canada) = [1_000_00] ∧ month.2.withdrawn = 0 ∧
      month.1.books.holdings.cash .rrsp = 30_000_00 ∧ month.2.essentials = ⟨5_000_00, 5_000_00⟩ ∧
      plans.minimum .rrsp 10_000_00 .canada = 1_300_00 := by
  decide

/-- December: the sale of Ada's 10 shares and Ben's 30 at $150.00, bought at
$100.00, realizes $500 and $1,500 in both countries, on December 14; each
one's part of the sale is reported short-term, the block bought on
November 2 (§1222(1)). -/
example : (report 1).realized .us .ada = [⟨Date.mk 2026 12 14, .brokerage, 500_00⟩] ∧
    (report 1).realized .us .ben = [⟨Date.mk 2026 12 14, .brokerage, 1_500_00⟩] ∧
    (report 1).realized .canada .ben = [⟨Date.mk 2026 12 14, .brokerage, 1_500_00⟩] ∧
    ((report 1).sold .ada).map (fun s => (s.date, s.long, s.gain .us, s.gain .canada)) =
      [(Date.mk 2026 12 14, false, 500_00, 500_00)] ∧
    ((report 1).sold .ben).map (fun s => (s.date, s.long, s.gain .us, s.gain .canada)) =
      [(Date.mk 2026 12 14, false, 1_500_00, 1_500_00)] := by
  decide

/-! ## The US return

Ada and Ben file jointly. Gross income $104,000: wages $90,000, the RRSP's
$10,000 all included (Rev. Proc. 2014-55: no investment in the contract), the
dividends $2,000 and the gains $2,000, short-term: the shares were bought in
November and held under a year (§1222(1)). Taxable income $104,000 − $32,200
= $71,800, of which $2,000 is qualified dividends. §1 on the other $69,800:
10% of $24,800 and 12% of $45,000, $2,480 + $5,400 = $7,880; the $2,000 above
it lies under $98,900, at 0%. The regular tax is $7,880.00. The
minimum tax's $140,200 exemption exceeds the $104,000 of alternative minimum
taxable income, and adjusted gross income is under the NIIT's $250,000: both
nil, and §72(t) does not reach a Canadian plan. -/

/-- The joint return owes $7,880.00 less a credit of $7,624.23: $255.77. -/
example : returns2026.us.map (fun r => (r.members, r.filing, r.owed)) =
      [([.ada, .ben], .joint, ⟨7_880_00, 7_624_23, 0, 0, 0⟩)] ∧
    (returns2026.us.map USReturn.due) = [255_77] := by
  decide

/-! ## Canada's returns

Ada: employment income $90,000, the RRSP's $10,000 (s. 146(8)), the US
company's dividend $500, not grossed up, and half her $500 gain, $250: $100,750
of income, less the CPP enhancement on her wages, 1% of $74,600 − $3,500 =
$711.00 and CPP2's 4% of $85,000 − $74,600 = $416.00, $1,127.00: taxable income
$99,623.00.

Federal: 14% of $58,523, $8,193.22, and 20.5% of the $41,100 above it,
$8,425.50: $16,618.72. Credits at 14% on the basic personal amount $16,452,
the employment amount $1,501, the base CPP contribution 4.95% of $71,100,
$3,519.45, and the EI premium 1.63% of $68,900, $1,123.07: $22,595.52, worth
$3,163.37 (to a millionth, $3,163.3728). Tax otherwise payable $13,455.34. The
credit for US tax: the $37.88 creditable (below), up to $13,455.34 ×
$500 / $99,623 = $67.53: $37.88. Federal tax $13,417.46. The minimum tax's
adjusted taxable income, $100,436.50, is under its $181,440 exemption.

BC: 5.6% of $50,363, $2,820.328, and 7.7% of the $49,260 above it,
$3,793.02: $6,613.348; credits at 5.6% on $13,216 and the same $4,642.52 of
contributions, $1,000.07712; $5,613.27, and the federal credit left nothing of
the US tax for BC's. BC's tax reduction is nil above $44,953 of income.
Contributions: $3,519.45 + $1,127.00 + $1,123.07 = $5,769.52. Ada owes
$13,417.46 + $5,613.27 + $5,769.52 = $24,800.25.

Ben: $1,500 of dividends and half his $1,500 gain, $2,250 of taxable income,
is below every basic personal amount: nothing. -/

/-- Ada owes $24,800.25 to Canada, Ben nothing. -/
example : returns2026.canada.map (fun r => (r.person, r.federal, r.provincial, r.recovery, r.contributions, r.due)) =
    [(.ada, 13_417_46, 5_613_27, 0, 5_769_52, 24_800_25), (.ben, 0, 0, 0, 0, 0)] := by
  decide

/-! ## The credits, in the treaty's order

**Canada's credit for US tax on income arising in the US** (XXIV(4)(a),
(5)(b)). Each dividend arises in the US (Art. X; `CanadaUS.source`). The US
tax it bears is its share of the joint return's regular tax by gross income:
$7,880 × $500 / $104,000 = $37.88 of Ada's and $7,880 × $1,500 / $104,000 =
$113.65 of Ben's. A non-citizen would owe 15% (X(2)(b)): $75 and $225. Both
under 15% of the dividend, nothing is deducted under s. 20(11), and all of it
is creditable: $37.88 and $113.65. Ada's is credited in full; Ben has no
Canadian tax to credit it against. -/
example : returns2026.canada.map (fun r => (r.person, r.filed.foreign, r.filed.foreignTax)) =
      [(.ada, 500_00, 37_88), (.ben, 1_500_00, 113_65)] ∧
    share 788000 50000 10400000 = 37_88 ∧ share 788000 150000 10400000 = 113_65 ∧
    CanadaUS.nonCitizenTax US.rates2026 true [(500_00, .dividends true)] = 75_00 := by
  decide

/-- **The US's treaty credit** (XXIV(4)(b), (5)(c), (6)) on Ada's dividend:
Canada's tax on it before its credit is its share of her $19,068.61 by
Canada's taxable income, $500 of $100,750: $94.63. The US credits the lesser
of its own tax and Canada's, each over the larger of the non-citizen tax and
Canada's credit: its $37.88 is under the $75, so nothing. What is left of
Canada's tax, $94.63 − $37.88 = $56.75, is passive category tax for §904.
Ben's is nil: Canada taxes him nothing. -/
example : share 1906861 50000 10075000 = 94_63 ∧ CanadaUS.usCredit 37_88 75_00 94_63 37_88 = 0 ∧
    CanadaUS.leftover 37_88 75_00 94_63 37_88 = 56_75 := by
  decide

/-! **The US's §904 credit on Canada's tax** (XXIV(4)(b)). Ada's Canadian tax
before its credit, $13,455.34 + $5,613.27 = $19,068.61, falls on the US's
categories by Canada's taxable income, $100,750 (Treas. Reg. §1.861-20):
wages $90,000, $17,033.99; the RRSP $10,000, $1,892.66; her gain's half $250,
$47.31. Canada's $47.31 on her $500 gain is under 10% of it, so the gain is
re-sourced (§865(g)(2)), as is Ben's, which Canada does not tax.

The joint return's limits: each basket's share of taxable income by gross
income, then of the regular tax. General, arising in Canada: $71,800 × 90/104
= $62,134.61, and $7,880 × $62,134.61 / $71,800 = $6,819.23. Passive, arising
in Canada (the RRSP): $6,903.84, limit $757.69. Passive, re-sourced (the
gains): $1,380.76, limit $151.53. The credit: $6,819.23 of the $17,033.99;
$757.69 of the $1,892.66 and the $56.75 the treaty left; and all $47.31:
$7,624.23. -/
example : share 1906861 9000000 10075000 = 17_033_99 ∧ share 1906861 1000000 10075000 = 1_892_66 ∧
    share 1906861 25000 10075000 = 47_31 ∧ CanadaUS.source true 500_00 (.gains 47_31) = .resourced ∧
    share 7180000 9000000 10400000 = 62_134_61 ∧ share 788000 6213461 7180000 = 6_819_23 ∧
    share 788000 (share 7180000 1000000 10400000) 7180000 = 757_69 ∧
    share 788000 (share 7180000 200000 10400000) 7180000 = 151_53 ∧
    6_819_23 + 757_69 + 47_31 = 7_624_23 := by
  decide

/-! ## What each carries into 2027

Ada's tax over her limits is carried (§904(c)): $17,033.99 − $6,819.23 =
$10,214.76 of general category tax, and $1,892.66 + $56.75 − $757.69 =
$1,191.72 of passive. On the re-sourced gains the joint limit is the spouses'
by their gains (Treas. Reg. §1.904-3(f)(1)): Ada's $37.88 and Ben's $113.65.
Ada's $47.31 is $9.43 over hers, which Ben's room absorbs (§1.904-3(f)(4)):
nothing carries, and $104.22 of Ben's room is left for a carryback from 2027. -/
example :
    let carried := fun p c s => ((returns2026.carried p).foreign c s)
    (carried .ada .general .canada).left.getLast? = some 10_214_76 ∧
      (carried .ada .passive .canada).left.getLast? = some 1_191_72 ∧
      (carried .ada .passive .resourced).left.sum = 0 ∧ (carried .ben .passive .resourced).room = 104_22 ∧
      US.limitShares 151_53 500_00 1_500_00 = (37_88, 113_65) := by
  decide

/-! ## The tax paid -/

/-- Each country's instalments toward 2026 were a quarter of its base from
2025: $50 to the US and $2,000 to Canada. Canada's fourth, on December 15,
would make $8,000 paid, less the $6,000 paid already; but the household
pays no more than its estimate, Canada's tax on the year's records through
November less the $19,000 withheld in November, from Ada's RRSP withdrawal
and her wages, which is under $6,000: nothing is paid. The US's, on January
15, 2027, is a quarter more of its $200, $50: its estimate, the US's tax on
the whole year's records, $255.77, is more than the $200.
On February 1, after January's settling has decided every 2026 loss, 2026 is
assessed: $255.77 to the US and $24,800.25 to Canada, nothing refunded of
2025's, as Ada's unused tax finds no room in 2025, when nothing was carried;
nothing is paid then.

The bases for 2027: the US's is its 2026 tax, $255.77, the joint return's
$104,000 of adjusted gross income being under $150,000 (§6654(d)(1)(C)).
Canada's is Ada's net tax owing, her federal $13,417.46 and BC $5,613.27,
less the $19,000 withheld: $30.73; under $3,000, but her 2025 net tax owing,
$8,000, was over it, so instalments are still required (s. 156.1(2)(b)).
Ben's is nothing.

In March Canada's first instalment toward 2027 falls due, a quarter of
$30.73, $7.68, and on April 15 the US's, a quarter of $255.77, $63.94; but
2027 has no tax so far, its only record Ada's RRSP contribution, so each is
nothing. On April 15 the US's balance for 2026 is $255.77 less the $200 paid
on account, $55.77; and on April 30 Canada refunds $199.75: its $24,800.25
less the $6,000 of instalments and the $19,000 withheld. April's tax is the
two, net: a refund of $143.98, deposited in checking. Checking, $5,000 +
$8,000 − $10,000 + $73,000 − $2,000 − $5,000 − $50 + $143.98, holds
$69,093.98. The engine assessed what the returns owe, and each person
carries what they say, Ada her net tax owing. -/
example : (report 0).taxes = [] ∧ (report 1).taxes = [instalment .canada (Date.mk 2026 12 15) 0] ∧
    (report 2).taxes = [instalment .us (Date.mk 2027 1 15) 50_00] ∧
    (now 4).assessed .us 2026 = some ⟨255_77, 0, 255_77⟩ ∧ (now 4).assessed .canada 2026 = some ⟨24_800_25, 0, 30_73⟩ ∧
    returns2026.due = 255_77 + 24_800_25 ∧ returns2026.refund = 0 ∧ (report 3).taxes = [] ∧
    ((now 4).carried .ada).owing = 30_73 ∧
    (report 4).taxes = [⟨.canada, 2027, Date.mk 2027 3 15, false, 0⟩] ∧ (report 4).tax = ⟨0, 0⟩ ∧
    (report 5).taxes = [⟨.us, 2027, Date.mk 2027 4 15, false, 0⟩, ⟨.us, 2026, Date.mk 2027 4 15, true, 55_77⟩,
      ⟨.canada, 2026, Date.mk 2027 4 30, true, -199_75⟩] ∧
    (report 5).tax = ⟨0, 0⟩ ∧ (report 5).refunded = 143_98 ∧
    (now 6).books.holdings.cash .checking = 69_093_98 ∧
    (((now 4).carried .ada).foreign .general .canada).left = ((returns2026.carried .ada).foreign .general .canada).left := by
  decide

/-- Had Ada's 2025 net tax owing been $3,000 or less too, no Canadian
instalment would be required for 2027 (s. 156.1(2)(b)); at $8,000 one is. -/
example : Canada.exempt Canada.rates2026 30_73 8_000_00 = false ∧
    Canada.exempt Canada.rates2026 30_73 3_000_00 = true := by
  decide

/-- A year's withholding, instalments and balance make its tax (`step_balance`):
the US's $200 on account and its $55.77 balance are its $255.77, and Canada's
$19,000 withheld, from the withdrawal and the wages, and $6,000 on account
less its $199.75 refunded are its $24,800.25. -/
example : TaxDue.onAccount (now 6).demanded .us 2026 = 200_00 ∧ Withheld.toward (now 6).withheld .us 2026 = 0 ∧
    TaxDue.onAccount (now 6).demanded .canada 2026 = 6_000_00 ∧ Withheld.toward (now 6).withheld .canada 2026 = 19_000_00 ∧
    200_00 + 55_77 = 255_77 ∧ (19_000_00 + 6_000_00 : ℤ) - 199_75 = 24_800_25 := by
  decide

/-- Claiming each balance is the year's whole tax, as if nothing were paid on
account, fails; so does claiming Canada's balance ignores what was withheld,
or only what was withheld from the wages. -/
example : ((report 5).taxes.map (·.amount)) ≠ [0, 255_77, 24_800_25] ∧
    ((report 5).taxes.map (·.amount)) ≠ [0, 55_77, 18_800_25] ∧
    ((report 5).taxes.map (·.amount)) ≠ [0, 55_77, 1_800_25] := by decide

/-! ## A refund and a payment in one month

A household that is refunded and owes in the same month uses the one toward the other. In April
2027 the US's 2026 balance, a $1,000 tax less the $1,100 demanded on account of it, is a refund of
$100, and Canada's, a $300 tax with nothing paid on account, is $300 owed. The US's first 2027
instalment, of a $1,200 base, is nothing, 2027 having no tax so far. The month's tax is the two
balances, net: $200 owed. -/

/-- An April household: `checking` and `brokerage` in its two accounts, the US's 2026 tax assessed
at $1,000 with a $1,200 base for 2027, and $1,100 of instalments demanded on account of 2026; and
Canada's 2026 tax assessed at $300, with no base for 2027. -/
def refunding (checking brokerage : ℕ) : House :=
  { household inCanada held fun
      | .checking => checking
      | .brokerage => brokerage
      | _ => 0
    with assessed := fun j year =>
           if year = 2026 then some (if j = .us then ⟨1_000_00, 0, 1_200_00⟩ else ⟨300_00, 0, 0⟩) else none,
         demanded := [⟨.us, 2026, Date.mk 2026 9 15, false, 1_100_00⟩] }

/-- April 2027. -/
def april : Month := (Date.mk 2027 4 1).toMonth

/-- April 2027 of `refunding checking brokerage`, paying from `order`, with nothing to spend. -/
def refundingApril (order : FundingOrder Acct) (checking brokerage : ℕ) :=
  step plans identical engine april (law 2027) (law 2026) (refunding checking brokerage)
    { date := Date.mk 2027 4 1, refundTo := .checking, feeFrom := .brokerage, funding := order, elections := fun _ => {} }
    { quote := fun _ _ => 100_00 * Share.unit, events := [] }

/-- Paying from checking alone, which holds $200: the $200 net is paid whole, and nothing is left
owed. Paid one by one, Canada's balance would have left $100 unpaid and owed, and the refund put $100
back in checking. -/
example : (refundingApril checkingOnly 200_00 0).2.taxes =
      [⟨.us, 2027, Date.mk 2027 4 15, false, 0⟩, ⟨.us, 2026, Date.mk 2027 4 15, true, -100_00⟩,
        ⟨.canada, 2026, Date.mk 2027 4 30, true, 300_00⟩] ∧
    (refundingApril checkingOnly 200_00 0).2.tax = ⟨200_00, 0⟩ ∧ (refundingApril checkingOnly 200_00 0).2.refunded = 0 ∧
    (refundingApril checkingOnly 200_00 0).1.books.holdings.cash .checking = 0 ∧
    (refundingApril checkingOnly 200_00 0).1.owed = 0 := by
  decide

/-- Paying from checking, empty, then the brokerage, which holds $1,000: the $200 net comes from the
brokerage, which keeps $800, and checking stays empty. Paid one by one, the brokerage would have paid
Canada's $300 balance and the refund put $100 in checking. -/
example : (refundingApril ⟨[.checking, .brokerage], by decide⟩ 0 1_000_00).2.tax = ⟨200_00, 0⟩ ∧
    (refundingApril ⟨[.checking, .brokerage], by decide⟩ 0 1_000_00).1.books.holdings.cash .checking = 0 ∧
    (refundingApril ⟨[.checking, .brokerage], by decide⟩ 0 1_000_00).1.books.holdings.cash .brokerage = 800_00 := by
  decide

/-! ## The end of the horizon

A run that ends after December 2026 has not assessed 2026. Its end assesses it
as if it ended there, under 2026's law (`ending`): the US's balance, $255.77
less the $150 paid on account, is $105.77, and Canada's, $24,800.25 less the
$19,000 withheld and the $6,000 on account, a refund of $199.75; the
household holds $107,000 at December's quote, and none of it is carried, so
nothing is left unpaid. -/
example : (Run.ending plans identical engine law follow november opening outside 1).balances.map
      (fun d => (d.jurisdiction, d.year, d.date, d.balance, d.amount)) =
      [(.us, 2026, Date.mk 2027 1 1, true, 105_77), (.canada, 2026, Date.mk 2027 1 1, true, -199_75)] ∧
    (Run.ending plans identical engine law follow november opening outside 1).unpaid = 0 ∧
    (now 2).resources plans (fun _ => 150_00 * Share.unit) = 107_000_00 := by
  decide

/-- The same household, had it paid nothing toward 2026 and had nothing withheld, and
carried unpaid $100,000 of an earlier balance (which was reported unpaid when
it was first left so): its balances are the whole $255.77 and $24,800.25. What
it holds, $107,000, pays what it carried first, and the $7,000 left meets
the balances, so $25,056.02 less $7,000, $18,056.02, is left unpaid; the
$100,000 carried is not counted again. -/
def owing : House :=
  { now 2 with demanded := [], withheld := [], owed := 100_000_00 }

example : (ending engine plans december (law 2026) (law 2025) owing (fun _ => 150_00 * Share.unit) (fun _ => {})).balances.map
      (fun d => d.amount) = [255_77, 24_800_25] ∧
    (ending engine plans december (law 2026) (law 2025) owing (fun _ => 150_00 * Share.unit) (fun _ => {})).unpaid = 18_056_02 := by
  decide

/-! ## A contribution, read by the next year's return

Ada's $5,000 premium of January 4, 2027 is reported as a contribution to her
RRSP, and moves cash between the household's accounts: nothing paid in. Her
2026 return adds to her RRSP deduction limit 18% of her $90,000 of earned
income, $16,200, under 2026's $33,810 dollar limit (T4040, Chart 3), and none
of it was used. So 2027's Canadian return, read from what the run did,
deducts the whole $5,000 (s. 146(5)); Ben contributed nothing. -/
example : (report 2).paid.take 1 = [⟨.ada, Date.mk 2027 1 4, .rrsp, 5_000_00, .contributed⟩] ∧
    (report 2).contributed = 5_000_00 ∧ (returns2026.carried .ada).rrspRoom = 16_200_00 ∧
    ((Returns.of ((now 3).given .us (law 2027 .us) born fun _ => true) (law 2027 .us) (law 2027 .canada) (now 3).paid
        ((now 3).longTerm .us) ((now 3).register.realized .canada) ((now 3).paired .us .canada (law 2027 .us) (law 2027 .canada))
        returns2026.carried).canada.map
      fun r => (r.person, r.filed.rrspDeduction)) = [(.ada, 5_000_00), (.ben, 0)] := by
  decide

/-! ## Deferrals into employer plans, read from what the run did

A second invented household, Ada and Ben again, with checking, Ben's 401(k)
and Ada's governmental §457(b) plan. On June 12, 2026 Ben is paid $160,000
for work in the US by the employer sponsoring his 401(k), defers $40,000 into
it and has $6,000 withheld toward the US; Ada is paid $100,000 for work in the
US by a state, defers $30,000 into its §457(b) plan and has $4,000 withheld
toward the US. Ben's employer paid him $140,000 in 2025, which he carries in.
Both countries shelter both plans (`US.shelters`, `Canada.shelters`). Their
2025 US tax was $40,000, on adjusted gross income over $150,000, so their
2026 base is 110% of it, $44,000 (§6654(d)(1)(C)); they paid the first
quarter, $11,000, on April 15. -/

/-- The second household's accounts. -/
inductive Saving where
  | checking
  | k401
  | gov457
deriving DecidableEq, Repr

instance : FinEnum Saving := FinEnum.ofList [.checking, .k401, .gov457] (by intro a; cases a <;> simp)

/-- Checking is ordinary, held jointly; the 401(k) is Ben's and the §457(b)
plan Ada's. -/
def savingWrapper : Saving → Wrapper
  | .checking => .ordinary
  | .k401 => .elective
  | .gov457 => .governmental

def savingHeld : Saving → Holding Person
  | .checking => .joint ⟨[(.ada, 1), (.ben, 1)], by decide, by decide⟩ (by decide)
  | .k401 => .inCommon (.sole .ben)
  | .gov457 => .inCommon (.sole .ada)

/-- The second household on June 1, 2026: nothing in any account. Ben carries
the $140,000 his employer paid him in 2025. The US assessed $40,000 for 2025,
a base of $44,000, of which a quarter was paid on April 15. -/
def saver : Household Country Person Saving Fund Wrapper Status Item (Person → Carry Saving) where
  facts person := ⟨person ≠ .eve, Cast.spouse person, usCitizenInCanada⟩
  heirs
    | .ada | .ben => children
    | .cy => ⟨[(.di, 1), (.eve, 1)], by decide, by decide⟩
    | .di | .eve => .sole .cy
  books := .opening savingWrapper savingHeld (fun _ => 0) fun j => (law2026 j).pools
  register := .empty
  carried p := if p = .ben then { Carry.none with sponsorWages := 140_000_00 } else .none
  assessed j year := if j = .us ∧ year = 2025 then some ⟨40_000_00, 0, 44_000_00⟩ else none
  demanded := [⟨.us, 2026, Date.mk 2026 4 15, false, 11_000_00⟩]

/-- June 2026: each pay, its deferral deposited in the plan and what is
withheld paid toward the US. -/
def june : Month := (Date.mk 2026 6 1).toMonth

/-- The month, run on the step, with the US and Canadian tax engine; the household acts on payday. -/
def saved :=
  step plans identical (Household.assess .us .canada (fun _ law => law .us) (fun _ law => law .canada) born fun _ => true)
    june (law 2026) (law 2025) saver { date := Date.mk 2026 6 12, refundTo := .checking, feeFrom := .checking, funding := ⟨[.checking], by decide⟩, elections := fun _ => {} }
    { quote := fun _ _ => 100_00 * Share.unit, events := [],
      pays := [{ person := .ben, date := Date.mk 2026 6 12, account := .checking, amount := 160_000_00,
                 item := .wages true false, deferral := some ⟨.k401, 40_000_00⟩, withheld := [(.us, 6_000_00)] },
               { person := .ada, date := Date.mk 2026 6 12, account := .checking, amount := 100_000_00,
                 item := .wages true false, deferral := some ⟨.gov457, 30_000_00⟩, withheld := [(.us, 4_000_00)] }] }

/-- Each pay is reported whole, with its deferral, and what was withheld from
it; checking takes $114,000 and $66,000, the 401(k) $40,000 and the §457(b)
plan $30,000, and the US $6,000 and $4,000 on account. The US's June 15
instalment would be the half of the $44,000 base due by then, $22,000, less
the $11,000 paid in April and the $10,000 withheld by June 15 (§6654(g)(1)):
$1,000; but the household's estimate of its 2026 tax as June began, with no
2026 record in its books, is nothing, so it pays nothing. Canada assessed
nothing for 2025, so its instalment is nil. Each pay's gross is what it
deposited and what was withheld (`Pay.gross`). -/
example : saved.2.paid.take 2 = [⟨.ben, Date.mk 2026 6 12, .checking, 160_000_00, .income (.wages true false) (some ⟨.k401, 40_000_00⟩)⟩,
      ⟨.ada, Date.mk 2026 6 12, .checking, 100_000_00, .income (.wages true false) (some ⟨.gov457, 30_000_00⟩)⟩] ∧
    saved.2.withheld = [⟨.ben, .us, Date.mk 2026 6 12, 6_000_00⟩, ⟨.ada, .us, Date.mk 2026 6 12, 4_000_00⟩] ∧
    saved.2.taxes = [⟨.us, 2026, Date.mk 2026 6 15, false, 0⟩, ⟨.canada, 2026, Date.mk 2026 6 15, false, 0⟩] ∧
    saved.2.tax = ⟨0, 0⟩ ∧
    saved.1.books.holdings.cash .checking = 180_000_00 ∧ saved.1.books.holdings.cash .k401 = 40_000_00 ∧
    saved.1.books.holdings.cash .gov457 = 30_000_00 := by
  decide

/-- A withdrawal of $10,000 Ben orders from his 401(k) must have $2,000
withheld toward the US, 20% (§3405(c)(1)(B)): with $1,000 the step would
refuse it, with $2,000 make it. -/
example :
    let short : Withdrawal Country Saving := { plan := .k401, account := .checking, amount := 10_000_00, withheld := [(.us, 1_000_00)] }
    let full : Withdrawal Country Saving := { plan := .k401, account := .checking, amount := 10_000_00, withheld := [(.us, 2_000_00)] }
    let action : Action Country Saving Fund (Person → Canada.GiftClaim Person) := { date := Date.mk 2026 6 1, refundTo := .checking, feeFrom := .checking, funding := ⟨[.checking], by decide⟩, withdrawals := [short, full], elections := fun _ => {} }
    saver.makes plans june action short = false ∧ saver.makes plans june action full = true := by
  decide

/-- The forecast resolves time to the month: with an estimate of the year's
tax as large as the base, $44,000, and the pays on June 30, after the
instalment's day, what they withheld would still count toward June's
instalment, $1,000. An estimate of $21,500 holds it to $500, what the
estimate leaves above the $11,000 paid and the $10,000 withheld; one of
$15,000, under what was paid and withheld, to nothing. -/
example :
    let w : List (Withheld Country Person) :=
      [⟨.ben, .us, Date.mk 2026 6 30, 6_000_00⟩, ⟨.ada, .us, Date.mk 2026 6 30, 4_000_00⟩]
    (Laws.instalments june (law 2026) (law 2025) saver.assessed (fun _ _ => 44_000_00) saver.demanded w).map
        (·.amount) = [1_000_00, 0] ∧
      (Laws.instalments june (law 2026) (law 2025) saver.assessed (fun _ _ => 21_500_00) saver.demanded w).map
        (·.amount) = [500_00, 0] ∧
      (Laws.instalments june (law 2026) (law 2025) saver.assessed (fun _ _ => 15_000_00) saver.demanded w).map
        (·.amount) = [0, 0] := by
  decide

/-- The year's returns, read from what the month reported. -/
def savedReturns : Returns Person Saving :=
  Returns.of (saved.1.given .us (law 2026 .us) born fun _ => true) (law 2026 .us) (law 2026 .canada) saved.1.paid
    (saved.1.longTerm .us) (saved.1.register.realized .canada) (saved.1.paired .us .canada (law 2026 .us) (law 2026 .canada))
    saved.1.carried

/-- **The 2026 joint return excludes what each deferred, within the year's
limits** (Notice 2025-67): Ben, 58, whose employer paid him $140,000 in 2025,
under $150,000, excludes $24,500 and the $8,000 catch-up, $32,500 of his
$40,000; Ada excludes $24,500 of her $30,000, a §457(b) plan's limit
(§457(b)(2), (c)). Each defers out of wages arising in the US. Ben carries
into 2027 the $160,000 his employer paid him in 2026, and Ada nothing. -/
example : savedReturns.us.map (fun r => r.years.map fun x =>
      (x.1, x.2.deferred .elective .us, x.2.excludedAt US.rates2026.limits .elective .us,
        x.2.deferred .governmental .us, x.2.excludedAt US.rates2026.limits .governmental .us)) =
      [[(.ada, 0, 0, 30_000_00, 24_500_00), (.ben, 40_000_00, 32_500_00, 0, 0)]] ∧
    (savedReturns.carried .ben).sponsorWages = 160_000_00 ∧ (savedReturns.carried .ada).sponsorWages = 0 := by
  decide

/-- In 2027, under 2026's rules assumed, the same deferral of Ben's is
excluded only to $24,500: his employer paid him over $150,000 in 2026, so his
catch-up must be Roth (§414(v)(7)(A)), and a deferral before tax beyond the
limit is an excess deferral. -/
example : ((Returns.of (saved.1.given .us (law 2027 .us) born fun _ => true) (law 2027 .us) (law 2027 .canada)
      [⟨.ben, Date.mk 2027 6 30, .checking, 160_000_00, .income (.wages true false) (some ⟨.k401, 40_000_00⟩)⟩]
      (fun _ => []) (fun _ => []) (fun _ => []) savedReturns.carried).us.map fun r => r.years.map fun x =>
        (x.1, x.2.excludedAt US.rates2026.limits .elective .us)) = [[(.ada, 0), (.ben, 24_500_00)]] := by
  decide

/-- Claiming Ben excludes all he deferred, as if there were no limit, fails. -/
example : savedReturns.us.map (fun r => r.years.map fun x => x.2.excludedAt US.rates2026.limits .elective .us) ≠
    [[0, 40_000_00]] := by
  decide

end Merrillfront.TaxExamples
