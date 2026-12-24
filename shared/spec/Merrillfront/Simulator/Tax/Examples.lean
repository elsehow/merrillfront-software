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
facts and every payment and gain as they then stand, nothing carried in. -/
def returns2026 : Returns Person Acct :=
  Returns.of ((now 3).given .us (law 2026 .us) born fun _ => true) (law 2026 .us) (law 2026 .canada) (now 3).paid
    ((now 3).longTerm .us) ((now 3).register.realized .canada) ((now 3).paired .us .canada (law 2026 .us) (law 2026 .canada))
    fun _ => .none

/-! ## What the year reported -/

/-- November: Ada's withdrawal is reported whole, $10,000 to her from an RRSP
worth $30,000 just before, of which $2,000 is withheld toward Canada and
$8,000 deposited in checking (`Withdrawal.gross`); checking, then worth
$13,000, pays the $10,000 of essentials on the same day, November 2, the
action's, a withdrawal to each of its two owners of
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

/-- A year's withholding, instalments and balance make its tax (`step_balance`):
the US's $200 on account and its $55.77 balance are its $255.77, and Canada's
$19,000 withheld, from the withdrawal and the wages, and $6,000 on account
less its $199.75 refunded are its $24,800.25. -/
example : TaxDue.onAccount (now 6).demanded .us 2026 = 200_00 ∧ Withheld.toward (now 6).withheld .us 2026 = 0 ∧
    TaxDue.onAccount (now 6).demanded .canada 2026 = 6_000_00 ∧ Withheld.toward (now 6).withheld .canada 2026 = 19_000_00 ∧
    200_00 + 55_77 = 255_77 ∧ (19_000_00 + 6_000_00 : ℤ) - 199_75 = 24_800_25 := by
  decide

end Merrillfront.TaxExamples
