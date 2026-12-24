module

public import Merrillfront.Household.Examples

/-!
# A year's returns with sales, one disposition at a time

The invented household of `Household/Examples.lean`, through its 2026
returns (`Returns.of`) with each disposition given, so that each is sourced
before any netting (`Returns.Stage.sourced`). In every case Ada, a US citizen
resident in British Columbia, is paid $60,000 of wages for work in Canada,
and each stock sale is in the brokerage on September 1, 2026, with its gain
the same in both countries' books. A disposition's loss is tested as
`StockSales.foreignLoss` tests it, at the top rate the residual of
`StockSales.residual` is given. Nothing is carried into the year.

* Ada alone, single, with one long-term gain of $30,000 (`alone`).
* Ada alone, single, with that gain and a long-term loss of $8,000 on another
  sale (`withLoss`).
* Ada alone, single, with a short-term gain of $5,000 and a long-term gain of
  $25,000 (`shortAndLong`).
* Ada alone, single, with no sale (`noSale`).
* Ada and Ben filing jointly, the gain Ada's and the loss Ben's (`joint`).

Amounts are cents. Each figure is the specification's, read by `decide`.
-/

@[expose] public section

namespace Merrillfront.SaleExamples

open Merrillfront Merrillfront.Law Merrillfront.HouseholdExamples Merrillfront.Cast

set_option maxRecDepth 4000

/-- When each was born: Ada on January 15, 1970, Ben on July 1, 1968, their
children in 2010 and 2012, and Eve, not yet born, in 2030. -/
def born : Person → Date
  | .ada => Date.mk 1970 1 15
  | .ben => Date.mk 1968 7 1
  | .cy => Date.mk 2010 3 1
  | .di => Date.mk 2012 9 1
  | .eve => Date.mk 2030 1 1

/-- The household with Ada and Ben unmarried, each filing alone. -/
def unmarried : House := household inCanada held (fun _ => 0) false

/-- What the returns read of the household `h`: its facts, the accounts'
wrappers, whether a married couple files jointly, and Ada's short-term net
from the US record, `short`. -/
def given (h : House) (joint : Bool) (short : ℤ := 0) : Given Person Acct :=
  { facts := h.facts, born, wrapper := wrapperOf, joint := fun _ => joint,
    usShort := fun _ p => if p = .ada then short else 0 }

/-- Ada's wages: $60,000 for work in Canada, paid into checking. -/
def wages : Payment Person Acct Item :=
  ⟨.ada, Date.mk 2026 6 30, .checking, 60_000_00, .income (.wages false false) none⟩

/-- A sale on September 1, 2026, of a gain of `gain` in both books, `long` of
it held long-term, with no observed payment. -/
def sale (gain long : ℤ) : StockSales.Disposition := ⟨gain, gain, long, none, true, 267500⟩

/-- The record of the gains `gains`, realized on September 1, 2026, in the
brokerage. -/
def realized (gains : List ℤ) : List (Realized Acct) := gains.map fun g => ⟨Date.mk 2026 9 1, .brokerage, g⟩

/-- Ada's, and nobody else's. -/
def ada {α : Type} (a : List α) : Person → List α := fun p => if p = .ada then a else []

/-- The returns of a year with Ada's wages and the records and sales given:
`long` the long-term gains on the US record, `canada` the gains on Canada's. -/
def year (g : Given Person Acct) (long canada : Person → List ℤ)
    (sales : Person → List StockSales.Disposition) : Returns Person Acct :=
  Returns.of g (law2026 .us) (law2026 .canada) [wages] (fun p => realized (long p))
    (fun p => realized (canada p)) sales fun _ => .none

/-- What each US return owes: its regular tax, its foreign tax credit and its
tax due. -/
def usFigures (r : Returns Person Acct) : List (List Person × ℕ × ℕ × ℕ) :=
  r.us.map fun u => (u.members, u.owed.regular, u.owed.credit, u.due)

/-- Each Canadian return's federal and provincial tax. -/
def canadaFigures (r : Returns Person Acct) : List (Person × ℕ × ℕ) :=
  r.canada.map fun c => (c.person, c.federal, c.provincial)

/-- A person's sales, sourced: the gains in the ordinary Canadian basket, the
treaty's re-sourced one and the US, and the foreign and domestic losses. -/
def sourcedOf (r : Returns Person Acct) (p : Person) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let s := r.sources p
  (s.canadianGain, s.treatyGain, s.domesticGain, s.foreignLoss, s.domesticLoss)

/-! ## No sale -/

def noSale : Returns Person Acct := year (given unmarried false) (fun _ => []) (fun _ => []) fun _ => []

/-- With wages alone, the US regular tax is $5,020.00 and Canada's tax on the
wages credits all of it; Canada's tax is $5,338.29 federal and $2,567.39 in
British Columbia. -/
example : usFigures noSale = [([.ada], 5_020_00, 5_020_00, 0)] ∧
    canadaFigures noSale = [(.ada, 5_338_29, 2_567_39)] := by
  decide

/-! ## A gain alone -/

def alone : Returns Person Acct :=
  year (given unmarried false) (ada [30_000_00]) (ada [30_000_00]) (ada [sale 30_000_00 30_000_00])

/-- The gain fails §865(g)(2)'s test on the estimate of Canada's tax on it, so
it is re-sourced by the treaty; the US regular tax rises to $8,687.50, and
the credit leaves two cents of it. -/
example : sourcedOf alone .ada = (0, 30_000_00, 0, 0, 0) ∧
    usFigures alone = [([.ada], 8_687_50, 8_687_48, 2)] ∧
    canadaFigures alone = [(.ada, 8_413_29, 3_722_39)] := by
  decide

/-! ## A gain with a loss on another sale -/

def withLoss : Returns Person Acct :=
  year (given unmarried false) (ada [30_000_00, -8_000_00]) (ada [30_000_00, -8_000_00])
    (ada [sale 30_000_00 30_000_00, sale (-8_000_00) (-8_000_00)])

/-- **Each sale sourced before netting.** The $30,000 gain is tested alone,
and fails on Canada's tax shared to it, so the treaty re-sources it whole; the
$8,000 loss is a foreign loss, which nets against no re-sourced gain. It
offsets only gain of the 15 percent group, so the credit's limit counts it at
15/37 (Treas. Reg. §1.904(b)-1(d)), and §904(f)(5) spreads that over the other
baskets. The US regular tax is $7,487.50, and Canada's tax is $7,593.29
federal and $3,414.39 in British Columbia.

The credit leaves $121.15. Of the $22,000 of net gain $5,550 is taxed at
nothing, so the same part of the $30,000 counts for nothing in the limit,
while the loss counts at 15/37 throughout ((d)(2), (f)(4)(ii)): the baskets
add up to less than the whole though all the income is foreign.

The loss is foreign because a gain on the sale would have been taxable in
Canada at a top rate of at least 10 percent (Treas. Reg. §1.865-2(a)(3)(i);
`StockSales.foreignLoss`), and ordinary passive ((a)(5)).

The figure rests on one reading the supplied texts leave open, **the measure
of Canada's tax paid on one gain**. §865(g)(2) asks for the tax "actually paid
... with respect to that gain"; read here as Canada's tax on the net
inclusion, shared among the gains by their positive Canadian gain, which fails
the test. A marginal measure, the tax with and without the gain, would pass
it. A regulation or ruling under §865(g)(2) saying how to measure the tax on
one gain beside the year's other sales would settle it. -/
example : sourcedOf withLoss .ada = (0, 30_000_00, 0, 8_000_00, 0) ∧
    usFigures withLoss = [([.ada], 7_487_50, 7_366_35, 121_15)] ∧
    canadaFigures withLoss = [(.ada, 7_593_29, 3_414_39)] := by
  decide

/-! ## A short-term and a long-term gain -/

def shortAndLong : Returns Person Acct :=
  year (given unmarried false 5_000_00) (ada [25_000_00]) (ada [5_000_00, 25_000_00])
    (ada [sale 5_000_00 0, sale 25_000_00 25_000_00])

/-- Both gains are re-sourced; the short-term one is taxed at ordinary rates,
so the US regular tax is $9,287.50, and the credit leaves a cent of it.
Canada taxes the two as it taxes the one gain of the same amount. -/
example : sourcedOf shortAndLong .ada = (0, 30_000_00, 0, 0, 0) ∧
    usFigures shortAndLong = [([.ada], 9_287_50, 9_287_49, 1)] ∧
    canadaFigures shortAndLong = [(.ada, 8_413_29, 3_722_39)] := by
  decide

/-! ## A joint return, the gain one spouse's and the loss the other's -/

def joint : Returns Person Acct :=
  year (given house true) (fun p => if p = .ada then [30_000_00] else if p = .ben then [-8_000_00] else [])
    (fun p => if p = .ada then [30_000_00] else if p = .ben then [-8_000_00] else [])
    (fun p => if p = .ada then [sale 30_000_00 30_000_00] else if p = .ben then [sale (-8_000_00) (-8_000_00)] else [])

/-- On the joint return each spouse's sale is sourced as their own: Ada's gain
re-sourced, Ben's loss foreign. The return's regular tax, $2,840.00, is all
credited. Canada taxes each alone: Ada as with the gain alone, and Ben, with
no income, nothing. -/
example : sourcedOf joint .ada = (0, 30_000_00, 0, 0, 0) ∧ sourcedOf joint .ben = (0, 0, 0, 8_000_00, 0) ∧
    usFigures joint = [([.ada, .ben], 2_840_00, 2_840_00, 0)] ∧
    canadaFigures joint = [(.ada, 8_413_29, 3_722_39), (.ben, 0, 0)] := by
  decide

end Merrillfront.SaleExamples
