module

public import Merrillfront.Core.Cash.Spec
public import Merrillfront.Core.Cast

/-!
# Worked examples of cash in two currencies

An invented household, Ada and Ben, with a joint account Ada furnished a
quarter of and Ben three quarters, and an account of Ada's own, each holding
US and Canadian dollars, kept by two invented countries: one that measures in
US dollars and keys each account's cash on its own, as the US keeps a basis
for an account's Canadian dollars, and one that measures in Canadian dollars
and pools each member's cash of a currency across accounts, as Canada keeps
adjusted cost base under ITA s. 47. No country's law is applied here: which
currency is each country's own, which key it uses and the day's quotes are
all the books are told. Each `example` is a claim Lean checks when the file
builds. Amounts are in cents, with the cents after the last `_`.
-/

@[expose] public section

namespace Merrillfront.CashExamples

open Merrillfront Merrillfront.Cast

inductive Acct where
  | joint
  | adaOwn
deriving DecidableEq, Repr

instance : Fintype Acct where
  elems := {.joint, .adaOwn}
  complete account := by cases account <;> decide

inductive Currency where
  | usd
  | cad
deriving DecidableEq, Repr

instance : Fintype Currency where
  elems := {.usd, .cad}
  complete c := by cases c <;> decide

/-- Two invented countries: one that measures in US dollars and keys each
account's cash on its own, one that measures in Canadian dollars and pools. -/
inductive Country where
  | dollars
  | loonies
deriving DecidableEq, Repr

def functional : Country → Currency
  | .dollars => .usd
  | .loonies => .cad

def pools : Country → Unit → Bool
  | .dollars, _ => false
  | .loonies, _ => true

def holding : Acct → Holding Person
  | .joint => .joint ⟨[(.ada, 1), (.ben, 3)], by decide, by decide⟩ (by decide)
  | .adaOwn => .inCommon (.sole .ada)

/-- A day's quotes: a Canadian dollar for `usdPerCad` ten-thousandths of a US
dollar, and a US dollar for `cadPerUsd` ten-thousandths of a Canadian one. -/
def quotes (usdPerCad cadPerUsd : ℕ) (pos : 0 < usdPerCad ∧ 0 < cadPerUsd) : Quotes Currency
  | .cad, .usd => ⟨usdPerCad, 10_000, pos.1, by decide⟩
  | .usd, .cad => ⟨cadPerUsd, 10_000, pos.2, by decide⟩
  | .usd, .usd => ⟨1, 1, by decide, by decide⟩
  | .cad, .cad => ⟨1, 1, by decide, by decide⟩

/-- Three days' quotes: C$1 for US$0.7300 (US$1 for C$1.3699), then US$0.7400
(C$1.3514), then US$0.7143 (C$1.4000). -/
def first : Quotes Currency := quotes 7_300 13_699 (by decide)
def second : Quotes Currency := quotes 7_400 13_514 (by decide)
def third : Quotes Currency := quotes 7_143 14_000 (by decide)

def opening : CashBooks functional Person Acct Unit := .opening (fun _ => ()) holding pools

def run (history : List (CashOp Country Person Acct Currency)) :
    Option (CashBooks functional Person Acct Unit × (Country → Person → Change)) :=
  opening.run history

/-- Ada is paid C$10,000.00 into her own account on the first day, and the
joint account receives C$4,000.00. -/
def paid : List (CashOp Country Person Acct Currency) :=
  [.deposit .adaOwn .cad ⟨10_000_00⟩ first, .deposit .joint .cad ⟨4_000_00⟩ first]

/-! ## Foreign cash is property in a country's records -/

/-- To the country that measures in US dollars, Ada's Canadian dollars are
property with a basis: her C$10,000.00 at US$7,300.00, their value that day.
To the other they are its own currency, and it keeps no record of them. -/
example : (run paid).map (fun (b, _) => ((b.money .dollars .ada).get (.held .adaOwn .cad),
      (b.money .loonies .ada).get (.held .adaOwn .cad), (b.money .loonies .ada).get (.pool .cad)))
    = some (some ⟨10_000_00, 7_300_00, by decide⟩, none, none) := by decide

/-- The joint account's C$4,000.00 is Ada's quarter and Ben's three quarters,
by what each furnished: C$1,000.00 at US$730.00 and C$3,000.00 at
US$2,190.00. -/
example : (run paid).map (fun (b, _) => ((b.cash.purse .joint .cad).map (·.owners),
      (b.money .dollars .ada).get (.held .joint .cad), (b.money .dollars .ben).get (.held .joint .cad)))
    = some (some [(.ada, 1_000_00), (.ben, 3_000_00)], some ⟨1_000_00, 730_00, by decide⟩,
      some ⟨3_000_00, 2_190_00, by decide⟩) := by decide

/-! ## An exchange is a sale of one currency and a purchase of the other

On the second day Ada exchanges C$5,000.00 for US dollars at the day's quote,
US$0.7400 each, and receives US$3,700.00. -/

def exchanged : List (CashOp Country Person Acct Currency) :=
  paid ++ [.exchange .adaOwn .adaOwn .cad .usd ⟨5_000_00⟩ ⟨7_400, 10_000, by decide, by decide⟩ second]

/-- To the country that measures in US dollars, half her Canadian dollars
leave her record with half their basis, US$3,650.00, and fetch the
US$3,700.00 received: a US$50.00 gain. To the other, she bought US$3,700.00
for the C$5,000.00 she paid, which is their cost in her pool. -/
example : (run exchanged).map (fun (b, changes) => ((changes .dollars .ada).gain,
      (b.money .dollars .ada).get (.held .adaOwn .cad), (changes .loonies .ada).gain,
      (b.money .loonies .ada).get (.pool .usd)))
    = some (50_00, some ⟨5_000_00, 3_650_00, by decide⟩, 0, some ⟨3_700_00, 5_000_00, by decide⟩) := by decide

/-- Claiming the exchange realized nothing in US dollars fails. -/
example : (run exchanged).map (fun (_, changes) => (changes .dollars .ada).gain) ≠ some 0 := by decide

/-! ## Spending foreign cash realizes its gain

On the third day Ada spends US$1,850.00 of it, worth C$2,590.00 that day at
C$1.4000. -/

def spent : List (CashOp Country Person Acct Currency) := exchanged ++ [.withdraw .adaOwn .usd ⟨1_850_00⟩ third]

/-- Half her pool leaves at half its cost, C$2,500.00, and fetches C$2,590.00:
a C$90.00 gain to the country that measures in Canadian dollars, and nothing
to the other, to which they are its own. -/
example : (run spent).map (fun (b, changes) => ((changes .loonies .ada).gain, (changes .dollars .ada).gain,
      (b.money .loonies .ada).get (.pool .usd), b.cash.unitsIn .usd))
    = some (90_00, 50_00, some ⟨1_850_00, 2_500_00, by decide⟩, 1_850_00) := by decide

/-! ## Each country's books balance in its own currency

The household's cash in a country's currency, plus every member's cost of the
other: deposits in at their value, the spending out at its value, and what was
realized (`run_balances`). -/

def balance (b : CashBooks functional Person Acct Unit) (j : Country) : ℕ :=
  b.cash.unitsIn (functional j) + (b.money j .ada).basis + (b.money j .ben).basis

/-- In US dollars: nothing in US dollars at first; C$14,000.00 deposited at
US$10,220.00; US$1,850.00 spent; US$50.00 realized. In Canadian dollars:
C$14,000.00 deposited, the spending at C$2,590.00, C$90.00 realized. -/
example : (run spent).map (fun (b, _) => (balance b .dollars, balance b .loonies))
    = some (10_220_00 - 1_850_00 + 50_00, 14_000_00 - 2_590_00 + 90_00) := by decide

/-- A transfer moves the cost with the cash: Ada's US$1,850.00 moved into the
joint account stays hers, and in the pooled country stays in her pool. -/
example : (run (spent ++ [.transfer .adaOwn .joint .usd ⟨1_850_00⟩])).map (fun (b, changes) =>
      ((b.cash.purse .joint .usd).map (·.owners), (b.money .loonies .ada).get (.pool .usd),
        (changes .loonies .ada).gain))
    = some (some [(.ada, 1_850_00)], some ⟨1_850_00, 2_500_00, by decide⟩, 90_00) := by decide

/-! ## Passing a joint purse at death -/

/-- Ada's quarter passes to Ben. The dollar country steps her US$730 cost
up to US$740. The currency's home country keeps no cost. -/
def inherited := run (paid ++ [.pass .joint .cad .ada (.sole .ben) fun
  | .dollars => some ⟨1_000_00, 740_00, false, by decide⟩
  | .loonies => none])

example : inherited.map (fun (b, _) =>
    ((b.cash.purse .joint .cad).unitsOf .ada, (b.cash.purse .joint .cad).unitsOf .ben,
      (b.money .dollars .ada).get (.held .joint .cad), (b.money .dollars .ben).get (.held .joint .cad)))
    = some (0, 4_000_00, none, some ⟨4_000_00, 2_930_00, by decide⟩) := by decide

example : inherited.map (fun (b, changes) =>
    ((changes .dollars .ada).stepped, (changes .dollars .ada).gain, (b.money .loonies .ben).get (.pool .cad)))
    = some (10_00, 0, none) := by decide

/-! ## Settlement rounds down, reporting rounds half up -/

/-- Two Canadian cents at US$0.75 per C$1 report as two US cents but
deliver just one. Exchanging that cent back delivers one Canadian cent. -/
def price : Quote Currency.cad Currency.usd := ⟨3, 4, by decide, by decide⟩

example : (price.convert ⟨2⟩).cents = 2 ∧ (price.proceeds ⟨2⟩).cents = 1 := by decide

example : (run (paid ++ [.exchange .adaOwn .adaOwn .cad .usd ⟨2⟩ price first,
      .exchange .adaOwn .adaOwn .usd .cad ⟨1⟩ price.reciprocal first])).map (fun (b, _) =>
      ((b.cash.purse .adaOwn .cad).units, (b.cash.purse .adaOwn .usd).units))
    = some (10_000_00 - 1, 0) := by decide

/-! ## Refused -/

/-- More than the purse holds, an exchange of a currency for itself, and one
whose proceeds round down to nothing are refused. -/
example : (run (paid ++ [.withdraw .adaOwn .cad ⟨10_000_01⟩ first])).isNone := by decide
example : (run (paid ++ [.exchange .adaOwn .adaOwn .cad .cad ⟨1_00⟩ ⟨1, 1, by decide, by decide⟩ first])).isNone := by
  decide
example : (run (paid ++ [.exchange .adaOwn .adaOwn .cad .usd ⟨1⟩ ⟨1, 10_000, by decide, by decide⟩ first])).isNone := by
  decide
example : (run (paid ++ [.exchange .adaOwn .adaOwn .cad .usd ⟨1⟩ price first])).isNone := by decide

end Merrillfront.CashExamples
