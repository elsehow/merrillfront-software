module

public import Merrillfront.Program.Rule
public meta import Merrillfront.Program.Rule

/-! # The rule at work, for an invented household and an invented law -/

@[expose] public meta section

namespace Domain.RuleExample
open Tax

def ann : Person := 0
def bank : Account := 0
def ira : Account := 1
def loonie : Asset := .other 0
def world : Asset := .other 1
def bonds : Asset := .other 2

def facts : Facts where
  people := 1
  born _ := ⟨1990, 1, 1, by decide, by decide⟩
  status _ := Merrillfront.Law.usCitizenInCanada
  spouse _ := none
  joint := false
  opener _ := ann
  wrapper a := if a = ira then .ira else .ordinary
  loonie
  first := 2027
  before _ := .none
  investment _ := 0
  lastYear _ := 0
  figures _ _ := ⟨Merrillfront.Law.US.rates2026, Merrillfront.Law.Canada.rates2026⟩

/-- Canada takes a tenth of what came in and what was gained in a year, the April after. -/
def tenth : Law Word := fun h => (List.range' 2027 (h.month / 12 + 1 - 2027)).map fun year =>
  let within := h.history.filter (·.month / 12 = year)
  let gained := (((facts.sales h).filter (·.month / 12 = year)).map (·.canada)).sum
  let came := (within.map fun e => match e.word with | .received _ _ => ((came e).map (·.amount)).getD 0 | _ => 0).sum
  ⟨.tax .canada year, loonie, if 12 * (year + 1) + 3 ≤ h.month then (gained + came) / 10 else 0⟩

def market (price : ℚ) : Market :=
  let p := fun x => if x = loonie then 3/4 else if x = world then price else if x = bonds then 5000 else 1
  ⟨p, p, fun _ => le_rfl⟩

/-- $240,000 in stocks, bought at $50, $110 and $130, $20,000 in the bank, and $50,000 of bonds in an IRA. -/
def start : Tax.Household where
  history := [
    ⟨2020 * 12, market 5000, .other 1, [⟨bank, .dollar, 23200000⟩, ⟨ira, .dollar, 5000000⟩]⟩,
    ⟨2020 * 12, market 5000, .buy, [⟨bank, .dollar, -5000000⟩, ⟨bank, world, 1000⟩]⟩,
    ⟨2020 * 12, market 5000, .buy, [⟨ira, .dollar, -5000000⟩, ⟨ira, bonds, 1000⟩]⟩,
    ⟨2025 * 12, market 11000, .buy, [⟨bank, .dollar, -11000000⟩, ⟨bank, world, 1000⟩]⟩,
    ⟨2026 * 12, market 13000, .buy, [⟨bank, .dollar, -5200000⟩, ⟨bank, world, 400⟩]⟩]
  month := 2027 * 12
  market := market 10000

/-- 80% in stocks, trading at 5% away. It spends C$5,000 a month, and $30,000 of tuition in April. -/
def rule : Rule where
  facts
  law := tenth
  spends h := [(.other 2, loonie, 500000)] ++ if h.month % 12 = 3 then [(.other 3, .dollar, 3000000)] else []
  stock := world
  bond := bonds
  isStock x := x = world
  target := 4/5
  drift := 1/20
  bank
  accounts := [ira, bank]
  givers := [bank, ira]

/-- Pay is C$7,000 a month. Stocks fall by three tenths in the fourth month and recover in the ninth. -/
def future : World Word := fun h =>
  let t := h.month + 1 - 2027 * 12
  ⟨market (if 3 ≤ t ∧ t < 8 then 7000 else 10000), [(.received (.wages false false) ann, [⟨bank, loonie, 700000⟩])]⟩

def said (t : Tax.Trade) : String :=
  let n := fun x => if x = Asset.dollar then "US$" else if x = loonie then "C$" else if x = world then "stock " else "bonds "
  let q := fun x (k : ℕ) => if x = Asset.dollar ∨ x = loonie then s!"{n x}{k / 100}" else s!"{k} {n x}"
  s!"[{t.payer}] {q t.give t.given} for {q t.take t.taken}" ++ if t.into = t.payer then "" else s!" in [{t.into}]"

def tell (h : Tax.Household) : String :=
  let d := rule.policy h
  let after := h.act tenth d
  s!"{h.month / 12}.{h.month % 12 + 1}: stocks {((Plan.mk rule (rule.needs h)).worth h rule.isStock / (Plan.mk rule (rule.needs h)).wealth h * 100).floor}%, then US${after.owns bank .dollar / 100} and C${after.owns bank loonie / 100} left, owed C${((tenth after).map fun b => (after.owed b).amount).sum / 100}; {d.trades.map said}"

def months : ℕ → Tax.Household → List String
  | 0, _ => []
  | n + 1, h => tell h :: months n (live future tenth rule.policy h)

#eval (months 16 start).forM IO.println
end Domain.RuleExample
