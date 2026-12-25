module

public import Merrillfront.Program.Figures

/-! # An invented couple's year, under the real law

US tax of $4,528.18 and Canadian tax of C$63,088.33 are US$51,844.43 together. The tax program, asked for the same year, gives that
total. -/

@[expose] public section

namespace Domain.TaxExample
open Tax

def ann : Person := 0
def bob : Person := 1
def bank : Account := 0
def ira : Account := 1
def loonie : Asset := .other 0
def world : Asset := .other 1

def facts : Facts where
  people := 2
  born _ := ⟨1970, 1, 1, by decide, by decide⟩
  status _ := Merrillfront.Law.usCitizenInCanada
  spouse who := some (if who = ann then bob else ann)
  joint := true
  opener _ := ann
  wrapper a := if a = ira then .ira else .ordinary
  loonie
  first := 2026
  before _ := .none
  lastYear _ := 0
  figures := indexed loonie (.other 2) (.other 3)

/-- What a Canadian dollar is worth. A share is $80. -/
def market (canadian : ℚ) : Market :=
  let price := fun x => if x = loonie then canadian else if x = world then 8000 else 1
  ⟨price, price, fun _ => le_rfl⟩

/-- Shares bought in 2020 for $50,000. In 2026: pay with tax held back, a dividend, a sale at a gain, and a withdrawal from the IRA. -/
def history : List (Tax.Event) := [
  ⟨2020 * 12, market (5/7), .buy, [⟨bank, .dollar, -5000000⟩, ⟨bank, world, 1000⟩]⟩,
  ⟨2026 * 12 + 2, market (3/4), .received (.wages false false) ann, [⟨bank, loonie, 16000000⟩]⟩,
  ⟨2026 * 12 + 2, market (3/4), .withheld .canada 2026 ann, [⟨bank, loonie, -4000000⟩]⟩,
  ⟨2026 * 12 + 5, market (3/4), .received (.dividends true false true) bob, [⟨bank, .dollar, 300000⟩]⟩,
  ⟨2026 * 12 + 5, market (40/53), .sell 0, [⟨bank, world, -1000⟩, ⟨bank, .dollar, 8000000⟩]⟩,
  ⟨2026 * 12 + 8, market (3/4), .move, [⟨ira, .dollar, -2000000⟩, ⟨bank, .dollar, 2000000⟩]⟩]

/-- April 2027. -/
def april : Tax.Household := ⟨history, 2027 * 12 + 3, market (3/4)⟩

/-- Ann dies in 2026, when a share is $80. Her shares and their Canadian cost are Bob's, and the US counts from their worth that day. He sells
half of them the next year. -/
def widowed : Tax.Household := ⟨[
  ⟨2020 * 12, market (5/7), .buy, [⟨bank, .dollar, -5000000⟩, ⟨bank, world, 1000⟩]⟩,
  ⟨2026 * 12, market (3/4), .died ann, []⟩,
  ⟨2027 * 12, market (3/4), .sell 0, [⟨bank, world, -500⟩, ⟨bank, .dollar, 4500000⟩]⟩], 2027 * 12, market (3/4)⟩

/-- Bob, long-term: $5,000 for the US, and C$25,000 for Canada. -/
example : (facts.sales widowed).map (fun s => (s.who, s.long, s.us, s.canada)) = [(bob, true, 500000, 2500000)] := by decide +kernel

/-- For the year Ann died, with nothing reported, the two file one joint return (§ 6013(a)(2), (3)), and after that none. -/
example : (facts.returnsOf widowed 2026).us.map (·.filing) = [.joint] ∧ ∀ r ∈ (facts.returnsOf widowed 2027).us, r.filing = .other := by decide +kernel

/-! ## Carl, alone, when a Canadian dollar is worth one of ours -/

def par : Market := market 1

/-- Carl, and what he carries into 2026. -/
def alone (before : Merrillfront.Law.Carry Account) : Facts := { facts with
  people := 1, spouse := fun _ => none, joint := false, opener := fun _ => ann, before := fun _ => before }

/-- $10,000 out of an IRA of $50,000, half of which he paid tax on before: each country includes $5,000 of it (treaty Art. XVIII(1)). -/
example :
    let f : Facts := { alone { (Merrillfront.Law.Carry.none : Merrillfront.Law.Carry Account) with investment := fun _ => 2500000 } with
      wrapper := fun a => if a = ira then .ira else .ordinary }
    let h : Tax.Household := ⟨[⟨2026 * 12, par, .other 0, [⟨ira, .dollar, 5000000⟩]⟩,
      ⟨2026 * 12, par, .move, [⟨ira, .dollar, -1000000⟩, ⟨bank, .dollar, 1000000⟩]⟩], 2027 * 12, par⟩
    (f.returnsOf h 2026).us.map (·.agi) = [500000] ∧ (f.returnsOf h 2026).canada.map (·.filed.income.arrangement) = [500000] := by decide +kernel

/-- $200,000 of a pension from a former US employer. Canada taxes it as a pension, and asks no CPP or EI on it. The US keeps 15% of it
(treaty Art. XVIII(2)(a)). -/
example :
    let h : Tax.Household := ⟨[⟨2026 * 12, par, .received .usPension ann, [⟨bank, .dollar, 20000000⟩]⟩], 2027 * 12, par⟩
    let r := (alone .none).returnsOf h 2026
    r.canada.map (fun c => (c.filed.income.pension, c.contributions)) = [(20000000, 0)] ∧ r.us.map (·.due) = [3000000] := by decide +kernel

/-! ## After 2027 -/

/-- What living costs in either country doubles every year. -/
def doubling (year : ℕ) : Market :=
  let price := fun x => if x = .other 2 ∨ x = .other 3 then 2 ^ (year - 2027) else 1
  ⟨price, price, fun _ => le_rfl⟩

/-- The US's standard deduction doubles with it. The one for seniors never does, and ends with 2028. British Columbia's basic amount first
grows in 2031, and Canada's gift credit starts at C$200 forever. -/
example :
    let figures := fun year => facts.figures year doubling
    [2027, 2028, 2029].map (fun year => ((figures year).us.basicDeduction .joint, (figures year).us.senior)) = [(3320000, 600000), (6640000, 600000), (13280000, 0)] ∧
    [2028, 2030, 2031].map (fun year => ((figures year).canada.federal.basic, (figures year).canada.province.basic, (figures year).canada.federal.giftFirst)) =
      [(3375800, 1321600, 20000), (13503200, 1321600, 20000), (27006400, 2643200, 20000)] := by decide +kernel
end Domain.TaxExample
