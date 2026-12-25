module

public import Merrillfront.Program.Tax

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
  figures year _ := {
    us := if year ≤ 2026 then Merrillfront.Law.US.rates2026 else Merrillfront.Law.US.rates2027
    canada := (if year ≤ 2026 then Merrillfront.Law.Canada.rates2026 else Merrillfront.Law.Canada.rates2027).at 3 4 }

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
  people := 1, spouse := fun _ => none, joint := false, opener := fun _ => ann, before := fun _ => before
  figures := fun year _ => {
    us := if year ≤ 2026 then Merrillfront.Law.US.rates2026 else Merrillfront.Law.US.rates2027
    canada := if year ≤ 2026 then Merrillfront.Law.Canada.rates2026 else Merrillfront.Law.Canada.rates2027 } }

/-- Wages in a month, for work in the US or not. -/
def paid (month : ℕ) (inUS : Bool) (n : ℤ) : Tax.Event := ⟨month, par, .received (.wages inUS false) ann, [⟨bank, .dollar, n⟩]⟩

/-- $108,000 for work in the US, at once or in twelve parts of $9,000: whether the US taxes it is asked of the year's pay
(treaty Art. XV(2)(a)), and not of each part. -/
example :
    let once : Tax.Household := ⟨[paid (2026 * 12) true 10800000], 2027 * 12, par⟩
    let monthly : Tax.Household := ⟨(List.range 12).map fun m => paid (2026 * 12 + m) true 900000, 2027 * 12, par⟩
    ∀ h ∈ [once, monthly], (alone .none).ofYear h 2026 .us = 1493000 ∧ (alone .none).ofYear h 2026 .canada = 1212469 := by decide +kernel

/-- Nothing in 2026, and $60,000 in 2027. -/
def idle : Tax.Household := ⟨[paid (2027 * 12) false 6000000], 2028 * 12, par⟩

/-- A year without income is a year. $10,000 given in 2021 is too old to claim in 2027 (s. 118.1(1)). -/
example : let f := alone { Merrillfront.Law.Carry.none with gifts := ⟨[1000000, 0, 0, 0, 0], rfl⟩ }
    f.ofYear idle 2027 .us = 0 ∧ f.ofYear idle 2027 .canada = 1203488 := by decide +kernel

/-- And tax not used in 2027 goes back to 2026, not to $5,000 of room left in 2025 (§904(c)). -/
example : ((alone { Merrillfront.Law.Carry.none with foreign := fun _ _ => { Merrillfront.Law.US.Carried.none with room := 500000 } }).returnsOf
    idle 2027).refund = 0 := by decide +kernel
end Domain.TaxExample
