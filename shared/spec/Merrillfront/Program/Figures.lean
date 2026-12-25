module

public import Merrillfront.Program.Domain
public import Merrillfront.Law.US
public import Merrillfront.Law.Canada
public import Merrillfront.Law.Canada.AtRate

/-! # Each year's figures

2026's and 2027's are enacted (`rates2026`, `rates2027`). After that an amount grows with what living costs in its country, unless its statute
gives a number of dollars, which stays.

Simpler than the statutes: the limits that follow wages, the RRSP's (ITA s. 146(1)) and the maximums of the CPP (CPP s. 18) and EI (EIA s. 4),
follow prices; amounts grow by the year's own prices, not by an index of earlier months; and they are not rounded to the multiples the statutes
name. -/

@[expose] public section

namespace Domain.Tax
open Merrillfront (rounded)
open Merrillfront.Law
open Merrillfront.Law.Canada (atRate scheduleAt)

/-- A year's rates in each country. The statutes count in US cents. -/
structure Figures where
  us : US.Rates
  canada : Canada.Rates

/-- What is enacted for a year. -/
def enacted (year : ℕ) : US.Rates × Canada.Rates := if year ≤ 2026 then (US.rates2026, Canada.rates2026) else (US.rates2027, Canada.rates2027)

/-- How many times as much something costs in a year as in the one its amounts were last set for, to a millionth. Until then, as much. -/
def growth (cost : ℕ → ℚ) (set year : ℕ) : ℚ := if year ≤ set then 1 else rounded (cost year / cost set * 1000000) / 1000000

/-- All of the US's amounts grow but the deduction for seniors (§ 151(d)(5)(C)(i)). -/
def american (grown : ℚ) (r : US.Rates) : US.Rates := { r with
  ordinary f := scheduleAt grown (r.ordinary f)
  capitalGains f := scheduleAt grown (r.capitalGains f)
  basicDeduction f := atRate grown (r.basicDeduction f)
  agedDeduction f := atRate grown (r.agedDeduction f)
  exemption f := ⟨atRate grown (r.exemption f).amount, atRate grown (r.exemption f).phaseOutFrom⟩
  minimum f := scheduleAt grown (r.minimum f) }

/-- All of Canada's grow but the pension amounts (s. 118(3); BC ITA s. 4.32), the first gifts (s. 118.1(3); BC ITA s. 4.4(2)), the CPP's
basic exemption (CPP s. 20) and the instalment threshold (s. 156.1(1)). -/
def canadian (grown bc : ℚ) (r : Canada.Rates) : Canada.Rates :=
  let part (grown : ℚ) (p : Canada.Part) : Canada.Part := { p.at grown with pension := p.pension, giftFirst := p.giftFirst }
  let ceiling := atRate grown (r.payroll.exemption + r.payroll.contributory)
  { r.at grown with
    federal := part grown r.federal
    province := part bc r.province
    payroll := { r.payroll.at grown with exemption := r.payroll.exemption, contributory := ceiling - r.payroll.exemption }
    instalmentThreshold := r.instalmentThreshold }

/-- **Each year's figures**, from each year's prices: what a Canadian dollar is worth, and what living costs in each country, `us` and
`canada`. BC's amounts stay as they are until 2030 (BC ITA s. 4.52(4.25)). -/
def indexed (loonie us canada : Asset) (year : ℕ) (prices : ℕ → Market) : Figures :=
  let price := fun (x : Asset) (year : ℕ) => (prices year).sell x
  let canada := growth fun year => price canada year / price loonie year
  { us := (american (growth (price us) 2027 year) (enacted year).1).inForce ⟨year⟩
    canada := (canadian (canada 2027 year) (canada 2030 year) (enacted year).2).at (price loonie year) }

end Domain.Tax
