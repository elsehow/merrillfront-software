module

public import Merrillfront.Simulator.Tax.Examples
public import Merrillfront.Simulator.Ledger.TieDeath

/-!
# A first death, then the last, and the run's end in the last death's month

The invented household of the death examples (`Merrillfront.DeathExamples`), Ada and Ben, spouses and
US citizens resident in Canada, holds one block in the brokerage: 1,000 shares of the index fund costing
$60,000.00 in the US and $80,000.00 in Canada, a quarter Ada's. Ada dies on March 20, 2026, at $100.00 a
share; Ben dies on August 10, 2026, at $120.00, and their children inherit. The run ends in August, the
month of the last death (`ending`, which the ledger's last close is tied to, `TieAny.last`).

* **The first death**: Ben survives her. The US steps up the half of the block it counts as hers
  (§2040(b)): his basis is $80,000.00. Canada rolls her shares over at their cost (s. 70(6)): his pool
  holds the whole $80,000.00. Nothing is realized.
* **The last death**: no spouse survives Ben. Canada deems the block sold at its value, $120,000.00
  (s. 70(5)), realizing $40,000.00 on his last return, dated the day he died; the US steps the whole
  block up to its value (§1014) and realizes nothing. Each child takes 500 shares at $60,000.00 in both
  countries.
* **The run's end**: the 2026 ending owes Canada $496.72, the tax on Ben's last return, which has only
  that deemed gain, and the US nothing. Had Ben survived to August, the ending would owe neither.
* **Both deaths in one month**: had Ada died on August 3, at $120.00, the heirs' records, the gain and
  the ending are the same: the step-up at the first death is undone by the second's, and Canada's
  cost carried over is the one deemed sold.

The ledger's integer death formulas give the same figures (`Year.stepUp`, `Year.deemed`): the step of
half the gain at the first death, the whole of it at the last, and the deemed value of the pool. The
ledger passes the two deaths in turn (`Month.deathsPhase`), the second as a death with no spouse.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.LastDeathExample

open Merrillfront Merrillfront.Law Merrillfront.HouseholdExamples Merrillfront.Cast Merrillfront.StepExamples
  Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Tie

/-- A block's basis in the US and cost in Canada. -/
def cost (us canada : ℕ) : Country → ℕ
  | .us => us
  | .canada => canada

/-- The household with its block: 1,000 index shares costing $60,000.00 in the US and $80,000.00 in
Canada, in the brokerage, held a quarter Ada's and three quarters Ben's. -/
def opening : House :=
  let h := household inCanada held fun _ => 0
  { h with books := ((h.books.run [.acquire .brokerage .index (Date.mk 2020 1 2) (1000 * Share.unit) 0
      (cost 60_000_00 80_000_00)]).map (·.1)).getD h.books }

/-- The quote at Ada's death, $100.00 a share, and at Ben's, $120.00. -/
def at100 : Fund → ℕ := fun _ => 100_00 * Share.unit
def at120 : Fund → ℕ := fun _ => 120_00 * Share.unit

/-- Ada's death on March 20, Ben's on August 10, and Ada's on August 3 for the case of one month. -/
def adaDied : LifeEvent Person Status := ⟨.ada, Date.mk 2026 3 20, .died, by decide⟩
def benDied : LifeEvent Person Status := ⟨.ben, Date.mk 2026 8 10, .died, by decide⟩
def adaDiedAugust : LifeEvent Person Status := ⟨.ada, Date.mk 2026 8 3, .died, by decide⟩

/-- The household after Ada's death in March. -/
def widowed : House := (opening.live law2026 (fun _ => at100) (fun _ _ c => c) adaDied).1

/-- The household after Ben's death in August. -/
def orphaned : House := (widowed.live law2026 (fun _ => at120) (fun _ _ c => c) benDied).1

/-- The household after both deaths in August, in turn. -/
def together : House :=
  (opening.liveAll law2026 (fun _ => at120) (fun _ _ c => c) [adaDiedAugust, benDied]).1

/-- August 2026, the run's last month. -/
def august : Month := (Date.mk 2026 8 1).toMonth

/-- The run's end in August, at $120.00 a share. -/
def endAt (h : House) := ending engine plans august (law 2026) (law 2025) h at120 fun _ => {}

/-- `member`'s record in country `j` of `key`, as its shares and basis. -/
def recordOf (h : House) (j : Country) (member : Person) (key : Key HouseholdExamples.Acct Fund) : Option (ℕ × ℕ) :=
  ((h.books.records j member).get key).map fun l => (l.shares, l.basis)

/-- The gains realized in Canada and the US by Ben, with their dates. -/
def benRealized (h : House) : List (Date × ℤ) × List (Date × ℤ) :=
  ((h.register.realized .canada .ben).map fun r => (r.date, r.gain),
    (h.register.realized .us .ben).map fun r => (r.date, r.gain))

/-- What each country is owed for 2026 at the run's end. -/
def owed2026 (h : House) : List (Country × ℤ) :=
  ((endAt h).balances.filter (·.year = 2026)).map fun d => (d.jurisdiction, d.amount)

/-! ## The first death -/

/-- Ben holds the 1,000 shares at $80,000.00 in each country: half the gain stepped up in the US, Ada's
cost carried over in Canada. -/
example : recordOf widowed .us .ben (.lot .brokerage 0) = some (1000 * Share.unit, 80_000_00) ∧
    recordOf widowed .canada .ben (.pool .index) = some (1000 * Share.unit, 80_000_00) ∧
    benRealized widowed = ([], []) := by
  decide

/-! ## The last death -/

/-- Each child takes 500 shares at $60,000.00 in each country: the US's stepped-up basis and Canada's
deemed value. Ben realizes $40,000.00 in Canada on the day he died, and nothing in the US. -/
example : recordOf orphaned .us .cy (.lot .brokerage 0) = some (500 * Share.unit, 60_000_00) ∧
    recordOf orphaned .canada .cy (.pool .index) = some (500 * Share.unit, 60_000_00) ∧
    recordOf orphaned .us .di (.lot .brokerage 0) = some (500 * Share.unit, 60_000_00) ∧
    benRealized orphaned = ([(Date.mk 2026 8 10, 40_000_00)], []) := by
  decide

/-! ## The run's end in the month of the last death -/

/-- The ending owes Canada the tax on Ben's last return, $496.72, and the US nothing. Had Ben survived,
it would owe neither: the deemed gain is all of it. -/
example : owed2026 orphaned = [(.us, 0), (.canada, 496_72)] ∧ owed2026 widowed = [(.us, 0), (.canada, 0)] := by
  decide

/-! ## Both deaths in one month -/

/-- The heirs' records, Ben's gain and the ending are the same as with the deaths months apart. -/
example : recordOf together .us .cy (.lot .brokerage 0) = recordOf orphaned .us .cy (.lot .brokerage 0) ∧
    recordOf together .canada .cy (.pool .index) = recordOf orphaned .canada .cy (.pool .index) ∧
    benRealized together = benRealized orphaned ∧ owed2026 together = owed2026 orphaned := by
  decide

/-! ## The ledger's formulas -/

/-- The ledger's step-up of the block: half the gain at the first death, at $100.00, then the whole of it
at the last, at $120.00; with both in August, half at $120.00 and then the whole. Its deemed value of the
pool at the last death, $120,000.00, less the $80,000.00 carried over, is Ben's $40,000.00. -/
example : Year.stepUp 60_000_00 100_000_00 (rate / 2) = 80_000_00 ∧
    Year.stepUp 80_000_00 120_000_00 rate = 120_000_00 ∧
    Year.stepUp 60_000_00 120_000_00 (rate / 2) = 90_000_00 ∧
    Year.stepUp 90_000_00 120_000_00 rate = 120_000_00 ∧
    Year.deemed (1000 * Share.unit) (120_00 * Share.unit) par = some 120_000_00 := by
  decide

end Merrillfront.Simulator.Ledger.LastDeathExample
