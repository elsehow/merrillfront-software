module

public import Merrillfront.Simulator.Ledger.RealClose
public import Merrillfront.Law.US
public import Merrillfront.Law.Canada

/-!
# An ordinary year's tax is within a close's bound

`RealClose.real_assesses` takes that the engine's tax of the household's year, and of an estate's if the
close is given marks, is within 2^50 cents (`RealClose.Within`). Here it is worked, on invented figures and
the published law of 2026 continued unchanged, for the 2028 of a couple in British Columbia at 0.73 US
dollars a Canadian dollar: Ada's wages of $60,000 Canadian with $9,000 US withheld, a sale of hers at a
long-term gain of $30,000 US, and a short-term loss of $2,000 US she carried in; Ben has nothing.

* The forecast's law of 2026, continued unchanged, is a law as the real pair takes it (`law_ok`).
* The couple's tax and carries are within the bound (`couple_within`), and so are those of an estate's
  quote of the same year, Ada's Canadian gain larger by a mark of $40,000 Canadian (`estate_within`).

The figures are the specification's, computed by the kernel. The years are written out here; that the
couple's is the year a ledger's state deflates to, and that of a household it stands for, is
`Ledger/RealYearExample.lean`. The estate's is not joined to a state.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.RealCloseExample

open Merrillfront Merrillfront.Law Merrillfront.Law.Engine Merrillfront.Law.RustTaxes
open Merrillfront.Simulator.Ledger.AccountReturn Merrillfront.Simulator.Ledger.HouseholdYear
  Merrillfront.Simulator.Ledger.RealPair Merrillfront.Simulator.Ledger.RealClose

/-! ## The published figures of 2026, as the Rust holds them -/

/-- A figure in Rust. -/
def u (n : ℕ) : U128 := ⟨BitVec.ofNat 128 n⟩

/-- A list of at most ten, in Rust. -/
def vec {α : Type} (l : List α) : alloc.vec.Vec α :=
  alloc.vec.Vec.from (l.take 10) (by have := List.length_take_le 10 l; scalar_tac)

def usSchedule (s : Schedule) : taxes.schedule.Schedule :=
  ⟨vec (s.bands.map fun b => ⟨u b.width, u b.rate.millionths⟩), u s.top.millionths⟩

def perFilingOf {α β : Type} (f : α → β) (x : US.Filing → α) : taxes.us.PerFiling β :=
  ⟨f (x .joint), f (x .separate), f (x .other)⟩

/-- The US's figures of 2026 (`US.rates2026`), in Rust. -/
def us2026 : taxes.us.Figures :=
  let r := US.rates2026
  ⟨perFilingOf usSchedule r.ordinary, perFilingOf usSchedule r.capitalGains, perFilingOf u r.basicDeduction,
    perFilingOf u r.agedDeduction, u r.senior, perFilingOf (fun e => ⟨u e.amount, u e.phaseOutFrom⟩) r.exemption,
    u r.phaseOut.millionths, perFilingOf usSchedule r.minimum,
    ⟨u r.limits.deferral, u r.limits.catchUp, u r.limits.catchUpAt60, u r.limits.rothCatchUp, u r.limits.ira,
      u r.limits.iraCatchUp⟩⟩

def caPart (p : Canada.Part) : taxes.canada.Part :=
  ⟨⟨vec (p.schedule.bands.map fun b => ⟨u b.width, u b.rate.millionths⟩), u p.schedule.top.millionths⟩, u p.basic,
    u p.basicCut, u p.basicFrom, u p.basicWidth, ⟨u p.age.amount, u p.age.start, u p.age.rate.millionths⟩,
    u p.pension, u p.employment, ⟨u p.reduction.amount, u p.reduction.start, u p.reduction.rate.millionths⟩,
    ⟨u p.otherCredit.num, u p.otherCredit.den⟩, ⟨u p.eligibleCredit.num, u p.eligibleCredit.den⟩,
    u p.giftRate.millionths, u p.giftFirst⟩

/-- Canada's figures of 2026 (`Canada.rates2026`), in Rust. -/
def ca2026 : taxes.canada.Rates :=
  let r := Canada.rates2026
  ⟨u r.rrspLimit, caPart r.federal, caPart r.province,
    ⟨u r.payroll.exemption, u r.payroll.contributory, u r.payroll.additional, u r.payroll.insurable,
      u r.payroll.base.millionths, u r.payroll.first.millionths, u r.payroll.second.millionths,
      u r.payroll.ei.millionths⟩,
    u r.oasThreshold, u r.minimumExemption, u r.instalmentThreshold⟩

theorem us2026_read : US.rates2026.toFigures = figures us2026 := by
  unfold figures
  congr 1

theorem us2026_ok : figuresOk us2026 := by
  refine ⟨fun f => ?_, by decide +kernel⟩
  unfold scheduleOk
  cases f <;> decide +kernel

theorem ca2026_read : canadaRates ca2026 = Canada.rates2026 := by rfl

theorem ca2026_ok : canadaRatesOk ca2026 := by
  unfold canadaRatesOk partOk scheduleOk
  decide +kernel

/-! ## The forecast's law -/

/-- 0.73 US dollars a Canadian dollar, over the ledger's `RATE`. -/
def fx : ℕ := 730000000000

/-- **The forecast's law of 2026, continued unchanged**: each country's rules of 2026 with its figures,
Canada's at the rate, sheltering what the engine's input shelters and taxing every filer. -/
def law : ForecastLaw where
  us _ := us2026
  ust yr _ := { US.y2026.assume yr "2026 continues" with
    rates := US.rates2026, shelters := usShelters, view := fun f => ⟨true, f.spouse⟩ }
  ca yr _ := { Canada.y2026.assume yr "2026 continues" with
    rates := Canada.rates2026.at fx books.postings.RATE.val, shelters := canadaShelters,
    view := fun f => ⟨true, f.spouse⟩ }

/-- **The law is one the real pair takes** (`RealPair.LawOk`), of any run at the rate with Canada's table of
2026 in every year. -/
theorem law_ok {J P Sec Item : Type} {N : ℕ} (c : Run J P Sec N Item) (hfx : ∀ yr, c.fx yr = fx)
    (hca : ∀ yr, c.canada yr = ca2026) : LawOk c law where
  us_ok _ := us2026_ok
  ca_ok yr := hca yr ▸ ca2026_ok
  us _ _ := us2026_read
  ca yr n := by rw [hca, ca2026_read, hfx]; rfl
  us_shelters _ _ := rfl
  ca_shelters _ _ := rfl
  us_view _ _ _ := rfl
  ca_view _ _ _ := rfl

/-! ## The couple's year -/

/-- Ada's date of birth: March 2, 1980, or, if `newYear`, January 1 of that year. -/
def adaBorn (newYear : Bool) : Date :=
  if newYear then ⟨1980, 1, 1, by decide, by decide⟩ else ⟨1980, 3, 2, by decide, by decide⟩

/-- Ada's year: $60,000.00 Canadian of wages, $9,000.00 US withheld toward Canada, a sale at a
long-term gain of $30,000.00 US ($41,095.89 Canadian), a short-term loss of $2,000.00 US carried in. -/
def ada (newYear : Bool) : AccountOwner where
  born := adaBorn newYear
  died := none
  wages := (43_800_00, 60_000_00)
  interest := (0, 0)
  dividends := (0, 0)
  parentalEi := 0
  topUp := 0
  socialSecurity := 0
  cpp := 0
  oas := 0
  governmental := 0
  usShort := 0
  usLong := 30_000_00
  canadaGain := 41_095_89
  shortLoss := 2_000_00
  longLoss := 0
  canadaLoss := 0
  withheld := 9_000_00
  owing := 0
  sales := [⟨30_000_00, 30_000_00, 30_000_00, none, true, 267_500⟩]

/-- Ben's year: nothing. -/
def ben : AccountOwner :=
  { ada false with
    born := ⟨1981, 7, 9, by decide, by decide⟩, wages := (0, 0), usLong := 0, canadaGain := 0, shortLoss := 0,
    withheld := 0, sales := [] }

/-- The couple's 2028. -/
def couple (newYear : Bool) : AccountYear :=
  ⟨2028, [ada newYear, ben], none, fx, books.postings.RATE.val, canadaRates ca2026⟩

/-- An estate's quote of the couple's 2028, on its last day, Ada's Canadian gain larger by $40,000.00. -/
def estate : AccountYear :=
  { couple false with
    owners := [{ ada false with canadaGain := 81_095_89 }, ben]
    terminal := some ⟨2028, 12, 31, by decide, by decide⟩ }

set_option maxRecDepth 100000 in
/-- **The couple's tax of the year, and what they carry out, are within the bound.** -/
theorem couple_within (newYear : Bool) :
    Within (figuresOf law (couple newYear)) (keptBy law (couple newYear)) := by
  cases newYear <;> decide +kernel

set_option maxRecDepth 100000 in
/-- **So are the estate's.** -/
theorem estate_within : Within (figuresOf law estate) (keptBy law estate) := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The couple's figures**: nothing due to the US, its foreign tax credit covering it; $13,169.15 US to
Canada, contributions included, $4,230.00 of the two for the gain; no base of the next year's instalments
in either country; and Ada's net tax owing to Canada, $1,001.14, the one figure carried out, her loss
used. -/
theorem couple_figures (newYear : Bool) : figuresOf law (couple newYear) = (0, 13_169_15, 4_230_00, 0, 0) ∧
    keptBy law (couple newYear) = [(1_001_14, 0, 0, 0), (0, 0, 0, 0)] := by
  cases newYear <;> decide +kernel

end Merrillfront.Simulator.Ledger.RealCloseExample
