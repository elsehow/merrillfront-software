module

public import Merrillfront.Simulator.Ledger.TieExamples

/-!
# Openings that state a year before

Every opening states the household's tax position for the year before (`ledger::Position`), and the ledger
opens owing what `ledger::opening_owing` makes of it (`TieDues.OpeningIn`, `TieDues.opening`). The worked
months of `TieExamples` open after April with a year before of no tax (`zeroPos`). Here the household of
`TieExamples` opens in 2028 with a year before that had tax:

* **in April** (`aprIn`): 2027 assessed, a balance of US tax to pay and a Canadian refund to receive,
  both falling in April; the ledger opens owing `aprOwing` (`apr_opens`), which stands for the household's
  tax (`apr_dues`);
* **in February** (`febIn`): 2027 closed with a balance of Canadian tax, not yet assessed; the ledger opens
  owing what a run that closed the year would hold (`feb_opens`), and that stands for the household's tax
  (`feb_opening_dues`);
* **in January** (`jan_opening_dues`): 2027 closed and not yet assessed, its last US instalment still to demand;
  the ledger's dues as January reads them stand for the household's tax.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieExamples

open Merrillfront Merrillfront.Law Merrillfront.Cast Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.HouseholdExamples

/-! ## April: a balance to pay in one country, a refund in the other -/

/-- The opening month, April 2028. -/
def april : Month := (Date.mk 2028 4 1).toMonth

/-- **The year before as an April opening states it**: 2027's US tax $3,100, $1,000 withheld and $500
paid in instalments, its base for 2028 $1,900; its Canadian tax $500, $900 withheld, its base $800; 2026's
US base for 2027 $1,200; nothing paid toward 2028. -/
def aprPos : books.ledger.Position :=
  ⟨Array.make 2#usize [3_100_00#i64, 500_00#i64] (by simp), Array.make 2#usize [1_000_00#u64, 900_00#u64] (by simp),
    Array.make 2#usize [500_00#u64, 0#u64] (by simp), Array.make 2#usize [1_900_00#u64, 800_00#u64] (by simp),
    Array.make 2#usize [1_200_00#u64, 0#u64] (by simp), Array.repeat 2#usize 0#u64⟩

/-- **The household at an April opening**: as `house`, 2027 assessed as `aprPos` states, 2026's US base
$1,200, the withholding of 2027 toward each country, and the US instalment paid toward it. -/
def houseApr : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit :=
  { house 300_00 0 with
    assessed := fun j Y =>
      if Y.year = 2027 then
        some (match j with | .us => ⟨3_100_00, 0, 1_900_00⟩ | .canada => ⟨500_00, 0, 800_00⟩)
      else if Y.year = 2026 then
        some (match j with | .us => ⟨0, 0, 1_200_00⟩ | .canada => ⟨0, 0, 0⟩)
      else none
    withheld := [⟨.ada, .us, Date.mk 2027 6 30, 1_000_00⟩, ⟨.ben, .canada, Date.mk 2027 6 30, 900_00⟩]
    demanded := [⟨.us, ⟨2027⟩, Date.mk 2027 9 15, false, 500_00⟩] }

/-- **The tax owing an April opening makes**: 2027 closed and assessed, $2,100 of US tax and $400 less
than nothing of Canadian tax left after withholding, neither balance settled, $500 demanded toward it on
a base of $1,200; 2028's instalments based on 2027's assessed bases. -/
def aprOwing : books.ledger.Owing :=
  ⟨{ base := Array.make 2#usize [1_200_00#u64, 0#u64] (by simp),
      demanded := Array.make 2#usize [500_00#u64, 0#u64] (by simp),
      closed := some ⟨Array.make 2#usize [2_100_00#i64, IScalar.ofInt (-400_00)] (by simp),
        Array.make 2#usize [1_000_00#u64, 900_00#u64] (by simp), Array.make 2#usize [1_900_00#u64, 800_00#u64] (by simp)⟩,
      assessed := true, settled := Array.repeat 2#usize false },
    { base := Array.make 2#usize [1_900_00#u64, 800_00#u64] (by simp), demanded := Array.repeat 2#usize 0#u64,
      closed := none, assessed := false, settled := Array.repeat 2#usize false }⟩

/-- **The April opening opens owing `aprOwing`.** -/
theorem apr_opens : books.ledger.opening_owing 4#u32 aprPos = Result.ok (core.result.Result.Ok aprOwing) := by
  have fits : TieDues.OpeningFits (4#u32 : U32).val aprPos := by
    refine ⟨by decide, by decide, fun h => absurd h (by decide), fun k => ?_⟩
    rcases TieDues.fin2 k with rfl | rfl <;> simp [aprPos, TieDues.LeftFits]
  rw [TieDues.opening_owing_eq _ aprPos fits (by decide)
    (Array.make 2#usize [2_100_00#i64, IScalar.ofInt (-400_00)] (by simp))
    (fun k => by rcases TieDues.fin2 k with rfl | rfl <;> simp [aprPos])]
  unfold TieDues.openedBefore TieDues.openedThis aprOwing
  simp [aprPos]
  rfl

/-- **The April opening** (`TieDues.OpeningIn`). -/
theorem aprIn : TieDues.OpeningIn zeroReadings.country april houseApr aprPos aprOwing where
  built := ⟨4#u32, by decide, apr_opens⟩
  tax_fits k := by rcases TieDues.fin2 k with rfl | rfl <;> simp [aprPos]
  assessed_before k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  base_before k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  this_unassessed k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  withheld_before k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  paid_before k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  paid_this k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  nothing_later j Y hY := by
    have : april.taxYear.year = 2028 := by decide
    have h2 : Y.year ≠ 2027 := by omega
    have h3 : Y.year ≠ 2026 := by omega
    have h4 : (⟨2027⟩ : TaxYear) ≠ Y := fun e => h2 (by rw [← e])
    simp [houseApr, house, TaxDue.onAccount, h2, h3, h4]
  dated := by simp [TieDues.Dated, houseApr, house]; decide

/-- **At the April opening the tax owing stands for the household's tax.** -/
theorem apr_dues : TieDues.DuesCorr zeroReadings.country april houseApr aprOwing :=
  TieDues.opening zeroReadings.country aprIn

/-! ## February: a year closed, not yet assessed -/

/-- The opening month, February 2028. -/
def february : Month := (Date.mk 2028 2 1).toMonth

/-- **The year before as a February opening states it**: 2027's Canadian tax $300, nothing withheld or
paid, no base. -/
def febPos : books.ledger.Position :=
  ⟨Array.make 2#usize [0#i64, 300_00#i64] (by simp), Array.repeat 2#usize 0#u64, Array.repeat 2#usize 0#u64,
    Array.repeat 2#usize 0#u64, Array.repeat 2#usize 0#u64, Array.repeat 2#usize 0#u64⟩

/-- **The household at a February opening**: as `house`, nothing assessed from 2027 on, 2026 assessed at
no tax. -/
def houseFeb : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit :=
  { house 300_00 0 with assessed := fun _ Y => if Y.year < 2027 then some ⟨0, 0, 0⟩ else none }

/-- **The February opening opens owing what a run that closed the year holds in February** (`febOwing`,
the state `TieExamples` builds for February 2029). -/
theorem feb_opens : books.ledger.opening_owing 2#u32 febPos = Result.ok (core.result.Result.Ok febOwing) := by
  have fits : TieDues.OpeningFits (2#u32 : U32).val febPos := by
    refine ⟨by decide, by decide, fun h => absurd h (by decide), fun k => ?_⟩
    rcases TieDues.fin2 k with rfl | rfl <;> simp [febPos, TieDues.LeftFits]
  rw [TieDues.opening_owing_eq _ febPos fits (by decide) (Array.make 2#usize [0#i64, 300_00#i64] (by simp))
    (fun k => by rcases TieDues.fin2 k with rfl | rfl <;> simp [febPos])]
  unfold TieDues.openedBefore TieDues.openedThis febOwing febClose books.ledger.EMPTY_DUES
  simp [febPos]
  rfl

/-- **The February opening** (`TieDues.OpeningIn`). -/
theorem febIn : TieDues.OpeningIn zeroReadings.country february houseFeb febPos febOwing where
  built := ⟨2#u32, by decide, feb_opens⟩
  tax_fits k := by rcases TieDues.fin2 k with rfl | rfl <;> simp [febPos]
  assessed_before k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  base_before k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  this_unassessed k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  withheld_before k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  paid_before k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  paid_this k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  nothing_later j Y hY := by
    have : february.taxYear.year = 2028 := by decide
    simp [houseFeb, house, TaxDue.onAccount]
    omega
  dated := by simp [TieDues.Dated, houseFeb, house]

/-- **At the February opening the tax owing stands for the household's tax.** -/
theorem feb_opening_dues : TieDues.DuesCorr zeroReadings.country february houseFeb febOwing :=
  TieDues.opening zeroReadings.country febIn

/-! ## January: the last US instalment of the year before still to demand -/

/-- The opening month, January 2028. -/
def january : Month := (Date.mk 2028 1 1).toMonth

/-- **The year before as a January opening states it**: 2027's US tax $400, $300 paid in instalments on a
base of $400; nothing else. -/
def janPos : books.ledger.Position :=
  ⟨Array.make 2#usize [400_00#i64, 0#i64] (by simp), Array.repeat 2#usize 0#u64,
    Array.make 2#usize [300_00#u64, 0#u64] (by simp), Array.repeat 2#usize 0#u64,
    Array.make 2#usize [400_00#u64, 0#u64] (by simp), Array.repeat 2#usize 0#u64⟩

/-- **The household at a January opening**: as `house`, nothing assessed from 2027 on, 2026's US base
$400, and $300 of US instalments demanded toward 2027. -/
def houseJan : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit :=
  { house 300_00 0 with
    assessed := fun j Y =>
      if Y.year < 2027 then some (match j with | .us => ⟨0, 0, 400_00⟩ | .canada => ⟨0, 0, 0⟩) else none
    demanded := [⟨.us, ⟨2027⟩, Date.mk 2027 9 15, false, 300_00⟩] }

/-- **The January opening opens**, and what it opens owing stands for the household's tax. -/
theorem jan_opening_dues : ∃ o, books.ledger.opening_owing 1#u32 janPos = Result.ok (core.result.Result.Ok o) ∧
    TieDues.DuesCorr zeroReadings.country january houseJan o := by
  have fits : TieDues.OpeningFits (1#u32 : U32).val janPos := by
    refine ⟨by decide, by decide, fun _ k => ?_, fun k => ?_⟩ <;>
      rcases TieDues.fin2 k with rfl | rfl <;> simp [janPos, TieDues.LeftFits]
  obtain ⟨o, -, hb, -⟩ := TieDues.opening_owing_opens _ janPos fits
  refine ⟨o, hb, TieDues.opening zeroReadings.country (p := janPos) ?_⟩
  exact {
    built := ⟨1#u32, by decide, hb⟩
    tax_fits := fun k => by rcases TieDues.fin2 k with rfl | rfl <;> simp [janPos]
    assessed_before := fun k => by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
    base_before := fun k => by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
    this_unassessed := fun k => by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
    withheld_before := fun k => by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
    paid_before := fun k => by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
    paid_this := fun k => by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
    nothing_later := fun j Y hY => by
      have : january.taxYear.year = 2028 := by decide
      have h1 : ¬ Y.year < 2027 := by omega
      have h4 : (⟨2027⟩ : TaxYear) ≠ Y := fun e => by rw [← e] at hY; exact absurd hY (by decide)
      simp [houseJan, house, TaxDue.onAccount, h1, h4]
    dated := by simp [TieDues.Dated, houseJan, house] }

end Merrillfront.Simulator.Ledger.TieExamples
