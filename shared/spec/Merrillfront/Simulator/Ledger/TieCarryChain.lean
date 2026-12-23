module

public import Merrillfront.Simulator.Ledger.TieExamples
public import Merrillfront.Simulator.Ledger.HouseholdYear

/-!
# A loss carried across a December close, read as the forecast's engine reads the carry

Invented figures. An engine (`lossAssess`) assesses no tax. Of 2028 it carries out Ada's US short-term
loss of $2,345.67, which nothing in the year uses; of any later year it carries out what was carried in. The
ledger's assessor's December tax (`lossTax`) carries that loss in its `banks`. December's close writes them
into the tallies (`lossTallies`). The tallies are read the way the forecast's engine reads the ledger's
carry (`HouseholdYear.carryRead`, `RealPair.realReads`), so they read as the engine's carry (`loss_read`).

In the order of the run's months, whatever the household and whatever January and February do:
* December's close makes the ledger's carry the carry into 2029 (`dec_close`, `TieCarry.CarryCorr.close`);
* in January the carry into the open year is the loss, as the assessment of 2028 carries it (`jan_reads`);
* January keeps it (`jan_keeps`, `TieCarry.CarryCorr.next`), and in February it is still the loss, read
  off the year before's assessment (`feb_reads`);
* February assesses 2028 and the household takes its carry (`feb_keeps`), so after February's assessment the
  household carries the loss itself (`mar_carried`), and March's carry into the year is the tallies'.

The engine reads a year's records only (`loss_local`, `TieAny.YearLocal`). Of 2029 it reads the
household's carry, which a household keeping the year has as it was.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieCarryChain

open Merrillfront Merrillfront.Law Merrillfront.Cast Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.TieExamples Merrillfront.Simulator.Ledger.HouseholdYear
  Merrillfront.Simulator.Ledger.TieCarry Merrillfront.HouseholdExamples

/-- The ledger's carried losses: Ada's US short-term loss of $2,345.67, nothing else. -/
def lossBanks : Array (Array U64 3#usize) 2#usize :=
  Array.make 2#usize [Array.make 3#usize [2345_67#u64, 0#u64, 0#u64], Array.repeat 3#usize 0#u64]

/-- The same carry, as the forecast's engine holds it. -/
def lossCarry : CarryN := (((2345_67, 0, 0), (0, 0, 0)), (0, 0))

/-- **The ledger's assessor's December tax**: no tax, carrying the loss. -/
def lossTax : books.ledger.Tax := { zeroTax with banks := lossBanks }

/-- **The tallies December's close leaves**: the opening's, the loss carried. -/
def lossTallies : books.ledger.Tallies := { (ghost 300_00#u64 0#u64 1#u64).tallies with banks := lossBanks }

/-- **The engine**: no tax; of 2028 it carries out the loss, of any other year what was carried in. -/
def lossAssess : Assess Country Person (Fin 2) ℕ Wrapper Status Item CarryN Unit Rates :=
  fun Y _ h _ => ⟨fun _ => ⟨0, 0, 0⟩, if Y.year = 2028 then lossCarry else h.carried⟩

/-- **The ledger's carry reads as the loss**, the way the forecast's engine reads it. -/
theorem loss_read : carryRead (carriedOf lossTallies) = lossCarry := by decide

/-- The assessor's tax carries what the close writes into the tallies. -/
theorem loss_written : carriedOf lossTallies = (lossTax.banks, lossTax.owing) := rfl

/-- **The engine reads a year's records only**: of 2028 nothing of the household, of any other year its
carry, which a household keeping the year has as it was. -/
theorem loss_local {r : TieMonth.Reads Unit CarryN Person (Household Country Person (Fin 2) ℕ Wrapper Status Item CarryN)} :
    TieAny.YearLocal reading lossAssess r := by
  intro Y law h h' el k
  simp only [lossAssess, k.carried]

/-- The engine's assessment of 2028 reads nothing of the household. -/
theorem loss_2028 {Y : TaxYear} (hY : Y.year = 2028) (law : Laws Country Person Wrapper Status Rates Y)
    (h : Household Country Person (Fin 2) ℕ Wrapper Status Item CarryN) (el : Unit) :
    (lossAssess Y law h el).carried = lossCarry := by
  simp [lossAssess, hY]

/-- **December 2028's close makes the ledger's carry the carry into 2029**: the year's assessment carries
out the loss, which the assessor's tax carries, read. -/
theorem dec_close (h : Household Country Person (Fin 2) ℕ Wrapper Status Item CarryN) :
    CarryCorr carryRead lossAssess (dec + 1) h lossTallies :=
  CarryCorr.close carryRead lossAssess dec h lossTallies (by decide) lossTax
    (fun law el => by rw [loss_2028 (by decide) law h el, ← loss_read]; rfl) loss_written

/-- **In January the carry into the open year is the loss**, read off the year before's assessment. -/
theorem jan_reads (h : Household Country Person (Fin 2) ℕ Wrapper Status Item CarryN)
    (law : Laws Country Person Wrapper Status Rates (dec + 1).taxYear.before) (el : Unit) :
    carryInto lossAssess (dec + 1) law h el = lossCarry :=
  (dec_close h law el).trans loss_read

/-- Under the encoded law, the year before is assessed in February only. -/
theorem assessing (M : Month) (hM : M.year = 2029) :
    Laws.assessing M (StepExamples.law M.taxYear.before) = decide (TieDues.calendar M = 2) :=
  TieFallDue.assessing_february zeroReadings.country (by decide) M _
    (fun k => (law_paying _ (by simp [TaxYear.before, Month.taxYear, hM]; decide) k).2) (by omega)

/-- **January keeps the carry into the open year**, whatever January does. -/
theorem jan_keeps (h : Household Country Person (Fin 2) ℕ Wrapper Status Item CarryN)
    (law : Laws Country Person Wrapper Status Rates (dec + 1).taxYear) (a : Action Country (Fin 2) ℕ Unit)
    (o : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item) :
    CarryCorr carryRead lossAssess (dec + 1 + 1)
      (Merrillfront.step StepExamples.plans identical lossAssess (dec + 1) law
        (StepExamples.law (dec + 1).taxYear.before) h a o).1 lossTallies :=
  CarryCorr.next StepExamples.plans identical lossAssess carryRead (dec + 1) law _ h a o
    (assessing _ (by decide)) (by decide)
    (fun _ law' el => by simp only [lossAssess, show (dec + 1).taxYear.before.year = 2028 by decide, ↓reduceIte])
    lossTallies lossTallies rfl (dec_close h)

/-- **In February the carry into the open year is still the loss**, January's household's assessment of
2028 carrying it. -/
theorem feb_reads (h : Household Country Person (Fin 2) ℕ Wrapper Status Item CarryN)
    (law : Laws Country Person Wrapper Status Rates (dec + 1).taxYear) (a : Action Country (Fin 2) ℕ Unit)
    (o : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item)
    (law' : Laws Country Person Wrapper Status Rates (dec + 1 + 1).taxYear.before) (el : Unit) :
    carryInto lossAssess (dec + 1 + 1)  law'
      (Merrillfront.step StepExamples.plans identical lossAssess (dec + 1) law
        (StepExamples.law (dec + 1).taxYear.before) h a o).1 el = lossCarry :=
  (jan_keeps h law a o law' el).trans loss_read

/-- **February assesses 2028 and keeps the carry into the open year**, whatever January and February do. -/
theorem feb_keeps (h : Household Country Person (Fin 2) ℕ Wrapper Status Item CarryN)
    (law : Laws Country Person Wrapper Status Rates (dec + 1).taxYear) (a : Action Country (Fin 2) ℕ Unit)
    (o : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item)
    (law₂ : Laws Country Person Wrapper Status Rates (dec + 1 + 1).taxYear) (a₂ : Action Country (Fin 2) ℕ Unit)
    (o₂ : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item) :
    CarryCorr carryRead lossAssess (dec + 1 + 1 + 1)
      (Merrillfront.step StepExamples.plans identical lossAssess (dec + 1 + 1) law₂
        (StepExamples.law (dec + 1 + 1).taxYear.before)
        (Merrillfront.step StepExamples.plans identical lossAssess (dec + 1) law
          (StepExamples.law (dec + 1).taxYear.before) h a o).1 a₂ o₂).1 lossTallies :=
  CarryCorr.next StepExamples.plans identical lossAssess carryRead (dec + 1 + 1) law₂ _ _ a₂ o₂
    (assessing _ (by decide)) (by decide) (fun c1 => absurd c1 (by decide)) lossTallies lossTallies rfl
    (jan_keeps h law a o)

/-- **After February's assessment the household carries the loss itself**, the tallies' carry, read. -/
theorem mar_carried (h : Household Country Person (Fin 2) ℕ Wrapper Status Item CarryN)
    (law : Laws Country Person Wrapper Status Rates (dec + 1).taxYear) (a : Action Country (Fin 2) ℕ Unit)
    (o : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item)
    (law₂ : Laws Country Person Wrapper Status Rates (dec + 1 + 1).taxYear) (a₂ : Action Country (Fin 2) ℕ Unit)
    (o₂ : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item) :
    (Merrillfront.step StepExamples.plans identical lossAssess (dec + 1 + 1) law₂
        (StepExamples.law (dec + 1 + 1).taxYear.before)
        (Merrillfront.step StepExamples.plans identical lossAssess (dec + 1) law
          (StepExamples.law (dec + 1).taxYear.before) h a o).1 a₂ o₂).1.carried = lossCarry := by
  have e := feb_keeps h law a o law₂ a₂ o₂ (StepExamples.law _) ()
  unfold carryInto at e
  simp only [show ¬ TieDues.calendar (dec + 1 + 1 + 1) ≤ 2 by decide, ↓reduceIte] at e
  exact e.trans loss_read

end Merrillfront.Simulator.Ledger.TieCarryChain
