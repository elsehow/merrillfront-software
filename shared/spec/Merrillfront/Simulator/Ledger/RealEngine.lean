module

public import Merrillfront.Simulator.Ledger.ForecastTax
public import Merrillfront.Simulator.Ledger.SaleTerms

/-!
# The ledger's assessment by the real tax engine

`ledger::assess_year` takes the tax year's figures of a state (`ledger::year_return`) and gives them, as the
engine's year (`ledger::account_year`), to the one thing it is handed, a tax engine (`books.ledger.Engine`),
whose assessment it reads back (`ledger::tax_of`). The simulator hands it `taxes::account::assess` at the
year's tables (`Tables`, `engine`): the US figures and Canada's table, data.

The tax of a year is then the forecast's own law, today's law indexed, of the year the return deflates to
(`year_tax`, from `ForecastTax.indexed_of_tax` and `AccountReturn.year_tax_spec`), its carries out
those of the engine's assessment.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.RealEngine

open Merrillfront Merrillfront.Law Merrillfront.Law.Engine Merrillfront.Law.RustTaxes Merrillfront.Monthly
open Merrillfront.Simulator.Ledger.AccountReturn Merrillfront.Simulator.Ledger.ForecastTax

/-! ## 1. The year's figures -/

/-- **The day a ledger month starts**, on a run's calendar: the first of the month `m` months after the
calendar's start, which counts months from January of year 0. A death in the month is dated on it. -/
def dayOf (c : books.ledger.Calendar) (m : Usize) : Date :=
  ⟨(c.start.val + m.val) / 12, (c.start.val + m.val) % 12 + 1, 1, by omega, le_refl 1, one_le_daysIn _ _⟩

theorem day_of_spec (c : books.ledger.Calendar) (m : Usize) :
    books.ledger.day_of c m ⦃ d => Lots.SaleTerms.Reads d (dayOf c m) ⦄ := by
  have h1 : c.start.val < 2 ^ 64 := by scalar_tac
  have h2 : m.val < 2 ^ 64 := by
    have := m.hBounds
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e] at this <;> omega
  have e1 : (UScalar.cast UScalarTy.U128 c.start).val = c.start.val := by simp
  have e2 : (UScalar.cast UScalarTy.U128 m).val = m.val := by simp; omega
  unfold books.ledger.day_of
  step*
  refine ⟨?_, ?_, rfl⟩ <;> simp_all [dayOf]

/-- **The year's ledger figures of a state** (`ledger::year_return`): the state's own tables, its sales as
the engine's rows, the owners' dates, and the day of the assessment, terminal for an estate only. -/
def returnOf (day : books.taxes.Date) (born : Array books.taxes.Date 2#usize)
    (died : Array (Option books.taxes.Date) 2#usize) (sales : Array (alloc.vec.Vec books.taxes.returns.sales.Sale) 2#usize)
    (estate : Bool) (st : books.ledger.State) (gains : Array (Array I64 3#usize) 2#usize) (fx : U64) :
    books.ledger.Return :=
  ⟨day.year, born, died, if estate then some day else none, gains, sales, st.tallies.payouts, st.tallies.banks,
    st.tallies.canada_owing, st.pay.total, st.annual, st.tallies.level, fx⟩

/-- The figures `year_return` gives are the state's (`returnOf`), of its real sales. -/
theorem year_return_read {c : books.ledger.Calendar} {st : books.ledger.State} {m : Usize} {estate : Bool}
    {gains : Array (Array I64 3#usize) 2#usize} {fx : U64} {r : books.ledger.Return}
    (h : books.ledger.year_return c st m estate gains fx = .ok (.Ok r)) :
    ∃ day died sales, Lots.SaleTerms.Reads day (dayOf c m) ∧ books.ledger.deaths c st.who = .ok died ∧
      books.year.real_sales st.tallies.rows st.tallies.level fx = .ok (.Ok sales) ∧
      r = returnOf day c.born died sales estate st gains fx := by
  unfold books.ledger.year_return at h
  obtain ⟨s, hs, h⟩ := bind_returned h
  cases s with
  | Err f =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h
  | Ok sales =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨day, hday, h⟩ := bind_returned h
    obtain ⟨died, hdied, h⟩ := bind_returned h
    have hd := day_of_spec c m
    rw [hday, WP.spec_ok] at hd
    refine ⟨day, died, sales, hd, hdied, hs, ?_⟩
    cases estate <;> simp at h <;> exact h.symm

/-- `year_return` returns when the state's sales do and the deaths have their days. -/
theorem year_return_returns {c : books.ledger.Calendar} {st : books.ledger.State} (m : Usize) (estate : Bool)
    (gains : Array (Array I64 3#usize) 2#usize) {fx : U64}
    {died : Array (Option books.taxes.Date) 2#usize} (hd : books.ledger.deaths c st.who = .ok died)
    {sales : Array (alloc.vec.Vec books.taxes.returns.sales.Sale) 2#usize}
    (hs : books.year.real_sales st.tallies.rows st.tallies.level fx = .ok (.Ok sales)) :
    ∃ r, books.ledger.year_return c st m estate gains fx = .ok (.Ok r) := by
  obtain ⟨day, hday, -⟩ := Journal.ok_of_spec (day_of_spec c m)
  unfold books.ledger.year_return
  rw [hs]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hday, hd]
  cases estate <;> exact ⟨_, rfl⟩

/-! ## 2. The engine -/

/-- **A year's tables**: the US figures and Canada's. -/
structure Tables where
  us : taxes.us.Figures
  canada : taxes.canada.Rates

/-- **The simulator's tax engine**: `taxes::account::assess` at the year's tables. -/
def engine : books.ledger.Engine Tables :=
  ⟨fun t y => do
    let A ← taxes.account.assess (Bridge.year y) t.us t.canada
    .ok (A.map Bridge.assessment)⟩

/-- The assessment of a year of the ledger, step by step. -/
theorem assess_ran {t : Tables} {r : books.ledger.Return} {y : books.taxes.account.Year}
    (hy : books.ledger.account_year r = .ok (.Ok y)) {A : taxes.account.Assessment}
    (hA : taxes.account.assess (Bridge.year y) t.us t.canada = .ok (some A)) :
    books.ledger.assess engine t r = books.ledger.tax_of (Bridge.assessment A) r.level := by
  unfold books.ledger.assess
  simp [hy, engine, hA, core.result.Result.Insts.CoreOpsTry.branch]

/-- A tax of a year a state holds is of the figures `year_return` gives. -/
theorem return_of_ok {E : Type} {EI : books.ledger.Engine E} {e : E} {c : books.ledger.Calendar}
    {st : books.ledger.State} {m : Usize} {estate : Bool} {gains : Array (Array I64 3#usize) 2#usize} {fx : U64}
    {tax : books.ledger.Tax} (ht : books.ledger.assess_year EI e c st m estate gains fx = .ok (.Ok tax)) :
    ∃ r, books.ledger.year_return c st m estate gains fx = .ok (.Ok r) ∧
      books.ledger.assess EI e r = .ok (.Ok tax) := by
  unfold books.ledger.assess_year at ht
  obtain ⟨r, hr, ht⟩ := bind_returned ht
  cases r with
  | Err f =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ht
  | Ok r =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at ht
    exact ⟨r, hr, ht⟩

theorem assess_year_ran {E : Type} {EI : books.ledger.Engine E} {e : E} {c : books.ledger.Calendar}
    {st : books.ledger.State} {m : Usize} {estate : Bool} {gains : Array (Array I64 3#usize) 2#usize} {fx : U64}
    {r : books.ledger.Return} (hr : books.ledger.year_return c st m estate gains fx = .ok (.Ok r)) :
    books.ledger.assess_year EI e c st m estate gains fx = books.ledger.assess EI e r := by
  unfold books.ledger.assess_year
  simp [hr, core.result.Result.Insts.CoreOpsTry.branch]

/-- **The tax of a year is today's law indexed, the forecast's.** For a year of the ledger whose figures
deflate to the engine's year `Y` (`realYear`), within the
engine's bounds (`fits`, class (a)), of two owners, the household electing to file jointly in the years before
which neither died (`JointWhileBoth`, class (a)), under a US and Canadian law of the year with the tables'
figures and shelters reading each filer as the input does (class (a), the forecast's law by definition), the
input small (class (a)) and each base fitting `i64`, every tax the engine gives is, indexed back, the
forecast's tax of `Y` (`forecastTax` of `assessed`), and its figures, its carries out included, are the
ledger's tax of the engine's assessment of `Y` (`taxOf`, each owner keeping what `AccountYear.kept`
says). -/
theorem year_tax (t : Tables) (fok : figuresOk t.us) (cok : canadaRatesOk t.canada) {r : books.ledger.Return}
    {Y : AccountYear} (hY : realYear r t.canada = some Y)
    (fits : ∀ y, books.ledger.account_year r = .ok (.Ok y) →
      YearFits t.canada (Bridge.year y) ∧ RowsFit (Bridge.year y))
    (two : Y.owners.length = 2) {joint : TaxYear → Bool} (hj : Y.JointWhileBoth joint)
    {ust : TaxTreatment (Y.toInput (figures t.us)).year (Fin (Y.toInput (figures t.us)).people) Wrapper Status US.Rates}
    {ca : TaxTreatment (Y.toInput (figures t.us)).year (Fin (Y.toInput (figures t.us)).people) Wrapper Status Canada.Rates}
    (hus : ust.rates.toFigures = figures t.us) (hca : ca.rates = Y.canada.at Y.fx Y.per)
    (hush : ust.shelters = usShelters) (hcash : ca.shelters = canadaShelters)
    (husv : ∀ p, ust.view ((Y.toInput (figures t.us)).facts p) = (Y.toInput (figures t.us)).usView p)
    (hcav : ∀ p, ca.view ((Y.toInput (figures t.us)).facts p) = (Y.toInput (figures t.us)).canadaView p)
    (hs : (Y.toInput (figures t.us)).Small)
    (hb : (assessed Y t.us joint ust ca).2.2.2.1 < 2 ^ 63 ∧ (assessed Y t.us joint ust ca).2.2.2.2 < 2 ^ 63)
    (tax : books.ledger.Tax) (ht : books.ledger.assess engine t r = .ok (.Ok tax)) :
    (∀ k : Fin 2, IndexedLaw.indexedAssessment tax r.level.val k = forecastTax (assessed Y t.us joint ust ca) r.level.val k) ∧
      taxOf (assessed Y t.us joint ust ca)
        (Y.kept ((Y.toInput (figures t.us)).assess (Y.given (figures t.us) joint) ust ca)) r.level.val =
        some (taxRead tax) := by
  have hd : Y.filing ≠ [] → (Y.toInput (figures t.us)).Describes (Y.given (figures t.us) joint) ust ca := fun hf =>
    Y.describes (figures t.us) two (fun h => hf ((Y.filing_nil two).mpr h)) hj hus hca hush hcash husv hcav
  obtain ⟨y, hy1, -, A, hA, hspec⟩ := year_tax_spec r t.canada t.us fok hY cok fits rfl hs hd
  rw [← assess_ran hy1 hA, ht, WP.spec_ok] at hspec
  exact ⟨fun k => indexed_of_tax hspec hb k, Year.got_ok hspec⟩

end Merrillfront.Simulator.Ledger.RealEngine
