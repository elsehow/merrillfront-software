module

public import Merrillfront.Simulator.Ledger.ForecastTax
public import Merrillfront.Simulator.Ledger.SaleTerms

/-!
# The shell's assessor

The ledger's close calls an assessor (`books.ledger.Assessor`) on its state. The simulator's shell gives it
one (`Engine` in `account_ledger.rs`): it takes the year's ledger figures of the state the close passes from
the proved `ledger::year_return`, and runs `ledger::account_year`, `taxes::account::assess` and
`ledger::tax_of` on them (`owners::assess`), each `expect`ed. This file is the model of that assessor
(`shellAssessor`), and the one place that states what the shell still tells it (`ShellTold`, class (b)): the
run's calendar, a month of the year, and the run's tables of the year (`figures::tables_on`), the US figures
and Canada's rates.

Its tax of a year is the forecast's own law, today's law indexed, of the year the return deflates to
(`shell_tax`, from `ForecastTax.todays_law_indexed` and `AccountReturn.year_tax_spec`), its carries out
those of the engine's assessment.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.ShellAssessor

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
    (estate : Bool) (st : books.ledger.State) (gains : Array (Array I64 3#usize) 2#usize) (level fx : U64) :
    books.ledger.Return :=
  ⟨day.year, born, died, if estate then some day else none, gains, sales, st.tallies.payouts, st.tallies.banks,
    st.tallies.canada_owing, st.pay.total, st.annual, level, fx⟩

/-- The figures `year_return` gives are the state's (`returnOf`), of its real sales. -/
theorem year_return_read {c : books.ledger.Calendar} {st : books.ledger.State} {m : Usize} {estate : Bool}
    {gains : Array (Array I64 3#usize) 2#usize} {level fx : U64} {r : books.ledger.Return}
    (h : books.ledger.year_return c st m estate gains level fx = .ok (.Ok r)) :
    ∃ day died sales, Lots.SaleTerms.Reads day (dayOf c m) ∧ books.ledger.deaths c st.who = .ok died ∧
      books.year.real_sales st.tallies.rows level fx = .ok (.Ok sales) ∧
      r = returnOf day c.born died sales estate st gains level fx := by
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

theorem return_level {c : books.ledger.Calendar} {st : books.ledger.State} {m : Usize} {estate : Bool}
    {gains : Array (Array I64 3#usize) 2#usize} {level fx : U64} {r : books.ledger.Return}
    (h : books.ledger.year_return c st m estate gains level fx = .ok (.Ok r)) : r.level = level := by
  obtain ⟨_, _, _, -, -, -, rfl⟩ := year_return_read h
  rfl

/-- `year_return` returns when the state's sales do and the deaths have their days. -/
theorem year_return_returns {c : books.ledger.Calendar} {st : books.ledger.State} (m : Usize) (estate : Bool)
    (gains : Array (Array I64 3#usize) 2#usize) {level fx : U64}
    {died : Array (Option books.taxes.Date) 2#usize} (hd : books.ledger.deaths c st.who = .ok died)
    {sales : Array (alloc.vec.Vec books.taxes.returns.sales.Sale) 2#usize}
    (hs : books.year.real_sales st.tallies.rows level fx = .ok (.Ok sales)) :
    ∃ r, books.ledger.year_return c st m estate gains level fx = .ok (.Ok r) := by
  obtain ⟨day, hday, -⟩ := Journal.ok_of_spec (day_of_spec c m)
  unfold books.ledger.year_return
  rw [hs]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hday, hd]
  cases estate <;> exact ⟨_, rfl⟩

/-! ## 2. The assessor -/

/-- **What the shell's assessor holds besides the ledger's state**: the run's calendar, the month of the
assessment, and the year's tables. -/
structure ShellArgs where
  calendar : books.ledger.Calendar
  month : Usize
  us : taxes.us.Figures
  canada : books.taxes.canada.Rates

/-- **The shell's assessment** (`Engine`): `year_return`, `account_year`, `taxes::account::assess` and
`tax_of` in turn, each refusal a panic (`expect`). -/
def shellAssess (a : ShellArgs) (estate : Bool) (st : books.ledger.State)
    (gains : Array (Array I64 3#usize) 2#usize) (level fx : U64) : Result books.ledger.Tax := do
  let r ← books.ledger.year_return a.calendar st a.month estate gains level fx
  match r with
  | .Err _ => .fail .panic
  | .Ok r =>
    let y ← books.ledger.account_year r a.canada
    match y with
    | .Err _ => .fail .panic
    | .Ok y =>
      let A ← taxes.account.assess (Bridge.year y) a.us
      match A with
      | none => .fail .panic
      | some A =>
        let t ← books.ledger.tax_of (Bridge.assessment A) level
        match t with
        | .Err _ => .fail .panic
        | .Ok t => .ok t

/-- **The shell's assessor.** -/
def shellAssessor : books.ledger.Assessor ShellArgs := ⟨shellAssess⟩

/-- **What the shell tells its assessor** (class (b)), of an assessment of the tax year `year`: the run's
calendar, a month in the year, and the tables `us`, `canada` of the year. -/
structure ShellTold (a : ShellArgs) (calendar : books.ledger.Calendar) (year : TaxYear) (us : taxes.us.Figures)
    (canada : books.taxes.canada.Rates) : Prop where
  run : a.calendar = calendar
  dated : (dayOf calendar a.month).taxYear = year
  us : a.us = us
  canada : a.canada = canada

/-- The year of the figures the shell assesses is the year told. -/
theorem ShellTold.return_year {a : ShellArgs} {calendar : books.ledger.Calendar} {year : TaxYear}
    {us : taxes.us.Figures} {canada : books.taxes.canada.Rates} (told : ShellTold a calendar year us canada)
    {st : books.ledger.State} {estate : Bool} {gains : Array (Array I64 3#usize) 2#usize} {level fx : U64}
    {r : books.ledger.Return}
    (hr : books.ledger.year_return a.calendar st a.month estate gains level fx = .ok (.Ok r)) :
    r.year.val = year.year := by
  obtain ⟨day, _, _, hday, -, -, rfl⟩ := year_return_read hr
  exact hday.1.trans (by rw [told.run]; exact congrArg TaxYear.year told.dated)

/-- **The estimate the shell keeps of the open year** (class (b), `begin_month`): of the assessment a month
begins with, at the state `st` and the exchange rate `fx`, the household's estimate the shell keeps
(`self.estimate`), if any, is what `estimate_open` makes of it, both returning (`assess_open`'s
`expect`). -/
def EstimateTold (a : ShellArgs) (st : books.ledger.State) (fx : U64) (est : Option (Array U64 2#usize)) : Prop :=
  ∀ e, est = some e → ∃ tax t, shellAssessor.assess a false st st.tallies.gains st.tallies.level fx = .ok tax ∧
    books.ledger.estimate_open tax st st.tallies.level = .ok (.Ok (t, e))

/-- A tax the shell's assessor returns is of the year's figures `year_return` gives. -/
theorem return_of_ok {a : ShellArgs} {estate : Bool} {st : books.ledger.State}
    {gains : Array (Array I64 3#usize) 2#usize} {level fx : U64} {tax : books.ledger.Tax}
    (ht : shellAssessor.assess a estate st gains level fx = .ok tax) :
    ∃ r, books.ledger.year_return a.calendar st a.month estate gains level fx = .ok (.Ok r) := by
  change shellAssess a estate st gains level fx = .ok tax at ht
  unfold shellAssess at ht
  obtain ⟨r, hr, ht⟩ := bind_returned ht
  cases r with
  | Err f => simp at ht
  | Ok r => exact ⟨r, hr⟩

/-- **The shell's tax of a year is today's law indexed, the forecast's.** For a close whose figures
deflate to the engine's year `Y` (`realYear`), under the hypotheses of `ForecastTax.todays_law_indexed`
(the engine's bounds, two owners, the joint election while both live, the forecast's law of the year,
the input small, each base fitting `i64`), every tax the shell's assessor returns is, indexed back, the
forecast's tax of `Y` (`forecastTax` of `assessed`), and its figures, its carries out included, are the
ledger's tax of the engine's assessment of `Y` (`taxOf`, each owner keeping what `AccountYear.kept`
says). -/
theorem shell_tax (a : ShellArgs) (estate : Bool) (st : books.ledger.State)
    (gains : Array (Array I64 3#usize) 2#usize) (level fx : U64) (fok : figuresOk a.us) {r : books.ledger.Return}
    (hr : books.ledger.year_return a.calendar st a.month estate gains level fx = .ok (.Ok r)) {Y : AccountYear}
    (hY : realYear r a.canada = some Y)
    (fits : ∀ y, books.ledger.account_year r a.canada = .ok (.Ok y) →
      YearFits (Bridge.year y) ∧ RowsFit (Bridge.year y) ∧
      canadaRatesOk (Bridge.year y).canada)
    (two : Y.owners.length = 2) {joint : TaxYear → Bool} (hj : Y.JointWhileBoth joint)
    {ust : TaxTreatment (Y.toInput (figures a.us)).year (Fin (Y.toInput (figures a.us)).people) Wrapper Status US.Rates}
    {ca : TaxTreatment (Y.toInput (figures a.us)).year (Fin (Y.toInput (figures a.us)).people) Wrapper Status Canada.Rates}
    (hus : ust.rates.toFigures = figures a.us) (hca : ca.rates = Y.canada.at Y.fx Y.per)
    (hush : ust.shelters = usShelters) (hcash : ca.shelters = canadaShelters)
    (husv : ∀ p, ust.view ((Y.toInput (figures a.us)).facts p) = (Y.toInput (figures a.us)).usView p)
    (hcav : ∀ p, ca.view ((Y.toInput (figures a.us)).facts p) = (Y.toInput (figures a.us)).canadaView p)
    (hs : (Y.toInput (figures a.us)).Small)
    (hb : (assessed Y a.us joint ust ca).2.2.2.1 < 2 ^ 63 ∧ (assessed Y a.us joint ust ca).2.2.2.2 < 2 ^ 63)
    (tax : books.ledger.Tax) (ht : shellAssessor.assess a estate st gains level fx = .ok tax) :
    (∀ k : Fin 2, IndexedLaw.indexedAssessment tax level.val k = forecastTax (assessed Y a.us joint ust ca) level.val k) ∧
      taxOf (assessed Y a.us joint ust ca)
        (Y.kept ((Y.toInput (figures a.us)).assess (Y.given (figures a.us) joint) ust ca)) level.val =
        some (taxRead tax) := by
  have hd : Y.filing ≠ [] → (Y.toInput (figures a.us)).Describes (Y.given (figures a.us) joint) ust ca := fun hf =>
    Y.describes (figures a.us) two (fun h => hf ((Y.filing_nil two).mpr h)) hj hus hca hush hcash husv hcav
  obtain ⟨y, hy1, -, A, hA, hspec⟩ := year_tax_spec _ a.canada a.us fok hY fits rfl hs hd
  rw [return_level hr] at hspec
  obtain ⟨res, hres, hgot⟩ := Journal.ok_of_spec hspec
  have hres' : books.ledger.tax_of (Bridge.assessment A) level = .ok res := hres
  simp only [shellAssessor, shellAssess, hr, hy1, hA, hres', bind_ok] at ht
  cases res with
  | Err f => simp at ht
  | Ok t =>
    simp only at ht
    cases Result.ok_injective ht
    exact ⟨fun k => indexed_of_tax hgot hb k, Year.got_ok hgot⟩

end Merrillfront.Simulator.Ledger.ShellAssessor
