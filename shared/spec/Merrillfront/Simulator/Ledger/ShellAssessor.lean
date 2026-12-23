module

public import Merrillfront.Simulator.Ledger.ForecastTax

/-!
# The shell's assessor

The ledger's close calls an assessor (`books.ledger.Assessor`) on its state. The simulator's shell gives it
one (`Engine` in `account_ledger.rs`, through `Ledger::assess` to `Filers::assess` in
`account_ledger/owners.rs`): it builds the year's ledger figures (`books.ledger.Return`) from the state the
close passes and from what the shell keeps itself, and runs `ledger::account_year`,
`taxes::account::assess` and `ledger::tax_of` on them, each `expect`ed. This file is the model of that
assessor (`shellAssessor`), and the one place that states what the shell copies into it
(`ShellTold`, class (b): the shell's field copies, discharged by moving them into a proved crate):

* the tax year of the close, each owner's birth date and the date each died, if they did (`self.died`,
  `self.last_died` by the owners' ids), as `taxes::Date`;
* the year's sales as the engine's rows: `year::real_sales` of the state's sale rows at its price level
  and the close's exchange rate (`Ledger::realized_rows`, which the shell's `Engine` holds as `rows`);
* the run's tables of the year (`figures::tables_on`), the US figures and Canada's rates;
* the estate's terminal date, which a close for an estate passes, and a current close does not.

Its tax of a year is the forecast's own law, today's law indexed, of the year the return deflates to
(`shell_tax`, from `ForecastTax.todays_law_indexed` and `AccountReturn.year_tax_spec`), its carries out
those of the engine's assessment.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.ShellAssessor

open Merrillfront Merrillfront.Law Merrillfront.Law.Engine Merrillfront.Law.RustTaxes
open Merrillfront.Simulator.Ledger.AccountReturn Merrillfront.Simulator.Ledger.ForecastTax

/-- **What the shell's assessor holds besides the ledger's state**: the tax year, each owner's birth and
death dates, the estate's terminal date, the year's sales as the engine's rows, and the year's tables. -/
structure ShellArgs where
  year : U128
  born : Array books.taxes.Date 2#usize
  died : Array (Option books.taxes.Date) 2#usize
  terminal : books.taxes.Date
  sales : Array (alloc.vec.Vec books.taxes.returns.sales.Sale) 2#usize
  us : taxes.us.Figures
  canada : books.taxes.canada.Rates

/-- **The year's ledger figures the shell builds** (`Filers::assess`): its own fields, the terminal date
for an estate only, the gains and level the close passes, and the state's payouts, carried losses,
Canadian tax owing, pay and annual figures. -/
def shellReturn (a : ShellArgs) (estate : Bool) (st : books.ledger.State)
    (gains : Array (Array I64 3#usize) 2#usize) (level fx : U64) : books.ledger.Return :=
  ⟨a.year, a.born, a.died, if estate then some a.terminal else none, gains, a.sales, st.tallies.payouts,
    st.tallies.banks, st.tallies.canada_owing, st.pay.total, st.annual, level, fx⟩

/-- **The shell's assessment** (`Filers::assess`): `account_year`, `taxes::account::assess` and `tax_of`
in turn, each refusal a panic (`expect`). -/
def shellAssess (a : ShellArgs) (estate : Bool) (st : books.ledger.State)
    (gains : Array (Array I64 3#usize) 2#usize) (level fx : U64) : Result books.ledger.Tax := do
  let y ← books.ledger.account_year (shellReturn a estate st gains level fx) a.canada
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

/-- **What the shell copies into its assessor** (class (b)), of an assessment of the tax year `year` at
the state `st` and the exchange rate `fx`: the year, the owners' birth and death dates `born`, `died`, the
year's sales the rows of `year::real_sales` of the state's sale rows, and the tables `us`, `canada` of
the year; and, of the open year's assessment a month begins with (`est`, `begin_month`), that the
household's estimate the shell keeps (`self.estimate`) is what `estimate_open` makes of it, both
returning (`assess_open`'s `expect`). -/
structure ShellTold (a : ShellArgs) (st : books.ledger.State) (fx : U64) (year : TaxYear)
    (born : Array books.taxes.Date 2#usize) (died : Array (Option books.taxes.Date) 2#usize)
    (us : taxes.us.Figures) (canada : books.taxes.canada.Rates) (est : Option (Array U64 2#usize)) : Prop where
  year : a.year.val = year.year
  born : a.born = born
  died : a.died = died
  sales : books.year.real_sales st.tallies.rows st.tallies.level fx = .ok (.Ok a.sales)
  us : a.us = us
  canada : a.canada = canada
  estimate : ∀ e, est = some e → ∃ tax t, shellAssessor.assess a false st st.tallies.gains st.tallies.level fx = .ok tax ∧
    books.ledger.estimate_open tax st st.tallies.level = .ok (.Ok (t, e))

/-- **The year's ledger figures, as the shell told them**: of a current close, the year, the dates and
the tables told, the sales `year::real_sales` makes of the state's rows, and the rest the state's and
the close's. -/
theorem shell_return {a : ShellArgs} {st : books.ledger.State} {fx : U64} {year : TaxYear}
    {born : Array books.taxes.Date 2#usize} {died : Array (Option books.taxes.Date) 2#usize}
    {us : taxes.us.Figures} {canada : books.taxes.canada.Rates} {est : Option (Array U64 2#usize)}
    (told : ShellTold a st fx year born died us canada est)
    (gains : Array (Array I64 3#usize) 2#usize) (level : U64) :
    (shellReturn a false st gains level fx).year.val = year.year ∧
      (shellReturn a false st gains level fx).born = born ∧ (shellReturn a false st gains level fx).died = died ∧
      (shellReturn a false st gains level fx).terminal = none ∧
      books.year.real_sales st.tallies.rows st.tallies.level fx =
        .ok (.Ok (shellReturn a false st gains level fx).sales) ∧
      (shellReturn a false st gains level fx).banks = st.tallies.banks ∧
      (shellReturn a false st gains level fx).owing = st.tallies.canada_owing :=
  ⟨told.year, told.born, told.died, rfl, told.sales, rfl, rfl⟩

/-- **The shell's tax of a year is today's law indexed, the forecast's.** For a close whose figures
deflate to the engine's year `Y` (`realYear`), under the hypotheses of `ForecastTax.todays_law_indexed`
(the engine's bounds, two owners, the joint election while both live, the forecast's law of the year,
the input small, each base fitting `i64`), every tax the shell's assessor returns is, indexed back, the
forecast's tax of `Y` (`forecastTax` of `assessed`), and its figures, its carries out included, are the
ledger's tax of the engine's assessment of `Y` (`taxOf`, each owner keeping what `AccountYear.kept`
says). -/
theorem shell_tax (a : ShellArgs) (estate : Bool) (st : books.ledger.State)
    (gains : Array (Array I64 3#usize) 2#usize) (level fx : U64) (fok : figuresOk a.us) {Y : AccountYear}
    (hY : realYear (shellReturn a estate st gains level fx) a.canada = some Y)
    (fits : ∀ y, books.ledger.account_year (shellReturn a estate st gains level fx) a.canada = .ok (.Ok y) →
      YearFits (Bridge.year y) ∧ RowsFit (Bridge.year y) ∧ canadaRatesOk (Bridge.year y).canada)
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
  obtain ⟨res, hres, hgot⟩ := Journal.ok_of_spec hspec
  have hres' : books.ledger.tax_of (Bridge.assessment A) level = .ok res := hres
  change shellAssess a estate st gains level fx = .ok tax at ht
  unfold shellAssess at ht
  rw [hy1] at ht
  simp only [bind_ok] at ht
  rw [hA] at ht
  simp only [bind_ok] at ht
  rw [hres'] at ht
  simp only [bind_ok] at ht
  cases res with
  | Err f => simp at ht
  | Ok t =>
    simp only at ht
    cases Result.ok_injective ht
    exact ⟨fun k => indexed_of_tax hgot hb k, Year.got_ok hgot⟩

end Merrillfront.Simulator.Ledger.ShellAssessor
