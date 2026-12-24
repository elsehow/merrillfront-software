module

public import Merrillfront.Simulator.Ledger.HouseholdYear
public import Merrillfront.Simulator.Ledger.TieAny
public import Merrillfront.Simulator.Ledger.SaleTerms

/-!
# The real pair: the ledger's assessment and the forecast's engine

The specification's engine of the forecast (`assessOf`) assesses a year of the household as the
forecast's law assesses the household's year (`HouseholdYear.householdYear`): each country's tax
today's law indexed (`ForecastTax.forecastTax` of `HouseholdYear.figuresOf`), what it carries out the
engine's carries as the ledger's tax holds them (`AccountReturn.taxOf`). Whenever the ledger assesses a
tax on a state that stands for a household (`Stands`) with the engine the simulator hands it
(`RealEngine.engine`) at the year's tables (`tablesOf`), under the forecast's law (`LawOk`, class (a)) and the
year's figures fitting the engine and the ledger (`YearFit`, class (a)), that tax is the engine's assessment
of the household, indexed, and what it carries is the engine's (`real_close`); so the pair agrees, as the month
tie takes it (`real_agrees`, `TieAny.Agrees`), read as `realReads` reads, at a year's close and at the open
year's estimate alike. The engine reads a year's records only (`real_local`, `TieAny.YearLocal`): its
year is the household's year of them (`householdYear_keeps`), each death as the run dates it.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.RealPair

open Merrillfront Merrillfront.Law Merrillfront.Law.Engine Merrillfront.Law.RustTaxes
open Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.AccountReturn
  Merrillfront.Simulator.Ledger.ForecastTax Merrillfront.Simulator.Ledger.RealEngine
  Merrillfront.Simulator.Ledger.HouseholdYear

/-- **The forecast's law of each year is the one the ledger's engine runs** (class (a)): the tables' US
figures and Canada's table within the engine's, each country's treatment of the year with those figures, Canada's table of
the year at the run's rate, each country's shelters, and each filer read as the engine's input reads
them, whatever the number of filers. -/
structure LawOk {J P Sec : Type} {N : ℕ} {Item : Type} (c : Run J P Sec N Item) (L : ForecastLaw) : Prop where
  us_ok : ∀ yr, figuresOk (L.us yr)
  ca_ok : ∀ yr, canadaRatesOk (c.canada yr)
  us : ∀ yr n, (L.ust yr n).rates.toFigures = figures (L.us yr)
  ca : ∀ yr n, (L.ca yr n).rates = (canadaRates (c.canada yr)).at (c.fx yr) books.postings.RATE.val
  us_shelters : ∀ yr n, (L.ust yr n).shelters = usShelters
  ca_shelters : ∀ yr n, (L.ca yr n).shelters = canadaShelters
  us_view : ∀ yr n f, (L.ust yr n).view f = ⟨true, f.spouse⟩
  ca_view : ∀ yr n f, (L.ca yr n).view f = ⟨true, f.spouse⟩

/-- **The run as the month `m` reads it, the exchange rate moving from month to month**: `rate m` is the
rate the month `m` begins at, the rate of the shell's last close (`owners.rs`, `pass_at_death`). The open year
is read at the month's rate, which the estimate is made at (`begin_month`), and a year before it at the
rate the next January begins at, December's close's. -/
def _root_.Merrillfront.Simulator.Ledger.HouseholdYear.Run.at {J P Sec Item : Type} {N : ℕ}
    (c : Run J P Sec N Item) (rate : Month → ℕ) (m : Month) : Run J P Sec N Item :=
  { c with fx := fun Y => if Y.year < m.year then rate ⟨12 * (Y.year + 1)⟩ else rate m }

/-- The forecast's law with Canada's table of each year at the run's rate. -/
def _root_.Merrillfront.Simulator.Ledger.HouseholdYear.ForecastLaw.at {J P Sec Item : Type} {N : ℕ}
    (L : ForecastLaw) (c : Run J P Sec N Item) : ForecastLaw :=
  { L with ca := fun yr n => { L.ca yr n with
      rates := (canadaRates (c.canada yr)).at (c.fx yr) books.postings.RATE.val } }

theorem LawOk.at {J P Sec Item : Type} {N : ℕ} {c : Run J P Sec N Item} {L : ForecastLaw} (lok : LawOk c L)
    (rate : Month → ℕ) (m : Month) : LawOk (c.at rate m) (L.at (c.at rate m)) :=
  ⟨lok.us_ok, lok.ca_ok, lok.us, fun _ _ => rfl, lok.us_shelters, lok.ca_shelters, lok.us_view, lok.ca_view⟩

/-- **The close of a month is at the rate the next month begins at**: the next month reads the month's tax
year at that rate, in December too, when the year is the one closed. -/
theorem at_next {J P Sec Item : Type} {N : ℕ} (c : Run J P Sec N Item) (rate : Month → ℕ) (m : Month) :
    (c.at rate (m + 1)).fx m.taxYear = rate (m + 1) := by
  have e : (m + 1).index = m.index + 1 := rfl
  simp only [Run.at, Month.taxYear]
  split_ifs with h
  · congr 1
    simp only [Month.year, e] at h ⊢
    show (⟨12 * (m.index / 12 + 1)⟩ : Month) = ⟨m.index + 1⟩
    congr 1
    omega
  · rfl

/-- A year before the month's is read at one rate from then on. -/
theorem at_before {J P Sec Item : Type} {N : ℕ} (c : Run J P Sec N Item) (rate : Month → ℕ) (m : Month)
    (hY : 1 ≤ m.year) : (c.at rate (m + 1)).fx m.taxYear.before = (c.at rate m).fx m.taxYear.before := by
  have e : (m + 1).index = m.index + 1 := rfl
  have h0 : m.taxYear.before.year < m.year := by simp only [TaxYear.before, Month.taxYear]; omega
  have h1 : m.taxYear.before.year < (m + 1).year := by simp only [Month.year, e] at h0 ⊢; omega
  simp only [Run.at, h0, h1, ↓reduceIte]

section Pair

variable {J P Sec W Status Item Election : Type} {Rates : J → Type} {N : ℕ}
  [DecidableEq J] [DecidableEq P] [DecidableEq Sec]

/-- **The forecast's engine**: of the year `Y` of a household, under any law and elections, each
country's tax the forecast's of the household's year, today's law indexed by the run's price level of
the year, and what it carries out the engine's carries, as the ledger's tax holds them. Nothing, and the
carry in, when the household's year does not deflate or its tax leaves the ledger's cents. -/
def assessOf (c : Run J P Sec N Item) (L : ForecastLaw) (country : J → Fin 2) :
    Assess J P (Fin N) Sec W Status Item CarryN Election Rates := fun Y _ h _ =>
  match householdYear c h Y with
  | some Yh =>
    ⟨fun j => (forecastTax (figuresOf L Yh) (c.level Y) (country j)).getD ⟨0, 0, 0⟩,
      match taxOf (figuresOf L Yh) (keptBy L Yh) (c.level Y) with
      | some T => (T.banks, T.owing)
      | none => h.carried⟩
  | none => ⟨fun _ => ⟨0, 0, 0⟩, h.carried⟩

/-- **The household's year `Y` fits the engine and the ledger** (class (a)): each owner's sales of the
year number no more than `usize` holds; and of its year, alike but for the order of the sales, the
input small, each base fitting `i64`, each country's tax indexed back within the ledger's cents, and the
engine's bounds of the Rust year `account_year` returns for it, from a return with the run's dates. The bounds are asked of no other Rust year: one with a date that is no day reads as a year
with that date the first of its year (`RustTaxes.date`), so asking them of every year that reads alike
would exclude an owner born on January 1. -/
def YearFit (c : Run J P Sec N Item) (L : ForecastLaw) (h : Household J P (Fin N) Sec W Status Item CarryN)
    (Y : TaxYear) : Prop :=
  (∀ k, k < 2 → (rowsH c h Y 0 k).length + (rowsH c h Y 1 k).length ≤ Usize.max) ∧
  ∀ Yh, householdYear c h Y = some Yh →
    (figuresOf L Yh).2.2.2.1 < 2 ^ 63 ∧ (figuresOf L Yh).2.2.2.2 < 2 ^ 63 ∧
    (∀ k, (forecastTax (figuresOf L Yh) (c.level Y) k).isSome) ∧
    ∀ Y', Alike Y' Yh → (Y'.toInput (figures (L.us Y))).Small ∧
      ∀ r y, r.born = c.calendar.born → (∀ k : Fin 2, r.died.val[k.val]'(by simpa using k.isLt) = diedOf c h Y k) →
        books.ledger.account_year r = .ok (.Ok y) → yearRead (c.canada Y) y = Y' →
          YearFits (c.canada Y) (Bridge.year y) ∧ RowsFit (Bridge.year y)

/-- **The ledger's state stands for the household in the year `Y`, for the forecast's engine**: its
pay and income figures and payout tallies for the household's records of the year, its sale rows for
the household's taxable sales of the year, its gain tallies for their gains and what the household's
Canadian record realized beyond them, its carried losses and Canadian tax owing, read, for the
household's carry, and its price level the run's of the year. -/
structure Stands (c : Run J P Sec N Item) (h : Household J P (Fin N) Sec W Status Item CarryN) (Y : TaxYear)
    (st : books.ledger.State) : Prop where
  figures : Tie.FigureCorr c.person Y c.R st.pay st.annual h
  payouts : Tie.PayoutCorr c.person Y c.R st.tallies h
  rows : TieRows.RowsCorr c.Rl Y st.tallies.rows h.register.sold
  gains : TieGains.Tallied c.Rl Y st.tallies.gains st.tallies.rows h.register
  carry : carryRead (st.tallies.banks, st.tallies.canada_owing) = h.carried
  level : st.tallies.level.val = c.level Y
  died : DeathsRead c h Y st.who

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- A tax of a year of the ledger is of one whose figures deflate. -/
theorem realYear_of_ok {t : Tables} {r : books.ledger.Return} {tax : books.ledger.Tax}
    (ht : books.ledger.assess engine t r = .ok (.Ok tax)) : ∃ Y, realYear r t.canada = some Y := by
  obtain ⟨res, hres, hgot⟩ := Journal.ok_of_spec (account_year_spec r t.canada)
  cases res with
  | Err e => simp [books.ledger.assess, hres, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ht
  | Ok y =>
    revert hgot
    cases realYear r t.canada with
    | none => intro hgot; cases hgot
    | some Y => intro _; exact ⟨Y, rfl⟩

/-- Two Rust dates that read one date are one. -/
theorem reads_unique {r r' : books.taxes.Date} {d : Date} (h : Lots.SaleTerms.Reads r d)
    (h' : Lots.SaleTerms.Reads r' d) : r = r' := by
  obtain ⟨y, m, n⟩ := r
  obtain ⟨y', m', n'⟩ := r'
  obtain ⟨a, b, e⟩ := h
  obtain ⟨a', b', e'⟩ := h'
  simp only [books.taxes.Date.mk.injEq]
  exact ⟨UScalar.eq_of_val_eq (a.trans a'.symm), UScalar.eq_of_val_eq (b.trans b'.symm),
    UScalar.eq_of_val_eq (e.trans e'.symm)⟩

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- The Rust year `account_year` returns reads as the year the return deflates to. -/
theorem year_reads {r : books.ledger.Return} {ca : taxes.canada.Rates} {Y : AccountYear}
    (hY : realYear r ca = some Y) {y : books.taxes.account.Year} (hy : books.ledger.account_year r = .ok (.Ok y)) :
    yearRead ca y = Y := by
  have h := account_year_spec r ca
  rw [hy, WP.spec_ok, hY] at h
  exact h

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
theorem realYear_two {r : books.ledger.Return} {ca : taxes.canada.Rates} {Y : AccountYear}
    (hY : realYear r ca = some Y) : Y.owners.length = 2 ∧ Y.year = r.year.val := by
  simp only [realYear] at hY
  revert hY
  cases realOwner r 0 <;> cases realOwner r 1 <;> simp
  intro h; rw [← h]; exact ⟨rfl, rfl⟩

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- The figures of a month of the year `Y` are of `Y`. -/
theorem return_year {c : books.ledger.Calendar} {m : Usize} {Y : TaxYear} (dated : (dayOf c m).taxYear = Y)
    {st : books.ledger.State} {estate : Bool} {gains : Array (Array I64 3#usize) 2#usize} {fx : U64}
    {r : books.ledger.Return} (hr : books.ledger.year_return c st m estate gains fx = .ok (.Ok r)) :
    r.year.val = Y.year := by
  obtain ⟨day, _, _, hday, -, -, rfl⟩ := year_return_read hr
  exact hday.1.trans (congrArg TaxYear.year dated)

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- The year deflates with Canada's table at the run's rate. -/
theorem tables_at {fxOf : ℕ} {ca : taxes.canada.Rates} {r : books.ledger.Return} {Y : AccountYear}
    (hY : realYear r ca = some Y) {c : books.ledger.Calendar} {st : books.ledger.State} {m : Usize} {estate : Bool}
    {gains : Array (Array I64 3#usize) 2#usize} {fx : U64}
    (hr : books.ledger.year_return c st m estate gains fx = .ok (.Ok r)) (hfx : fx.val = fxOf) :
    Y.canada.at Y.fx Y.per = (canadaRates ca).at fxOf books.postings.RATE.val := by
  simp only [realYear] at hY
  revert hY
  cases realOwner r 0 <;> cases realOwner r 1 <;> simp
  intro e
  obtain ⟨_, _, _, _, _, _, rfl⟩ := year_return_read hr
  rw [← e, ← hfx]
  rfl

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
theorem carryRead_taxRead (t : books.ledger.Tax) :
    carryRead (t.banks, t.owing) = ((taxRead t).banks, (taxRead t).owing) := by
  simp only [carryRead, taxRead]
  simp (disch := simp) only [figureAt_at, getElem!_pos]

/-- **The year's tables are the law's** (class (a), a claim about data): the US figures the forecast's law
gives the year, and the run's Canadian table of it. -/
def tablesOf (c : Run J P Sec N Item) (L : ForecastLaw) (Y : TaxYear) : Tables := ⟨L.us Y, c.canada Y⟩

omit [DecidableEq J] in
/-- **The real pair agrees at an assessment.** When the ledger assesses `tax` on a state `st` that stands for
the household `h` in the year `Y` (`Stands`), in a month of the year on the run's calendar, at the year's
tables (`tablesOf`) and the run's rate, under the forecast's law (`LawOk`) and the year fitting (`YearFit`,
class (a)): under any law and elections, the year's tax is today's law indexed, the forecast's engine's
assessment of the year being `tax` indexed back, and what that assessment carries out is what `tax` carries,
read. -/
theorem real_close (c : Run J P Sec N Item) (L : ForecastLaw) (country : J → Fin 2)
    (hc : ∀ k, country (c.R.country k) = k) (lok : LawOk c L)
    (h : Household J P (Fin N) Sec W Status Item CarryN) (Y : TaxYear) (m : Usize) (st : books.ledger.State)
    (fx : U64) (dated : (dayOf c.calendar m).taxYear = Y)
    (hfx : fx.val = c.fx Y) (sd : Stands c h Y st) (fit : YearFit c L h Y) (tax : books.ledger.Tax)
    (ht : books.ledger.assess_year engine (tablesOf c L Y) c.calendar st m false st.tallies.gains fx =
      .ok (.Ok tax)) :
    ∀ (law : Laws J P W Status Rates Y) (el : Election),
      IndexedLaw.TodaysLawIndexed c.R.country (assessOf c L country Y law h el).tax tax st.tallies.level.val ∧
        (assessOf c L country Y law h el).carried = carryRead (tax.banks, tax.owing) := by
  intro law el
  obtain ⟨r, hr, hta⟩ := return_of_ok ht
  obtain ⟨Yl, hYl⟩ := realYear_of_ok hta
  obtain ⟨Yh, hYh, al⟩ := ledger_year c h Y m st fx dated sd.died hr hfx sd.level sd.figures sd.payouts
    sd.rows sd.gains sd.carry (fun k hk => by
      rw [(sd.rows.2 k 0 hk (by decide)).length_eq, (sd.rows.2 k 1 hk (by decide)).length_eq]
      exact fit.1 k hk) hYl
  obtain ⟨hb0, hb1, hsome, hfits⟩ := fit.2 Yh hYh
  obtain ⟨two, hyr⟩ := realYear_two hYl
  have hyr' : (⟨Yl.year⟩ : TaxYear) = Y := by
    rw [hyr]; exact congrArg TaxYear.mk (return_year dated hr)
  obtain ⟨small, yfits⟩ := hfits Yl al
  have hfig := (alike_figures L al)
  have hy3 : ∀ us, (Yl.toInput us).year = Y := fun _ => hyr'
  obtain ⟨_, _, _, -, -, -, hreq⟩ := year_return_read hr
  have hlv : r.level = st.tallies.level := by rw [hreq]; rfl
  have T := year_tax (tablesOf c L Y) (lok.us_ok _) (lok.ca_ok _) hYl
    (fun y hy => yfits _ y (return_dates sd.died hr).1 (return_dates sd.died hr).2 hy (year_reads hYl hy))
    two (joint := jointOf Yl) (fun _ => rfl)
    (ust := L.ust (Yl.toInput (figures (L.us Y))).year (Yl.toInput (figures (L.us Y))).people)
    (ca := L.ca (Yl.toInput (figures (L.us Y))).year (Yl.toInput (figures (L.us Y))).people)
    (by rw [lok.us, hy3]; rfl) (by rw [lok.ca, hy3, tables_at hYl hr hfx]; rfl) (lok.us_shelters _ _) (lok.ca_shelters _ _)
    (fun p => lok.us_view _ _ _) (fun p => lok.ca_view _ _ _) small
    (by
      have b : (figuresOf L Yl).2.2.2.1 < 2 ^ 63 ∧ (figuresOf L Yl).2.2.2.2 < 2 ^ 63 := by
        rw [← hfig.1]; exact ⟨hb0, hb1⟩
      rw [figuresOf_eq, hyr'] at b; exact b) tax hta
  have T' : (∀ k : Fin 2, IndexedLaw.indexedAssessment tax r.level.val k = forecastTax (figuresOf L Yl) r.level.val k) ∧
      taxOf (figuresOf L Yl) (keptBy L Yl) r.level.val = some (taxRead tax) := by
    rw [figuresOf_eq, keptBy_eq, hyr']; exact T
  rw [hlv, ← hfig.1, ← hfig.2, sd.level] at T'
  obtain ⟨hidx, htax⟩ := T'
  unfold assessOf
  rw [hYh]
  simp only
  refine ⟨fun k => ?_, ?_⟩
  · rw [sd.level, hidx]
    simp only [hc]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome k)
    rw [hv]
    rfl
  · rw [htax]
    exact (carryRead_taxRead tax).symm

/-- **What the forecast's engine reads besides the household**: the ledger's carry, read
(`HouseholdYear.carryRead`), the run's price level of each year, the ledger's engine at the year's tables
(`tablesOf`) and the run's exchange rate, a year fitting as `YearFit` says and as the gain
tallies need (`TieGains.YearFits`), class (a), and the run's date of each owner's death (`Run.death`): a
death on `d` is the death the run dates on `d`, class (a), the ledger dating a death on the first day of its
month (`RealEngine.dayOf`). -/
def realReads (c : Run J P Sec N Item) (L : ForecastLaw) :
    TieMonth.Reads Tables CarryN P (Household J P (Fin N) Sec W Status Item CarryN) :=
  ⟨carryRead, c.level,
    fun t fx Y => t = tablesOf c L Y ∧ fx.val = c.fx Y,
    fun Y h => YearFit c L h Y ∧ TieGains.YearFits c.Rl Y h.register,
    fun p d => ∀ i, c.Rl.person i = p → Lots.SaleTerms.Reads (c.death i) d, dayOf c.calendar⟩

omit [DecidableEq J] in
/-- **The ledger dates the deaths as the year reads them**, from the months it keeps being the household's
(`TieAny.DiedCorr`). -/
theorem deaths_read (c : Run J P Sec N Item) (L : ForecastLaw) {Y : TaxYear}
    {h : Household J P (Fin N) Sec W Status Item CarryN} {who : books.ledger.Who}
    (dd : TieAny.DiedCorr c.Rl (realReads (W := W) (Status := Status) c L) Y who.died h.facts) :
    DeathsRead c h Y who := by
  have one : ∀ i : Fin 2, books.ledger.death_day c.calendar (who.died.val[i.val]!) = .ok (diedOf c h Y i) := by
    intro i
    obtain ⟨alive, dead⟩ := dd i
    unfold books.ledger.death_day diedOf
    cases hm : who.died.val[i.val]! with
    | none => simp [alive hm]
    | some m =>
      obtain ⟨out, hd, le⟩ := dead m hm
      obtain ⟨d, hday, hr⟩ := Journal.ok_of_spec (day_of_spec c.calendar m)
      have hc := hd i rfl
      have e := reads_unique hr hc
      subst e
      have ly : (c.death i).year.val ≤ Y.year := by rw [hr.1]; exact le
      simp [hday, out, ly]
  obtain ⟨o0, o1, ho⟩ : ∃ o0 o1, who.died.val = [o0, o1] := by
    have hlen : who.died.val.length = 2 := by simp
    rcases hv : who.died.val with _ | ⟨o0, _ | ⟨o1, _ | ⟨x, t⟩⟩⟩ <;> simp [hv] at hlen
    exact ⟨o0, o1, rfl⟩
  have h0 := one 0
  have h1 := one 1
  simp only [ho] at h0 h1
  refine ⟨Array.make 2#usize [diedOf c h Y 0, diedOf c h Y 1], ?_, fun k => by fin_cases k <;> rfl⟩
  unfold books.ledger.deaths
  have i0 : Array.index_usize who.died 0#usize = .ok o0 := by simp [Array.index_usize, ho]
  have i1 : Array.index_usize who.died 1#usize = .ok o1 := by simp [Array.index_usize, ho]
  rw [i0, i1]
  simp only [bind_ok]
  rw [show books.ledger.death_day c.calendar o0 = _ from h0, show books.ledger.death_day c.calendar o1 = _ from h1]
  simp only [bind_ok]

omit [DecidableEq J] in
/-- **The real pair agrees** (`TieAny.Agrees`), the ledger's assessment by the real engine and the forecast's
engine, in every month, under the forecast's law (`LawOk`, class (a)). -/
theorem real_agrees [FinEnum J] [FinEnum P] (c : Run J P Sec N Item) (L : ForecastLaw) (country : J → Fin 2)
    (hc : ∀ k, country (c.R.country k) = k) (lok : LawOk c L) :
    TieAny.Agrees (W := W) (Status := Status) (Election := Election) (Rates := Rates) c.Rl engine c.person c.R
      (assessOf c L country) (realReads c L) c.calendar := by
  refine ⟨fun t m month st fx h tax hm fig po rows gains cc lv dd told fits ht law el => ?_⟩
  obtain ⟨rfl, hfx⟩ := told
  have dated : (dayOf c.calendar m).taxYear = month.taxYear := by
    show (⟨(c.calendar.start.val + m.val) / 12⟩ : TaxYear) = ⟨month.index / 12⟩
    rw [hm]
  exact real_close c L country hc lok h _ m st fx dated hfx
    ⟨fig, po, rows, gains.2.2 fits.2, cc, lv, deaths_read c L dd⟩ fits.1 tax ht law el

omit [DecidableEq J] [DecidableEq Sec] in
/-- Records added outside the year `Y` leave the year's figures of them. -/
theorem dated_out {α : Type} {date : α → TaxYear} {Y : TaxYear} {new : List α} (hn : ∀ x ∈ new, date x ≠ Y)
    (f : α → Bool) (hf : ∀ x, f x = true → date x = Y) : new.filter f = [] :=
  List.filter_eq_nil_iff.mpr fun x hx e => hn x hx (hf x (by simpa using e))

omit [DecidableEq J] in
/-- **The household's year reads the year's records only**: of two households one of which keeps the year
`Y` of the other (`TieAny.KeepsYear`, the run dating each death as `realReads` reads it), the year is the
same. -/
theorem householdYear_keeps [FinEnum J] [FinEnum P] (c : Run J P Sec N Item) (L : ForecastLaw) {Y : TaxYear}
    {h h' : Household J P (Fin N) Sec W Status Item CarryN}
    (k : TieAny.KeepsYear c.Rl (realReads (W := W) (Status := Status) c L) Y h h') :
    householdYear c h' Y = householdYear c h Y := by
  obtain ⟨np, hp, hnp⟩ := k.paid
  obtain ⟨nw, hw, hnw⟩ := k.withheld
  have pn : ∀ (g : Payment P (Fin N) Item → Bool) (q : P),
      (np.filter fun x => decide (x.person = q ∧ x.date.taxYear = Y) && g x) = [] :=
    fun g q => dated_out (date := fun x : Payment P (Fin N) Item => x.date.taxYear) hnp _ fun x e => by simp_all
  have wn : ∀ q : P, (nw.filter fun w => decide (w.person = q ∧ w.date.taxYear = Y)) = [] :=
    fun q => dated_out (date := fun w : Withheld J P => w.date.taxYear) hnw _ fun x e => by simp_all
  have died : ∀ i, diedOf c h' Y i = diedOf c h Y i := by
    intro i
    rcases k.member (c.Rl.person i) with e | ⟨d, hd, lt⟩
    · unfold diedOf; rw [e]
    · have hy := (hd i rfl).1
      unfold diedOf
      simp only [show ¬ (c.death i).year.val ≤ Y.year by omega, and_false, ↓reduceIte]
  have owner : ∀ i, ownerH c h' Y i = ownerH c h Y i := by
    intro i
    unfold ownerH salesH rowsH
    simp only [Tie.paidFigure, Tie.receivedFigure, Tie.drawnFigure, Tie.withheldFigure, hp, hw,
      List.filter_append, pn, wn, List.append_nil, k.sold, k.residual, k.carried, died]
  unfold householdYear
  rw [owner 0, owner 1]

omit [DecidableEq J] in
/-- **The forecast's engine reads the year's records only** (`TieAny.YearLocal`), the run dating each death
as `realReads` reads it: it reads a year of the household through the household's year alone
(`householdYear_keeps`) and the carry. -/
theorem real_local [FinEnum J] [FinEnum P] (c : Run J P Sec N Item) (L : ForecastLaw) (country : J → Fin 2) :
    TieAny.YearLocal (W := W) (Status := Status) (Election := Election) (Rates := Rates) c.Rl
      (assessOf c L country) (realReads c L) := by
  intro Y law h h' el k
  unfold assessOf
  rw [householdYear_keeps c L k, k.carried]

omit [DecidableEq J] in
/-- The engine reads the run's rate, and Canada's table, of the year it assesses only. -/
theorem assess_rate (c : Run J P Sec N Item) (f g : TaxYear → ℕ) (L : ForecastLaw) (country : J → Fin 2)
    (Y : TaxYear) (e : f Y = g Y) (law : Laws J P W Status Rates Y)
    (h : Household J P (Fin N) Sec W Status Item CarryN) (el : Election) :
    assessOf { c with fx := f } (L.at { c with fx := f }) country Y law h el =
      assessOf { c with fx := g } (L.at { c with fx := g }) country Y law h el := by
  have hy : householdYear { c with fx := f } h Y = householdYear { c with fx := g } h Y := by
    simp only [householdYear, ownerH, salesH, e]
    rfl
  unfold assessOf
  rw [hy]
  cases hh : householdYear { c with fx := g } h Y with
  | none => rfl
  | some Yh =>
    have yr : (⟨Yh.year⟩ : TaxYear) = Y := by
      simp only [householdYear, Option.bind_eq_bind, Option.bind_eq_some_iff] at hh
      obtain ⟨_, -, _, -, hh⟩ := hh
      rw [← Option.some.inj hh]
    have hp : ∀ j, pairOf (L.at { c with fx := f }) j (Yh.toInput (figures (L.us ⟨Yh.year⟩))) =
        pairOf (L.at { c with fx := g }) j (Yh.toInput (figures (L.us ⟨Yh.year⟩))) := by
      intro j
      have t : (Yh.toInput (figures (L.us ⟨Yh.year⟩))).year = Y := yr
      simp only [pairOf, ForecastLaw.at, t, e]
    have hf : figuresOf (L.at { c with fx := f }) Yh = figuresOf (L.at { c with fx := g }) Yh := by
      show Yh.assessment (pairOf _ _ (Yh.toInput (figures (L.us ⟨Yh.year⟩)))).1 _ = _
      unfold figuresOf
      simp only [ForecastLaw.at] at hp ⊢
      rw [hp]
    have hk : keptBy (L.at { c with fx := f }) Yh = keptBy (L.at { c with fx := g }) Yh := by
      unfold keptBy
      simp only [ForecastLaw.at] at hp ⊢
      rw [hp]
    simp only [hf, hk]

omit [DecidableEq J] in
/-- **Each month's engine and readings follow the month's before** (`TieAny.Follows`), the exchange rate
moving from month to month. -/
theorem real_follows (c : Run J P Sec N Item) (L : ForecastLaw) (country : J → Fin 2) (rate : Month → ℕ)
    (m : Month) :
    TieAny.Follows (W := W) (Status := Status) (Election := Election) (Rates := Rates) m
      (assessOf (c.at rate m) (L.at (c.at rate m)) country)
      (assessOf (c.at rate (m + 1)) (L.at (c.at rate (m + 1))) country)
      (realReads (c.at rate m) (L.at (c.at rate m))) (realReads (c.at rate (m + 1)) (L.at (c.at rate (m + 1)))) :=
  ⟨fun hY law h el => assess_rate c _ _ L country _ (at_before c rate m hY) law h el, rfl, rfl, rfl, rfl⟩

/-- **The simulator's run whose deaths are stated anew ties on from where it stands** (`Ledger::state_deaths`).
From the invariant of the run `c` at the start of the month `now`, a run alike but for the owners' dates of
death `death`, which keeps the date of each death that has passed, the exchange rate moving as before, ties over any months from `now`
(`TieAny.tied`), whatever the shell's conversions `C` of those months, on the run's calendar (`dates`). -/
theorem real_restated [FinEnum J] [FinEnum P] {S Level Spending Market Paid Receipt E : Type}
    (I : books.postings.Lots Lots.Inheriting) (c : Run J P Sec N Item) (death : Fin 2 → books.taxes.Date)
    (L : ForecastLaw) (country : J → Fin 2) (hc : ∀ k, country (c.R.country k) = k) (lok : LawOk c L)
    (rate : Month → ℕ) (pool : Fin 2 → ℕ)
    (C : Month.Conv (Lots.inheritingSpec (W := W) (Z := Acct) c.Rl pool) S Level Spending Market Paid Receipt E Tables) (dates : C.dates = c.calendar)
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Acct) c.Rl pool))
    (s : Month.MState (Lots.inheritingSpec (W := W) (Z := Acct) c.Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item CarryN) (now : Month)
    (inv : TieAny.Inv c.Rl pool c.person c.R identical
      (assessOf (Election := Election) (Rates := Rates) (c.at rate now) (L.at (c.at rate now)) country)
      (realReads (c.at rate now) (L.at (c.at rate now))) now s h)
    (passed : ∀ i, (h.facts (c.Rl.person i)).member = false → death i = c.death i) (n : ℕ) :
    let c' : Run J P Sec N Item := { c with death := death }
    TieAny.Tied I c.Rl pool engine C c.person c.R plans identical
      (fun m => assessOf (Election := Election) (Rates := Rates) (c'.at rate m) (L.at (c'.at rate m)) country)
      (fun m => realReads (c'.at rate m) (L.at (c'.at rate m))) n now s h := by
  intro c'
  have lok' : LawOk c' L := ⟨lok.us_ok, lok.ca_ok, lok.us, lok.ca, lok.us_shelters, lok.ca_shelters, lok.us_view, lok.ca_view⟩
  have year : ∀ Y, householdYear (c'.at rate now) h Y = householdYear (c.at rate now) h Y := by
    intro Y
    have died : ∀ i, diedOf (c'.at rate now) h Y i = diedOf (c.at rate now) h Y i := by
      intro i
      show (if (h.facts (c.Rl.person i)).member = false ∧ (death i).year.val ≤ Y.year then some (death i) else none) =
        if (h.facts (c.Rl.person i)).member = false ∧ (c.death i).year.val ≤ Y.year then some (c.death i) else none
      by_cases gone : (h.facts (c.Rl.person i)).member = false
      · simp only [passed i gone]
      · rw [ite_eq_right fun e => gone e.1, ite_eq_right fun e => gone e.1]
    have owner : ∀ i, ownerH (c'.at rate now) h Y i = ownerH (c.at rate now) h Y i := by
      intro i
      unfold ownerH
      rw [died i]
      rfl
    unfold householdYear
    rw [owner 0, owner 1]
    rfl
  refine TieAny.tied I c.Rl pool engine C c.person c.R plans identical hj _ _
    (fun m => real_local (c'.at rate m) _ country)
    (fun m => dates ▸ real_agrees (c'.at rate m) _ country hc (lok'.at rate m)) (real_follows c' L country rate) n now s h
    (inv.restated c.Rl pool c.person c.R identical _ _ rfl rfl rfl (fun Y law el => ?_) fun p d gone on i hi => ?_)
  · unfold assessOf
    rw [year Y]
    rfl
  · subst hi
    rw [show (c'.at rate now).death i = death i from rfl, passed i gone]
    exact on i rfl

end Pair

/-- **Runs of months from the opening tie, for the simulator's shell and the forecast's engine.** For the
engine the simulator hands the ledger (`RealEngine.engine`), the forecast's engine (`assessOf`) and what it reads
(`realReads`), the exchange rate moving from month to month (`rate`, the rate each month begins at, `Run.at`;
class (a)), from an opening as `TieAny.opening_tied` takes it, every run of months from the opening ties
(`TieAny.Tied`), as `TieAny.tied` says, of months whose life events are none or deaths. The pair's agreement
(`real_agrees`) and the engine reading a year's records only (`real_local`) are proved, not taken. That the
engine returns, and its taxes fit, at each close is taken by the month (`TieMonth.CloseIn.assesses`,
`TieAny.LastIn.assesses`), and of this engine follows from bounds on the year and its tax
(`RealClose.real_assesses`). What is taken besides is of class (a), the run (`Run`), the forecast's law
(`LawOk`), the shell's months counted on the run's calendar (`dates`), the countries' order (`hc`), the
opening's facts and what each month is told, the tables handed over being the year's among it (`tablesOf`). Outside the proof
is the estate figure reported at a horizon reached with survivors (the second return, `closed.death`, with the
terminal marks). -/
theorem real_tied {J P Sec W Status Item Election : Type} {Rates : J → Type} {N : ℕ}
    {S Level Spending Market Paid Receipt E : Type}
    [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (I : books.postings.Lots Lots.Inheriting) (c : Run J P Sec N Item) (L : ForecastLaw) (country : J → Fin 2)
    (hc : ∀ k, country (c.R.country k) = k) (lok : LawOk c L) (rate : Month → ℕ) (pool : Fin 2 → ℕ)
    (C : Month.Conv (Lots.inheritingSpec (W := W) (Z := Acct) c.Rl pool) S Level Spending Market Paid Receipt E Tables) (dates : C.dates = c.calendar)
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Acct) c.Rl pool))
    (s : Month.MState (Lots.inheritingSpec (W := W) (Z := Acct) c.Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item CarryN) (lots0 : Lots.Inheriting)
    (units : Array (Array U64 2#usize) 3#usize) (os : List Lots.OpenLot) (title : ℕ → Ownership P)
    (xs : List (Lots.ShelterLot J Sec N)) (now : Month)
    (opening : TieOpen.OpeningIn (Lots.inheritingSpec (W := W) (Z := Acct) c.Rl pool) now.taxYear s h c.person c.R)
    (lin : TieOpen.LotsOpeningIn c.Rl pool lots0 units os title xs s h) (p : books.ledger.Position)
    (tax : TieDues.OpeningIn c.R.country now h p s.g.owing)
    (rows : TieRows.RowsCorr c.Rl now.taxYear s.g.tallies.rows h.register.sold)
    (gains : TieGains.GainsCorr c.Rl now.taxYear s.g.tallies.gains s.g.tallies.rows h.register)
    (stated : TieDues.Awaiting c.R.country (assessOf (Election := Election) (Rates := Rates) (c.at rate now)
      (L.at (c.at rate now)) country) now h
      s.g.owing)
    (carried : TieCarry.CarryCorr (realReads (W := W) (Status := Status) (c.at rate now) (L.at (c.at rate now)))
      (assessOf (Election := Election) (Rates := Rates) (c.at rate now)
      (L.at (c.at rate now)) country) now h
      s.g.tallies)
    (level : s.g.tallies.level.val = c.level now.taxYear)
    (withheld : ∀ k : Fin 2, Tie.withheldFigure (c.R.withheld k) now.taxYear (c.person 0) h.withheld +
      Tie.withheldFigure (c.R.withheld k) now.taxYear (c.person 1) h.withheld =
        Withheld.toward h.withheld (c.R.country k) now.taxYear)
    (died : TieAny.DiedCorr c.Rl (realReads (W := W) (Status := Status) (c.at rate now) (L.at (c.at rate now))) now.taxYear s.g.who.died h.facts) (n : ℕ) :
    TieAny.Tied I c.Rl pool engine C c.person c.R plans identical
      (fun m => assessOf (Election := Election) (Rates := Rates) (c.at rate m) (L.at (c.at rate m)) country)
      (fun m => realReads (c.at rate m) (L.at (c.at rate m))) n now s h :=
  TieAny.opening_tied I c.Rl pool engine C c.person c.R plans identical
    (fun m => assessOf (c.at rate m) (L.at (c.at rate m)) country)
    (fun m => realReads (c.at rate m) (L.at (c.at rate m))) hj s h lots0 units os title xs now opening lin p tax rows gains stated carried level withheld died
    (fun m => real_local (c.at rate m) _ country)
    (fun m => dates ▸ real_agrees (c.at rate m) _ country hc (lok.at rate m)) (real_follows c L country rate) n

end Merrillfront.Simulator.Ledger.RealPair
