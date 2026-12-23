module

public import Merrillfront.Simulator.Ledger.AccountReturn
public import Merrillfront.Simulator.Ledger.IndexedLaw
public import Merrillfront.Law.Engine.Proof.AccountDescribes

/-!
# The forecast's own tax law, and the ledger's tax under it

The forecast assumes the law of a later year is today's law indexed
(`IndexedLaw.TodaysLawIndexed`). This file says what that law assesses of the
ledger's year (`forecastTax`): the specification's engine (`Engine.Input.assess`)
on the year's totals in real cents (`AccountYear`), its people the year's
filers, what the household gives them as `AccountYear.given` says, each
country's tax less its refund and its base of the next year's instalments
(`AccountYear.assessment`), indexed back by the year's price level with the
ledger's rounding (`Closes.nominalV`). It then proves the ledger's tax of the
year, made by `account_year`, `taxes::account::assess` and `tax_of`, indexed
back, is that (`todays_law_indexed`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.ForecastTax

open Merrillfront Merrillfront.Law Merrillfront.Law.Engine Merrillfront.Law.RustTaxes
open Merrillfront.Simulator.Ledger.AccountReturn

/-- **A country's tax under the forecast's law**, of the year assessed in five
figures `F` (`AccountYear.assessment`, real cents), at the year's price level
`level`: the ledger's country `k`'s tax less what it refunds, and the base of
its next year's instalments, each indexed back as the close indexes them
(`Closes.nominalV`), the tax split into what is due and what is refunded, one
of them nothing. None if either leaves the ledger's range. -/
def forecastTax (F : ℤ × ℤ × ℤ × ℕ × ℕ) (level : ℕ) (k : Fin 2) : Option Assessment :=
  match Closes.nominalV (if k.val = 0 then F.1 else F.2.1) level,
      Closes.nominalV ((if k.val = 0 then F.2.2.2.1 else F.2.2.2.2 : ℕ) : ℤ) level with
  | some due, some base => some ⟨due.toNat, (-due).toNat, base.toNat⟩
  | _, _ => none

/-- **The forecast's assessment of the ledger's year** `Y` in five figures: the
specification's engine on its input, of the household the forecast reads
(`AccountYear.given`, with the household's election to file jointly `joint`),
under the year's US and Canadian law `ust`, `ca`, with and without its gains. -/
def assessed (Y : AccountYear) (us : taxes.us.Figures) (joint : TaxYear → Bool)
    (ust : TaxTreatment (Y.toInput (figures us)).year (Fin (Y.toInput (figures us)).people) Wrapper Status US.Rates)
    (ca : TaxTreatment (Y.toInput (figures us)).year (Fin (Y.toInput (figures us)).people) Wrapper Status Canada.Rates) :
    ℤ × ℤ × ℤ × ℕ × ℕ :=
  Y.assessment ((Y.toInput (figures us)).assess (Y.given (figures us) joint) ust ca)
    ((Y.toInput (figures us)).withoutCapital.assess (Y.given (figures us) joint).withoutShort ust ca)

theorem taxV_due_base {g u c : ℤ} {ub cb : ℕ} {k0 k1 : ℕ × ℕ × ℕ × ℕ} {level : ℕ} {T : TaxFigures}
    (h : taxV g u c ub cb k0 k1 level = some T) : T.due = (u, c) ∧ T.base = (ub, cb) := by
  unfold taxV at h
  cases h1 : signedV g <;> cases h2 : signedV u <;> cases h3 : signedV c <;> cases h4 : unsignedV ub <;>
    cases h5 : unsignedV cb <;> simp only [h1, h2, h3, h4, h5] at h <;> try contradiction
  rename_i g' u' c' ub' cb'
  simp only [signedV, unsignedV] at h1 h2 h3 h4 h5
  split_ifs at h2 h3 h4 h5
  cases h2; cases h3; cases h4; cases h5
  revert h
  cases carriedV k0.1 level <;> cases carriedV k1.1 level <;> cases carriedV k0.2.1 level <;>
    cases carriedV k0.2.2.1 level <;> cases carriedV k0.2.2.2 level <;> cases carriedV k1.2.1 level <;>
    cases carriedV k1.2.2.1 level <;> cases carriedV k1.2.2.2 level <;> intro h <;> try contradiction
  cases h
  exact ⟨rfl, rfl⟩

theorem i64_of_u64 (x : U64) (hx : x.val < 2 ^ 63) : (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.I64_numBits_eq]
  unfold Int.bmod
  have h1 : (x.val : ℤ) % ((2 ^ 64 : ℕ) : ℤ) = x.val := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [h1]
  split <;> omega

/-- **The ledger's tax of a year, indexed back, is the forecast's**: when
`tax_of` gives the ledger's tax of a year assessed as `F`, each base fitting
`i64`, each country's tax indexed back (`IndexedLaw.indexedAssessment`) is
the forecast's (`forecastTax`). -/
theorem indexed_of_tax {F : ℤ × ℤ × ℤ × ℕ × ℕ} {K : List (ℕ × ℕ × ℕ × ℕ)} {level : ℕ} {tax : books.ledger.Tax}
    (h : Year.Got taxRead (.Ok tax) (taxOf F K level)) (hb : F.2.2.2.1 < 2 ^ 63 ∧ F.2.2.2.2 < 2 ^ 63)
    (k : Fin 2) : IndexedLaw.indexedAssessment tax level k = forecastTax F level k := by
  have ht := Year.got_ok h
  obtain ⟨hd, hbase⟩ := taxV_due_base (by unfold taxOf at ht; exact ht)
  simp only [taxRead, Prod.mk.injEq] at hd hbase
  have kk : k.val = 0 ∨ k.val = 1 := by omega
  unfold IndexedLaw.indexedAssessment forecastTax
  rcases kk with e | e
  · rw [e, hd.1, i64_of_u64 _ (by rw [hbase.1]; exact hb.1), hbase.1]
    rfl
  · rw [e, hd.2, i64_of_u64 _ (by rw [hbase.2]; exact hb.2), hbase.2]
    rfl

/-- **The ledger's tax is today's law indexed, the forecast's.** For a ledger
year whose amounts deflate to the engine's year `Y` (`realYear`), within the
engine's bounds (`fits`, class (a)), of two owners, for the household's
election to file jointly in the years before which neither died
(`JointWhileBoth`, class (a)), a US and Canadian law of the year with today's
figures and shelters reading each filer as the input does (class (a), the
forecast's law by definition), the input small (class (a)) and each base
fitting `i64`: `account_year` gives the engine `Y`, `taxes::account::assess`
assesses it, and every tax `tax_of` makes of that is, indexed back, the
forecast's tax of `Y` (`forecastTax` of `assessed`). -/
theorem todays_law_indexed (r : books.ledger.Return) (ca' : books.taxes.canada.Rates) (us : taxes.us.Figures)
    (fok : figuresOk us) {Y : AccountYear} (hY : realYear r ca' = some Y)
    (fits : ∀ y, yearRead y = Y → YearFits (Bridge.year y) ∧ RowsFit (Bridge.year y) ∧
      canadaRatesOk (Bridge.year y).canada)
    (two : Y.owners.length = 2) {joint : TaxYear → Bool} (hj : Y.JointWhileBoth joint)
    {ust : TaxTreatment (Y.toInput (figures us)).year (Fin (Y.toInput (figures us)).people) Wrapper Status US.Rates}
    {ca : TaxTreatment (Y.toInput (figures us)).year (Fin (Y.toInput (figures us)).people) Wrapper Status Canada.Rates}
    (hus : ust.rates.toFigures = figures us) (hca : ca.rates = Y.canada.at Y.fx Y.per)
    (hush : ust.shelters = usShelters) (hcash : ca.shelters = canadaShelters)
    (husv : ∀ p, ust.view ((Y.toInput (figures us)).facts p) = (Y.toInput (figures us)).usView p)
    (hcav : ∀ p, ca.view ((Y.toInput (figures us)).facts p) = (Y.toInput (figures us)).canadaView p)
    (hs : (Y.toInput (figures us)).Small)
    (hb : (assessed Y us joint ust ca).2.2.2.1 < 2 ^ 63 ∧ (assessed Y us joint ust ca).2.2.2.2 < 2 ^ 63) :
    ∃ y, books.ledger.account_year r ca' = .ok (.Ok y) ∧ yearRead y = Y ∧
    ∃ A, taxes.account.assess (Bridge.year y) us = .ok (some A) ∧
      books.ledger.tax_of (Bridge.assessment A) r.level ⦃ res => ∀ tax, res = .Ok tax → ∀ k : Fin 2,
        IndexedLaw.indexedAssessment tax r.level.val k = forecastTax (assessed Y us joint ust ca) r.level.val k ⦄ := by
  have hd : Y.filing ≠ [] → (Y.toInput (figures us)).Describes (Y.given (figures us) joint) ust ca := fun hf =>
    Y.describes (figures us) two (fun h => hf ((Y.filing_nil two).mpr h)) hj hus hca hush hcash husv hcav
  obtain ⟨y, hy1, hy2, A, hA, hspec⟩ := year_tax_spec r ca' us fok hY fits rfl hs hd
  refine ⟨y, hy1, hy2, A, hA, WP.spec_mono hspec ?_⟩
  rintro res hres tax rfl k
  exact indexed_of_tax hres hb k

end Merrillfront.Simulator.Ledger.ForecastTax
