module

public import Merrillfront.Simulator.Ledger.RealCloseExample
public import Merrillfront.Simulator.Ledger.TieExamples

/-!
# One filed year through the real tax calculation

Invented figures. In 2028 Ada, of the couple of `Ledger/RealCloseExample.lean`, is paid $3,650.00 US
($5,000.00 Canadian) of wages on the 15th of each month, has $9,000.00 US withheld toward Canada, sells
in October at a long-term gain of $30,000.00 US ($41,095.89 Canadian), and carries in a short-term loss of
$2,000.00 US. The ledger's state holds the year's figures (`state`), the household its records (`filer`).

Everything the real pair takes of a year is met by this one household together:

* the forecast's law (`RealCloseExample.law_ok`), the state standing for the household (`stands`), the
  shell's assessor told of the state (`told`, its sales what `year::real_sales` returns), the year fitting
  (`fit`), the household's year deflating to `RealCloseExample.couple` (`year_eq`), and its tax within
  the bound;
* so the shell's assessor returns a tax that fits the close (`filed_fits`, by `RealClose.real_assesses`),
  through `ledger::account_year`, `taxes::account::assess` and `ledger::tax_of`, and that tax is the
  forecast's, indexed: nothing due to the US and $13,169.15 US to Canada (`filed`).

It holds of Ada born on March 2, 1980 and on January 1, 1980 (`newYear`): a birth on January 1 is one the
bounds do not exclude (`RealPair.YearFit`).

The state's books are an opening's and hold no lot sold: nothing here reads them. No month is run.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.RealYearExample

open Merrillfront Merrillfront.Law Merrillfront.Law.Engine Merrillfront.Law.RustTaxes Merrillfront.Cast
open Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.AccountReturn
  Merrillfront.Simulator.Ledger.HouseholdYear Merrillfront.Simulator.Ledger.ShellAssessor
  Merrillfront.Simulator.Ledger.ForecastTax Merrillfront.Simulator.Ledger.RealPair
  Merrillfront.Simulator.Ledger.RealClose Merrillfront.Simulator.Ledger.RealCloseExample
  Merrillfront.HouseholdExamples

/-! ## The run and the household -/

/-- US cents in Canadian cents at the rate. -/
def cad (n : ℕ) : ℕ := nearest (n * rate) fx

/-- **How the ledger's figures read the records**: wages in each currency, parental insurance and a
top-up, each benefit, withholding toward each country, and dividends and interest in the tallies' fine
units. -/
def readings : Tie.Readings Country Person (Fin 2) Item where
  pay k x := match x.flow with
    | .income (.wages _ _) _ => if k = 0 then x.amount else cad x.amount
    | _ => 0
  leave k x := match x.flow with
    | .income .parentalEi _ => if k = 0 then x.amount else 0
    | .income .qualifyingTopUp _ => if k = 1 then x.amount else 0
    | _ => 0
  benefit k x := match x.flow with
    | .income (.benefits .cpp) _ => if k = 0 then x.amount else 0
    | .income (.benefits .oas) _ => if k = 1 then x.amount else 0
    | .income (.benefits .socialSecurity) _ => if k = 2 then x.amount else 0
    | _ => 0
  drawn _ _ := 0
  withheld k w := if w.jurisdiction = ![Country.us, .canada] k then w.amount else 0
  payout k x := match x.flow with
    | .earned (.dividends _ _ _) => if k = 0 then x.amount * Year.FINE else 0
    | .income (.interest _) _ => if k = 1 then x.amount * Year.FINE else 0
    | _ => 0
  country := ![.us, .canada]

/-- Ada's date of birth (`RealCloseExample.adaBorn`), in Rust. -/
def bornOf (newYear : Bool) : books.taxes.Date :=
  if newYear then ⟨1980#u128, 1#u128, 1#u128⟩ else ⟨1980#u128, 3#u128, 2#u128⟩

/-- **The run**: Ada and Ben, neither dying before 2070, prices as they are today in 2028 and two points
higher each year after, the rate 0.73, and Canada's table of 2026. -/
def run (newYear : Bool) : Run Country Person ℕ 2 Item where
  person := TieExamples.person
  R := readings
  Rl := TieExamples.reading
  born := ![bornOf newYear, ⟨1981#u128, 7#u128, 9#u128⟩]
  death _ := ⟨2070#u128, 6#u128, 1#u128⟩
  level Y := rate * (100 + 2 * (Y.year - 2028)) / 100
  fx _ := fx
  canada _ := ca2026

/-- Ada's sale of October 12, 2028. -/
def sale : Books.Sold Country (Fin 2) :=
  ⟨Date.mk 2028 10 12, 0, true, fun | .us => 30_000_00 | .canada => 41_095_89⟩

/-- **The household at the year's end**: Ada's twelve pays, what was withheld, her sale on each country's
record, and the loss she carried in. -/
def filer : Household Country Person (Fin 2) ℕ Wrapper Status Item CarryN :=
  { TieExamples.house 0 0 with
    paid := [Date.mk 2028 1 15, Date.mk 2028 2 15, Date.mk 2028 3 15, Date.mk 2028 4 15, Date.mk 2028 5 15,
      Date.mk 2028 6 15, Date.mk 2028 7 15, Date.mk 2028 8 15, Date.mk 2028 9 15, Date.mk 2028 10 15,
      Date.mk 2028 11 15, Date.mk 2028 12 15].map
        fun d => ⟨.ada, d, 0, 3_650_00, .income (.wages false false) none⟩
    withheld := [⟨.ada, .canada, Date.mk 2028 12 15, 9_000_00⟩]
    register := { Books.Register.empty with
      realized := fun j p => if p = .ada then [⟨sale.date, 0, sale.gain j⟩] else []
      sold := fun p => if p = .ada then [sale] else [] }
    carried := (((2_000_00, 0, 0), (0, 0, 0)), (0, 0)) }

/-- The year filed. -/
def year : TaxYear := ⟨2028⟩

deriving instance DecidableEq for StockSales.Disposition
deriving instance DecidableEq for AccountOwner

/-- **The household's year deflates to the couple's.** -/
theorem year_eq (newYear : Bool) : householdYear (run newYear) filer year = some (couple newYear) := by
  have h0 : ownerH (run newYear) filer year 0 = some (ada newYear) := by cases newYear <;> decide +kernel
  have h1 : ownerH (run newYear) filer year 1 = some ben := by cases newYear <;> decide +kernel
  unfold householdYear
  rw [h0, h1]
  rfl

/-! ## The ledger's state -/

/-- The sale rows: Ada's long-term one. -/
def rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize :=
  Array.make 2#usize [Array.make 2#usize [vec [], vec [Array.make 2#usize [30_000_00#i64, 41_095_89#i64]]],
    Array.make 2#usize [vec [], vec []]]

/-- **The ledger's figures at the year's end.** -/
def ghost : Journal.Ghost Country Person ℕ Wrapper 2 :=
  { TieExamples.ghost 0#u64 0#u64 1_000_000_000_000#u64 with
    tallies := ⟨Array.make 2#usize [Array.make 3#usize [0#i64, 30_000_00#i64, 41_095_89#i64],
        Array.repeat 3#usize 0#i64], rows, Array.repeat 2#usize (Array.repeat 2#usize 0#u64),
      Array.make 2#usize [Array.make 3#usize [2_000_00#u64, 0#u64, 0#u64], Array.repeat 3#usize 0#u64],
      Array.repeat 2#usize 0#u64, 1_000_000_000_000#u64⟩
    pay := ⟨Array.make 2#usize [Array.make 2#usize [43_800_00#u64, 60_000_00#u64], Array.repeat 2#usize 0#u64]⟩
    annual := ⟨Array.repeat 2#usize (Array.repeat 4#usize 0#u64), Array.repeat 2#usize (Array.repeat 2#usize 0#u64),
      Array.make 2#usize [Array.make 2#usize [0#u64, 9_000_00#u64], Array.repeat 2#usize 0#u64]⟩ }

/-- The state the close reads. -/
abbrev state : books.ledger.State := CloseOk.stateOf ghost

/-- **The state stands for the household.** -/
theorem stands (newYear : Bool) : Stands (run newYear) filer year state where
  figures := by cases newYear <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  payouts := by cases newYear <;> exact ⟨by decide +kernel⟩
  rows := by
    refine ⟨fun m => ?_, fun k t hk ht => ?_⟩
    · cases newYear <;> cases m <;> decide +kernel
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      all_goals obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
      all_goals cases newYear <;> decide +kernel
  gains := by
    intro k hk
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals cases newYear <;> exact ⟨by decide +kernel, by decide +kernel⟩
  carry := by decide +kernel
  level := by cases newYear <;> decide +kernel

/-! ## What the shell's assessor is told -/

/-- The exchange rate the close passes. -/
def rateU : U64 := 730_000_000_000#u64

theorem few (k : ℕ) (hk : k < 2) : (Year.rowsOf rows k 0).length + (Year.rowsOf rows k 1).length ≤ 1 := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals decide +kernel

theorem sales_returned : ∃ v, books.year.real_sales rows 1_000_000_000_000#u64 rateU = .ok (.Ok v) := by
  obtain ⟨r, hr, g⟩ := Journal.ok_of_spec (Year.real_sales_spec rows 1_000_000_000_000#u64 rateU
    (fun k hk => le_trans (few k hk) (by scalar_tac)))
  have some : (Year.realSalesV rows (1_000_000_000_000#u64 : U64).val rateU.val).isSome := by decide +kernel
  obtain ⟨_, some⟩ := Option.isSome_iff_exists.mp some
  rw [some] at g
  obtain ⟨v, rfl, -⟩ := got_some_ok g
  exact ⟨v, hr⟩

/-- **What the shell's assessor holds at the close**, its sales what `year::real_sales` returns. -/
noncomputable def args (newYear : Bool) : ShellArgs where
  year := 2028#u128
  born := bornArr (run newYear)
  died := diedArr (run newYear) filer year
  terminal := ⟨2028#u128, 12#u128, 31#u128⟩
  sales := sales_returned.choose
  us := us2026
  canada := ca2026

theorem told (newYear : Bool) :
    ShellTold (args newYear) state rateU year (bornArr (run newYear)) (diedArr (run newYear) filer year)
      (law.us year) ((run newYear).canada year) none where
  year := by rfl
  born := rfl
  died := rfl
  sales := sales_returned.choose_spec
  us := rfl
  canada := rfl
  estimate _ e := nomatch e

/-! ## The year fits -/

/-- A year alike to one whose owners each sold once at most is that year. -/
theorem alike_eq {Y Y' : AccountYear} (a : Alike Y Y') (h : ∀ o ∈ Y'.owners, o.sales.length ≤ 1) : Y = Y' := by
  obtain ⟨e, F⟩ := a
  have key : ∀ {l l' : List AccountOwner},
      List.Forall₂ (fun o o' => strip o' = strip o ∧ o.sales.Perm o'.sales) l l' →
      (∀ o ∈ l', o.sales.length ≤ 1) → l = l' := by
    intro l l' F
    induction F with
    | nil => intro _; rfl
    | @cons o o' l l' hab _ ih =>
      intro h
      have hs : o.sales = o'.sales := by
        have hl := h o' (by simp)
        match hs : o'.sales, hl with
        | [], _ => exact (hs ▸ hab.2).eq_nil
        | [x], _ => exact List.perm_singleton.mp (hs ▸ hab.2)
      have ho : o = o' := by
        have : o = { strip o with sales := o.sales } := rfl
        rw [this, ← hab.1, hs]
        rfl
      rw [ho, ih fun x hx => h x (by simp [hx])]
  rw [e, ← key F h]
  rfl

theorem small (newYear : Bool) : ((couple newYear).toInput (figures us2026)).Small where
  size := by cases newYear <;> decide +kernel
  us := by
    intro f
    unfold Input.scheduleSmall
    cases newYear <;> cases f <;> decide +kernel
  canada := by
    unfold Input.canadaSmall Input.partSmall Input.scheduleSmall Input.fractionSmall
    cases newYear <;> decide +kernel
  investment _ _ := Nat.zero_le _
  people := by cases newYear <;> decide +kernel
  payments := by cases newYear <;> decide +kernel
  sales := by cases newYear <;> decide +kernel
  year := by cases newYear <;> decide +kernel
  born := by cases newYear <;> decide +kernel
  dates := by cases newYear <;> decide +kernel

/-- An owner that reads as one of the couple, born on a day, is within the engine's bounds. -/
theorem owner_fits {o : books.taxes.account.Owner} {w : AccountOwner} (h : ownerRead o = w)
    (hw : w.wages.2 ≤ big ∧ w.interest.2 ≤ big ∧ w.dividends.2 ≤ big ∧ w.canadaLoss ≤ big ∧
      w.usShort.natAbs ≤ big ∧ w.usLong.natAbs ≤ big ∧ w.canadaGain.natAbs ≤ big)
    (hb : dateValid (Bridge.date o.born)) (hd : o.died = none) : ownerFits (Bridge.owner o) := by
  subst h
  obtain ⟨a, b, c, d, e, f, g⟩ := hw
  refine ⟨a, b, c, d, e, f, g, hb, ?_⟩
  simp [Bridge.owner, hd]

/-- **The couple's Rust year is within the engine's bounds**, of any return with the run's dates and
table. -/
theorem bounds (newYear : Bool) (r : books.ledger.Return) (y : books.taxes.account.Year)
    (hb : r.born = bornArr (run newYear)) (hd : r.died = diedArr (run newYear) filer year)
    (hy : books.ledger.account_year r ca2026 = .ok (.Ok y)) (hr : yearRead y = couple newYear) :
    YearFits (Bridge.year y) ∧ RowsFit (Bridge.year y) ∧ canadaRatesOk (Bridge.year y).canada := by
  have k := account_year_keeps r ca2026
  rw [hy, WP.spec_ok] at k
  obtain ⟨hca, dates⟩ := k y rfl
  have own := congrArg AccountYear.owners hr
  obtain ⟨o0, o1, ho⟩ : ∃ o0 o1, y.owners.val = [o0, o1] := by
    refine List.length_eq_two.mp ?_
    have := congrArg List.length own
    simpa [yearRead, accountYear, Bridge.year, Bridge.vmap_val, couple] using this
  have own' : ownerRead o0 = ada newYear ∧ ownerRead o1 = ben := by
    simpa [yearRead, accountYear, Bridge.year, Bridge.vmap_val, ho, couple, ownerRead] using own
  have born : ∀ o ∈ y.owners.val, dateValid (Bridge.date o.born) ∧ o.died = none := by
    intro o m
    obtain ⟨b, d⟩ := dates o m
    rw [hb] at b
    rw [hd] at d
    constructor
    · have all : ∀ x ∈ (bornArr (run newYear)).val, dateValid (Bridge.date x) := by
        cases newYear <;> decide +kernel
      exact all _ b
    · have all : ∀ x ∈ (diedArr (run newYear) filer year).val, x.isNone := by
        cases newYear <;> decide +kernel
      exact Option.isNone_iff_eq_none.mp (all _ d)
  have sales : ∀ o ∈ y.owners.val, ∀ w, ownerRead o = w → w.sales = [] ∨ w.sales = (ada false).sales →
      (∀ s ∈ (Bridge.owner o).sales.val, RowOk s) ∧ rowsSize (Bridge.owner o) ≤ 9_000_000 := by
    intro o _ w e hs
    have hm : (Bridge.owner o).sales.val.map disposition = w.sales := by rw [← e]; rfl
    rcases hs with hs | hs
    · rw [hs] at hm
      have := List.map_eq_nil_iff.mp hm
      simp [this, rowsSize]
    · rw [hs] at hm
      obtain ⟨s, hs1, hs2⟩ : ∃ s, (Bridge.owner o).sales.val = [s] ∧
          disposition s = ⟨30_000_00, 30_000_00, 30_000_00, none, true, 267_500⟩ := by
        obtain ⟨s, l, h1, h2, h3⟩ := List.map_eq_cons_iff.mp hm
        exact ⟨s, by rw [h1, List.map_eq_nil_iff.mp h3], h2⟩
      simp only [disposition, StockSales.Disposition.mk.injEq, Option.map_eq_none_iff] at hs2
      obtain ⟨a, b, c, d, -, f⟩ := hs2
      rw [rowsSize, hs1]
      simp [RowOk, rowSize, a, b, c, d, f]
  have hfx : y.fx.val = fx := congrArg AccountYear.fx hr
  have hper : y.per.val = books.postings.RATE.val := congrArg AccountYear.per hr
  have rate_eq : books.postings.RATE.val = 10 ^ 12 := by decide +kernel
  have m0 : o0 ∈ y.owners.val := by simp [ho]
  have m1 : o1 ∈ y.owners.val := by simp [ho]
  have s0 := sales o0 m0 _ own'.1 (.inr rfl)
  have s1 := sales o1 m1 _ own'.2 (.inl rfl)
  have os : (Bridge.year y).owners.val = [Bridge.owner o0, Bridge.owner o1] := by
    simp [Bridge.year, Bridge.vmap_val, ho]
  refine ⟨⟨by simp [alloc.vec.Vec.length, os], ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [os]
    intro o m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact owner_fits own'.1 (by cases newYear <;> decide +kernel) (born o0 m0).1 (born o0 m0).2
    · exact owner_fits own'.2 (by decide +kernel) (born o1 m1).1 (born o1 m1).2
  · show 0 < y.fx.val ∧ y.fx.val ≤ 2 ^ 64
    rw [hfx]; decide
  · show 0 < y.per.val ∧ y.per.val ≤ 2 ^ 64
    rw [hper, rate_eq]; decide
  · show AtFits y.fx.val (Bridge.rates y.canada)
    rw [hfx, hca]
    unfold AtFits PartFits fitsAt
    rw [show U128.max = 2 ^ 128 - 1 by scalar_tac]
    decide +kernel
  · rw [os]
    intro o m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact s0.1
    · exact s1.1
  · rw [os, sales_bound_val]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have := s0.2
    have := s1.2
    omega
  · show canadaRatesOk (Bridge.rates y.canada)
    rw [hca]
    unfold canadaRatesOk partOk scheduleOk
    decide +kernel

/-- **The household's year fits** (`RealPair.YearFit`), Ada born on March 2 or on January 1. -/
theorem fit (newYear : Bool) : YearFit (run newYear) law filer year := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have st := (stands newYear).rows.2
    refine le_trans (le_of_eq (congrArg₂ (· + ·) (st k 0 hk (by decide)).length_eq.symm
      (st k 1 hk (by decide)).length_eq.symm)) (le_trans (few k hk) (by scalar_tac))
  intro Yh hYh
  rw [year_eq] at hYh
  obtain rfl := Option.some.inj hYh
  refine ⟨by cases newYear <;> decide +kernel, by cases newYear <;> decide +kernel,
    by cases newYear <;> decide +kernel, ?_⟩
  intro Y' al
  obtain rfl := alike_eq al (by cases newYear <;> decide +kernel)
  exact ⟨small newYear, fun r y hb hd hy hr => bounds newYear r y hb hd hy hr⟩

/-! ## The year, filed -/

/-- **The shell's assessor's taxes fit the year's close.** -/
theorem filed_fits (newYear : Bool) : CloseOk.Assesses shellAssessor ghost (args newYear) rateU none :=
  real_assesses (run newYear) law (law_ok _ (fun _ => rfl) fun _ => rfl) filer year (args newYear) ghost rateU none
    (told newYear) rfl (stands newYear) (fit newYear) ⟨_, year_eq newYear, couple_within newYear⟩
    (by cases newYear <;> decide +kernel) (fun _ e => nomatch e)

/-- **The year, filed**: the shell's assessor returns a tax, and each country's, indexed, is the forecast's:
nothing due to the US and $13,169.15 US to Canada, neither with a base of the next year's instalments. -/
theorem filed (newYear : Bool) : ∃ tax,
    shellAssessor.assess (args newYear) false state state.tallies.gains state.tallies.level rateU = .ok tax ∧
      IndexedLaw.indexedAssessment tax state.tallies.level.val 0 = some ⟨0, 0, 0⟩ ∧
      IndexedLaw.indexedAssessment tax state.tallies.level.val 1 = some ⟨13_169_15, 0, 0⟩ := by
  obtain ⟨tax, ht, -⟩ := Journal.ok_of_spec (filed_fits newYear).1
  refine ⟨tax, ht, ?_⟩
  have h := (real_close (W := Wrapper) (Status := Status) (Rates := Rates) (Election := Unit) (run newYear) law
    (fun | .us => 0 | .canada => 1) (by cases newYear <;> decide +kernel) (law_ok _ (fun _ => rfl) fun _ => rfl) filer year (args newYear) state
    rateU (told newYear) rfl (stands newYear) (fit newYear) tax ht
    (fun j => (StepExamples.law year j)) ()).1
  have e0 := h 0
  have e1 := h 1
  unfold assessOf at e0 e1
  rw [year_eq] at e0 e1
  rw [e0, e1]
  exact ⟨by cases newYear <;> decide +kernel, by cases newYear <;> decide +kernel⟩

end Merrillfront.Simulator.Ledger.RealYearExample
