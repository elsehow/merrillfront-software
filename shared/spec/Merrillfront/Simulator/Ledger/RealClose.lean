module

public import Merrillfront.Simulator.Ledger.RealPair

/-!
# The real assessor's taxes fit a close

The year's close takes of its assessor that its taxes fit (`CloseOk.Assesses`). This file proves it of the
shell's assessor (`ShellAssessor.shellAssessor`) from bounds (`real_assesses`):

* of the household, whose year the close reads: its year deflates (`householdYear`) and fits the engine
  (`RealPair.YearFit`), and each figure of its tax, and of what it carries out, is at most 2^50 cents, over
  eleven trillion dollars (`Within`);
* of an estate, only if the close is given its marks (the shell gives them at a horizon reached with
  survivors, and at no other close): likewise of the year the estate's return deflates to (`EstateFits`);
* the year's price level is at most 2048 times today's.

The bound on the tax is taken: that the engine's tax of a year within the engine's bounds is so small is
not proved. `Ledger/RealYearExample.lean` works it, and all the rest but an estate's marks, for one
ordinary household's year.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.RealClose

open Merrillfront Merrillfront.Law Merrillfront.Law.Engine Merrillfront.Law.RustTaxes
open Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.AccountReturn
  Merrillfront.Simulator.Ledger.ForecastTax Merrillfront.Simulator.Ledger.ShellAssessor
  Merrillfront.Simulator.Ledger.HouseholdYear Merrillfront.Simulator.Ledger.RealPair

/-! ## 1. Figures small enough -/

/-- What an owner keeps is at most 2^50 cents each. -/
def KeptWithin (k : ℕ × ℕ × ℕ × ℕ) : Prop :=
  k.1 ≤ 2 ^ 50 ∧ k.2.1 ≤ 2 ^ 50 ∧ k.2.2.1 ≤ 2 ^ 50 ∧ k.2.2.2 ≤ 2 ^ 50

/-- **A year's tax is within 2^50 cents**, over eleven trillion dollars: each of its five figures `F`
(`HouseholdYear.figuresOf`) and each figure the two owners keep, `K` (`HouseholdYear.keptBy`), in real
cents. -/
def Within (F : ℤ × ℤ × ℤ × ℕ × ℕ) (K : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  (F.1.natAbs ≤ 2 ^ 50 ∧ F.2.1.natAbs ≤ 2 ^ 50 ∧ F.2.2.1.natAbs ≤ 2 ^ 50 ∧ F.2.2.2.1 ≤ 2 ^ 50 ∧
    F.2.2.2.2 ≤ 2 ^ 50) ∧ KeptWithin K[0]! ∧ KeptWithin K[1]!

instance (k : ℕ × ℕ × ℕ × ℕ) : Decidable (KeptWithin k) := by unfold KeptWithin; infer_instance
instance (F : ℤ × ℤ × ℤ × ℕ × ℕ) (K : List (ℕ × ℕ × ℕ × ℕ)) : Decidable (Within F K) := by
  unfold Within; infer_instance

theorem scaled_fits {c level : ℕ} (hc : c ≤ 2 ^ 51) (hl : level ≤ 2048 * rate) :
    ∃ q, Year.scaleU c level rate = some q ∧ q ≤ 2 ^ 62 + 1 := by
  have h1 : c * level ≤ 2 ^ 62 * rate := by
    calc c * level ≤ 2 ^ 51 * (2048 * rate) := Nat.mul_le_mul hc hl
      _ = 2 ^ 62 * rate := by ring
  have h2 : c * level / rate ≤ 2 ^ 62 := Nat.div_le_of_le_mul (by rw [Nat.mul_comm rate]; exact h1)
  have h3 := nearest_le_succ (c * level) rate
  have h4 : nearest (c * level) rate ≤ 2 ^ 62 + 1 := by omega
  refine ⟨nearest (c * level) rate, ?_, h4⟩
  unfold Year.scaleU ratioV
  rw [ite_eq_right_of_eq_false _ _ (by simp [rate]), ite_eq_left_of_eq_true _ _ (by simp only [top, eq_iff_iff, iff_true]; omega)]

/-- An amount of at most 2^51 real cents is nominal within `i64`. -/
theorem nominal_fits {x : ℤ} {level : ℕ} (hx : x.natAbs ≤ 2 ^ 51) (hl : level ≤ 2048 * rate) :
    CloseOk.Nominal level x := by
  obtain ⟨q, hq, hb⟩ := scaled_fits hx hl
  unfold CloseOk.Nominal Closes.nominalV Year.postBill Year.inflate Year.scaledI
  rw [hq]
  simp only [Option.isSome_map]
  rw [ite_eq_right_of_eq_false _ _ (by simp only [Ledger.hi, eq_iff_iff, iff_false, not_lt]; omega)]
  rfl

theorem carried_fits {c level : ℕ} (hc : c ≤ 2 ^ 50) (hl : level ≤ 2048 * rate) :
    ∃ v, carriedV c level = some v := by
  obtain ⟨q, hq, -⟩ := scaled_fits (c := c) (by omega) hl
  refine ⟨q, ?_⟩
  unfold carriedV unsignedV
  rw [ite_eq_left_of_eq_true _ _ (by simp only [top, eq_iff_iff, iff_true]; omega)]
  exact hq

theorem signed_fits {c : ℤ} (hc : c.natAbs ≤ 2 ^ 50) : signedV c = some c := by
  unfold signedV
  rw [ite_eq_left_of_eq_true _ _ (by simp only [eq_iff_iff, iff_true]; omega)]

theorem unsigned_fits {c : ℕ} (hc : c ≤ 2 ^ 50) : unsignedV c = some c := by
  unfold unsignedV
  rw [ite_eq_left_of_eq_true _ _ (by simp only [top, eq_iff_iff, iff_true]; omega)]

/-- A year's tax within the bound is the ledger's tax: its figures as they are. -/
theorem taxOf_within {F : ℤ × ℤ × ℤ × ℕ × ℕ} {K : List (ℕ × ℕ × ℕ × ℕ)} {level : ℕ} (w : Within F K)
    (hl : level ≤ 2048 * rate) :
    ∃ T, taxOf F K level = some T ∧ T.gains = F.2.2.1 ∧ T.due = (F.1, F.2.1) ∧
      T.base = (F.2.2.2.1, F.2.2.2.2) := by
  obtain ⟨⟨a, b, c, d, e⟩, ⟨k1, k2, k3, k4⟩, ⟨l1, l2, l3, l4⟩⟩ := w
  obtain ⟨v1, h1⟩ := carried_fits k1 hl
  obtain ⟨v2, h2⟩ := carried_fits k2 hl
  obtain ⟨v3, h3⟩ := carried_fits k3 hl
  obtain ⟨v4, h4⟩ := carried_fits k4 hl
  obtain ⟨w1, g1⟩ := carried_fits l1 hl
  obtain ⟨w2, g2⟩ := carried_fits l2 hl
  obtain ⟨w3, g3⟩ := carried_fits l3 hl
  obtain ⟨w4, g4⟩ := carried_fits l4 hl
  refine ⟨⟨F.2.2.1, (F.1, F.2.1), (F.2.2.2.1, F.2.2.2.2), (v1, w1), ((v2, v3, v4), (w2, w3, w4))⟩, ?_, rfl, rfl, rfl⟩
  unfold taxOf taxV
  simp only [signed_fits a, signed_fits b, signed_fits c, unsigned_fits d, unsigned_fits e, h1, h2, h3, h4, g1, g2,
    g3, g4]
  rfl

/-- A ledger's tax whose figures are a year's within the bound fits the close. -/
theorem fits_within {F : ℤ × ℤ × ℤ × ℕ × ℕ} {K : List (ℕ × ℕ × ℕ × ℕ)} {level : ℕ} {tax : books.ledger.Tax}
    (w : Within F K) (hl : level ≤ 2048 * rate) (ht : taxOf F K level = some (taxRead tax)) :
    CloseOk.Fits tax level := by
  obtain ⟨T, hT, eg, ed, eb⟩ := taxOf_within w hl
  rw [ht] at hT
  cases Option.some.inj hT
  obtain ⟨⟨a, b, c, d, e⟩, -, -⟩ := w
  simp only [taxRead, Prod.mk.injEq] at eg ed eb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro du dc h
    simp only [h, List.getElem!_cons_zero, List.getElem!_cons_succ] at ed
    rw [ed.1, ed.2]
    exact ⟨nominal_fits (by omega) hl, nominal_fits (by omega) hl⟩
  · intro du dc h
    simp only [h, List.getElem!_cons_zero, List.getElem!_cons_succ] at ed
    rw [ed.1, ed.2]
    refine nominal_fits ?_ hl
    unfold clampV Ledger.lo Ledger.hi
    omega
  · rw [eg]; exact nominal_fits (by omega) hl
  · intro bu bc h
    simp only [h, List.getElem!_cons_zero, List.getElem!_cons_succ] at eb
    rw [i64_of_u64 bu (by omega), i64_of_u64 bc (by omega), eb.1, eb.2]
    exact ⟨nominal_fits (by omega) hl, nominal_fits (by omega) hl⟩

/-! ## 2. The shell's assessor returns -/

/-- **A return's year fits the engine**: the input of the year `Y` it deflates to small, and the engine's
bounds of the Rust year `account_year` returns for it. -/
def EngineFits (L : ForecastLaw) (r : books.ledger.Return) (ca : books.taxes.canada.Rates) (Y : AccountYear) : Prop :=
  (Y.toInput (figures (L.us ⟨Y.year⟩))).Small ∧
    ∀ y, books.ledger.account_year r ca = .ok (.Ok y) → YearFits (Bridge.year y) ∧ RowsFit (Bridge.year y) ∧ canadaRatesOk (Bridge.year y).canada

section Real

variable {J P Sec Item : Type} {N : ℕ}

/-- **The shell's assessor returns a tax that fits the close**, of a household or an estate: when the
year's return deflates (`realYear`) to a year that fits the engine, its tax within the bound, under the
forecast's law with the shell's tables the run's. -/
theorem shell_fits (c : Run J P Sec N Item) (L : ForecastLaw) (lok : LawOk c L) (a : ShellArgs) (estate : Bool)
    (st : books.ledger.State) (gains : Array (Array I64 3#usize) 2#usize) (level fx : U64) {r : books.ledger.Return}
    (hr : books.ledger.year_return a.calendar st a.month estate gains level fx = .ok (.Ok r)) {Y : AccountYear}
    (hY : realYear r a.canada = some Y)
    (hus : a.us = L.us ⟨r.year.val⟩) (hca : a.canada = c.canada ⟨r.year.val⟩) (hfx : fx.val = c.fx ⟨r.year.val⟩)
    (fit : EngineFits L r a.canada Y) (w : Within (figuresOf L Y) (keptBy L Y)) (hl : level.val ≤ 2048 * rate) :
    shellAssessor.assess a estate st gains level fx ⦃ t => CloseOk.Fits t level.val ⦄ := by
  obtain ⟨two, hyr⟩ := realYear_two hY
  have hyr' : Y.year = r.year.val := hyr
  have hus' : a.us = L.us ⟨Y.year⟩ := by rw [hus, hyr']
  have hcan : Y.canada.at Y.fx Y.per =
      (canadaRates (Bridge.rates (c.canada ⟨Y.year⟩))).at (c.fx ⟨Y.year⟩) books.postings.RATE.val := by
    have e := hY
    rw [hyr', ← hca, ← hfx]
    simp only [realYear] at e
    revert e
    cases realOwner r 0 <;> cases realOwner r 1 <;> simp
    intro e
    obtain ⟨_, _, _, _, _, _, rfl⟩ := year_return_read hr
    rw [← e]
    rfl
  have hd : Y.filing ≠ [] → (Y.toInput (figures a.us)).Describes (Y.given (figures a.us) (jointOf Y))
      (L.ust (Y.toInput (figures a.us)).year (Y.toInput (figures a.us)).people)
      (L.ca (Y.toInput (figures a.us)).year (Y.toInput (figures a.us)).people) := fun hf =>
    Y.describes (figures a.us) two (fun h => hf ((Y.filing_nil two).mpr h)) (fun _ => rfl)
      (by rw [lok.us, hus']; rfl) (by rw [lok.ca, hcan]; rfl) (lok.us_shelters _ _) (lok.ca_shelters _ _)
      (fun p => by rw [lok.us_view]; rfl) (fun p => by rw [lok.ca_view]; rfl)
  obtain ⟨y, hy1, -, A, hA, hspec⟩ := year_tax_spec _ a.canada a.us (by rw [hus]; exact lok.us_ok _) hY fit.2 rfl
    (by rw [hus']; exact fit.1) hd
  rw [return_level hr] at hspec
  obtain ⟨res, hres, hgot⟩ := Journal.ok_of_spec hspec
  have hT : Year.Got taxRead res (taxOf (figuresOf L Y) (keptBy L Y) level.val) := by
    rw [figuresOf_eq, keptBy_eq, ← hus']
    exact hgot
  obtain ⟨T, hT1, -⟩ := taxOf_within w hl
  rw [hT1] at hT
  obtain ⟨tax, rfl, hread⟩ := got_some_ok hT
  have hres' : books.ledger.tax_of (Bridge.assessment A) level = .ok (.Ok tax) := hres
  have run : shellAssessor.assess a estate st gains level fx = .ok tax := by
    simp only [shellAssessor, shellAssess, hr, hy1, hA, hres', bind_ok]
  rw [run, WP.spec_ok]
  exact fits_within w hl (by rw [hT1, hread])

end Real

/-! ## 3. The household's year deflates in the ledger as it does on its records -/

section Close

variable {J P Sec W Status Item : Type} {N : ℕ} [DecidableEq J] [DecidableEq P] [DecidableEq Sec]

omit [DecidableEq J] in
/-- **The ledger's year deflates when the household's does**: `HouseholdYear.shell_year`'s converse, of a
state that stands for the household (`RealPair.Stands`): its sales are real when the household's are, so
`year_return` gives its figures, and they deflate. -/
theorem year_deflates (c : Run J P Sec N Item) (h : Household J P (Fin N) Sec W Status Item CarryN) (Y : TaxYear)
    (a : ShellArgs) (st : books.ledger.State) (fx : U64) {us : taxes.us.Figures}
    {canada : books.taxes.canada.Rates} (told : ShellTold a c.calendar Y us canada) (hfx : fx.val = c.fx Y)
    (sd : Stands c h Y st)
    (room : ∀ k, k < 2 → (Year.rowsOf st.tallies.rows k 0).length + (Year.rowsOf st.tallies.rows k 1).length ≤
      Usize.max) {Yh : AccountYear} (hY : householdYear c h Y = some Yh) :
    ∃ r Yl, books.ledger.year_return a.calendar st a.month false st.tallies.gains st.tallies.level fx = .ok (.Ok r) ∧
      realYear r a.canada = some Yl := by
  obtain ⟨died', hdied', dates⟩ := sd.died
  have sold : ∀ k : Fin 2, (ownerH c h Y k).isSome → ∀ t, t < 2 →
      (Year.realTerm (t = 1) (c.level Y) (c.fx Y) (Year.rowsOf st.tallies.rows k.val t)).isSome := by
    intro k ho t ht
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ho
    unfold ownerH at ho
    obtain ⟨s, hs, -⟩ := Option.bind_eq_some_iff.mp ho
    unfold salesH at hs
    obtain ⟨x, hx, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp hs
    have p := (sd.rows.2 k.val t k.isLt ht).symm
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · obtain ⟨x', hx', -⟩ := realTerm_perm false _ _ p hx
      simpa using Option.isSome_iff_exists.mpr ⟨x', hx'⟩
    · obtain ⟨y', hy', -⟩ := realTerm_perm true _ _ p hy
      simpa using Option.isSome_iff_exists.mpr ⟨y', hy'⟩
  have some_k : ∀ k : Fin 2, (ownerH c h Y k).isSome := by
    have e := hY
    unfold householdYear at e
    obtain ⟨o0, h0, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨o1, h1, -⟩ := Option.bind_eq_some_iff.mp e
    intro k
    fin_cases k
    · exact Option.isSome_iff_exists.mpr ⟨o0, h0⟩
    · exact Option.isSome_iff_exists.mpr ⟨o1, h1⟩
  obtain ⟨sales, hsales⟩ : ∃ sales, books.year.real_sales st.tallies.rows st.tallies.level fx = .ok (.Ok sales) := by
    obtain ⟨a0, e0⟩ := Option.isSome_iff_exists.mp (sold 0 (some_k 0) 0 (by decide))
    obtain ⟨a1, e1⟩ := Option.isSome_iff_exists.mp (sold 0 (some_k 0) 1 (by decide))
    obtain ⟨b0, f0⟩ := Option.isSome_iff_exists.mp (sold 1 (some_k 1) 0 (by decide))
    obtain ⟨b1, f1⟩ := Option.isSome_iff_exists.mp (sold 1 (some_k 1) 1 (by decide))
    simp at e0 e1 f0 f1
    obtain ⟨res, hres, hgot⟩ := Journal.ok_of_spec (Year.real_sales_spec st.tallies.rows st.tallies.level fx room)
    unfold Year.realSalesV at hgot
    rw [sd.level, hfx, e0, e1, f0, f1] at hgot
    obtain ⟨v, rfl, -⟩ := got_some_ok hgot
    exact ⟨v, hres⟩
  obtain ⟨r, hr⟩ := year_return_returns a.month false st.tallies.gains (hd := told.run ▸ hdied') hsales
  refine ⟨r, ?_⟩
  simp only [hr, true_and]
  obtain ⟨day, died, sales', -, hdied, -, rfl⟩ := year_return_read hr
  rw [told.run, hdied'] at hdied
  cases Result.ok_injective hdied
  have owner : ∀ k : Fin 2, (ownerH c h Y k).isSome →
      ∃ o, realOwner (returnOf day a.calendar.born died' sales' false st st.tallies.gains st.tallies.level fx) k.val =
        some o := by
    intro k ho
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ho
    unfold ownerH at ho
    obtain ⟨s, hs, ho⟩ := Option.bind_eq_some_iff.mp ho
    have born : a.calendar.born.val[k.val]'(by simpa using k.isLt) = c.born k := by
      simp only [told.run]; rfl
    have hb : banksOf h.carried k = (Tie.figureAt st.tallies.banks k 0, Tie.figureAt st.tallies.banks k 1,
        Tie.figureAt st.tallies.banks k 2) := by
      rw [← sd.carry]; fin_cases k <;> rfl
    have hw : owingOf h.carried k = (st.tallies.canada_owing.val[k.val]'(by simpa using k.isLt)).val := by
      rw [← sd.carry]; fin_cases k <;> simp [owingOf, carryRead, getElem!_pos]
    obtain ⟨tg, tc⟩ := sd.gains k.val k.isLt
    have pk : ∀ t, t < 2 → (Year.rowsOf st.tallies.rows k.val t).Perm (rowsH c h Y t k.val) := fun t ht =>
      sd.rows.2 k.val t k.isLt ht
    have g0 : Lots.colSum 0 (rowsH c h Y 0 k) = Year.cell st.tallies.gains k 0 := by
      rw [tg 0 (by decide), colSum_perm 0 (pk 0 (by decide))]
    have g1 : Lots.colSum 0 (rowsH c h Y 1 k) = Year.cell st.tallies.gains k 1 := by
      rw [tg 1 (by decide), colSum_perm 0 (pk 1 (by decide))]
    have g2 : Lots.colSum 1 (rowsH c h Y 0 k) + Lots.colSum 1 (rowsH c h Y 1 k) +
        TieBasket.residual h.register c.Rl.canada (c.Rl.who k) c.Rl.taxable Y.year = Year.cell st.tallies.gains k 2 := by
      rw [tc, colSum_perm 1 (pk 0 (by decide)), colSum_perm 1 (pk 1 (by decide))]
    rw [realOwner_shell, born, dates k]
    rw [← sd.figures.pay k 0, ← sd.figures.pay k 1, ← sd.payouts.payouts k 0, ← sd.payouts.payouts k 1,
      ← sd.figures.leave k 0, ← sd.figures.leave k 1, ← sd.figures.benefits k 0, ← sd.figures.benefits k 1,
      ← sd.figures.benefits k 2, ← sd.figures.benefits k 3, g0, g1, g2, hb, hw, ← sd.figures.withheld k 1,
      ← sd.level, ← hfx] at ho
    exact ⟨_, ownerN_sales ho _⟩
  unfold householdYear at hY
  cases e0 : ownerH c h Y 0 with
  | none => rw [e0] at hY; cases hY
  | some o0 =>
    cases e1 : ownerH c h Y 1 with
    | none => rw [e0, e1] at hY; cases hY
    | some o1 =>
      obtain ⟨p0, h0⟩ := owner 0 (by rw [e0]; rfl)
      obtain ⟨p1, h1⟩ := owner 1 (by rw [e1]; rfl)
      refine ⟨⟨day.year.val, [p0, p1], none, fx.val, books.postings.RATE.val, canadaRates (Bridge.rates a.canada)⟩, ?_⟩
      unfold realYear
      rw [show realOwner _ 0 = _ from h0, show realOwner _ 1 = _ from h1]
      rfl

/-- **What the close of an estate takes** (class (a)): on each owner's Canadian gain with their mark
(`CloseOk.Deemed`), the estate's return deflates to a year that fits the engine, its tax within the
bound. -/
def EstateFits (L : ForecastLaw) (a : ShellArgs) (st : books.ledger.State) (fx : U64)
    (mk : Array I64 2#usize) : Prop :=
  ∀ gains, CloseOk.Deemed st.tallies.gains mk gains →
    ∃ r Y, books.ledger.year_return a.calendar st a.month true gains st.tallies.level fx = .ok (.Ok r) ∧
      realYear r a.canada = some Y ∧ EngineFits L r a.canada Y ∧ Within (figuresOf L Y) (keptBy L Y)

omit [DecidableEq J] in
/-- **The real assessor's taxes fit the close** (`CloseOk.Assesses`): at a ghost whose state stands for the
household `h` in the year `Y` (`RealPair.Stands`), under what the shell tells its assessor
(`ShellTold`, class (b): the run's calendar, a month of the year and the year's tables), the forecast's law (`RealPair.LawOk`) and the year fitting the engine
(`RealPair.YearFit`); of class (a) besides, the household's year deflates and its tax is within 2^50 cents
(`Within`), the price level is at most 2048 times today's, and, only of a close given an estate's marks,
the estate's year fits likewise (`EstateFits`). -/
theorem real_assesses (c : Run J P Sec N Item) (L : ForecastLaw) (lok : LawOk c L)
    (h : Household J P (Fin N) Sec W Status Item CarryN) (Y : TaxYear) (a : ShellArgs)
    (g : Journal.Ghost J P Sec W N) (fx : U64) (marks : Option (Array I64 2#usize))
    (told : ShellTold a c.calendar Y (L.us Y) (c.canada Y))
    (hfx : fx.val = c.fx Y) (sd : Stands c h Y (CloseOk.stateOf g)) (fit : YearFit c L h Y)
    (within : ∃ Yh, householdYear c h Y = some Yh ∧ Within (figuresOf L Yh) (keptBy L Yh))
    (level : c.level Y ≤ 2048 * rate)
    (estate : ∀ mk, marks = some mk → EstateFits L a (CloseOk.stateOf g) fx mk) :
    CloseOk.Assesses shellAssessor g a fx marks := by
  obtain ⟨Yh, hYh, w⟩ := within
  have tables : ∀ {r : books.ledger.Return}, r.year.val = Y.year →
      a.us = L.us ⟨r.year.val⟩ ∧ a.canada = c.canada ⟨r.year.val⟩ := fun e => by
    rw [e]; exact ⟨told.us, told.canada⟩
  have room : ∀ k, k < 2 → (Year.rowsOf g.tallies.rows k 0).length + (Year.rowsOf g.tallies.rows k 1).length ≤
      Usize.max := fun k hk => by
    show (Year.rowsOf (CloseOk.stateOf g).tallies.rows k 0).length +
      (Year.rowsOf (CloseOk.stateOf g).tallies.rows k 1).length ≤ _
    rw [(sd.rows.2 k 0 hk (by decide)).length_eq, (sd.rows.2 k 1 hk (by decide)).length_eq]
    exact fit.1 k hk
  have hl : g.tallies.level.val ≤ 2048 * rate := by
    rw [show g.tallies.level.val = c.level Y from sd.level]; exact level
  constructor
  · obtain ⟨r, Yl, hr, hYl⟩ := year_deflates c h Y a _ fx told hfx sd room hYh
    obtain ⟨Yh', hYh', al⟩ := shell_year c h Y a _ _ fx told sd.died hr rfl hfx sd.level sd.figures sd.payouts
      sd.rows sd.gains sd.carry room hYl
    obtain ⟨hus, hca⟩ := tables (told.return_year hr)
    rw [hYh] at hYh'
    cases Option.some.inj hYh'
    have hyl : (⟨Yl.year⟩ : TaxYear) = Y := by
      rw [(realYear_two hYl).2]; exact congrArg TaxYear.mk (told.return_year hr)
    have ef := (fit.2 Yh hYh).2.2.2 Yl al
    have figs := alike_figures L al
    exact shell_fits c L lok a false _ _ _ fx hr hYl hus hca (by rw [told.return_year hr]; exact hfx) ⟨by rw [hyl]; exact ef.1, fun y hy =>
        ef.2 _ y (told.return_dates sd.died hr).1 (told.return_dates sd.died hr).2 (by rw [← told.canada]; exact hy) (year_reads hYl hy)⟩
      (by rw [← figs.1, ← figs.2]; exact w) hl
  · intro mk hmk gains dg
    obtain ⟨r, Ye, hr, hYe, ef, we⟩ := estate mk hmk gains dg
    obtain ⟨hus, hca⟩ := tables (told.return_year hr)
    exact WP.spec_mono (shell_fits c L lok a true _ gains _ fx hr hYe hus hca (by rw [told.return_year hr]; exact hfx) ef we hl) fun _ f => f.1

end Close

end Merrillfront.Simulator.Ledger.RealClose
