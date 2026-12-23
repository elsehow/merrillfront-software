module

public import Merrillfront.Simulator.Ledger.SettleUp
public import Merrillfront.Simulator.Ledger.TieFallDue

/-!
# The end of a run, of the ledger against the specification's `ending`

At the end of a run the ledger closes the year so far and puts in the bill what of the closed years' tax
has not fallen due (`ledger::settle_up`, `SettleUp.leftOverV`); the specification's `ending` assesses
each year not yet assessed and counts every balance not yet demanded (`Ending.balances`). Here the two are
the same:
* Section 1: what the ending's balances add up to, year by year (`ending_sum`).
* Section 2: **what the ledger leaves to fall due is the ending's balances** (`left_over_ending`), from a
  tax owing that stands for the household's tax at the end of the last month (`TieDues.DuesAt`) and the
  year's close.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieLast

open Merrillfront Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.SettleUp

variable {J P Sec W Status Item Carry Election : Type} {Rates : J → Type} [DecidableEq J] [DecidableEq P]
  [DecidableEq Sec] {N : ℕ}

/-! ## 1. The ending's balances, year by year -/

/-- Country `j`'s balance of the year `Y`, assessed `a`: its tax less its refund and what was paid on
account of it, as `ending` reckons it. -/
def bal (h : Household J P (Fin N) Sec W Status Item Carry) (j : J) (Y : TaxYear) (a : Assessment) : ℤ :=
  (a.due : ℤ) - a.refund - paidOnAccount h.demanded h.withheld j Y

/-- No country has assessed the year `Y`. -/
def Unassessed [FinEnum J] (h : Household J P (Fin N) Sec W Status Item Carry) (Y : TaxYear) : Bool :=
  (FinEnum.toList J).all fun j => (h.assessed j Y).isNone

/-- **What the ending's balances add up to**: for the year before and the year, if not yet assessed, the
balance of each country's assessment at the end; and for the year before, if assessed, each country's
balance whose due day has not yet come. -/
theorem ending_sum [FinEnum J] [FinEnum P] (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (plans : Plans J W) (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (h : Household J P (Fin N) Sec W Status Item Carry)
    (price : Sec → ℕ) (el : Election) :
    ((ending assess plans M law before h price el).balances.map (·.amount)).sum =
      (if Unassessed h M.taxYear.before then
        ((FinEnum.toList J).map fun j => bal h j M.taxYear.before ((assess _ before h el).tax j)).sum else 0) +
      (if Unassessed h M.taxYear then
        ((FinEnum.toList J).map fun j => bal h j M.taxYear
          ((assess _ law (h.atEnd assess M before el) el).tax j)).sum else 0) +
      ((FinEnum.toList J).map fun j => ((h.assessed j M.taxYear.before).elim 0 fun a =>
        if (M + 1).first.days ≤ ((before j).paying.due.on M.taxYear.before).days then
          bal h j M.taxYear.before a else 0)).sum := by
  unfold ending
  simp only [List.map_append, List.sum_append, TieFallDue.sum_flatMap, TieFallDue.sum_filterMap]
  congr 1
  · unfold Unassessed
    split <;> split <;> simp [bal, Function.comp_def]
  · congr 1
    refine List.map_congr_left fun j _ => ?_
    cases h.assessed j M.taxYear.before with
    | none => rfl
    | some a => by_cases c : (M + 1).first.days ≤ ((before j).paying.due.on M.taxYear.before).days <;> simp [c, bal]

/-! ## 2. What the ledger leaves to fall due, against the ending -/

omit [DecidableEq J] in
theorem unassessed_iff [FinEnum J] (country : Fin 2 → J) (bij : Function.Bijective country)
    (h : Household J P (Fin N) Sec W Status Item Carry) (Y : TaxYear) :
    Unassessed h Y = true ↔ ∀ k, h.assessed (country k) Y = none := by
  unfold Unassessed
  simp only [List.all_eq_true, FinEnum.mem_toList, true_implies, Option.isNone_iff_eq_none]
  constructor
  · intro H k; exact H _
  · intro H j; obtain ⟨k, rfl⟩ := bij.2 j; exact H k

theorem none_of_assessed {country : Fin 2 → J} {h : Household J P (Fin N) Sec W Status Item Carry} {Y : TaxYear}
    {d : books.ledger.Dues} (dd : TieDues.DuesOf country h Y d) (ha : d.assessed = false) (k : Fin 2) :
    h.assessed (country k) Y = none := by
  have := dd.assessed k
  rw [ha] at this
  exact Option.not_isSome_iff_eq_none.mp (by rw [← this]; simp)

theorem some_of_assessed {country : Fin 2 → J} {h : Household J P (Fin N) Sec W Status Item Carry} {Y : TaxYear}
    {d : books.ledger.Dues} (dd : TieDues.DuesOf country h Y d) (ha : d.assessed = true) (k : Fin 2) :
    ∃ a, h.assessed (country k) Y = some a := by
  have := dd.assessed k
  rw [ha] at this
  exact Option.isSome_iff_exists.mp this.symm

/-- **The household the ending assesses its last year on, by the month** (`Household.atEnd`), from a tax
owing that stands for `h`'s tax at the end of the last month `M` (`TieDues.DuesAt`): in January, the year
before not yet assessed, `h` carrying what that year's assessment carries out of it; in any later month, the
year before assessed, `h` itself. -/
theorem atEnd_of_dues [FinEnum J] (country : Fin 2 → J) (bij : Function.Bijective country)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (M : Month)
    (before : Laws J P W Status Rates M.taxYear.before) (h : Household J P (Fin N) Sec W Status Item Carry)
    (el : Election) (ow : books.ledger.Owing) (d : TieDues.DuesAt country (TieDues.calendar M + 1) M.taxYear h ow) :
    (TieDues.calendar M = 1 → h.atEnd assess M before el = { h with carried := (assess _ before h el).carried }) ∧
      (TieDues.calendar M ≠ 1 → h.atEnd assess M before el = h) := by
  have t : TieDues.turned (TieDues.calendar M + 1) ow = ow := by
    unfold TieDues.turned
    have : TieDues.calendar M + 1 ≠ 1 := by unfold TieDues.calendar; omega
    simp only [this, ↓reduceIte]
  have hc1 : 1 ≤ TieDues.calendar M := by unfold TieDues.calendar; omega
  have dB := d.before
  rw [t] at dB
  refine ⟨fun c1 => ?_, fun c1 => ?_⟩
  · have ha := d.assessable (by omega)
    rw [t] at ha
    have u := (unassessed_iff country bij h M.taxYear.before).mpr (none_of_assessed dB ha)
    unfold Unassessed at u
    unfold Household.atEnd
    rw [u]
    rfl
  · have ha := d.assessed_late (by omega)
    rw [t] at ha
    obtain ⟨a, hk⟩ := some_of_assessed dB ha 0
    unfold Household.atEnd
    split
    · next hall =>
      simp only [List.all_eq_true, FinEnum.mem_toList, true_implies, Option.isNone_iff_eq_none] at hall
      rw [hall (country 0)] at hk
      cases hk
    · rfl

/-- **What the ledger leaves to fall due at the end of a run is the ending's balances.** From a tax owing
`ow` that stands for the household `h`'s tax at the end of the last month `M` (`TieDues.DuesAt`), each
country's paying of the year before the encoded law's (`pays`: its balance in April), and this year's close
`cl` made from the assessor's tax `tax` at the year's level (`hfrom`), withholding toward each country what
the household withheld toward it (`hw`): what of the year before and of this year has not fallen due,
`ow` with the close recorded (`SettleUp.leftOverV`), is what the ending's balances add up to. Taken: the
year's law is today's indexed (`indexed`), and so, if it is not yet assessed, the year before's
(`indexed_before`), each balance fitting `i64` (`fits`, `fits_before`). -/
theorem left_over_ending [FinEnum J] [FinEnum P] (country : Fin 2 → J) (bij : Function.Bijective country)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (plans : Plans J W) (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (h : Household J P (Fin N) Sec W Status Item Carry)
    (price : Sec → ℕ) (el : Election) (hY : 1 ≤ M.year) (ow : books.ledger.Owing)
    (d : TieDues.DuesAt country (TieDues.calendar M + 1) M.taxYear h ow)
    (pays : ∀ k : Fin 2, TieFallDue.PaysAs (DuesFall.payingOf k.val) (before (country k)).paying)
    (cl : books.ledger.Closing) (tax : books.ledger.Tax) (level : ℕ) (hfrom : IndexedLaw.ClosedFrom cl tax level)
    (hw : ∀ k : Fin 2, (cl.withheld.val[k.val]!).val = Withheld.toward h.withheld (country k) M.taxYear)
    (indexed : IndexedLaw.TodaysLawIndexed country (assess M.taxYear law (h.atEnd assess M before el) el).tax tax level)
    (fits : ∀ k : Fin 2,
      -2 ^ 63 ≤ (((assess M.taxYear law (h.atEnd assess M before el) el).tax (country k)).due : ℤ) -
        ((assess M.taxYear law (h.atEnd assess M before el) el).tax (country k)).refund - Withheld.toward h.withheld (country k) M.taxYear ∧
      (((assess M.taxYear law (h.atEnd assess M before el) el).tax (country k)).due : ℤ) -
        ((assess M.taxYear law (h.atEnd assess M before el) el).tax (country k)).refund - Withheld.toward h.withheld (country k) M.taxYear <
        2 ^ 63)
    (indexed_before : ow.before.assessed = false → ∀ cl0, ow.before.closed = some cl0 →
      ∃ tax0 level0, IndexedLaw.ClosedFrom cl0 tax0 level0 ∧
        IndexedLaw.TodaysLawIndexed country (assess M.taxYear.before before h el).tax tax0 level0)
    (fits_before : ow.before.assessed = false → ∀ k : Fin 2,
      -2 ^ 63 ≤ (((assess M.taxYear.before before h el).tax (country k)).due : ℤ) -
        ((assess M.taxYear.before before h el).tax (country k)).refund -
        Withheld.toward h.withheld (country k) M.taxYear.before ∧
      (((assess M.taxYear.before before h el).tax (country k)).due : ℤ) -
        ((assess M.taxYear.before before h el).tax (country k)).refund -
        Withheld.toward h.withheld (country k) M.taxYear.before < 2 ^ 63) :
    leftOverV ow.before + leftOverV { ow.this with closed := some cl } =
      ((ending assess plans M law before h price el).balances.map (·.amount)).sum := by
  have t : TieDues.turned (TieDues.calendar M + 1) ow = ow := by
    unfold TieDues.turned
    have : TieDues.calendar M + 1 ≠ 1 := by unfold TieDues.calendar; omega
    simp only [this, ↓reduceIte]
  have dB := d.before
  have dT := d.this
  have dS := d.settled
  have dU := d.unsettled
  have dW := d.closed_withheld
  have dL := d.closed_left
  have dO := d.this_open
  have dC := d.closed_before
  rw [t] at dB dT dS dU dW dL dO dC
  have uT : Unassessed h M.taxYear = true :=
    (unassessed_iff country bij h M.taxYear).mpr (none_of_assessed dT dO)
  rw [ending_sum, uT]
  simp only [↓reduceIte, TieFallDue.sum_countries country bij]
  -- This year: each country's balance of the year's close.
  have hT : ∀ k : Fin 2, termV { ow.this with closed := some cl } cl k.val =
      bal h (country k) M.taxYear ((assess M.taxYear law (h.atEnd assess M before el) el).tax (country k)) := by
    intro k
    unfold termV
    simp only [dU k, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨-, hl⟩ := indexed.closed hfrom k
    rw [hw k] at hl
    rw [hl (fits k).1 (fits k).2, dT.demanded k]
    unfold bal paidOnAccount
    push_cast
    ring
  have lT : leftOverV { ow.this with closed := some cl } =
      bal h (country 0) M.taxYear ((assess M.taxYear law (h.atEnd assess M before el) el).tax (country 0)) +
        bal h (country 1) M.taxYear ((assess M.taxYear law (h.atEnd assess M before el) el).tax (country 1)) := by
    unfold leftOverV
    exact congrArg₂ (· + ·) (hT 0) (hT 1)
  rw [lT]
  -- The year before.
  have due4 : ∀ k : Fin 2, ((before (country k)).paying.due.on M.taxYear.before).days < (M + 1).first.days ↔
      4 ≤ TieDues.calendar M := by
    intro k
    rw [(TieFallDue.due_day _ (pays k).due_next M hY).1, ← (pays k).due_month, TieFallDue.payingOf_due]
  rcases hcl : ow.before.closed with _ | cl0
  · rw [hcl] at dC; simp at dC
  · have lB : leftOverV ow.before = termV ow.before cl0 0 + termV ow.before cl0 1 := by
      unfold leftOverV; rw [hcl]
    rw [lB]
    cases ha : ow.before.assessed
    · have uB : Unassessed h M.taxYear.before = true :=
        (unassessed_iff country bij h M.taxYear.before).mpr (none_of_assessed dB ha)
      obtain ⟨tax0, level0, hf0, hi⟩ := indexed_before ha cl0 hcl
      have hB : ∀ k : Fin 2, termV ow.before cl0 k.val =
          bal h (country k) M.taxYear.before ((assess M.taxYear.before before h el).tax (country k)) := by
        intro k
        have hs : ow.before.settled.val[k.val]! = false := by
          cases e : ow.before.settled.val[k.val]!
          · rfl
          · have := ((dS k).mp e).1; rw [ha] at this; cases this
        unfold termV
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨-, hl⟩ := hi.closed hf0 k
        rw [dW k cl0 hcl] at hl
        rw [hl (fits_before ha k).1 (fits_before ha k).2, dB.demanded k]
        unfold bal paidOnAccount
        push_cast
        ring
      rw [uB, none_of_assessed dB ha 0, none_of_assessed dB ha 1]
      have e : termV ow.before cl0 0 + termV ow.before cl0 1 = _ := congrArg₂ (· + ·) (hB 0) (hB 1)
      simp only [↓reduceIte, Option.elim]
      rw [e]
      ring
    · have uB : Unassessed h M.taxYear.before = false := by
        cases e : Unassessed h M.taxYear.before
        · rfl
        · obtain ⟨a, ha0⟩ := some_of_assessed dB ha 0
          rw [(unassessed_iff country bij h M.taxYear.before).mp e 0] at ha0
          cases ha0
      have hB : ∀ k : Fin 2, termV ow.before cl0 k.val = (h.assessed (country k) M.taxYear.before).elim 0
          fun a => if (M + 1).first.days ≤ ((before (country k)).paying.due.on M.taxYear.before).days then
            bal h (country k) M.taxYear.before a else 0 := by
        intro k
        obtain ⟨a, hak⟩ := some_of_assessed dB ha k
        rw [hak]
        simp only [Option.elim]
        unfold termV
        by_cases c4 : 4 ≤ TieDues.calendar M
        · have hs : ow.before.settled.val[k.val]! = true := (dS k).mpr ⟨ha, by omega⟩
          have nl : ¬ (M + 1).first.days ≤ ((before (country k)).paying.due.on M.taxYear.before).days := by
            have := (due4 k).mpr c4; omega
          simp only [hs, nl, ↓reduceIte]
        · have hs : ow.before.settled.val[k.val]! = false := by
            cases e : ow.before.settled.val[k.val]!
            · rfl
            · have := ((dS k).mp e).2; omega
          have yl : (M + 1).first.days ≤ ((before (country k)).paying.due.on M.taxYear.before).days := by
            have := mt (due4 k).mp c4; omega
          simp only [hs, yl, Bool.false_eq_true, ↓reduceIte]
          rw [dL k cl0 hcl a hak, dB.demanded k]
          unfold bal paidOnAccount
          push_cast
          ring
      rw [uB]
      have e : termV ow.before cl0 0 + termV ow.before cl0 1 = _ := congrArg₂ (· + ·) (hB 0) (hB 1)
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [e]
      ring

end Merrillfront.Simulator.Ledger.TieLast
