module

public import Merrillfront.Simulator.Ledger.TieRows

/-!
# The carry into the open year, of the ledger against the specification

What each owner carries into a year, the carried losses and the Canadian tax owing, the ledger keeps in
its tallies (`tallies.banks`, `tallies.canada_owing`; `TieMonth.Carried`): the opening writes them and
the year's close does, from the assessor's tax (`IndexedLaw.close_records`), and no other phase of the
month does (`trade_carried`, `TieRows.settle_rows`, `TieRows.pass_at_death_rows`).

The specification's household carries `Household.carried`, which only February's assessment of the year
before sets (`step_tax`). So from December's close to February's assessment the two lag: the ledger
holds what the year just closed carries out, the household still what that year carried in. Both mean
**the carry into the open year** (`carryInto`): in January and February what the year before's
assessment carries out of it, under any law of the year and any elections, as February does not yet
know its elections; in any later month the household's carry. `CarryCorr` says that is the ledger's
carry, read as the specification's (`carry`). December's close makes it (`CarryCorr.close`, from
`TieAny.Agrees`), and every other month keeps it (`CarryCorr.next`): January because it
leaves the year before's assessment as it was, February because it assesses the year before, and the
months after because they assess nothing.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieCarry

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.TieMonth

variable {J P Sec W Status Item Carry Election : Type} {Rates : J → Type} {N : ℕ} {L S : Type}
  {Level Spending Market Paid Receipt E A : Type}

/-! ## 1. The ledger -/

/-- The ledger's carry in its tallies. -/
abbrev carriedOf (t : books.ledger.Tallies) : Carried := (t.banks, t.canada_owing)

section Ledger

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}

/-- **The book's `trade` keeps the carry and the price level**: with no order, or one that only
withdraws, it keeps the tallies; with one that trades the lots keep only their gains and rows
(`Spec.kept_other`). -/
theorem trade_carried (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Assessor A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s s3 : MState M S) (m : Usize) (lv target : Level)
    (sp : Spending)
    (traded : (modelBook I BI AI C).trade s m lv target sp = Result.ok (core.result.Result.Ok (), s3)) :
    (carriedOf s3.g.tallies, s3.g.tallies.level) = (carriedOf s.g.tallies, s.g.tallies.level) := by
  cases ho : C.order s m lv target sp with
  | none => rw [TieRows.trade_rows_none I BI AI C s s3 m lv target sp (Or.inl ho) traded]
  | some oa =>
    cases hord : oa.order with
    | none => rw [TieRows.trade_rows_none I BI AI C s s3 m lv target sp (Or.inr ⟨oa, ho, hord⟩) traded]
    | some ord =>
      rw [TieRows.trade_kept I BI AI C s s3 m lv target sp oa ord ho hord traded]
      obtain ⟨gains, rows, e⟩ := M.kept_other s3.lots s.g.tallies
      rw [e]

end Ledger

/-! ## 2. The carry into the open year -/

section Spec

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]

/-- **The carry into the open year** of the month `now`: in January and February, while the year
before is not yet assessed, what its assessment of `h` carries out of it under the law `law` and the
elections `el`; in any later month the household's carry, which February's assessment set. -/
def carryInto (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (now : Month)
    (law : Laws J P W Status Rates now.taxYear.before) (h : Household J P (Fin N) Sec W Status Item Carry)
    (el : Election) : Carry :=
  if TieDues.calendar now ≤ 2 then (assess now.taxYear.before law h el).carried else h.carried

/-- **The ledger's carry is the carry into the open year**: under any law of the year before and any
elections, the carry into the open year (`carryInto`) is the carried losses and the Canadian tax owing
of the tallies `t`, read as the specification's carry (`carry`). -/
def CarryCorr (carry : Carried → Carry) (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (now : Month) (h : Household J P (Fin N) Sec W Status Item Carry) (t : books.ledger.Tallies) : Prop :=
  ∀ (law : Laws J P W Status Rates now.taxYear.before) (el : Election),
    carryInto assess now law h el = carry (carriedOf t)

omit [DecidableEq J] [FinEnum J] [FinEnum P] in
/-- **December's close makes the carry into the next year**: the assessor's tax the close is made from
carries what the year's assessment of `h` carries out of it, under any law and elections, and the close
leaves that in the tallies `t`. In January the carry into the open year is that. -/
theorem CarryCorr.close (carry : Carried → Carry) (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (month : Month) (h : Household J P (Fin N) Sec W Status Item Carry) (t : books.ledger.Tallies)
    (c12 : TieDues.calendar month = 12) (tax : books.ledger.Tax)
    (hc : ∀ (law : Laws J P W Status Rates month.taxYear) (el : Election),
      (assess month.taxYear law h el).carried = carry (tax.banks, tax.owing))
    (ht : carriedOf t = (tax.banks, tax.owing)) :
    CarryCorr carry assess (month + 1) h t := by
  obtain ⟨ec, ey⟩ := TieDues.december_next c12
  unfold CarryCorr carryInto
  rw [ec, ey, TieDues.next_before]
  intro law el
  simp only [show (1 : ℕ) ≤ 2 by decide, ↓reduceIte]
  rw [ht]
  exact hc law el

/-- **Every month but December keeps the carry into the open year**, the ledger's tallies `t'` after
it carrying what `t` did before it, and the year before assessed in February only (`hassess`):
January leaves the year before's assessment as it was (`jan`), February assesses the year before and
the household takes its carry (`step_tax`), and a later month assesses nothing. -/
theorem CarryCorr.next (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (carry : Carried → Carry) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (hassess : Laws.assessing month before = decide (TieDues.calendar month = 2))
    (c12 : TieDues.calendar month ≠ 12)
    (jan : TieDues.calendar month = 1 → ∀ (law' : Laws J P W Status Rates month.taxYear.before) (el : Election),
      assess month.taxYear.before law' (Merrillfront.step plans identical assess month law before h a o).1 el =
        assess month.taxYear.before law' h el)
    (t t' : books.ledger.Tallies) (ht : carriedOf t' = carriedOf t) (cc : CarryCorr carry assess month h t) :
    CarryCorr carry assess (month + 1) (Merrillfront.step plans identical assess month law before h a o).1 t' := by
  have e := (Merrillfront.step_tax plans identical assess month law before h a o).2.2.2.2
  obtain ⟨ec, ey⟩ := TieDues.next_month c12
  have hc1 : 1 ≤ TieDues.calendar month := by unfold TieDues.calendar; omega
  unfold CarryCorr carryInto
  rw [ec, ey, ht]
  intro law' el
  by_cases c1 : TieDues.calendar month = 1
  · have := cc law' el
    unfold carryInto at this
    simp only [c1, show (1 : ℕ) ≤ 2 by decide, show (1 + 1 : ℕ) ≤ 2 by decide, ↓reduceIte] at this ⊢
    rw [jan c1 law' el]
    exact this
  · have c3 : ¬ TieDues.calendar month + 1 ≤ 2 := by omega
    simp only [c3, ↓reduceIte]
    rw [e, hassess]
    by_cases c2 : TieDues.calendar month = 2
    · have := cc before a.elections
      unfold carryInto at this
      simp only [c2, show (2 : ℕ) ≤ 2 by decide, decide_true, ↓reduceIte, Option.map_some, Option.getD_some]
        at this ⊢
      exact this
    · have := cc law' el
      unfold carryInto at this
      simp only [c2, show ¬ TieDues.calendar month ≤ 2 by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        Option.map_none, Option.getD_none] at this ⊢
      exact this

end Spec

end Merrillfront.Simulator.Ledger.TieCarry
