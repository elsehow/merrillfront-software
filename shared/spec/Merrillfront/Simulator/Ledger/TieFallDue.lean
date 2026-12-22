module

public import Merrillfront.Simulator.Ledger.DuesFall
public import Merrillfront.Simulator.Ledger.TieDues
public import Merrillfront.Law.US.Paying
public import Merrillfront.Law.Canada.Paying

/-!
# The ledger's month's dues against the law's

`DuesFall.fall_due_val` says what the ledger's `fall_due` demands of each country; this file ties it to
what the specification's month demands (`Laws.dues`).

* Section 1: **a country's instalments**: the ledger's paying of a country is the law's (`PaysAs`), for
  the encoded laws (`us_pays`, `canada_pays`); then what the law's instalments demand toward a year in a
  month (`Paying.owing`, read in the month) is what the ledger's do (`owing_in_month`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieFallDue

open Merrillfront Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.DuesFall

/-! ## 1. A country's instalments -/

/-- **A ledger instalment is the law's**: the same share of the base, on a day of the same month, in the
year or the next alike. -/
def Corresp (x : books.paying.Instalment) (d : Payday × Rate) : Prop :=
  x.share.val = d.2.millionths ∧ x.day.next = d.1.next ∧ x.day.month.val = d.1.month

/-- **The ledger's paying is the law's**: its instalments in turn, whether tax withheld counts, and the
balance's month, a month of the next year. -/
structure PaysAs (lp : books.paying.Paying) (p : Paying) : Prop where
  instalments : List.Forall₂ Corresp lp.instalments.val p.instalments
  counts : lp.counts_withheld = p.countsWithheld
  due_month : lp.due.month.val = p.due.month
  due_next : p.due.next = true

theorem us_pays : PaysAs (payingOf 0) Law.US.paying := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [payingOf, Law.US.paying, Array.make, Corresp, Law.US.pct]

theorem canada_pays : PaysAs (payingOf 1) Law.Canada.paying := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [payingOf, Law.Canada.paying, Array.make, Corresp, Law.Canada.pct]

theorem rate_of (r : Rate) (base : ℕ) : r.of base = r.millionths * base / 1000000 := by
  simp [Rate.of, Schedule.tax, Schedule.owed]

/-- A payday's date is in the month `M` exactly when it is of the year that `M` is in relative to the
tax year `Y` (`next`), and of `M`'s place in its year. -/
theorem on_toMonth (d : Payday) (Y : TaxYear) (M : Month) (nxt : Bool)
    (hM : M.year = Y.year + if nxt then 1 else 0) :
    (d.on Y).toMonth = M ↔ d.next = nxt ∧ d.month = TieDues.calendar M := by
  have hv := d.month_valid
  obtain ⟨idx⟩ := M
  simp only [Month.year] at hM
  simp only [Payday.on, Date.toMonth, TieDues.calendar, Month.mk.injEq]
  cases d.next <;> cases nxt <;> simp at hM ⊢ <;> omega

/-- **What the law's instalments demand toward the year `Y` in the month `M`** is what the ledger's do, of
the same base and credited alike, the instalments corresponding in turn. -/
theorem owing_in_month {J : Type} (j : J) (Y : TaxYear) (M : Month) (nxt : Bool)
    (hM : M.year = Y.year + if nxt then 1 else 0) (base cred : ℕ) :
    ∀ (lx : List books.paying.Instalment) (ps : List (Payday × Rate)), List.Forall₂ Corresp lx ps →
      ∀ b : ℕ, (((Paying.owing Y base (fun _ => cred) ps b).filterMap fun (day, amount) =>
          if day.toMonth = M then some (⟨j, Y, day, false, amount⟩ : TaxDue J) else none).map
            (·.amount.toNat)).sum = instOwed base nxt (TieDues.calendar M) cred lx b
  | [], [], _, b => by simp [Paying.owing, instOwed]
  | x :: lx, (d, r) :: ps, .cons hx hrest, b => by
    obtain ⟨hs, hn, hm⟩ := hx
    have ih := owing_in_month j Y M nxt hM base cred lx ps hrest (b + r.of base)
    have hon := on_toMonth d Y M nxt hM
    simp only [Paying.owing, List.filterMap_cons, instOwed]
    rw [hs, hn, hm, ← rate_of, ← ih]
    by_cases hc : d.next = nxt ∧ d.month = TieDues.calendar M
    · simp only [hon.mpr hc, ↓reduceIte, hc, and_self, List.map_cons, List.sum_cons, Int.toNat_natCast]
    · have : ¬ (d.on Y).toMonth = M := fun h => hc (hon.mp h)
      simp only [this, ↓reduceIte, hc, Nat.zero_add]

/-! ## 2. The law's dues of one country and one year -/

section Law

variable {J P W Status : Type} {Rates : J → Type} [DecidableEq J]

/-- **What country `j`'s instalments demand toward the year `Y` in the month `M`**, under its paying `p`, of
the base `base`, credited with `cred`: the law's `Paying.owing`, read in the month, as `Laws.instalments`
reads it. -/
def dueIn (M : Month) (j : J) (Y : TaxYear) (p : Paying) (base cred : ℕ) : List (TaxDue J) :=
  (Paying.owing Y base (fun _ => cred) p.instalments 0).filterMap fun (day, amount) =>
    if day.toMonth = M then some ⟨j, Y, day, false, amount⟩ else none

theorem instalments_eq [FinEnum J] (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (assessed : J → TaxYear → Option Assessment)
    (paid : List (TaxPaid J)) (withheld : List (Withheld J P)) (owed : List (TaxDue J)) :
    Laws.instalments M law before assessed paid withheld owed = (FinEnum.toList J).flatMap fun j =>
      let cred := fun (Y : TaxYear) (p : Paying) => TaxPaid.onAccount paid j Y + TaxDue.onAccount owed j Y +
        if p.countsWithheld then Withheld.toward withheld j Y else 0
      dueIn M j M.taxYear.before (before j).paying ((assessed j M.taxYear.before.before).elim 0 (·.base))
          (cred M.taxYear.before (before j).paying) ++
        dueIn M j M.taxYear (law j).paying ((assessed j M.taxYear.before).elim 0 (·.base))
          (cred M.taxYear (law j).paying) := rfl

omit [DecidableEq J] in
theorem dueIn_mem {M : Month} {j : J} {Y : TaxYear} {p : Paying} {base cred : ℕ} :
    ∀ d ∈ dueIn M j Y p base cred, d.jurisdiction = j ∧ d.year = Y ∧ d.balance = false ∧ 0 ≤ d.amount := by
  intro d hd
  simp only [dueIn, List.mem_filterMap] at hd
  obtain ⟨⟨day, amount⟩, -, h⟩ := hd
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, by positivity⟩
  · cases h

/-- On account of a country and a year, a list of dues all of one country and one year counts whole or
not at all. -/
theorem onAccount_one (ds : List (TaxDue J)) (j : J) (Y : TaxYear)
    (h : ∀ d ∈ ds, d.jurisdiction = j ∧ d.year = Y ∧ d.balance = false ∧ 0 ≤ d.amount) (j0 : J) (Y0 : TaxYear) :
    TaxDue.onAccount ds j0 Y0 = if j = j0 ∧ Y = Y0 then (ds.map (·.amount.toNat)).sum else 0 := by
  induction ds with
  | nil => simp [TaxDue.onAccount]
  | cons d rest ih =>
    have hd := h d List.mem_cons_self
    have ih := ih fun e he => h e (List.mem_cons_of_mem _ he)
    unfold TaxDue.onAccount at ih ⊢
    obtain ⟨h1, h2, h3, -⟩ := hd
    by_cases hc : j = j0 ∧ Y = Y0
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [and_self, ↓reduceIte] at ih ⊢
      simpa [List.filter_cons, h1, h2, h3] using ih
    · simp only [hc, ↓reduceIte] at ih ⊢
      have : ¬ (d.jurisdiction = j0 ∧ d.year = Y0 ∧ d.balance = false) := by
        rw [h1, h2]; exact fun ⟨a, b, _⟩ => hc ⟨a, b⟩
      simp only [List.filter_cons, decide_eq_true_eq, this, ↓reduceIte]
      exact ih

theorem onAccount_flatMap {α : Type} (l : List α) (f : α → List (TaxDue J)) (j : J) (Y : TaxYear) :
    TaxDue.onAccount (l.flatMap f) j Y = (l.map fun a => TaxDue.onAccount (f a) j Y).sum := by
  induction l with
  | nil => simp [TaxDue.onAccount]
  | cons a rest ih => simp [List.flatMap_cons, TaxDue.onAccount_append, ih]

theorem sum_toList_ite [FinEnum J] (j0 : J) (x : ℕ) :
    ((FinEnum.toList J).map fun j => if j = j0 then x else 0).sum = x := by
  rw [← List.sum_toFinset _ (FinEnum.nodup_toList (α := J))]
  rw [show (FinEnum.toList J).toFinset = Finset.univ from by ext; simp]
  simp

theorem year_ne {M : Month} (hY : 1 ≤ M.year) : M.taxYear.before ≠ M.taxYear := by
  intro h
  have := congrArg TaxYear.year h
  simp only [TaxYear.before, Month.taxYear] at this
  omega

/-- **What the law's instalments demand of country `j` on account of the year `Y` in the month `M`**:
what `dueIn` gives for it, toward the year before or this year, as `Y` is one or the other. -/
theorem onAccount_instalments [FinEnum J] (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (assessed : J → TaxYear → Option Assessment)
    (paid : List (TaxPaid J)) (withheld : List (Withheld J P)) (owed : List (TaxDue J)) (hY : 1 ≤ M.year)
    (j : J) (thisYear : Bool) :
    let Y := if thisYear then M.taxYear else M.taxYear.before
    let p := if thisYear then (law j).paying else (before j).paying
    TaxDue.onAccount (Laws.instalments M law before assessed paid withheld owed) j Y =
      ((dueIn M j Y p ((assessed j Y.before).elim 0 (·.base))
        (TaxPaid.onAccount paid j Y + TaxDue.onAccount owed j Y +
          if p.countsWithheld then Withheld.toward withheld j Y else 0)).map (·.amount.toNat)).sum := by
  intro Y p
  rw [instalments_eq, onAccount_flatMap]
  have hne := year_ne hY
  have key : ∀ j', TaxDue.onAccount (
      dueIn M j' M.taxYear.before (before j').paying ((assessed j' M.taxYear.before.before).elim 0 (·.base))
          (TaxPaid.onAccount paid j' M.taxYear.before + TaxDue.onAccount owed j' M.taxYear.before +
            if (before j').paying.countsWithheld then Withheld.toward withheld j' M.taxYear.before else 0) ++
        dueIn M j' M.taxYear (law j').paying ((assessed j' M.taxYear.before).elim 0 (·.base))
          (TaxPaid.onAccount paid j' M.taxYear + TaxDue.onAccount owed j' M.taxYear +
            if (law j').paying.countsWithheld then Withheld.toward withheld j' M.taxYear else 0)) j Y =
      if j' = j then ((dueIn M j Y p ((assessed j Y.before).elim 0 (·.base))
        (TaxPaid.onAccount paid j Y + TaxDue.onAccount owed j Y +
          if p.countsWithheld then Withheld.toward withheld j Y else 0)).map (·.amount.toNat)).sum else 0 := by
    intro j'
    rw [TaxDue.onAccount_append, onAccount_one _ _ _ dueIn_mem, onAccount_one _ _ _ dueIn_mem]
    by_cases hj : j' = j
    · subst hj
      cases thisYear
      · have hne' : ¬ M.taxYear = M.taxYear.before := fun h => hne h.symm
        simp only [Y, p, Bool.false_eq_true, ↓reduceIte, and_self, true_and, hne', Nat.add_zero]
      · simp only [Y, p]; simp [hne]
    · simp [hj]
  simp only [key]
  exact sum_toList_ite j _

end Law

end Merrillfront.Simulator.Ledger.TieFallDue
