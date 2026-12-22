module

public import Merrillfront.Simulator.Ledger.DuesFall
public import Merrillfront.Simulator.Ledger.TieDues
public import Merrillfront.Law.US.Paying
public import Merrillfront.Law.Canada.Paying
public import Merrillfront.Core.Time.Calendar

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

/-- **The law's instalments of country `j` toward a year in the month are the ledger's**: with its paying
the law's (`PaysAs`), of the base and the credit the law reads, what `instOwed` makes of the ledger's
instalments, those of the next year's months for the year before. -/
theorem inst_tie [FinEnum J] (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (assessed : J → TaxYear → Option Assessment)
    (paid : List (TaxPaid J)) (withheld : List (Withheld J P)) (owed : List (TaxDue J)) (hY : 1 ≤ M.year)
    (j : J) (thisYear : Bool) (k : ℕ)
    (hp : PaysAs (payingOf k) (if thisYear then (law j).paying else (before j).paying)) (base cred : ℕ)
    (hbase : base = (assessed j (if thisYear then M.taxYear else M.taxYear.before).before).elim 0 (·.base))
    (hcred : cred = TaxPaid.onAccount paid j (if thisYear then M.taxYear else M.taxYear.before) +
      TaxDue.onAccount owed j (if thisYear then M.taxYear else M.taxYear.before) +
      if (payingOf k).counts_withheld then
        Withheld.toward withheld j (if thisYear then M.taxYear else M.taxYear.before) else 0) :
    TaxDue.onAccount (Laws.instalments M law before assessed paid withheld owed) j
        (if thisYear then M.taxYear else M.taxYear.before) =
      instOwed base (!thisYear) (TieDues.calendar M) cred (payingOf k).instalments.val 0 := by
  rw [onAccount_instalments M law before assessed paid withheld owed hY j thisYear]
  rw [← hp.counts, ← hbase, ← hcred]
  apply owing_in_month j _ M (!thisYear) _ base cred _ _ hp.instalments 0
  cases thisYear
  · simp [Month.taxYear, TaxYear.before]; omega
  · simp [Month.taxYear]

/-- **A balance's due day, a day of the next year's month `m`, against the month `M` of that year**: it is
before the next month begins exactly when `M` is `m` or later, and before `M` begins exactly when `M` is
later. -/
theorem due_day (d : Payday) (hn : d.next = true) (M : Month) (hY : 1 ≤ M.year) :
    (d.on M.taxYear.before).days < (M + 1).first.days ↔ d.month ≤ TieDues.calendar M ∧
      ((d.on M.taxYear.before).days < M.first.days ↔ d.month < TieDues.calendar M) := by
  have hv := d.month_valid
  have hdv := d.day_valid
  obtain ⟨idx⟩ := M
  simp only [Month.year] at hY
  simp only [Payday.on, hn, ↓reduceIte, Month.taxYear, TaxYear.before, Month.year, Month.first,
    TieDues.calendar, Date.days_lt_iff]
  have e : ((⟨idx⟩ : Month) + 1).index = idx + 1 := rfl
  simp only [e]
  constructor <;> omega

theorem instOwed_none (base : ℕ) (nxt : Bool) (c cred : ℕ) :
    ∀ (lx : List books.paying.Instalment) (b : ℕ), (∀ x ∈ lx, ¬ (x.day.next = nxt ∧ x.day.month.val = c)) →
      instOwed base nxt c cred lx b = 0
  | [], _, _ => rfl
  | x :: rest, b, h => by
    have hx := h x List.mem_cons_self
    simp only [instOwed, hx, ↓reduceIte, Nat.zero_add]
    exact instOwed_none base nxt c cred rest _ fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- The ledger's instalments of the next year are January's, and none is in February or in April of the
next year. -/
theorem payingOf_days (k : ℕ) : ∀ x ∈ (payingOf k).instalments.val,
    (x.day.next = true → x.day.month.val = 1) ∧ x.day.month.val ≠ 2 := by
  unfold payingOf; split <;> simp [Array.make]

omit [DecidableEq J] in
theorem sum_filterMap {α : Type} (l : List α) (f : α → Option (TaxDue J)) :
    ((l.filterMap f).map (·.amount)).sum = (l.map fun a => (f a).elim 0 (·.amount)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases f a <;> simp [ih]

omit [DecidableEq J] in
theorem sum_flatMap {α : Type} (l : List α) (f : α → List (TaxDue J)) :
    ((l.flatMap f).map (·.amount)).sum = (l.map fun a => ((f a).map (·.amount)).sum).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, ih]

omit [DecidableEq J] in
theorem sum_dueIn (M : Month) (j : J) (Y : TaxYear) (p : Paying) (base cred : ℕ) :
    ((dueIn M j Y p base cred).map (·.amount)).sum = (((dueIn M j Y p base cred).map (·.amount.toNat)).sum : ℤ) := by
  have h := @dueIn_mem J M j Y p base cred
  generalize dueIn M j Y p base cred = ds at h
  induction ds with
  | nil => simp
  | cons d rest ih =>
    have hd := (h d List.mem_cons_self).2.2.2
    simp only [List.map_cons, List.sum_cons, Int.toNat_of_nonneg hd]
    rw [ih fun e he => h e (List.mem_cons_of_mem _ he)]

/-- With `country` a bijection, a sum over every country is the US's and Canada's. -/
theorem sum_countries [FinEnum J] (country : Fin 2 → J) (bij : Function.Bijective country) (g : J → ℤ) :
    ((FinEnum.toList J).map g).sum = g (country 0) + g (country 1) := by
  rw [← List.sum_toFinset _ (FinEnum.nodup_toList (α := J))]
  rw [show (FinEnum.toList J).toFinset = Finset.univ from by ext; simp]
  rw [← Fintype.sum_bijective country bij (fun k => g (country k)) g (fun _ => rfl)]
  simp [Fin.sum_univ_two]

/-- **Country `j`'s balance of the year before in the month `M`**, if one falls due, as `Laws.balances`
reckons it. -/
def balOpt (M : Month) (before : Laws J P W Status Rates M.taxYear.before)
    (was now : J → TaxYear → Option Assessment) (paid : List (TaxPaid J)) (withheld : List (Withheld J P))
    (owed : List (TaxDue J)) (j : J) : Option (TaxDue J) :=
  (now j M.taxYear.before).bind fun a =>
    if ((before j).paying.due.on M.taxYear.before).days < (M + 1).first.days ∧
        ¬ ((was j M.taxYear.before).isSome ∧ ((before j).paying.due.on M.taxYear.before).days < M.first.days) then
      some ⟨j, M.taxYear.before, if M.first.days ≤ ((before j).paying.due.on M.taxYear.before).days then
          (before j).paying.due.on M.taxYear.before else M.first, true,
        (a.due : ℤ) - a.refund - paidOnAccount paid withheld j M.taxYear.before -
          TaxDue.onAccount owed j M.taxYear.before⟩
    else none

theorem balances_eq [FinEnum J] (M : Month) (before : Laws J P W Status Rates M.taxYear.before)
    (was now : J → TaxYear → Option Assessment) (paid : List (TaxPaid J)) (withheld : List (Withheld J P))
    (owed : List (TaxDue J)) :
    Laws.balances M before was now paid withheld owed =
      (FinEnum.toList J).filterMap (balOpt M before was now paid withheld owed) := rfl

theorem onAccount_instalments_list [FinEnum J] (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (assessed : J → TaxYear → Option Assessment)
    (paid : List (TaxPaid J)) (withheld : List (Withheld J P)) (owed : List (TaxDue J)) (hY : 1 ≤ M.year) :
    ((Laws.instalments M law before assessed paid withheld owed).map (·.amount)).sum =
      ((FinEnum.toList J).map fun j =>
        (TaxDue.onAccount (Laws.instalments M law before assessed paid withheld owed) j M.taxYear.before : ℤ) +
          TaxDue.onAccount (Laws.instalments M law before assessed paid withheld owed) j M.taxYear).sum := by
  conv_lhs => rw [instalments_eq, sum_flatMap]
  congr 1
  apply List.map_congr_left
  intro j _
  have h1 := onAccount_instalments M law before assessed paid withheld owed hY j false
  have h2 := onAccount_instalments M law before assessed paid withheld owed hY j true
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
  rw [h1, h2, List.map_append, List.sum_append, sum_dueIn, sum_dueIn]
  push_cast
  simp only [List.map_map, Function.comp_def]

/-- **The month's dues add up, country by country**: each country's instalments on account of the year
before and of this year, and its balance. -/
theorem dues_sum [FinEnum J] (country : Fin 2 → J) (bij : Function.Bijective country) (M : Month)
    (law : Laws J P W Status Rates M.taxYear) (before : Laws J P W Status Rates M.taxYear.before)
    (was now : J → TaxYear → Option Assessment) (paid : List (TaxPaid J)) (withheld : List (Withheld J P))
    (owed : List (TaxDue J)) (hY : 1 ≤ M.year) :
    let insts := Laws.instalments M law before now paid withheld owed
    let g := fun j => (TaxDue.onAccount insts j M.taxYear.before : ℤ) + TaxDue.onAccount insts j M.taxYear +
      (balOpt M before was now paid withheld (owed ++ insts) j).elim 0 (·.amount)
    ((Laws.dues M law before was now paid withheld owed).map (·.amount)).sum = g (country 0) + g (country 1) := by
  intro insts g
  have hI : (insts.map (·.amount)).sum = ((FinEnum.toList J).map fun j =>
      (TaxDue.onAccount insts j M.taxYear.before : ℤ) + TaxDue.onAccount insts j M.taxYear).sum := by
    have e : insts = Laws.instalments M law before now paid withheld owed := rfl
    rw [e, onAccount_instalments_list M law before now paid withheld owed hY]
  have hB : ((Laws.balances M before was now paid withheld (owed ++ insts)).map (·.amount)).sum =
      ((FinEnum.toList J).map fun j =>
        (balOpt M before was now paid withheld (owed ++ insts) j).elim 0 (·.amount)).sum := by
    rw [balances_eq, sum_filterMap]
  show ((insts ++ Laws.balances M before was now paid withheld (owed ++ insts)).map (·.amount)).sum = _
  rw [List.map_append, List.sum_append, hI, hB, sum_countries country bij, sum_countries country bij]
  simp only [g]
  ring

end Law

end Merrillfront.Simulator.Ledger.TieFallDue
