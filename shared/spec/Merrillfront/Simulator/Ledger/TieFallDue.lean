module

public import Merrillfront.Simulator.Ledger.BeginMonth
public import Merrillfront.Simulator.Ledger.TieDues
public import Merrillfront.Law.US.Paying
public import Merrillfront.Law.Canada.Paying
public import Merrillfront.Law.US
public import Merrillfront.Law.Canada
public import Merrillfront.Core.Time.Calendar

/-!
# The ledger's month's dues against the law's

`DuesFall.fall_due_val` says what the ledger's `fall_due` demands of each country; this file ties it to
what the specification's month demands (`Laws.dues`).

* Section 1: **a country's instalments**: the ledger's paying of a country is the law's (`PaysAs`), for
  the encoded laws (`us_pays`, `canada_pays`); then what the law's instalments demand toward a year in a
  month (`Paying.owing`, read in the month) is what the ledger's do (`owing_in_month`).
* Section 2: the law's dues of one country and one year, and how they add up (`dues_sum`).
* Section 3: **a country's dues in the month, ledger against law** (`country_tie`), and so the month's
  (`fall_due_dues`); as what `fall_due` returns (`fall_due_posted`).
* Section 4: **the tax owing after the month's dues** stands for the household's tax at the month's end
  (`TieDues.DuesAt`): in a month that is not February and assesses nothing (`DuesCorr.posted`), and
  February, which assesses the year before (`DuesCorr.assessing`), under the forecast's assumption about
  its law (`IndexedLaw.TodaysLawIndexed`); the specification's month among them (`step_posted`).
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
the same base, capped and credited alike, the instalments corresponding in turn. -/
theorem owing_in_month {J : Type} (j : J) (Y : TaxYear) (M : Month) (nxt : Bool)
    (hM : M.year = Y.year + if nxt then 1 else 0) (base cap cred : ℕ) :
    ∀ (lx : List books.paying.Instalment) (ps : List (Payday × Rate)), List.Forall₂ Corresp lx ps →
      ∀ b : ℕ, (((Paying.owing Y base (fun _ => cap) (fun _ => cred) ps b).filterMap fun (day, amount) =>
          if day.toMonth = M then some (⟨j, Y, day, false, amount⟩ : TaxDue J) else none).map
            (·.amount.toNat)).sum = instOwed base nxt (TieDues.calendar M) cap cred lx b
  | [], [], _, b => by simp [Paying.owing, instOwed]
  | x :: lx, (d, r) :: ps, .cons hx hrest, b => by
    obtain ⟨hs, hn, hm⟩ := hx
    have ih := owing_in_month j Y M nxt hM base cap cred lx ps hrest (b + r.of base)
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
the base `base`, capped at `cap` and credited with `cred`: the law's `Paying.owing`, read in the month, as
`Laws.instalments` reads it. -/
def dueIn (M : Month) (j : J) (Y : TaxYear) (p : Paying) (base cap cred : ℕ) : List (TaxDue J) :=
  (Paying.owing Y base (fun _ => cap) (fun _ => cred) p.instalments 0).filterMap fun (day, amount) =>
    if day.toMonth = M then some ⟨j, Y, day, false, amount⟩ else none

theorem instalments_eq [FinEnum J] (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (assessed : J → TaxYear → Option Assessment)
    (estimate : J → TaxYear → ℕ) (demanded : List (TaxDue J)) (withheld : List (Withheld J P)) :
    Laws.instalments M law before assessed estimate demanded withheld = (FinEnum.toList J).flatMap fun j =>
      let cred := fun (Y : TaxYear) (p : Paying) => TaxDue.onAccount demanded j Y +
        if p.countsWithheld then Withheld.toward withheld j Y else 0
      dueIn M j M.taxYear.before (before j).paying ((assessed j M.taxYear.before.before).elim 0 (·.base))
          (estimate j M.taxYear.before) (cred M.taxYear.before (before j).paying) ++
        dueIn M j M.taxYear (law j).paying ((assessed j M.taxYear.before).elim 0 (·.base))
          (estimate j M.taxYear) (cred M.taxYear (law j).paying) := rfl

omit [DecidableEq J] in
theorem dueIn_mem {M : Month} {j : J} {Y : TaxYear} {p : Paying} {base cap cred : ℕ} :
    ∀ d ∈ dueIn M j Y p base cap cred, d.jurisdiction = j ∧ d.year = Y ∧ d.balance = false ∧ 0 ≤ d.amount := by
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
    (estimate : J → TaxYear → ℕ) (demanded : List (TaxDue J)) (withheld : List (Withheld J P)) (hY : 1 ≤ M.year)
    (j : J) (thisYear : Bool) :
    let Y := if thisYear then M.taxYear else M.taxYear.before
    let p := if thisYear then (law j).paying else (before j).paying
    TaxDue.onAccount (Laws.instalments M law before assessed estimate demanded withheld) j Y =
      ((dueIn M j Y p ((assessed j Y.before).elim 0 (·.base)) (estimate j Y)
        (TaxDue.onAccount demanded j Y +
          if p.countsWithheld then Withheld.toward withheld j Y else 0)).map (·.amount.toNat)).sum := by
  intro Y p
  rw [instalments_eq, onAccount_flatMap]
  have hne := year_ne hY
  have key : ∀ j', TaxDue.onAccount (
      dueIn M j' M.taxYear.before (before j').paying ((assessed j' M.taxYear.before.before).elim 0 (·.base))
          (estimate j' M.taxYear.before) (TaxDue.onAccount demanded j' M.taxYear.before +
            if (before j').paying.countsWithheld then Withheld.toward withheld j' M.taxYear.before else 0) ++
        dueIn M j' M.taxYear (law j').paying ((assessed j' M.taxYear.before).elim 0 (·.base))
          (estimate j' M.taxYear) (TaxDue.onAccount demanded j' M.taxYear +
            if (law j').paying.countsWithheld then Withheld.toward withheld j' M.taxYear else 0)) j Y =
      if j' = j then ((dueIn M j Y p ((assessed j Y.before).elim 0 (·.base)) (estimate j Y)
        (TaxDue.onAccount demanded j Y +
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
    (estimate : J → TaxYear → ℕ) (demanded : List (TaxDue J)) (withheld : List (Withheld J P)) (hY : 1 ≤ M.year)
    (j : J) (thisYear : Bool) (k : ℕ)
    (hp : PaysAs (payingOf k) (if thisYear then (law j).paying else (before j).paying)) (base cap cred : ℕ)
    (hbase : base = (assessed j (if thisYear then M.taxYear else M.taxYear.before).before).elim 0 (·.base))
    (hcap : cap = estimate j (if thisYear then M.taxYear else M.taxYear.before))
    (hcred : cred = TaxDue.onAccount demanded j (if thisYear then M.taxYear else M.taxYear.before) +
      if (payingOf k).counts_withheld then
        Withheld.toward withheld j (if thisYear then M.taxYear else M.taxYear.before) else 0) :
    TaxDue.onAccount (Laws.instalments M law before assessed estimate demanded withheld) j
        (if thisYear then M.taxYear else M.taxYear.before) =
      instOwed base (!thisYear) (TieDues.calendar M) cap cred (payingOf k).instalments.val 0 := by
  rw [onAccount_instalments M law before assessed estimate demanded withheld hY j thisYear]
  rw [← hp.counts, ← hbase, ← hcap, ← hcred]
  apply owing_in_month j _ M (!thisYear) _ base cap cred _ _ hp.instalments 0
  cases thisYear
  · simp [Month.taxYear, TaxYear.before]; omega
  · simp [Month.taxYear]

/-- **A balance's due day, a day of the next year's month `m`, against the month `M` of that year**: it is
before the next month begins exactly when `M` is `m` or later, and before `M` begins exactly when `M` is
later. -/
theorem due_day (d : Payday) (hn : d.next = true) (M : Month) (hY : 1 ≤ M.year) :
    ((d.on M.taxYear.before).days < (M + 1).first.days ↔ d.month ≤ TieDues.calendar M) ∧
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

theorem forall₂_mem {α β : Type} {r : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ r l1 l2 → ∀ {x}, x ∈ l1 → ∃ y ∈ l2, r x y
  | _ :: _, _ :: _, .cons hxy hrest, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hxy⟩
    · obtain ⟨y, hy, h⟩ := forall₂_mem hrest hx
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-- A pair of lists related member for member: each member of the second is related to one of the
first. -/
theorem forall₂_mem_right {α β : Type} {Rel : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rel l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, Rel a b
  | _, _, .nil, _, m => absurd m List.not_mem_nil
  | _, _, .cons r rest, b, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨a, am, ra⟩ := forall₂_mem_right rest b m
      exact ⟨a, List.mem_cons_of_mem _ am, ra⟩

theorem instOwed_none (base : ℕ) (nxt : Bool) (c cap cred : ℕ) :
    ∀ (lx : List books.paying.Instalment) (b : ℕ), (∀ x ∈ lx, ¬ (x.day.next = nxt ∧ x.day.month.val = c)) →
      instOwed base nxt c cap cred lx b = 0
  | [], _, _ => rfl
  | x :: rest, b, h => by
    have hx := h x List.mem_cons_self
    simp only [instOwed, hx, ↓reduceIte, Nat.zero_add]
    exact instOwed_none base nxt c cap cred rest _ fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- The ledger's instalments of the next year are January's, and none is in February or in April of the
next year. -/
theorem payingOf_days (k : ℕ) : ∀ x ∈ (payingOf k).instalments.val,
    (x.day.next = true → x.day.month.val = 1) ∧ x.day.month.val ≠ 2 := by
  unfold payingOf; split <;> simp [Array.make]

theorem payingOf_late (k : ℕ) : ∀ x ∈ (payingOf k).instalments.val,
    x.day.next = false → 3 ≤ x.day.month.val := by
  unfold payingOf; split <;> simp [Array.make]

/-- **An instalment toward a month's year falls in it only from March on**, of a paying the ledger's. So
the open year's estimate is read only once the year before is assessed, and the carry into the open year
is the household's (`TieCarry.carryInto`). -/
theorem falls_late {p : Paying} {k : ℕ} (pays : PaysAs (payingOf k) p) {M : Month}
    (hf : p.fallsIn M.taxYear M = true) : 3 ≤ TieDues.calendar M := by
  simp only [Paying.fallsIn, List.any_eq_true, decide_eq_true_eq] at hf
  obtain ⟨d, hd, hm⟩ := hf
  obtain ⟨hn, hmo⟩ := (on_toMonth d.1 M.taxYear M false (by simp [Month.taxYear])).mp hm
  obtain ⟨x, hx, hc⟩ := forall₂_mem_right pays.instalments d hd
  have := payingOf_late k x hx (hc.2.1.trans hn)
  rw [hc.2.2, hmo] at this
  exact this

/-- **When an instalment toward a month's year falls in it, the ledger makes its estimate that month**
(`BeginMonth.falling`), of a paying the ledger's. -/
theorem falls_ledger {p : Paying} (k : Fin 2) (pays : PaysAs (payingOf k.val) p) {M : Month}
    (hf : p.fallsIn M.taxYear M = true) : BeginMonth.falling (TieDues.calendar M) = true := by
  simp only [Paying.fallsIn, List.any_eq_true, decide_eq_true_eq] at hf
  obtain ⟨d, hd, hm⟩ := hf
  obtain ⟨hn, hmo⟩ := (on_toMonth d.1 M.taxYear M false (by simp [Month.taxYear])).mp hm
  obtain ⟨x, hx, hc⟩ := forall₂_mem_right pays.instalments d hd
  have one : BeginMonth.fallsFor k.val (TieDues.calendar M) = true :=
    List.any_eq_true.mpr ⟨x, hx, by simp [hc.2.1.trans hn, hc.2.2.trans hmo]⟩
  unfold BeginMonth.falling
  rcases TieDues.fin2 k with rfl | rfl
  · rw [show BeginMonth.fallsFor 0 _ = true from one]; rfl
  · rw [show BeginMonth.fallsFor 1 _ = true from one, Bool.or_true]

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
theorem sum_dueIn (M : Month) (j : J) (Y : TaxYear) (p : Paying) (base cap cred : ℕ) :
    ((dueIn M j Y p base cap cred).map (·.amount)).sum =
      (((dueIn M j Y p base cap cred).map (·.amount.toNat)).sum : ℤ) := by
  have h := @dueIn_mem J M j Y p base cap cred
  generalize dueIn M j Y p base cap cred = ds at h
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
    (was now : J → TaxYear → Option Assessment) (demanded : List (TaxDue J))
    (withheld : List (Withheld J P)) (j : J) : Option (TaxDue J) :=
  (now j M.taxYear.before).bind fun a =>
    if ((before j).paying.due.on M.taxYear.before).days < (M + 1).first.days ∧
        ¬ ((was j M.taxYear.before).isSome ∧ ((before j).paying.due.on M.taxYear.before).days < M.first.days) then
      some ⟨j, M.taxYear.before, if M.first.days ≤ ((before j).paying.due.on M.taxYear.before).days then
          (before j).paying.due.on M.taxYear.before else M.first, true,
        (a.due : ℤ) - a.refund - paidOnAccount demanded withheld j M.taxYear.before⟩
    else none

theorem balances_eq [FinEnum J] (M : Month) (before : Laws J P W Status Rates M.taxYear.before)
    (was now : J → TaxYear → Option Assessment) (demanded : List (TaxDue J))
    (withheld : List (Withheld J P)) :
    Laws.balances M before was now demanded withheld =
      (FinEnum.toList J).filterMap (balOpt M before was now demanded withheld) := rfl

theorem onAccount_instalments_list [FinEnum J] (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (assessed : J → TaxYear → Option Assessment)
    (estimate : J → TaxYear → ℕ) (demanded : List (TaxDue J)) (withheld : List (Withheld J P)) (hY : 1 ≤ M.year) :
    ((Laws.instalments M law before assessed estimate demanded withheld).map (·.amount)).sum =
      ((FinEnum.toList J).map fun j =>
        (TaxDue.onAccount (Laws.instalments M law before assessed estimate demanded withheld) j M.taxYear.before : ℤ) +
          TaxDue.onAccount (Laws.instalments M law before assessed estimate demanded withheld) j M.taxYear).sum := by
  conv_lhs => rw [instalments_eq, sum_flatMap]
  congr 1
  apply List.map_congr_left
  intro j _
  have h1 := onAccount_instalments M law before assessed estimate demanded withheld hY j false
  have h2 := onAccount_instalments M law before assessed estimate demanded withheld hY j true
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
  rw [h1, h2, List.map_append, List.sum_append, sum_dueIn, sum_dueIn]
  push_cast
  simp only [List.map_map, Function.comp_def]

/-- **The month's dues add up, country by country**: each country's instalments on account of the year
before and of this year, and its balance. -/
theorem dues_sum [FinEnum J] (country : Fin 2 → J) (bij : Function.Bijective country) (M : Month)
    (law : Laws J P W Status Rates M.taxYear) (before : Laws J P W Status Rates M.taxYear.before)
    (was now : J → TaxYear → Option Assessment) (estimate : J → TaxYear → ℕ)
    (demanded : List (TaxDue J))
    (withheld : List (Withheld J P)) (hY : 1 ≤ M.year) :
    let insts := Laws.instalments M law before now estimate demanded withheld
    let g := fun j => (TaxDue.onAccount insts j M.taxYear.before : ℤ) + TaxDue.onAccount insts j M.taxYear +
      (balOpt M before was now (demanded ++ insts) withheld j).elim 0 (·.amount)
    ((Laws.dues M law before was now estimate demanded withheld).map (·.amount)).sum =
      g (country 0) + g (country 1) := by
  intro insts g
  have hI : (insts.map (·.amount)).sum = ((FinEnum.toList J).map fun j =>
      (TaxDue.onAccount insts j M.taxYear.before : ℤ) + TaxDue.onAccount insts j M.taxYear).sum := by
    have e : insts = Laws.instalments M law before now estimate demanded withheld := rfl
    rw [e, onAccount_instalments_list M law before now estimate demanded withheld hY]
  have hB : ((Laws.balances M before was now (demanded ++ insts) withheld).map (·.amount)).sum =
      ((FinEnum.toList J).map fun j =>
        (balOpt M before was now (demanded ++ insts) withheld j).elim 0 (·.amount)).sum := by
    rw [balances_eq, sum_filterMap]
  show ((insts ++ Laws.balances M before was now (demanded ++ insts) withheld).map (·.amount)).sum = _
  rw [List.map_append, List.sum_append, hI, hB, sum_countries country bij, sum_countries country bij]
  simp only [g]
  ring

/-- The encoded law's period around a sale in which a replacement counts, of the ledger's country `k`:
the US's (`Law.US.replacing`, §1091), then Canada's (`Law.Canada.replacing`, s. 54). -/
def replacingOf (k : Fin 2) : Replacing :=
  if k.val = 0 then Law.US.replacing else Law.Canada.replacing

theorem replacingOf_days (k : Fin 2) : (replacingOf k).days = 30 := by
  unfold replacingOf; split <;> rfl

omit [DecidableEq J] in
/-- The longest period of a law whose every country's is thirty days is thirty days. -/
theorem window_thirty [FinEnum J] {Y : TaxYear} (law : Laws J P W Status Rates Y) (j0 : J)
    (all : ∀ j, (law j).replacing.days = 30) : Laws.window law = 30 := by
  unfold Laws.window
  have mem := FinEnum.mem_toList j0
  generalize FinEnum.toList J = js at mem
  induction js with
  | nil => cases mem
  | cons k rest ih =>
    simp only [List.map_cons, List.foldr_cons, all k]
    by_cases hr : j0 ∈ rest
    · rw [ih hr]; rfl
    · have le : ∀ l : List J, (l.map fun j => (law j).replacing.days).foldr max 0 ≤ 30 := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ihx => simp only [List.map_cons, List.foldr_cons, all x]; omega
      have := le rest
      omega

omit [DecidableEq J] in
/-- On the first day of a month of the year after `Y`, the year is closed under a law whose longest
period is thirty days exactly when the month is not January. -/
theorem closedBy_first [FinEnum J] {Y : TaxYear} (law : Laws J P W Status Rates Y) (hw : Laws.window law = 30)
    (m : Month) (hm : m.year = Y.year + 1) :
    Laws.closedBy law m.first = decide (m.index % 12 ≠ 0) := by
  unfold Laws.closedBy
  rw [hw]
  simp only [Month.first, Date.days, hm]
  have h1 : m.index % 12 + 1 - 1 = m.index % 12 := by omega
  rw [h1]
  by_cases h0 : m.index % 12 = 0
  · rw [h0]; simp [monthsDays]
  · have ge := monthsDays_mono (Y.year + 1) (show 1 ≤ m.index % 12 by omega)
    have one : monthsDays (Y.year + 1) 1 = 31 := by simp [monthsDays, daysIn]
    simp only [h0, ne_eq, not_false_eq_true, decide_true, decide_eq_true_eq]
    omega

omit [DecidableEq J] in
/-- **The encoded laws assess the year before in February and in no other month** (`Laws.assessing`), the
ledger's month of assessing (`ASSESSED_IN`): with each country's period of the year before the encoded
law's (`replacingOf`), every loss of the year is decided by February 1 and not by January 1. -/
theorem assessing_february [FinEnum J] (country : Fin 2 → J) (bij : Function.Bijective country) (M : Month)
    (before : Laws J P W Status Rates M.taxYear.before)
    (replacing : ∀ k : Fin 2, (before (country k)).replacing = replacingOf k) (hY : 1 ≤ M.year) :
    Laws.assessing M before = decide (TieDues.calendar M = 2) := by
  have hw : Laws.window before = 30 := window_thirty before (country 0) fun j => by
    obtain ⟨k, rfl⟩ := bij.2 j
    rw [replacing k, replacingOf_days]
  have hyear : ∀ m : Month, m.year = M.year → m.year = M.taxYear.before.year + 1 := fun m e => by
    rw [e]; simp only [TaxYear.before, Month.taxYear]; omega
  unfold Laws.assessing
  rw [closedBy_first before hw M (hyear M rfl)]
  unfold TieDues.calendar
  by_cases h0 : M.index % 12 = 0
  · simp [h0]
  · have hp : (⟨M.index - 1⟩ : Month).year = M.year := by
      simp only [Month.year]; omega
    rw [closedBy_first before hw _ (hyear _ hp)]
    have e : (M.index - 1) % 12 = M.index % 12 - 1 := by omega
    simp only [e]
    by_cases h1 : M.index % 12 = 1
    · simp [h1]
    · simp only [h0, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
      have : M.index % 12 - 1 ≠ 0 := by omega
      simp [this]
      omega

/-- The encoded US and Canada laws have the ledger's periods. -/
example : (Law.US.y2026 (Person := Unit)).replacing = replacingOf 0 ∧
    (Law.Canada.y2026 (Person := Unit)).replacing = replacingOf 1 := ⟨rfl, rfl⟩

end Law

/-! ## 3. A country's dues in the month, ledger against law -/

theorem payingOf_due (k : ℕ) : (payingOf k).due.month.val = 4 := by
  unfold payingOf; split <;> rfl

/-- **The owings `P` and `Q` agree at country `k`**: everything of `k` that `fall_due` reads. -/
structure SameAt (k : ℕ) (P Q : books.ledger.Owing) : Prop where
  bbase : P.before.base.val[k]! = Q.before.base.val[k]!
  bdem : P.before.demanded.val[k]! = Q.before.demanded.val[k]!
  bsettled : P.before.settled.val[k]! = Q.before.settled.val[k]!
  bclosed : P.before.closed = Q.before.closed
  bassessed : P.before.assessed = Q.before.assessed
  tbase : P.this.base.val[k]! = Q.this.base.val[k]!
  tdem : P.this.demanded.val[k]! = Q.this.demanded.val[k]!

/-- **One country's step leaves the other country as it was.** -/
theorem CountryStep.same {m : ℕ} {e w : Array U64 2#usize} {c : ℕ} {P P' : books.ledger.Owing} {d : ℤ}
    (st : CountryStep m e w c P P' d) (k : ℕ) (hk : k ≠ c) : SameAt k P' P := by
  have br := st.before_rest
  have tr := st.this_rest
  refine ⟨?_, st.before_other k hk, ?_, ?_, ?_, ?_, st.this_other k hk⟩
  · rw [br]
  · have := st.settled
    simp only [List.getElem!_eq_getElem?_getD, this]
    split
    · rw [List.getElem?_set_ne (Ne.symm hk)]
    · rfl
  · rw [br]
  · rw [br]
  · rw [tr]

theorem SameAt.refl (k : ℕ) (P : books.ledger.Owing) : SameAt k P P := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameAt.trans {k : ℕ} {P Q R : books.ledger.Owing} (a : SameAt k P Q) (b : SameAt k Q R) : SameAt k P R :=
  ⟨a.bbase.trans b.bbase, a.bdem.trans b.bdem, a.bsettled.trans b.bsettled, a.bclosed.trans b.bclosed,
    a.bassessed.trans b.bassessed, a.tbase.trans b.tbase, a.tdem.trans b.tdem⟩

theorem SameAt.instBefore {k : ℕ} {P Q : books.ledger.Owing} (a : SameAt k P Q) (m : ℕ) :
    instBefore P k m = instBefore Q k m := by
  unfold DuesFall.instBefore; rw [a.bbase, a.bdem, a.bclosed]

theorem SameAt.instThis {k : ℕ} {P Q : books.ledger.Owing} (a : SameAt k P Q) (e w : Array U64 2#usize) (m : ℕ) :
    instThis P e w k m = instThis Q e w k m := by
  unfold DuesFall.instThis; rw [a.tbase, a.tdem]

theorem SameAt.balanceDue {k : ℕ} {P Q : books.ledger.Owing} (a : SameAt k P Q) (m : ℕ) :
    balanceDue P.before k m = balanceDue Q.before k m := by
  unfold DuesFall.balanceDue; rw [a.bassessed, a.bsettled, a.bclosed]

section Tie

variable {J P Sec W Status Item Carry : Type} {Rates : J → Type} [DecidableEq J] [DecidableEq P]
  [DecidableEq Sec] {N : ℕ}

/-- **One country's instalments toward the year before, ledger against law**: from an owing `Pw` that
agrees at country `k` with the tax owing as the month reads it, standing for the household's tax, what the
ledger's instalments of the year before demand of `k` is what the law's month demands of `country k` on
account of the year before. -/
theorem inst_before_tie [FinEnum J] (country : Fin 2 → J) (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (h : Household J P (Fin N) Sec W Status Item Carry)
    (withheld : List (Withheld J P)) (estimate : J → TaxYear → ℕ) (o : books.ledger.Owing) (k : Fin 2)
    (Pw : books.ledger.Owing)
    (hY : 1 ≤ M.year) (same : SameAt k.val Pw (TieDues.turned (TieDues.calendar M) o))
    (dc : TieDues.DuesCorr country M h o)
    (pays : PaysAs (payingOf k.val) (before (country k)).paying)
    (kept : Withheld.toward withheld (country k) M.taxYear.before =
      Withheld.toward h.withheld (country k) M.taxYear.before)
    (capB : TieDues.calendar M = 1 → ∀ cl, (TieDues.turned (TieDues.calendar M) o).before.closed = some cl →
      closedCap k.val cl = estimate (country k) M.taxYear.before) :
    instBefore Pw k.val (TieDues.calendar M) = TaxDue.onAccount
      (Laws.instalments M law before h.assessed estimate h.demanded withheld) (country k) M.taxYear.before := by
  have he := inst_tie M law before h.assessed estimate h.demanded withheld hY (country k) false k.val
    (by simpa using pays) _ _ _ rfl rfl rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at he
  rw [he, same.instBefore]
  unfold DuesFall.instBefore
  by_cases h1 : TieDues.calendar M = 1
  · obtain ⟨cl, hcl⟩ := Option.isSome_iff_exists.mp dc.closed_before
    rw [hcl, dc.before.base k, dc.before.demanded k]
    simp only [Option.elim, dc.closed_withheld k cl hcl, kept, capB h1 cl hcl]
  · have none : ∀ x ∈ (payingOf k.val).instalments.val,
        ¬ (x.day.next = true ∧ x.day.month.val = TieDues.calendar M) :=
      fun x hx hnm => h1 (hnm.2 ▸ (payingOf_days _ x hx).1 hnm.1)
    rw [instOwed_none _ _ _ _ _ _ _ none, instOwed_none _ _ _ _ _ _ _ none]

/-- **One country's instalments toward this year, ledger against law**: as `inst_before_tie`, credited
with what the ledger's withholding of the year so far is (`hwk`), and capped at the ledger's estimate,
the household's (`hek`). -/
theorem inst_this_tie [FinEnum J] (country : Fin 2 → J) (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (h : Household J P (Fin N) Sec W Status Item Carry)
    (withheld : List (Withheld J P)) (estimate : J → TaxYear → ℕ) (o : books.ledger.Owing)
    (e w : Array U64 2#usize) (k : Fin 2)
    (Pw : books.ledger.Owing) (hY : 1 ≤ M.year) (same : SameAt k.val Pw (TieDues.turned (TieDues.calendar M) o))
    (dc : TieDues.DuesCorr country M h o) (pays : PaysAs (payingOf k.val) (law (country k)).paying)
    (hwk : (w.val[k.val]!).val = Withheld.toward withheld (country k) M.taxYear)
    (hek : (law (country k)).paying.fallsIn M.taxYear M = true →
      (e.val[k.val]!).val = estimate (country k) M.taxYear) :
    instThis Pw e w k.val (TieDues.calendar M) = TaxDue.onAccount
      (Laws.instalments M law before h.assessed estimate h.demanded withheld) (country k) M.taxYear := by
  have he := inst_tie M law before h.assessed estimate h.demanded withheld hY (country k) true k.val
    (by simpa using pays) _ _ _ rfl rfl rfl
  simp only [↓reduceIte, Bool.not_true] at he
  rw [he, same.instThis]
  unfold DuesFall.instThis
  by_cases hfa : (law (country k)).paying.fallsIn M.taxYear M = true
  · rw [dc.this.base k, dc.this.demanded k, hwk, hek hfa]
  · have none : ∀ x ∈ (payingOf k.val).instalments.val,
        ¬ (x.day.next = false ∧ x.day.month.val = TieDues.calendar M) := by
      intro x hx hnm
      obtain ⟨d, hd, hc⟩ := forall₂_mem pays.instalments hx
      apply hfa
      simp only [Paying.fallsIn, List.any_eq_true, decide_eq_true_eq]
      refine ⟨d, hd, (on_toMonth d.1 M.taxYear M false (by simp [Month.taxYear])).mpr ⟨?_, ?_⟩⟩
      · rw [← hc.2.1]; exact hnm.1
      · rw [← hc.2.2]; exact hnm.2
    rw [instOwed_none _ _ _ _ _ _ _ none, instOwed_none _ _ _ _ _ _ _ none]

/-- **One country's dues in a month, ledger against law.** From an owing `P` that
agrees at country `k` with the tax owing as the month reads it (`TieDues.turned`), standing for the
household's tax (`TieDues.DuesCorr`), the ledger's step at `k` (`CountryStep`) adds what the law's month
demands of `country k`: its instalments on account of the year before and of this year, and its
balance. Taken: the law's paying is the ledger's (`pays`); the ledger's withholding of the year so far is
the household's (`hwk`), and what the law reads withheld toward the year before is what the household had
(`kept`); the ledger's estimate of this year's tax is the household's (`hek`), and in January the year
before's close's estimate (`closedCap`) is the household's of that year (`capB`); the month assesses
nothing (`now` is as was). -/
theorem country_tie [FinEnum J] (country : Fin 2 → J) (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (h : Household J P (Fin N) Sec W Status Item Carry)
    (withheld : List (Withheld J P)) (estimate : J → TaxYear → ℕ) (o : books.ledger.Owing)
    (e w : Array U64 2#usize) (k : Fin 2)
    (Pw o' : books.ledger.Owing) (delta : ℤ) (hY : 1 ≤ M.year)
    (step : CountryStep (TieDues.calendar M) e w k.val Pw o' delta)
    (same : SameAt k.val Pw (TieDues.turned (TieDues.calendar M) o))
    (dc : TieDues.DuesCorr country M h o)
    (pays : PaysAs (payingOf k.val) (law (country k)).paying ∧ PaysAs (payingOf k.val) (before (country k)).paying)
    (hwk : (w.val[k.val]!).val = Withheld.toward withheld (country k) M.taxYear)
    (kept : Withheld.toward withheld (country k) M.taxYear.before =
      Withheld.toward h.withheld (country k) M.taxYear.before)
    (hek : (law (country k)).paying.fallsIn M.taxYear M = true →
      (e.val[k.val]!).val = estimate (country k) M.taxYear)
    (capB : TieDues.calendar M = 1 → ∀ cl, (TieDues.turned (TieDues.calendar M) o).before.closed = some cl →
      closedCap k.val cl = estimate (country k) M.taxYear.before) :
    let insts := Laws.instalments M law before h.assessed estimate h.demanded withheld
    delta = (TaxDue.onAccount insts (country k) M.taxYear.before : ℤ) +
      TaxDue.onAccount insts (country k) M.taxYear +
      (balOpt M before h.assessed h.assessed (h.demanded ++ insts) withheld (country k)).elim 0 (·.amount) := by
  intro insts
  set c := TieDues.calendar M with hcdef
  set T := TieDues.turned c o with hT
  have hB := inst_before_tie country M law before h withheld estimate o k Pw hY same dc pays.2 kept capB
  have hTh := inst_this_tie country M law before h withheld estimate o e w k Pw hY same dc pays.1 hwk hek
  rw [step.delta_eq, hB, hTh]
  congr 1
  -- the balance
  rw [same.balanceDue, same.bclosed, step.before_demanded, same.bdem, same.instBefore]
  have hdue : (before (country k)).paying.due.month = 4 := by rw [← pays.2.due_month, payingOf_due]
  have dd := due_day _ pays.2.due_next M hY
  rw [hdue] at dd
  have hsa := dc.before.assessed k
  have hst := dc.settled k
  rw [← hT] at hsa hst
  unfold balOpt
  rcases ha : h.assessed (country k) M.taxYear.before with _ | a
  · rw [ha] at hsa
    simp [DuesFall.balanceDue, hsa]
  · rw [ha] at hsa
    simp only [Option.isSome_some] at hsa
    obtain ⟨cl, hcl⟩ := Option.isSome_iff_exists.mp (dc.before.closed (by rw [← hT]; exact hsa))
    rw [← hT] at hcl
    by_cases c4 : c = 4
    · have hns : T.before.settled.val[k.val]! = false := by
        cases hh : T.before.settled.val[k.val]! with
        | false => rfl
        | true => have := (hst.mp hh).2; omega
      have hbd : DuesFall.balanceDue T.before k.val c = true := by
        simp [DuesFall.balanceDue, hsa, hns, payingOf_due, hcl, c4]
      have h1 : c ≠ 1 := by omega
      have none : ∀ x ∈ (payingOf k.val).instalments.val, ¬ (x.day.next = true ∧ x.day.month.val = c) :=
        fun x hx hnm => h1 (hnm.2 ▸ (payingOf_days _ x hx).1 hnm.1)
      have hz : instBefore T k.val c = 0 := by
        unfold DuesFall.instBefore; exact instOwed_none _ _ _ _ _ _ _ none
      have hzs : TaxDue.onAccount insts (country k) M.taxYear.before = 0 := by
        rw [← hB, same.instBefore, hz]
      have hdle : (T.before.demanded.val[k.val]!).val ≤ 2 ^ 64 - 1 := by scalar_tac
      have cond : ((before (country k)).paying.due.on M.taxYear.before).days < (M + 1).first.days ∧
          ¬ ((some a).isSome ∧ ((before (country k)).paying.due.on M.taxYear.before).days < M.first.days) := by
        refine ⟨dd.1.mpr (by omega), ?_⟩
        simp only [Option.isSome_some, true_and]
        rw [dd.2]
        omega
      simp only [hbd, ↓reduceIte, hcl, Option.bind_some]
      rw [ite_eq_left_of_eq_true _ _ (eq_true cond)]
      simp only [Option.elim]
      simp only [paidOnAccount]
      rw [hz, Nat.add_zero, Nat.min_eq_right hdle, dc.closed_left k cl hcl a ha, ← kept, dc.before.demanded k,
        TaxDue.onAccount_append, hzs]
      push_cast; ring
    · have hbd : DuesFall.balanceDue T.before k.val c = false := by
        unfold DuesFall.balanceDue
        rw [payingOf_due]
        by_cases hlt : 4 < c
        · have : T.before.settled.val[k.val]! = true := hst.mpr ⟨hsa, hlt⟩
          simp [this]
        · have : ¬ 4 ≤ c := by omega
          simp [this]
      have cond : ¬ (((before (country k)).paying.due.on M.taxYear.before).days < (M + 1).first.days ∧
          ¬ ((some a).isSome ∧ ((before (country k)).paying.due.on M.taxYear.before).days < M.first.days)) := by
        rw [dd.1, dd.2]; simp only [Option.isSome_some, true_and]; omega
      simp only [hbd, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
      rw [ite_eq_right_of_eq_false _ _ (eq_false cond)]
      rfl

/-- **No instalment and no balance is the ledger's in February**, whatever the owing. -/
theorem february_parts (P : books.ledger.Owing) (e w : Array U64 2#usize) (c : ℕ) :
    instBefore P c 2 = 0 ∧ instThis P e w c 2 = 0 ∧ DuesFall.balanceDue P.before c 2 = false := by
  have noPay (nxt : Bool) : ∀ x ∈ (payingOf c).instalments.val, ¬ (x.day.next = nxt ∧ x.day.month.val = 2) :=
    fun x hx hnm => (payingOf_days _ x hx).2 hnm.2
  refine ⟨?_, ?_, by simp [DuesFall.balanceDue, payingOf_due]⟩
  · unfold DuesFall.instBefore
    rw [instOwed_none _ _ _ _ _ _ _ (noPay true)]
  · unfold DuesFall.instThis
    rw [instOwed_none _ _ _ _ _ _ _ (noPay false)]

/-- **Nothing falls due in the ledger's February**: no instalment is paid in it, and no balance before
the due day. -/
theorem CountryStep.february {e w : Array U64 2#usize} {c : ℕ} {P P' : books.ledger.Owing} {d : ℤ}
    (st : CountryStep 2 e w c P P' d) : d = 0 := by
  have noPay (nxt : Bool) : ∀ x ∈ (payingOf c).instalments.val, ¬ (x.day.next = nxt ∧ x.day.month.val = 2) :=
    fun x hx hnm => (payingOf_days _ x hx).2 hnm.2
  have hb : DuesFall.balanceDue P.before c 2 = false := by
    simp [DuesFall.balanceDue, payingOf_due]
  rw [st.delta_eq, hb]
  unfold DuesFall.instBefore DuesFall.instThis
  rw [instOwed_none _ _ _ _ _ _ _ (noPay true), instOwed_none _ _ _ _ _ _ _ (noPay false)]
  rfl

omit [DecidableEq P] in
/-- **No instalment of the law's is in February**, toward either year, from a country whose paying is the
ledger's. -/
theorem february_onAccount [FinEnum J] (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (assessed : J → TaxYear → Option Assessment)
    (estimate : J → TaxYear → ℕ) (demanded : List (TaxDue J)) (withheld : List (Withheld J P)) (hY : 1 ≤ M.year)
    (hc : TieDues.calendar M = 2) (j : J) (k : ℕ)
    (pays : PaysAs (payingOf k) (law j).paying ∧ PaysAs (payingOf k) (before j).paying) :
    TaxDue.onAccount (Laws.instalments M law before assessed estimate demanded withheld) j M.taxYear.before = 0 ∧
      TaxDue.onAccount (Laws.instalments M law before assessed estimate demanded withheld) j M.taxYear = 0 := by
  have noPay (nxt : Bool) : ∀ x ∈ (payingOf k).instalments.val,
      ¬ (x.day.next = nxt ∧ x.day.month.val = TieDues.calendar M) :=
    fun x hx hnm => (payingOf_days _ x hx).2 (hnm.2.trans hc)
  have e1 := inst_tie M law before assessed estimate demanded withheld hY j false k (by simpa using pays.2) _ _ _
    rfl rfl rfl
  have e2 := inst_tie M law before assessed estimate demanded withheld hY j true k (by simpa using pays.1) _ _ _
    rfl rfl rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] at e1 e2
  rw [instOwed_none _ _ _ _ _ _ _ (noPay true)] at e1
  rw [instOwed_none _ _ _ _ _ _ _ (noPay false)] at e2
  exact ⟨e1, e2⟩

omit [DecidableEq P] in
/-- **Nothing falls due in the law's February** toward a country whose paying is the ledger's. -/
theorem february [FinEnum J] (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (was assessed : J → TaxYear → Option Assessment)
    (estimate : J → TaxYear → ℕ) (demanded demanded' : List (TaxDue J)) (withheld : List (Withheld J P)) (hY : 1 ≤ M.year)
    (hc : TieDues.calendar M = 2) (j : J) (k : ℕ)
    (pays : PaysAs (payingOf k) (law j).paying ∧ PaysAs (payingOf k) (before j).paying) :
    let insts := Laws.instalments M law before assessed estimate demanded withheld
    (TaxDue.onAccount insts j M.taxYear.before : ℤ) + TaxDue.onAccount insts j M.taxYear +
      (balOpt M before was assessed demanded' withheld j).elim 0 (·.amount) = 0 := by
  intro insts
  have noPay (nxt : Bool) : ∀ x ∈ (payingOf k).instalments.val,
      ¬ (x.day.next = nxt ∧ x.day.month.val = TieDues.calendar M) :=
    fun x hx hnm => (payingOf_days _ x hx).2 (hnm.2.trans hc)
  have e1 := inst_tie M law before assessed estimate demanded withheld hY j false k (by simpa using pays.2) _ _ _
    rfl rfl rfl
  have e2 := inst_tie M law before assessed estimate demanded withheld hY j true k (by simpa using pays.1) _ _ _
    rfl rfl rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] at e1 e2
  rw [instOwed_none _ _ _ _ _ _ _ (noPay true)] at e1
  rw [instOwed_none _ _ _ _ _ _ _ (noPay false)] at e2
  have hdue : (before j).paying.due.month = 4 := by rw [← pays.2.due_month, payingOf_due]
  have dd := due_day _ pays.2.due_next M hY
  rw [hdue, hc] at dd
  have hnone : balOpt M before was assessed demanded' withheld j = none := by
    unfold balOpt
    cases assessed j M.taxYear.before with
    | none => rfl
    | some a =>
      simp only [Option.bind_some]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun cnd => absurd (dd.1.mp cnd.1) (by omega)))]
  simp only [insts, e1, e2, hnone, Option.elim]
  rfl

/-- **What falls due in the ledger's month is what falls due in the law's**, the assessments after the
month being `now`, as before the month except in February, when nothing falls due: `fall_due`, from a tax owing that stands for the household's tax (`TieDues.DuesCorr`), adds up the
law's dues of the month (`Laws.dues`), the US's step and then Canada's (`CountryStep`), and gives their
total if it fits `i64`. Taken, as for `country_tie`, for each country: the law's paying is the ledger's
(`pays`); the year's withholding the ledger reads is the household's (`hw`), and what the law reads
withheld toward the year before is what the household had (`kept`). -/
theorem fall_due_dues [FinEnum J] (country : Fin 2 → J) (bij : Function.Bijective country) (M : Month)
    (law : Laws J P W Status Rates M.taxYear) (before : Laws J P W Status Rates M.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (now : J → TaxYear → Option Assessment)
    (hnow : TieDues.calendar M ≠ 2 → now = h.assessed) (withheld : List (Withheld J P))
    (estimate : J → TaxYear → ℕ) (e : Array U64 2#usize)
    (o : books.ledger.Owing) (annual : books.ledger.Annual) (month : U32)
    (hm : month.val = TieDues.calendar M) (hY : 1 ≤ M.year) (dc : TieDues.DuesCorr country M h o)
    (pays : ∀ k : Fin 2,
      PaysAs (payingOf k.val) (law (country k)).paying ∧ PaysAs (payingOf k.val) (before (country k)).paying)
    (hw : Closes.withheldV (Figures.rowsOf annual.withheld) =
      some (Withheld.toward withheld (country 0) M.taxYear, Withheld.toward withheld (country 1) M.taxYear))
    (kept : ∀ k : Fin 2, Withheld.toward withheld (country k) M.taxYear.before =
      Withheld.toward h.withheld (country k) M.taxYear.before)
    (hek : ∀ k : Fin 2, (law (country k)).paying.fallsIn M.taxYear M = true →
      (e.val[k.val]!).val = estimate (country k) M.taxYear)
    (capB : ∀ k : Fin 2, TieDues.calendar M = 1 → ∀ cl,
      (TieDues.turned (TieDues.calendar M) o).before.closed = some cl →
        closedCap k.val cl = estimate (country k) M.taxYear.before) :
    books.ledger.fall_due o annual month e ⦃ r => ∃ (w : Array U64 2#usize) (o1 : books.ledger.Owing) (d0 d1 : ℤ),
      (∀ k : Fin 2, (w.val[k.val]!).val = Withheld.toward withheld (country k) M.taxYear) ∧
      CountryStep month.val e w 0 (prepared o month.val) o1 d0 ∧ CountryStep month.val e w 1 o1 r.2 d1 ∧
      ((Laws.dues M law before h.assessed now estimate h.demanded withheld).map (·.amount)).sum = d0 + d1 ∧
      Dues.Within (d0 + d1) 2 ∧
      (-2 ^ 63 ≤ d0 + d1 → d0 + d1 < 2 ^ 63 → ∃ v : I64, r.1 = .Ok v ∧ v.val = d0 + d1) ⦄ := by
  apply WP.spec_mono (fall_due_val o annual month e (by rw [hw]; rfl))
  rintro r ⟨w, o1, d0, d1, hwv, s0, s1, hin, hfit⟩
  rw [hw] at hwv
  simp only [Option.some.injEq, Prod.mk.injEq] at hwv
  have hwk : ∀ k : Fin 2, (w.val[k.val]!).val = Withheld.toward withheld (country k) M.taxYear := by
    intro k; fin_cases k
    · exact hwv.1.symm
    · exact hwv.2.symm
  refine ⟨w, o1, d0, d1, hwk, s0, s1, ?_, hin, hfit⟩
  rw [hm] at s0 s1
  by_cases c2 : TieDues.calendar M = 2
  · rw [dues_sum country bij M law before h.assessed now estimate h.demanded withheld hY]
    beta_reduce
    rw [c2] at s0 s1
    rw [CountryStep.february s0, CountryStep.february s1,
      february M law before h.assessed now estimate h.demanded _ withheld hY c2 (country 0) 0 (pays 0),
      february M law before h.assessed now estimate h.demanded _ withheld hY c2 (country 1) 1 (pays 1)]
  · rw [hnow c2, dues_sum country bij M law before h.assessed h.assessed estimate h.demanded withheld hY]
    beta_reduce
    have hp : prepared o (TieDues.calendar M) = TieDues.turned (TieDues.calendar M) o := by
      unfold prepared turnedL TieDues.turned; simp [c2]
    rw [country_tie country M law before h withheld estimate o e w 0 _ o1 d0 hY s0 (hp ▸ SameAt.refl _ _) dc
        (pays 0) (hwk 0) (kept 0) (hek 0) (capB 0),
      country_tie country M law before h withheld estimate o e w 1 o1 r.2 d1 hY s1
        ((CountryStep.same s0 1 (by decide)).trans (hp ▸ SameAt.refl _ _)) dc (pays 1) (hwk 1) (kept 1)
        (hek 1) (capB 1)]

/-- **`fall_due` in the month, as what it returns**: under the hypotheses of `fall_due_dues`, when the
law's dues of the month add up to an `i64`, `fall_due` gives their total, and the tax owing it leaves is
the two countries' steps' (`CountryStep`), on the household's withholding of the year. -/
theorem fall_due_posted [FinEnum J] (country : Fin 2 → J) (bij : Function.Bijective country) (M : Month)
    (law : Laws J P W Status Rates M.taxYear) (before : Laws J P W Status Rates M.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (now : J → TaxYear → Option Assessment)
    (hnow : TieDues.calendar M ≠ 2 → now = h.assessed) (withheld : List (Withheld J P))
    (estimate : J → TaxYear → ℕ) (e : Array U64 2#usize)
    (o : books.ledger.Owing) (annual : books.ledger.Annual) (month : U32)
    (hm : month.val = TieDues.calendar M) (hY : 1 ≤ M.year) (dc : TieDues.DuesCorr country M h o)
    (pays : ∀ k : Fin 2,
      PaysAs (payingOf k.val) (law (country k)).paying ∧ PaysAs (payingOf k.val) (before (country k)).paying)
    (hw : Closes.withheldV (Figures.rowsOf annual.withheld) =
      some (Withheld.toward withheld (country 0) M.taxYear, Withheld.toward withheld (country 1) M.taxYear))
    (kept : ∀ k : Fin 2, Withheld.toward withheld (country k) M.taxYear.before =
      Withheld.toward h.withheld (country k) M.taxYear.before)
    (hek : ∀ k : Fin 2, (law (country k)).paying.fallsIn M.taxYear M = true →
      (e.val[k.val]!).val = estimate (country k) M.taxYear)
    (capB : ∀ k : Fin 2, TieDues.calendar M = 1 → ∀ cl,
      (TieDues.turned (TieDues.calendar M) o).before.closed = some cl →
        closedCap k.val cl = estimate (country k) M.taxYear.before)
    (fit : -2 ^ 63 ≤ ((Laws.dues M law before h.assessed now estimate h.demanded withheld).map (·.amount)).sum ∧
      ((Laws.dues M law before h.assessed now estimate h.demanded withheld).map (·.amount)).sum < 2 ^ 63) :
    ∃ (v : I64) (o' o1 : books.ledger.Owing) (w : Array U64 2#usize) (d0 d1 : ℤ),
      books.ledger.fall_due o annual month e = Result.ok (.Ok v, o') ∧
      v.val = ((Laws.dues M law before h.assessed now estimate h.demanded withheld).map (·.amount)).sum ∧
      (∀ k : Fin 2, (w.val[k.val]!).val = Withheld.toward withheld (country k) M.taxYear) ∧
      CountryStep (TieDues.calendar M) e w 0 (prepared o (TieDues.calendar M)) o1 d0 ∧
      CountryStep (TieDues.calendar M) e w 1 o1 o' d1 := by
  have hs := fall_due_dues country bij M law before h now hnow withheld estimate e o annual month hm hY dc pays
    hw kept hek capB
  cases hf : books.ledger.fall_due o annual month e with
  | ret x =>
    rw [hf] at hs
    obtain ⟨w, o1, d0, d1, hwk, s0, s1, hsum, -, hok⟩ := (WP.spec_ok _).mp hs
    rw [← hsum] at hok
    obtain ⟨v, hv, hvv⟩ := hok fit.1 fit.2
    obtain ⟨r, o'⟩ := x
    simp only at hv s1
    subst hv
    rw [hm] at s0 s1
    exact ⟨v, o', o1, w, d0, d1, rfl, hvv, hwk, s0, s1⟩
  | vis e k => rw [hf] at hs; simp [WP.spec_vis] at hs
  | div => rw [hf] at hs; simp at hs

/-! ## 4. The tax owing after the month's dues -/

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- **The two countries' steps, seen from one**: country `k`'s step goes from an owing that agrees at `k`
with the owing before both, to one that agrees at `k` with the owing after both. -/
theorem CountryStep.at {c : ℕ} {e w : Array U64 2#usize} {T o1 o' : books.ledger.Owing} {d0 d1 : ℤ}
    (s0 : CountryStep c e w 0 T o1 d0) (s1 : CountryStep c e w 1 o1 o' d1) (k : Fin 2) :
    ∃ (Pw Q : books.ledger.Owing) (d : ℤ), SameAt k.val Pw T ∧ CountryStep c e w k.val Pw Q d ∧
      SameAt k.val o' Q := by
  rcases TieDues.fin2 k with rfl | rfl
  · exact ⟨T, o1, d0, SameAt.refl _ _, s0, CountryStep.same s1 0 (by decide)⟩
  · exact ⟨o1, o', d1, CountryStep.same s0 1 (by decide), s1, SameAt.refl _ _⟩

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- **A country's step keeps** each year's bases, assessment and close, and this year's balances. -/
theorem CountryStep.keeps {m : ℕ} {e w : Array U64 2#usize} {c : ℕ} {P Q : books.ledger.Owing} {d : ℤ}
    (st : CountryStep m e w c P Q d) :
    Q.before.base = P.before.base ∧ Q.before.assessed = P.before.assessed ∧
      Q.before.closed = P.before.closed ∧ Q.this.base = P.this.base ∧ Q.this.assessed = P.this.assessed ∧
      Q.this.closed = P.this.closed ∧ Q.this.settled = P.this.settled := by
  have br := st.before_rest
  have tr := st.this_rest
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [br]
  · rw [br]
  · rw [br]
  · rw [tr]
  · rw [tr]
  · rw [tr]
  · rw [tr]

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- After country `c`'s step, its balance of the year before has fallen due if it had or if it fell due
in the step. -/
theorem CountryStep.settled_at {m : ℕ} {e w : Array U64 2#usize} {c : ℕ} {P Q : books.ledger.Owing} {d : ℤ}
    (st : CountryStep m e w c P Q d) (hc : c < 2) :
    Q.before.settled.val[c]! = (balanceDue P.before c m || P.before.settled.val[c]!) := by
  have hl : P.before.settled.val.length = 2 := P.before.settled.property
  simp only [List.getElem!_eq_getElem?_getD, st.settled]
  split
  · next hb => rw [List.getElem?_set_self (by omega), hb]; rfl
  · next hb => simp [hb]

omit [DecidableEq P] [DecidableEq Sec] in
/-- **On account, a month's dues are its instalments**: its balances are not on account. -/
theorem onAccount_dues [FinEnum J] (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (was now : J → TaxYear → Option Assessment) (estimate : J → TaxYear → ℕ)
    (demanded : List (TaxDue J)) (withheld : List (Withheld J P)) (j : J) (Y : TaxYear) :
    TaxDue.onAccount (Laws.dues M law before was now estimate demanded withheld) j Y =
      TaxDue.onAccount (Laws.instalments M law before now estimate demanded withheld) j Y := by
  show TaxDue.onAccount (_ ++ _) j Y = _
  rw [TaxDue.onAccount_append, balances_eq]
  suffices z : TaxDue.onAccount ((FinEnum.toList J).filterMap
      (balOpt M before was now (demanded ++ Laws.instalments M law before now estimate demanded withheld) withheld)) j Y = 0 by
    omega
  unfold TaxDue.onAccount
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro d hd
    obtain ⟨j', -, hj'⟩ := List.mem_filterMap.mp hd
    have hb : d.balance = true := by
      unfold balOpt at hj'
      cases hn : now j' M.taxYear.before with
      | none => rw [hn] at hj'; cases hj'
      | some a =>
        rw [hn] at hj'
        simp only [Option.bind_some] at hj'
        split at hj'
        · cases hj'; rfl
        · cases hj'
    simp [hb]

omit [DecidableEq P] [DecidableEq Sec] in
/-- **A month's dues demand nothing on account of a later year.** -/
theorem onAccount_dues_later [FinEnum J] (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (was now : J → TaxYear → Option Assessment) (estimate : J → TaxYear → ℕ)
    (demanded : List (TaxDue J)) (withheld : List (Withheld J P)) (j : J) (Y : TaxYear)
    (hY : M.taxYear.year < Y.year) :
    TaxDue.onAccount (Laws.dues M law before was now estimate demanded withheld) j Y = 0 := by
  rw [onAccount_dues, instalments_eq, onAccount_flatMap]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨j', -, rfl⟩ := List.mem_map.mp hx
  rw [TaxDue.onAccount_append, onAccount_one _ _ _ dueIn_mem, onAccount_one _ _ _ dueIn_mem]
  have h1 : M.taxYear.before ≠ Y := fun e => by
    have := congrArg TaxYear.year e; simp only [TaxYear.before] at this; omega
  have h2 : M.taxYear ≠ Y := fun e => by rw [e] at hY; omega
  simp [h1, h2]

/-- **The tax owing after the month's dues stands for the household's tax at the month's end**
(`TieDues.DuesAt`), in a month that assesses nothing (the year before's assessments are the household's after as
before, and the month is not February, when the ledger assesses): `fall_due`'s steps (`CountryStep`), from
an owing that stands for the household `h`, leave one that stands for a household `h'` with the same
assessments that was demanded on account what `h` was and what the month's dues demanded on account
(`Laws.dues`, on `h'`'s withholding), and withheld toward the year before what `h` had (`kept`). Taken as
for `fall_due_dues`, with `h'`'s instalments toward each year fitting `u64`. -/
theorem DuesCorr.posted [FinEnum J] (country : Fin 2 → J) (M : Month) (law : Laws J P W Status Rates M.taxYear)
    (before : Laws J P W Status Rates M.taxYear.before) (h h' : Household J P (Fin N) Sec W Status Item Carry)
    (estimate : J → TaxYear → ℕ) (o o1 o' : books.ledger.Owing) (e w : Array U64 2#usize) (d0 d1 : ℤ)
    (hY : 1 ≤ M.year) (c2 : TieDues.calendar M ≠ 2)
    (dc : TieDues.DuesCorr country M h o)
    (s0 : CountryStep (TieDues.calendar M) e w 0 (prepared o (TieDues.calendar M)) o1 d0)
    (s1 : CountryStep (TieDues.calendar M) e w 1 o1 o' d1)
    (pays : ∀ k : Fin 2,
      PaysAs (payingOf k.val) (law (country k)).paying ∧ PaysAs (payingOf k.val) (before (country k)).paying)
    (hwk : ∀ k : Fin 2, (w.val[k.val]!).val = Withheld.toward h'.withheld (country k) M.taxYear)
    (kept : ∀ k : Fin 2, Withheld.toward h'.withheld (country k) M.taxYear.before =
      Withheld.toward h.withheld (country k) M.taxYear.before)
    (hek : ∀ k : Fin 2, (law (country k)).paying.fallsIn M.taxYear M = true →
      (e.val[k.val]!).val = estimate (country k) M.taxYear)
    (capB : ∀ k : Fin 2, TieDues.calendar M = 1 → ∀ cl,
      (TieDues.turned (TieDues.calendar M) o).before.closed = some cl →
        closedCap k.val cl = estimate (country k) M.taxYear.before)
    (assessed : h'.assessed = h.assessed)
    (hdem : ∀ j Y, TaxDue.onAccount h'.demanded j Y = TaxDue.onAccount h.demanded j Y +
      TaxDue.onAccount (Laws.dues M law before h.assessed h.assessed estimate h.demanded h'.withheld) j Y)
    (fits : ∀ k : Fin 2, TaxDue.onAccount h'.demanded (country k) M.taxYear.before ≤ 2 ^ 64 - 1 ∧
      TaxDue.onAccount h'.demanded (country k) M.taxYear ≤ 2 ^ 64 - 1) :
    TieDues.DuesAt country (TieDues.calendar M + 1) M.taxYear h' o' := by
  have hp : prepared o (TieDues.calendar M) = TieDues.turned (TieDues.calendar M) o := by
    unfold prepared turnedL TieDues.turned; simp [c2]
  rw [hp] at s0
  have t2 : TieDues.turned (TieDues.calendar M + 1) o' = o' := by
    have : TieDues.calendar M + 1 ≠ 1 := by unfold TieDues.calendar; omega
    unfold TieDues.turned; simp only [this, ↓reduceIte]
  have ins := onAccount_dues M law before h.assessed h.assessed estimate h.demanded h'.withheld
  obtain ⟨b1, a1, c1, tb1, ta1, tc1, ts1⟩ := CountryStep.keeps s1
  obtain ⟨b0, a0, c0, tb0, ta0, tc0, ts0⟩ := CountryStep.keeps s0
  have dB : ∀ k : Fin 2, (o'.before.demanded.val[k.val]!).val =
      TaxDue.onAccount h'.demanded (country k) M.taxYear.before := by
    intro k
    obtain ⟨Pw, Q, d, sP, st, sQ⟩ := CountryStep.at s0 s1 k
    have f := (fits k).1
    rw [hdem, ins] at f ⊢
    rw [sQ.bdem, st.before_demanded, sP.bdem, dc.before.demanded k,
      inst_before_tie country M law before h h'.withheld estimate o k Pw hY sP dc (pays k).2 (kept k) (capB k)]
    exact Nat.min_eq_right f
  have dT : ∀ k : Fin 2, (o'.this.demanded.val[k.val]!).val =
      TaxDue.onAccount h'.demanded (country k) M.taxYear := by
    intro k
    obtain ⟨Pw, Q, d, sP, st, sQ⟩ := CountryStep.at s0 s1 k
    have f := (fits k).2
    rw [hdem, ins] at f ⊢
    rw [sQ.tdem, st.this_demanded, sP.tdem, dc.this.demanded k,
      inst_this_tie country M law before h h'.withheld estimate o e w k Pw hY sP dc (pays k).1 (hwk k) (hek k)]
    exact Nat.min_eq_right f
  have dS : ∀ k : Fin 2, o'.before.settled.val[k.val]! = true ↔
      (o'.before.assessed = true ∧ 4 < TieDues.calendar M + 1) := by
    intro k
    obtain ⟨Pw, Q, d, sP, st, sQ⟩ := CountryStep.at s0 s1 k
    rw [sQ.bsettled, CountryStep.settled_at st k.isLt, sP.balanceDue, sP.bsettled, a1, a0]
    have hst := dc.settled k
    have hcl := dc.before.closed
    unfold DuesFall.balanceDue
    rw [payingOf_due]
    cases hA : (TieDues.turned (TieDues.calendar M) o).before.assessed
    · rw [hA] at hst
      simp only [Bool.false_eq_true, false_and, iff_false] at hst
      simp [hst]
    · rw [hA] at hst hcl
      obtain ⟨cl, hcl⟩ := Option.isSome_iff_exists.mp (hcl rfl)
      rw [hcl]
      simp only [true_and] at hst
      cases hS : (TieDues.turned (TieDues.calendar M) o).before.settled.val[k.val]!
      · rw [hS] at hst
        simp only [Bool.false_eq_true, false_iff, not_lt] at hst
        simp only [Bool.not_false, Bool.true_and, Option.isSome_some, Bool.and_true, Bool.or_false,
          decide_eq_true_eq, true_and]
        omega
      · rw [hS] at hst
        have := hst.mp rfl
        simp only [Bool.or_true, true_and, true_iff]
        omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [t2]
    refine ⟨dB, fun k => ?_, fun k => ?_, fun hA => ?_⟩
    · rw [b1, b0, dc.before.base k, assessed]
    · rw [a1, a0, dc.before.assessed k, assessed]
    · rw [c1, c0]; exact dc.before.closed (by rw [← a0, ← a1]; exact hA)
  · rw [t2]
    refine ⟨dT, fun k => ?_, fun k => ?_, fun hA => ?_⟩
    · rw [tb1, tb0, dc.this.base k, assessed]
    · rw [ta1, ta0, dc.this.assessed k, assessed]
    · rw [tc1, tc0]; exact dc.this.closed (by rw [← ta0, ← ta1]; exact hA)
  · intro k; rw [t2]; exact dS k
  · intro k; rw [t2, ts1, ts0]; exact dc.unsettled k
  · intro h2
    rw [t2, a1, a0]
    exact dc.assessable (by omega)
  · intro h3
    rw [t2, a1, a0]
    exact dc.assessed_late (by omega)
  · rw [t2, c1, c0]
    exact dc.closed_before
  · intro k cl hcl
    rw [t2, c1, c0] at hcl
    rw [kept k]
    exact dc.closed_withheld k cl hcl
  · intro k cl hcl a ha
    rw [t2, c1, c0] at hcl
    rw [kept k]
    exact dc.closed_left k cl hcl a (by rw [← assessed]; exact ha)
  · intro cl hcl
    rw [t2, c1, c0] at hcl
    exact dc.closed_from cl hcl
  · rw [t2, ta1, ta0]; exact dc.this_open
  · intro j Y' hY'
    obtain ⟨l1, l2⟩ := dc.later j Y' hY'
    refine ⟨by rw [assessed]; exact l1, ?_⟩
    rw [hdem, l2, onAccount_dues_later M law before _ _ _ _ _ j Y' hY']

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- **A country's step in February keeps what each year demanded and the balances.** -/
theorem CountryStep.february_keeps {e w : Array U64 2#usize} {c : ℕ} {P Q : books.ledger.Owing} {d : ℤ}
    (st : CountryStep 2 e w c P Q d) :
    (Q.before.demanded.val[c]!).val = (P.before.demanded.val[c]!).val ∧
      (Q.this.demanded.val[c]!).val = (P.this.demanded.val[c]!).val ∧
      Q.before.settled.val = P.before.settled.val := by
  obtain ⟨ib, it, bd⟩ := february_parts P e w c
  have b1 : (P.before.demanded.val[c]!).val < 2 ^ 64 := (P.before.demanded.val[c]!).hBounds
  have b2 : (P.this.demanded.val[c]!).val < 2 ^ 64 := (P.this.demanded.val[c]!).hBounds
  refine ⟨?_, ?_, ?_⟩
  · rw [st.before_demanded, ib]; simp only [Nat.add_zero]; omega
  · rw [st.this_demanded, it]; simp only [Nat.add_zero]; omega
  · have e := st.settled
    rw [bd] at e
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    exact e

/-- **The tax owing after February stands for the household's tax in March**, the year before assessed:
`fall_due`'s steps (`CountryStep`), from an owing that stands for the household `h` in February, assess the
closed year before and leave one that stands for a household `h'` whose assessments are `h`'s with the
year before's, `r`, recorded, that was demanded on account of each year what `h` was and withheld
toward the year before what `h` had (`kept`). Taken: the year is after the first two; the law of the
year before is today's law indexed (`IndexedLaw.TodaysLawIndexed`), the ledger's tax the close was made
from giving `r`; and each country's tax left of `r` fits `i64`. -/
theorem DuesCorr.assessing [FinEnum J] (country : Fin 2 → J) (M : Month)
    (h h' : Household J P (Fin N) Sec W Status Item Carry) (r : J → Assessment)
    (o o1 o' : books.ledger.Owing) (e w : Array U64 2#usize) (d0 d1 : ℤ)
    (hY : 2 ≤ M.year) (c2 : TieDues.calendar M = 2) (dc : TieDues.DuesCorr country M h o)
    (s0 : CountryStep 2 e w 0 (prepared o 2) o1 d0) (s1 : CountryStep 2 e w 1 o1 o' d1)
    (kept : ∀ k : Fin 2, Withheld.toward h'.withheld (country k) M.taxYear.before =
      Withheld.toward h.withheld (country k) M.taxYear.before)
    (assessed : ∀ j Y, h'.assessed j Y = if Y = M.taxYear.before then some (r j) else h.assessed j Y)
    (hdem : ∀ k : Fin 2,
      TaxDue.onAccount h'.demanded (country k) M.taxYear.before =
        TaxDue.onAccount h.demanded (country k) M.taxYear.before ∧
      TaxDue.onAccount h'.demanded (country k) M.taxYear = TaxDue.onAccount h.demanded (country k) M.taxYear)
    (indexed : ∀ cl, o.before.closed = some cl →
      ∃ tax level, IndexedLaw.ClosedFrom cl tax level ∧ IndexedLaw.TodaysLawIndexed country r tax level)
    (left_fits : ∀ k : Fin 2,
      -2 ^ 63 ≤ ((r (country k)).due : ℤ) - (r (country k)).refund -
        Withheld.toward h.withheld (country k) M.taxYear.before ∧
      ((r (country k)).due : ℤ) - (r (country k)).refund -
        Withheld.toward h.withheld (country k) M.taxYear.before < 2 ^ 63)
    (hdemL : ∀ j Y, M.taxYear.year < Y.year → TaxDue.onAccount h'.demanded j Y = TaxDue.onAccount h.demanded j Y) :
    TieDues.DuesAt country (TieDues.calendar M + 1) M.taxYear h' o' := by
  have t1 : TieDues.turned (TieDues.calendar M) o = o := by
    unfold TieDues.turned; rw [c2]; simp
  have t2 : TieDues.turned (TieDues.calendar M + 1) o' = o' := by
    unfold TieDues.turned; rw [c2]; simp
  have hb := dc.before
  have ht := dc.this
  have hst := dc.settled
  have hun := dc.unsettled
  have hcw := dc.closed_withheld
  have hop := dc.this_open
  have hna := dc.assessable (by omega)
  have hcs := dc.closed_before
  rw [t1] at hb ht hst hun hcw hna hcs hop
  obtain ⟨cl, hcl⟩ := Option.isSome_iff_exists.mp hcs
  have hp : prepared o 2 =
      (⟨{ o.before with assessed := true }, { o.this with base := cl.next }⟩ : books.ledger.Owing) := by
    unfold prepared turnedL; simp [hna, hcl]
  rw [hp] at s0
  obtain ⟨b1, a1, c1, tb1, ta1, tc1, ts1⟩ := CountryStep.keeps s1
  obtain ⟨b0, a0, c0, tb0, ta0, tc0, ts0⟩ := CountryStep.keeps s0
  simp only at b0 a0 c0 tb0 ta0 tc0 ts0
  obtain ⟨tax, level, hfrom, hi⟩ := indexed cl hcl
  have hYb : M.taxYear.before.before ≠ M.taxYear.before := by
    intro e
    have := congrArg TaxYear.year e
    simp only [TaxYear.before, Month.taxYear] at this
    omega
  have hYt : M.taxYear ≠ M.taxYear.before := (year_ne (by omega)).symm
  have keepD : ∀ k : Fin 2, (o'.before.demanded.val[k.val]!).val = (o.before.demanded.val[k.val]!).val ∧
      (o'.this.demanded.val[k.val]!).val = (o.this.demanded.val[k.val]!).val ∧
      o'.before.settled.val[k.val]! = o.before.settled.val[k.val]! := by
    intro k
    obtain ⟨Pw, Q, d, sP, st, sQ⟩ := CountryStep.at s0 s1 k
    obtain ⟨e1, e2, e3⟩ := CountryStep.february_keeps st
    refine ⟨?_, ?_, ?_⟩
    · rw [sQ.bdem, e1, sP.bdem]
    · rw [sQ.tdem, e2, sP.tdem]
    · rw [sQ.bsettled, e3]; exact sP.bsettled
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [t2]
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun _ => ?_⟩
    · rw [(keepD k).1, hb.demanded k, (hdem k).1]
    · rw [b1, b0, hb.base k, assessed]; simp only [hYb, ↓reduceIte]
    · rw [a1, a0, assessed]; simp
    · rw [c1, c0, hcl]; rfl
  · rw [t2]
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun hA => ?_⟩
    · rw [(keepD k).2.1, ht.demanded k, (hdem k).2]
    · rw [tb1, tb0, assessed]
      simp only [↓reduceIte, Option.elim]
      exact (IndexedLaw.TodaysLawIndexed.closed hi hfrom k).1
    · rw [ta1, ta0, ht.assessed k, assessed]; simp only [hYt, ↓reduceIte]
    · rw [tc1, tc0]; exact ht.closed (by rw [← ta0, ← ta1]; exact hA)
  · intro k
    rw [t2, (keepD k).2.2, hst k, c2, a1, a0]
    simp
  · intro k; rw [t2, ts1, ts0]; exact hun k
  · intro h2; rw [c2] at h2; omega
  · intro _; rw [t2, a1, a0]
  · rw [t2, c1, c0, hcl]; rfl
  · intro k cl' hcl'
    rw [t2, c1, c0, hcl] at hcl'
    cases hcl'
    rw [kept k]
    exact hcw k cl hcl
  · intro k cl' hcl' a ha
    rw [t2, c1, c0, hcl] at hcl'
    cases hcl'
    rw [assessed] at ha
    simp only [↓reduceIte, Option.some.injEq] at ha
    subst ha
    rw [kept k]
    have cw := hcw k cl hcl
    obtain ⟨-, hl⟩ := IndexedLaw.TodaysLawIndexed.closed hi hfrom k
    rw [cw] at hl
    exact hl (left_fits k).1 (left_fits k).2
  · intro cl' hcl'
    rw [t2, c1, c0, hcl] at hcl'
    cases hcl'
    exact ⟨tax, level, hfrom⟩
  · rw [t2, ta1, ta0]; exact hop
  · intro j Y' hY'
    obtain ⟨l1, l2⟩ := dc.later j Y' hY'
    have hne : Y' ≠ M.taxYear.before := fun e => by
      rw [e] at hY'; simp only [TaxYear.before] at hY'; omega
    refine ⟨by rw [assessed]; simp only [hne, ↓reduceIte]; exact l1, ?_⟩
    rw [hdemL j Y' hY', l2]

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- **A closed year's estimate is the household's**, under the forecast's assumption about its law: of a
close made from the ledger's tax (`ClosedFrom`), what `closedCap` reads of country `k` is the
assessment's tax less its refund and, unless the law counts withholding toward the instalments, less
what was withheld toward it (`Household.estimate`'s reading), the tax left fitting `i64` and the tax
`u64`. -/
theorem closedCap_estimate (country : Fin 2 → J) (a : J → Assessment) (p : Paying) (k : Fin 2)
    (cl : books.ledger.Closing) (tax : books.ledger.Tax) (level W : ℕ)
    (hi : IndexedLaw.TodaysLawIndexed country a tax level) (hf : IndexedLaw.ClosedFrom cl tax level)
    (hw : (cl.withheld.val[k.val]!).val = W) (pays : PaysAs (payingOf k.val) p)
    (lf : -2 ^ 63 ≤ ((a (country k)).due : ℤ) - (a (country k)).refund - W ∧
      ((a (country k)).due : ℤ) - (a (country k)).refund - W < 2 ^ 63)
    (cf : ((a (country k)).due : ℤ) - (a (country k)).refund < 2 ^ 64) :
    closedCap k.val cl = (a (country k)).due - (a (country k)).refund - if p.countsWithheld then 0 else W := by
  obtain ⟨-, hl⟩ := IndexedLaw.TodaysLawIndexed.closed hi hf k
  rw [hw] at hl
  have e := hl lf.1 lf.2
  unfold closedCap
  rw [e, hw, ← pays.counts]
  cases (payingOf k.val).counts_withheld
  · simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [↓reduceIte]
    omega

/-- **The ledger's estimate of this year's tax, read as the step's**: in a month in which an instalment of
the month's year falls, the household's estimate as the month began (`Household.estimate`) is the step's
(`Household.estimates`) of the year. -/
theorem estimate_this {Election : Type} [FinEnum J] [FinEnum P] (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (M : Month) (law : Laws J P W Status Rates M.taxYear) (before : Laws J P W Status Rates M.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (el : Election) (country : Fin 2 → J) (e : Array U64 2#usize)
    (hek : ∀ k : Fin 2, (law (country k)).paying.fallsIn M.taxYear M = true →
      (e.val[k.val]!).val = Household.estimate assess M.taxYear law h el (country k)) :
    ∀ k : Fin 2, (law (country k)).paying.fallsIn M.taxYear M = true →
      (e.val[k.val]!).val = Household.estimates assess M law before h el (country k) M.taxYear :=
  fun k hf => by rw [hek k hf]; simp [Household.estimates, hf]

/-- **In January, the year before's close's estimate is the step's**, the close being the year before's
assessment (`TieDues.Awaiting`), its tax fitting (`fits_jan`): the household's estimate of that year
(`Household.estimates`), from a tax owing that stands for it (`TieDues.DuesCorr`). -/
theorem estimate_before {Election : Type} [FinEnum J] [FinEnum P]
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (M : Month) (law : Laws J P W Status Rates M.taxYear) (before : Laws J P W Status Rates M.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (el : Election) (country : Fin 2 → J)
    (ow : books.ledger.Owing) (hY : 1 ≤ M.year) (dc : TieDues.DuesCorr country M h ow)
    (pays : ∀ k : Fin 2, PaysAs (payingOf k.val) (before (country k)).paying)
    (aw : TieDues.Awaiting country assess M h ow)
    (fits_jan : TieDues.calendar M = 1 → ∀ k : Fin 2,
      -2 ^ 63 ≤ (((assess M.taxYear.before before h el).tax (country k)).due : ℤ) -
        ((assess M.taxYear.before before h el).tax (country k)).refund -
        Withheld.toward h.withheld (country k) M.taxYear.before ∧
      (((assess M.taxYear.before before h el).tax (country k)).due : ℤ) -
        ((assess M.taxYear.before before h el).tax (country k)).refund -
        Withheld.toward h.withheld (country k) M.taxYear.before < 2 ^ 63 ∧
      (((assess M.taxYear.before before h el).tax (country k)).due : ℤ) -
        ((assess M.taxYear.before before h el).tax (country k)).refund < 2 ^ 64) :
    ∀ k : Fin 2, TieDues.calendar M = 1 → ∀ cl,
      (TieDues.turned (TieDues.calendar M) ow).before.closed = some cl →
        closedCap k.val cl = Household.estimates assess M law before h el (country k) M.taxYear.before := by
  intro k c1 cl hcl
  have hne := year_ne hY
  have ht : (TieDues.turned (TieDues.calendar M) ow).before.closed = ow.this.closed := by
    unfold TieDues.turned; rw [c1]; rfl
  obtain ⟨tax, level, hfrom, hi⟩ := aw (by omega) cl hcl
  have cw := dc.closed_withheld k cl hcl
  rw [ht] at hcl
  simp only [Household.estimates, hne, ↓reduceIte, Household.estimate]
  obtain ⟨f1, f2, f3⟩ := fits_jan c1 k
  exact closedCap_estimate country _ _ k cl tax level _ (hi before el)
    hfrom cw (pays k) ⟨f1, f2⟩ f3

/-- **The correspondence carries over a month with fresh dues** to the household the specification's
month gives, at the month's end, February's assessing the year before: `fall_due`'s steps leave a tax
owing that stands for it. Taken as for `DuesCorr.posted`, the withholding the ledger reads being the
household's after the month, and nothing of the month's withheld toward the year before; the law
assessing in February only (`hassess`); the ledger's estimate `e` of this year's tax being the household's
as the month began (`hek`); in January and February, the year before's close its assessment
(`TieDues.Awaiting`), in January its tax fitting (`fits_jan`), so that its close's estimate is the
household's; and, in February, as for `DuesCorr.assessing`, of the assessment the month makes. -/
theorem step_posted [FinEnum J] [FinEnum P] {Election : Type}
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (M : Month)
    (law : Laws J P W Status Rates M.taxYear) (before : Laws J P W Status Rates M.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (country : Fin 2 → J)
    (ow o1 ow' : books.ledger.Owing) (e w : Array U64 2#usize) (d0 d1 : ℤ)
    (hY : 2 ≤ M.year)
    (hassess : Laws.assessing M before = decide (TieDues.calendar M = 2)) (dc : TieDues.DuesCorr country M h ow)
    (s0 : CountryStep (TieDues.calendar M) e w 0 (prepared ow (TieDues.calendar M)) o1 d0)
    (s1 : CountryStep (TieDues.calendar M) e w 1 o1 ow' d1)
    (pays : ∀ k : Fin 2,
      PaysAs (payingOf k.val) (law (country k)).paying ∧ PaysAs (payingOf k.val) (before (country k)).paying)
    (hwk : ∀ k : Fin 2, (w.val[k.val]!).val =
      Withheld.toward (step plans identical assess M law before h a o).1.withheld (country k) M.taxYear)
    (kept : ∀ k : Fin 2,
      Withheld.toward (step plans identical assess M law before h a o).2.withheld (country k) M.taxYear.before = 0)
    (fits : ∀ k : Fin 2,
      TaxDue.onAccount (step plans identical assess M law before h a o).1.demanded (country k) M.taxYear.before ≤
        2 ^ 64 - 1 ∧
      TaxDue.onAccount (step plans identical assess M law before h a o).1.demanded (country k) M.taxYear ≤
        2 ^ 64 - 1)
    (hek : ∀ k : Fin 2, (law (country k)).paying.fallsIn M.taxYear M = true →
      (e.val[k.val]!).val = Household.estimate assess M.taxYear law h a.elections (country k))
    (aw : TieDues.Awaiting country assess M h ow)
    (fits_jan : TieDues.calendar M = 1 → ∀ k : Fin 2,
      -2 ^ 63 ≤ (((assess M.taxYear.before before h a.elections).tax (country k)).due : ℤ) -
        ((assess M.taxYear.before before h a.elections).tax (country k)).refund -
        Withheld.toward h.withheld (country k) M.taxYear.before ∧
      (((assess M.taxYear.before before h a.elections).tax (country k)).due : ℤ) -
        ((assess M.taxYear.before before h a.elections).tax (country k)).refund -
        Withheld.toward h.withheld (country k) M.taxYear.before < 2 ^ 63 ∧
      (((assess M.taxYear.before before h a.elections).tax (country k)).due : ℤ) -
        ((assess M.taxYear.before before h a.elections).tax (country k)).refund < 2 ^ 64)
    (left_fits : TieDues.calendar M = 2 → ∀ k : Fin 2,
      -2 ^ 63 ≤ (((assess M.taxYear.before before h a.elections).tax (country k)).due : ℤ) -
        ((assess M.taxYear.before before h a.elections).tax (country k)).refund -
        Withheld.toward h.withheld (country k) M.taxYear.before ∧
      (((assess M.taxYear.before before h a.elections).tax (country k)).due : ℤ) -
        ((assess M.taxYear.before before h a.elections).tax (country k)).refund -
        Withheld.toward h.withheld (country k) M.taxYear.before < 2 ^ 63) :
    TieDues.DuesAt country (TieDues.calendar M + 1) M.taxYear (step plans identical assess M law before h a o).1 ow' := by
  have hkept : ∀ k : Fin 2,
      Withheld.toward (step plans identical assess M law before h a o).1.withheld (country k) M.taxYear.before =
        Withheld.toward h.withheld (country k) M.taxYear.before := fun k => by
    rw [(step_taxKept plans identical assess M law before h a o).2, TieDues.toward_append, kept k, Nat.add_zero]
  have hek' := estimate_this assess M law before h a.elections country e hek
  have capB := estimate_before assess M law before h a.elections country ow (by omega) dc (fun k => (pays k).2)
    aw fits_jan
  by_cases c2 : TieDues.calendar M = 2
  · rw [c2] at s0 s1
    have ha : Laws.assessing M before = true := by rw [hassess, c2]; rfl
    refine DuesCorr.assessing country M h _ (assess M.taxYear.before before h a.elections).tax ow o1 ow' e w d0 d1
      hY c2 dc s0 s1 hkept (TieDues.step_assessing plans identical assess M law before h a o ha) (fun k => ?_)
      (fun cl hcl => by
        obtain ⟨tax, level, hfrom, hi⟩ := aw (by omega) cl (by unfold TieDues.turned; rw [c2]; exact hcl)
        exact ⟨tax, level, hfrom, hi before a.elections⟩) (left_fits c2) (fun j Y hYl => ?_)
    have ins := fun Y => onAccount_dues M law before h.assessed
      (step plans identical assess M law before h a o).1.assessed
      (Household.estimates assess M law before h a.elections) h.demanded
      (step plans identical assess M law before h a o).1.withheld (country k) Y
    obtain ⟨z1, z2⟩ := february_onAccount M law before (step plans identical assess M law before h a o).1.assessed
      (Household.estimates assess M law before h a.elections) h.demanded
      (step plans identical assess M law before h a o).1.withheld (by omega) c2 (country k) k.val (pays k)
    · refine ⟨?_, ?_⟩
      · rw [TieDues.step_onAccount, ins, z1, Nat.add_zero]
      · rw [TieDues.step_onAccount, ins, z2, Nat.add_zero]
    · rw [TieDues.step_onAccount, onAccount_dues_later M law before _ _ _ _ _ j Y hYl, Nat.add_zero]
  · have ka := TieDues.step_assessed plans identical assess M law before h a o
      (by rw [hassess]; simp [c2])
    refine DuesCorr.posted country M law before h _ (Household.estimates assess M law before h a.elections)
      ow o1 ow' e w d0 d1 (by omega) c2 dc s0 s1 pays hwk hkept hek' capB ka (fun j Y => ?_) fits
    rw [TieDues.step_onAccount, ka]

end Tie

end Merrillfront.Simulator.Ledger.TieFallDue
