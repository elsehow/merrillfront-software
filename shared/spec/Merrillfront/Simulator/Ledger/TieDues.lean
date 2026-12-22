module

public import Merrillfront.Simulator.Ledger.Corr
public import Merrillfront.Simulator.Ledger.IndexedLaw

/-!
# The ledger's tax owing against the household's tax

The ledger keeps what of each of two tax years' tax has fallen due (`ledger::Owing`: the year before's
dues and this year's, `ledger::Dues`); the specification keeps the household's assessments
(`Household.assessed`) and every due toward each year (`Household.demanded`). `DuesCorr` says that the
two stand for each other at the start of a month: what each country's instalments have demanded toward a
year is what the household was demanded on account of it, each base is the year before's assessed base, a
year is assessed exactly when the household's is, and each balance has fallen due exactly when its month
has passed.

* Section 1: the specification's month keeps what it demands on account (`step_onAccount`): what was
  demanded on account of each year after a month is what was before, and what the month demanded; and a
  month that assesses nothing keeps the assessments (`step_assessed`).
* Section 2: `DuesCorr`, and that it holds at the opening (`opening`), gives the ledger's `Dues.Still` in
  a month with no tax day (`DuesCorr.still`), and carries over such a month (`DuesCorr.next`), the
  specification's month among them (`step_next`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieDues

open Merrillfront Merrillfront.Simulator.Ledger

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
  {N : ℕ}

/-! ## 1. What the specification's month keeps -/

section Step

variable [FinEnum J] [FinEnum P]
  {Rates : J → Type} {Election : Type}
  (plans : Plans J W) (identical : J → Sec → Sec → Bool)
  (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
  (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
  (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
  (o : Outside J P (Fin N) Sec W Status Rates Item)

/-- **A month keeps what it demands on account.** What was demanded on account of country `j`'s tax for
`Y` after the month is what was before, and what the month's fresh dues demanded on account of it. -/
theorem step_onAccount (j : J) (Y : TaxYear) :
    let after := (step plans identical assess month law before h a o).1
    TaxDue.onAccount after.demanded j Y =
      TaxDue.onAccount h.demanded j Y +
        TaxDue.onAccount (Laws.dues month law before h.assessed after.assessed h.demanded after.withheld) j Y := by
  intro after
  obtain ⟨-, -, taxes, -⟩ := step_tax plans identical assess month law before h a o
  have kept := (step_taxKept plans identical assess month law before h a o).1
  show TaxDue.onAccount after.demanded j Y = _
  rw [kept, taxes, TaxDue.onAccount_append]

/-- **A month that assesses records the year before's assessment**, keeping the other years'. -/
theorem step_assessing (hassess : Laws.assessing month before = true) (j : J) (Y : TaxYear) :
    (step plans identical assess month law before h a o).1.assessed j Y =
      if Y = month.taxYear.before then some ((assess month.taxYear.before before h a.elections).tax j)
      else h.assessed j Y := by
  obtain ⟨-, -, -, known, -⟩ := step_tax plans identical assess month law before h a o
  rw [known]
  simp only [hassess, ↓reduceIte, Assessed.record]

/-- **A month that assesses nothing keeps the assessments.** -/
theorem step_assessed (hassess : Laws.assessing month before = false) :
    (step plans identical assess month law before h a o).1.assessed = h.assessed := by
  obtain ⟨-, -, -, known, -⟩ := step_tax plans identical assess month law before h a o
  rw [known]
  simp only [hassess, Bool.false_eq_true, ↓reduceIte]
  rfl

end Step

/-! ## 1a. What the specification's month dates -/

section Dating

/-- **The household's records are dated no later than the tax year `Y`**: every payment and every amount
withheld. -/
def Dated (Y : TaxYear) (h : Household J P (Fin N) Sec W Status Item Carry) : Prop :=
  (∀ p ∈ h.paid, p.date.taxYear.year ≤ Y.year) ∧ ∀ w ∈ h.withheld, w.date.taxYear.year ≤ Y.year

/-- **What withdrawals withhold is dated on their day.** -/
theorem withdraw_dated (price : Sec → ℕ) (date : Date) :
    ∀ (ws : List (Withdrawal J (Fin N))) (g : Household J P (Fin N) Sec W Status Item Carry),
      ∀ x ∈ (g.withdraw price date ws).2.2.2.1, x.date = date
  | [], g => by simp [Household.withdraw]
  | w :: rest, g => by
    intro x hx
    unfold Household.withdraw at hx
    split at hx
    · simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [Withdrawal.withholdings, List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, -, _, -, rfl⟩ := hx
        rfl
      · exact withdraw_dated price date rest _ x hx
    · exact withdraw_dated price date rest g x hx

omit [DecidableEq J] in
/-- The payments a history's withdrawals make are dated on their day. -/
theorem drawn_dated (g : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ) (date : Date) :
    ∀ (ops : List (Books.Op J P (Fin N) Sec)), ∀ x ∈ g.drawn (Item := Item) price date ops, x.date = date := by
  intro ops x hx
  simp only [Household.drawn, List.mem_flatMap] at hx
  obtain ⟨op, -, hx⟩ := hx
  cases op with
  | withdraw account amount =>
    simp only [List.mem_map] at hx
    obtain ⟨_, -, rfl⟩ := hx
    rfl
  | _ => simp at hx

/-- **What withdrawals pay is dated on their day.** -/
theorem withdraw_paid_dated (price : Sec → ℕ) (date : Date) :
    ∀ (ws : List (Withdrawal J (Fin N))) (g : Household J P (Fin N) Sec W Status Item Carry),
      ∀ x ∈ (g.withdraw price date ws).2.2.1, x.date = date
  | [], g => by simp [Household.withdraw]
  | w :: rest, g => by
    intro x hx
    unfold Household.withdraw at hx
    split at hx
    · simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact drawn_dated g price date _ x hx
      · exact withdraw_paid_dated price date rest _ x hx
    · exact withdraw_paid_dated price date rest g x hx

/-- **What contributions pay is dated on their day.** -/
theorem contribute_dated (date : Date) :
    ∀ (cs : List (Contribution (Fin N))) (g : Household J P (Fin N) Sec W Status Item Carry),
      ∀ x ∈ (g.contribute date cs).2.2.1, x.date = date
  | [], g => by simp [Household.contribute]
  | c :: rest, g => by
    intro x hx
    simp only [Household.contribute, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨_, -, rfl⟩ | hx
    · rfl
    · exact contribute_dated date rest _ x hx

omit [DecidableEq J] in
/-- **What is given in cash is dated on its day.** -/
theorem cashGifts_dated (g : Household J P (Fin N) Sec W Status Item Carry) (date : Date) :
    ∀ (e r : ℕ) (ops : List (Books.Op J P (Fin N) Sec)), ∀ x ∈ g.cashGifts (Item := Item) date e r ops, x.date = date
  | _, _, [] => by simp [Household.cashGifts]
  | e, r, op :: rest => by
    intro x hx
    cases op with
    | withdraw account amount =>
      simp only [Household.cashGifts, List.mem_append] at hx
      rcases hx with hx | hx
      · unfold Household.giftFrom at hx
        split at hx
        · simp at hx
        · simp only [List.mem_map] at hx
          obtain ⟨_, -, rfl⟩ := hx
          rfl
      · exact cashGifts_dated g date _ _ rest x hx
    | _ => simp only [Household.cashGifts] at hx; exact cashGifts_dated g date _ _ rest x hx

/-- **What is received is dated on the day of its pay or its payout**, and what is withheld from it on
the day of its pay. -/
theorem receive_dated [FinEnum (Fin N)] (g : Household J P (Fin N) Sec W Status Item Carry)
    (pays : List (Pay J P (Fin N) Item)) (payouts : List (Payout Sec Item)) (Y : TaxYear)
    (hp : ∀ p ∈ pays, p.date.taxYear = Y) (hpo : ∀ x ∈ payouts, x.date.taxYear = Y) :
    (∀ x ∈ (g.receive pays payouts).2.2.1, x.date.taxYear = Y) ∧
      ∀ w ∈ (g.receive pays payouts).2.2.2, w.date.taxYear = Y := by
  refine ⟨fun x hx => ?_, fun w hw => ?_⟩
  · simp only [Household.receive, List.mem_append, List.mem_map, List.mem_flatMap] at hx
    rcases hx with ⟨p, hpm, rfl⟩ | ⟨y, hy, hx⟩
    · exact hp p hpm
    · simp only [Household.earnings, List.mem_flatMap, List.mem_map] at hx
      obtain ⟨_, -, _, -, rfl⟩ := hx
      exact hpo y hy
  · simp only [Household.receive, List.mem_flatMap, Pay.withholdings, List.mem_map] at hw
    obtain ⟨p, hpm, _, -, rfl⟩ := hw
    exact hp p hpm

omit [DecidableEq P] [DecidableEq Sec] in
theorem taxYear_of_toMonth {d : Date} {month : Month} (h : d.toMonth = month) : d.taxYear = month.taxYear := by
  rw [← Date.taxYear_toMonth, h]

/-- **A month's records are dated in its tax year**, when its pays and payouts are: what the month
contributes and withdraws is dated on the action's date, made only when that is in the month; what is drawn
and given, on the action's day of the month; what is received, on its pay's or payout's day. So a household
whose records are dated no later than the month's tax year still is after the month. -/
theorem step_dated [FinEnum J] [FinEnum P] {Rates : J → Type} {Election : Type}
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (hp : ∀ p ∈ o.pays, p.date.taxYear = month.taxYear) (hpo : ∀ x ∈ o.payouts, x.date.taxYear = month.taxYear)
    (d : Dated month.taxYear h) :
    Dated month.taxYear (step plans identical assess month law before h a o).1 := by
  let assessed := if Laws.assessing month before then some (assess month.taxYear.before before h a.elections) else none
  let known := Assessed.record month assessed h.assessed
  let early : Date → Bool := fun d => decide (d.days ≤ (a.day month).days)
  let order := h.funding plans a.funding
  let traded := h.executeBasket law identical month o.quote o.permissions plans a o.counted
  let basket := traded.getD (h, [])
  let given := basket.1.contribute a.date (a.contributionsIn month)
  let taken := given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))
  let income := taken.1.receive (o.pays.filter (early ·.date)) (o.payouts.filter (early ·.date))
  let later := (o.pays.filter (!early ·.date), o.payouts.filter (!early ·.date))
  let withheld := h.withheld ++ (taken.2.2.2.1 ++ income.2.2.2 ++ later.1.flatMap Pay.withholdings)
  let dues := Laws.dues month law before h.assessed known h.demanded withheld
  let first := income.1.payTax order taken.1.books.holdings.cash (Household.sourcesOf income.2.1) a.refundTo
    (h.owed + (dues.map (·.amount)).sum)
  let spent := first.1.spendFrom order taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
    (h.plan.essentials month + a.flexible) a.spending
  let received := spent.1.receive later.1 later.2
  have hpaid : (step plans identical assess month law before h a o).1.paid = h.paid ++
      (given.2.2.1 ++ taken.2.2.1 ++ income.2.2.1 ++
        income.1.drawn (o.quote (a.day month)) (a.day month) first.2.1 ++
        first.1.drawn (o.quote (a.day month)) (a.day month) spent.2.1 ++
        first.1.cashGifts (a.day month) (h.plan.essentials month) (min a.charity a.flexible) spent.2.1 ++
        received.2.2.1) := rfl
  have hwith : (step plans identical assess month law before h a o).1.withheld = withheld := rfl
  have hday : (a.day month).taxYear = month.taxYear := taxYear_of_toMonth (a.day_toMonth month).1
  have hpE : ∀ p ∈ o.pays.filter (early ·.date), p.date.taxYear = month.taxYear :=
    fun p hm => hp p (List.mem_filter.mp hm).1
  have hpL : ∀ p ∈ later.1, p.date.taxYear = month.taxYear := fun p hm => hp p (List.mem_filter.mp hm).1
  have hoE : ∀ x ∈ o.payouts.filter (early ·.date), x.date.taxYear = month.taxYear :=
    fun x hm => hpo x (List.mem_filter.mp hm).1
  have hoL : ∀ x ∈ later.2, x.date.taxYear = month.taxYear := fun x hm => hpo x (List.mem_filter.mp hm).1
  have rI := receive_dated taken.1 _ _ month.taxYear hpE hoE
  have rL := receive_dated spent.1 later.1 later.2 month.taxYear hpL hoL
  have hact : ∀ x : Date, x = a.date →
      (a.contributionsIn month ≠ [] ∨ a.withdrawals.filter (h.makes plans month a) ≠ []) →
      x.taxYear = month.taxYear := by
    intro x hx hne
    rw [hx]
    by_cases hd : a.date.toMonth = month
    · exact taxYear_of_toMonth hd
    · exfalso
      rcases hne with hne | hne
      · exact hne (by simp [Action.contributionsIn, hd])
      · exact hne (List.filter_eq_nil_iff.mpr fun w _ => by simp [Household.makes, hd])
  have hG : ∀ x ∈ given.2.2.1, x.date.taxYear = month.taxYear := by
    intro x hx
    refine hact x.date (contribute_dated a.date _ basket.1 x hx) (Or.inl fun e => ?_)
    have : given.2.2.1 = [] := by
      show (basket.1.contribute a.date (a.contributionsIn month)).2.2.1 = []
      rw [e]; simp [Household.contribute]
    rw [this] at hx; cases hx
  have hT : ∀ x ∈ taken.2.2.1, x.date.taxYear = month.taxYear := by
    intro x hx
    refine hact x.date (withdraw_paid_dated _ a.date _ given.1 x hx) (Or.inr fun e => ?_)
    have : taken.2.2.1 = [] := by
      show (given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))).2.2.1 = []
      rw [e]; simp [Household.withdraw]
    rw [this] at hx; cases hx
  have hTW : ∀ x ∈ taken.2.2.2.1, x.date.taxYear = month.taxYear := by
    intro x hx
    refine hact x.date (withdraw_dated _ a.date _ given.1 x hx) (Or.inr fun e => ?_)
    have : taken.2.2.2.1 = [] := by
      show (given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))).2.2.2.1 = []
      rw [e]; simp [Household.withdraw]
    rw [this] at hx; cases hx
  refine ⟨fun p hm => ?_, fun w hm => ?_⟩
  · rw [hpaid] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact d.1 p hm
    · suffices e : p.date.taxYear = month.taxYear by rw [e]
      simp only [List.mem_append] at hm
      rcases hm with ((((((hm | hm) | hm) | hm) | hm) | hm) | hm)
      · exact hG p hm
      · exact hT p hm
      · exact rI.1 p hm
      · rw [drawn_dated _ _ _ _ p hm]; exact hday
      · rw [drawn_dated _ _ _ _ p hm]; exact hday
      · rw [cashGifts_dated _ _ _ _ _ p hm]; exact hday
      · exact rL.1 p hm
  · rw [hwith] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact d.2 w hm
    · suffices e : w.date.taxYear = month.taxYear by rw [e]
      simp only [List.mem_append] at hm
      rcases hm with (hm | hm) | hm
      · exact hTW w hm
      · exact rI.2 w hm
      · simp only [List.mem_flatMap, Pay.withholdings, List.mem_map] at hm
        obtain ⟨p, hpm, _, -, rfl⟩ := hm
        exact hpL p hpm

end Dating

/-! ## 2. The tax owing against the household's tax -/

omit [DecidableEq P] [DecidableEq Sec] in
theorem toward_append (a b : List (Withheld J P)) (j : J) (Y : TaxYear) :
    Withheld.toward (a ++ b) j Y = Withheld.toward a j Y + Withheld.toward b j Y := by
  simp [Withheld.toward, List.filter_append]

theorem fin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

/-- A month's place in its year: 1 for January, up to 12 for December. -/
def calendar (month : Month) : ℕ := month.index % 12 + 1

/-- The ledger's dues as `fall_due` reads them in the month `c` of the year: in January the year turns
first, this year's dues becoming the year before's. -/
def turned (c : ℕ) (o : books.ledger.Owing) : books.ledger.Owing :=
  if c = 1 then { before := o.this, this := books.ledger.EMPTY_DUES } else o

/-- **The ledger's dues of a tax year stand for the household's tax of the year `Y`**, toward each
country, `country k` being the ledger's country `k`:
* `demanded`: what the instalments demanded is what the household was demanded on account of it;
* `base`: the base of its instalments is the year before's assessed base, nothing if that is not assessed;
* `assessed`: it is assessed exactly when the household's is, and only once the ledger has closed it. -/
structure DuesOf (country : Fin 2 → J) (h : Household J P (Fin N) Sec W Status Item Carry) (Y : TaxYear)
    (d : books.ledger.Dues) : Prop where
  demanded : ∀ k : Fin 2, (d.demanded.val[k.val]!).val = TaxDue.onAccount h.demanded (country k) Y
  base : ∀ k : Fin 2, (d.base.val[k.val]!).val = (h.assessed (country k) Y.before).elim 0 (·.base)
  assessed : ∀ k : Fin 2, d.assessed = (h.assessed (country k) Y).isSome
  closed : d.assessed = true → d.closed.isSome

/-- **The ledger's tax owing `o` stands for the household's tax at the place `c` of the tax year `Y`**:
the start of its month `c` (1 for January, up to 12 for December), or its end, 13, after December's dues and
before the year's close; its dues read as `fall_due` reads them in the month (`turned`):
* `before`, `this`: the year before's and this year's dues stand for the household's tax of those years;
* `settled`: each balance of the year before has fallen due exactly when the year is assessed and April,
  each balance's month (`paying::us`, `paying::canada`), has passed;
* `unsettled`: no balance of this year has fallen due;
* `assessable`: in January and February the year before is closed and not yet assessed, so that the ledger
  assesses it in February as the household's is assessed;
* `closed_withheld`, `closed_left`: once the year before is closed, its close's withholding toward each
  country is the household's withholding toward the year, and its tax left, for a year the household has
  assessed, is the assessment's tax less its refund and that withholding;
* `closed_from`: the year before's close is made from an assessor's tax at a price level
  (`IndexedLaw.ClosedFrom`), as `ledger.close` makes it;
* `this_open`: this year is not assessed;
* `later`: no later year is assessed or was demanded anything on account. -/
structure DuesAt (country : Fin 2 → J) (c : ℕ) (Y : TaxYear) (h : Household J P (Fin N) Sec W Status Item Carry)
    (o : books.ledger.Owing) : Prop where
  before : DuesOf country h Y.before (turned c o).before
  this : DuesOf country h Y (turned c o).this
  settled : ∀ k : Fin 2, (turned c o).before.settled.val[k.val]! = true ↔
    ((turned c o).before.assessed = true ∧ 4 < c)
  unsettled : ∀ k : Fin 2, (turned c o).this.settled.val[k.val]! = false
  assessable : c ≤ 2 → (turned c o).before.closed.isSome ∧ (turned c o).before.assessed = false
  closed_withheld : ∀ (k : Fin 2) cl, (turned c o).before.closed = some cl →
    (cl.withheld.val[k.val]!).val = Withheld.toward h.withheld (country k) Y.before
  closed_left : ∀ (k : Fin 2) cl, (turned c o).before.closed = some cl → ∀ a,
    h.assessed (country k) Y.before = some a →
    (cl.left.val[k.val]!).val = (a.due : ℤ) - a.refund - Withheld.toward h.withheld (country k) Y.before
  closed_from : ∀ cl, (turned c o).before.closed = some cl → ∃ tax level, IndexedLaw.ClosedFrom cl tax level
  this_open : (turned c o).this.assessed = false
  later : ∀ j Y', Y.year < Y'.year → h.assessed j Y' = none ∧ TaxDue.onAccount h.demanded j Y' = 0

/-- **The ledger's tax owing `o` stands for the household's tax at the start of `month`** (`DuesAt`, at the
month's place in its tax year). -/
abbrev DuesCorr (country : Fin 2 → J) (month : Month) (h : Household J P (Fin N) Sec W Status Item Carry)
    (o : books.ledger.Owing) : Prop :=
  DuesAt country (calendar month) month.taxYear h o

/-- A month with no tax day: May, July, August, October or November. -/
def Away (month : Month) : Prop :=
  calendar month = 5 ∨ calendar month = 7 ∨ calendar month = 8 ∨ calendar month = 10 ∨ calendar month = 11

theorem turned_away {month : Month} (away : Away month) (o : books.ledger.Owing) :
    turned (calendar month) o = o := by
  unfold turned
  have : calendar month ≠ 1 := by unfold Away at away; omega
  simp only [this, ↓reduceIte]

/-- **In a month with no tax day, each balance of the year before has fallen due once it is assessed**, as
the ledger's `Dues.Still` asks. -/
theorem DuesCorr.still {country : Fin 2 → J} {month : Month} {h : Household J P (Fin N) Sec W Status Item Carry}
    {o : books.ledger.Owing} (dc : DuesCorr country month h o) (away : Away month) :
    o.before.assessed = true → ∀ k : Fin 2, o.before.settled.val[k.val]! = true := by
  intro ha k
  have s := (dc.settled k).mpr
  rw [turned_away away] at s
  exact s ⟨ha, by unfold Away at away; omega⟩

/-- Before December, the next month is the next in the calendar, of the same tax year. -/
theorem next_month {month : Month} (c12 : calendar month ≠ 12) :
    calendar (month + 1) = calendar month + 1 ∧ (month + 1).taxYear = month.taxYear := by
  unfold calendar at c12 ⊢
  have e : (month + 1).index = month.index + 1 := rfl
  refine ⟨by rw [e]; omega, ?_⟩
  simp only [Month.taxYear, Month.year, e]
  congr 1
  omega

/-- The month after a month with no tax day is in the same tax year, and its place is one later. -/
theorem away_next {month : Month} (away : Away month) :
    calendar (month + 1) = calendar month + 1 ∧ (month + 1).taxYear = month.taxYear :=
  next_month (by unfold Away at away; omega)

/-- **The correspondence carries over a month with no tax day** to the household after it, if that keeps
the assessments, what was demanded on account of each year and what was withheld toward the year
before, the ledger's tax owing being as it was. -/
theorem DuesCorr.next {country : Fin 2 → J} {month : Month} {h h' : Household J P (Fin N) Sec W Status Item Carry}
    {o : books.ledger.Owing} (dc : DuesCorr country month h o) (away : Away month)
    (assessed : h'.assessed = h.assessed)
    (onAccount : ∀ j Y, TaxDue.onAccount h'.demanded j Y = TaxDue.onAccount h.demanded j Y)
    (kept : ∀ k : Fin 2, Withheld.toward h'.withheld (country k) month.taxYear.before =
      Withheld.toward h.withheld (country k) month.taxYear.before) :
    DuesCorr country (month + 1) h' o := by
  obtain ⟨ec, ey⟩ := away_next away
  have t1 := turned_away away o
  have t2 : turned (calendar (month + 1)) o = o := by
    have : calendar month + 1 ≠ 1 := by unfold Away at away; omega
    unfold turned; rw [ec]; simp only [this, ↓reduceIte]
  have dof : ∀ Y d, DuesOf country h Y d → DuesOf country h' Y d := fun Y d hd =>
    ⟨fun k => by rw [hd.demanded k, onAccount], fun k => by rw [hd.base k, assessed],
      fun k => by rw [hd.assessed k, assessed], hd.closed⟩
  have b := dc.before
  have th := dc.this
  have st := dc.settled
  have un := dc.unsettled
  have cw := dc.closed_withheld
  have cl := dc.closed_left
  have cf := dc.closed_from
  have op := dc.this_open
  rw [t1] at b th st un cw cl cf op
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [t2, ey]; exact dof _ _ b
  · rw [t2, ey]; exact dof _ _ th
  · intro k
    rw [t2, st k, ec]
    unfold Away at away
    constructor <;> rintro ⟨ha, -⟩ <;> exact ⟨ha, by omega⟩
  · intro k; rw [t2]; exact un k
  · intro h2; rw [ec] at h2; unfold Away at away; omega
  · intro k c hc; rw [t2] at hc; rw [ey, kept k]; exact cw k c hc
  · intro k c hc a ha; rw [t2] at hc; rw [ey] at ha ⊢; rw [kept k]
    exact cl k c hc a (by rw [← assessed]; exact ha)
  · intro c hc; rw [t2] at hc; exact cf c hc
  · rw [t2]; exact op
  · intro j Y' hY'
    rw [ey] at hY'
    obtain ⟨l1, l2⟩ := dc.later j Y' hY'
    exact ⟨by rw [assessed]; exact l1, by rw [onAccount]; exact l2⟩

/-- **The scope of the opening, for its tax**, at the opening month `now`:
* `late`: the opening month is after February, so that no month of the run assesses the year before the
  opening, whose tax the ledger is not told;
* `none_assessed`: the household has no assessed year;
* `nothing_paid`: nothing was demanded on account of the opening year's tax or the year before's, or of
  any later year's;
* `dated`: the household's records are dated no later than the opening year. -/
structure OpeningIn (now : Month) (h : Household J P (Fin N) Sec W Status Item Carry) : Prop where
  late : 3 ≤ calendar now
  none_assessed : ∀ j Y, h.assessed j Y = none
  nothing_paid : ∀ j, TaxDue.onAccount h.demanded j now.taxYear = 0 ∧
    TaxDue.onAccount h.demanded j now.taxYear.before = 0
  nothing_later : ∀ j Y, now.taxYear.year < Y.year → TaxDue.onAccount h.demanded j Y = 0
  dated : Dated now.taxYear h

/-- **At the opening the tax owing stands for the household's tax**: the ledger opens owing nothing of
either year (`ledger::EMPTY_DUES`), and the household opens as `OpeningIn` says. -/
theorem opening (country : Fin 2 → J) {month : Month} {h : Household J P (Fin N) Sec W Status Item Carry}
    (oin : OpeningIn month h) :
    DuesCorr country month h { before := books.ledger.EMPTY_DUES, this := books.ledger.EMPTY_DUES } := by
  obtain ⟨late, none_assessed, nothing_paid, nothing_later, -⟩ := oin
  have t : turned (calendar month) { before := books.ledger.EMPTY_DUES, this := books.ledger.EMPTY_DUES } =
      { before := books.ledger.EMPTY_DUES, this := books.ledger.EMPTY_DUES } := by
    unfold turned; have : calendar month ≠ 1 := by omega
    simp only [this, ↓reduceIte]
  have empty : ∀ Y, (∀ j, TaxDue.onAccount h.demanded j Y = 0) →
      DuesOf country h Y books.ledger.EMPTY_DUES := fun Y hy =>
    ⟨fun k => by
        rcases fin2 k with rfl | rfl <;> unfold books.ledger.EMPTY_DUES <;>
          simp [hy],
      fun k => by rcases fin2 k with rfl | rfl <;> unfold books.ledger.EMPTY_DUES <;> simp [none_assessed],
      fun k => by unfold books.ledger.EMPTY_DUES; simp [none_assessed],
      fun ha => by unfold books.ledger.EMPTY_DUES at ha; simp at ha⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [t]; exact empty _ fun j => (nothing_paid j).2
  · rw [t]; exact empty _ fun j => (nothing_paid j).1
  · intro k; rw [t]; rcases fin2 k with rfl | rfl <;> unfold books.ledger.EMPTY_DUES <;> simp
  · intro k; rw [t]; rcases fin2 k with rfl | rfl <;> unfold books.ledger.EMPTY_DUES <;> simp
  · intro h2; omega
  · intro k c hc; rw [t] at hc; unfold books.ledger.EMPTY_DUES at hc; cases hc
  · intro k c hc; rw [t] at hc; unfold books.ledger.EMPTY_DUES at hc; cases hc
  · intro c hc; rw [t] at hc; unfold books.ledger.EMPTY_DUES at hc; cases hc
  · rw [t]; unfold books.ledger.EMPTY_DUES; rfl
  · exact fun j Y hY => ⟨none_assessed j Y, nothing_later j Y hY⟩

/-- **The correspondence carries over a month with no tax day, no assessment and no fresh dues** to the
household the specification's month gives, the ledger's tax owing being as it was. -/
theorem step_next [FinEnum J] [FinEnum P] {Rates : J → Type} {Election : Type}
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) {country : Fin 2 → J} {ow : books.ledger.Owing}
    (dc : DuesCorr country month h ow) (away : Away month) (hassess : Laws.assessing month before = false)
    (fresh : ∀ demanded withheld, Laws.dues month law before h.assessed h.assessed demanded withheld = [])
    (kept : ∀ k : Fin 2, Withheld.toward (step plans identical assess month law before h a o).2.withheld
      (country k) month.taxYear.before = 0) :
    DuesCorr country (month + 1) (step plans identical assess month law before h a o).1 ow := by
  have ka := step_assessed plans identical assess month law before h a o hassess
  refine dc.next away ka (fun j Y => ?_) fun k => ?_
  · rw [step_onAccount, ka, fresh]
    simp [TaxDue.onAccount]
  · rw [(step_taxKept plans identical assess month law before h a o).2, toward_append, kept k,
      Nat.add_zero]

/-- **After a month before December, the correspondence at the month's end is the next month's.** -/
theorem DuesAt.next {country : Fin 2 → J} {month : Month} {h : Household J P (Fin N) Sec W Status Item Carry}
    {o : books.ledger.Owing} (c12 : calendar month ≠ 12) (d : DuesAt country (calendar month + 1) month.taxYear h o) :
    DuesCorr country (month + 1) h o := by
  obtain ⟨ec, ey⟩ := next_month c12
  show DuesAt country (calendar (month + 1)) (month + 1).taxYear h o
  rw [ec, ey]; exact d

/-- After December, the next month is the next year's January. -/
theorem december_next {month : Month} (c12 : calendar month = 12) :
    calendar (month + 1) = 1 ∧ (month + 1).taxYear = ⟨month.taxYear.year + 1⟩ := by
  unfold calendar at c12 ⊢
  have e : (month + 1).index = month.index + 1 := rfl
  refine ⟨by rw [e]; omega, ?_⟩
  simp only [Month.taxYear, Month.year, e]
  congr 1
  omega

theorem next_before (Y : TaxYear) : (⟨Y.year + 1⟩ : TaxYear).before = Y := by
  cases Y; simp [TaxYear.before]

/-- **The year's close turns the correspondence at the end of the year into the next year's January's**:
from the end of the tax year `Y` (after December's dues), the close (`cl`, recorded as this year's, made from
the assessor's tax at a price level, its withholding toward each country the household's toward `Y`)
leaves a tax owing that stands for the same household at the start of the next year, where `fall_due`
turns the year. -/
theorem DuesAt.close {country : Fin 2 → J} {Y : TaxYear} {h : Household J P (Fin N) Sec W Status Item Carry}
    {o : books.ledger.Owing} (d : DuesAt country 13 Y h o) (cl : books.ledger.Closing) (tax : books.ledger.Tax)
    (level : ℕ) (hfrom : IndexedLaw.ClosedFrom cl tax level)
    (hw : ∀ k : Fin 2, (cl.withheld.val[k.val]!).val = Withheld.toward h.withheld (country k) Y) :
    DuesAt country 1 ⟨Y.year + 1⟩ h { o with this := { o.this with closed := some cl } } := by
  have t13 : turned 13 o = o := by unfold turned; simp
  have db := d.before
  have dt := d.this
  have du := d.unsettled
  have op := d.this_open
  rw [t13] at db dt du op
  have hnone : ∀ k : Fin 2, h.assessed (country k) Y = none := fun k => by
    have e := dt.assessed k
    rw [op] at e
    exact Option.not_isSome_iff_eq_none.mp (by rw [← e]; simp)
  have t1 : turned 1 { o with this := { o.this with closed := some cl } } =
      ⟨{ o.this with closed := some cl }, books.ledger.EMPTY_DUES⟩ := by
    unfold turned; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [t1, next_before]
    exact ⟨dt.demanded, dt.base, dt.assessed, fun _ => by simp⟩
  · rw [t1]
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun ha => ?_⟩
    · rw [(d.later (country k) ⟨Y.year + 1⟩ (by simp)).2]
      rcases fin2 k with rfl | rfl <;> unfold books.ledger.EMPTY_DUES <;> simp
    · rw [next_before, hnone k]
      rcases fin2 k with rfl | rfl <;> unfold books.ledger.EMPTY_DUES <;> simp
    · rw [(d.later (country k) ⟨Y.year + 1⟩ (by simp)).1]
      unfold books.ledger.EMPTY_DUES; simp
    · unfold books.ledger.EMPTY_DUES at ha; simp at ha
  · intro k
    rw [t1]
    simp only [du k, Bool.false_eq_true, false_iff, not_and]
    omega
  · intro k; rw [t1]; rcases fin2 k with rfl | rfl <;> unfold books.ledger.EMPTY_DUES <;> simp
  · intro _; rw [t1]; exact ⟨by simp, op⟩
  · intro k cl' hcl
    rw [t1] at hcl
    cases hcl
    rw [next_before]
    exact hw k
  · intro k cl' hcl a ha
    rw [next_before, hnone k] at ha
    cases ha
  · intro cl' hcl
    rw [t1] at hcl
    cases hcl
    exact ⟨tax, level, hfrom⟩
  · rw [t1]; unfold books.ledger.EMPTY_DUES; rfl
  · intro j Y' hY'
    exact d.later j Y' (by simp at hY'; omega)

end Merrillfront.Simulator.Ledger.TieDues
