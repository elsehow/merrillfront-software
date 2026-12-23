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
* Section 2: `DuesCorr`, and that it holds at the opening (`opening`), whose tax owing the proved rule
  makes from the opening's tax position (`opening_owing_spec`); after a month before December it is the
  next month's (`DuesAt.next`), and after December the next year's January's (`DuesAt.close`).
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
        TaxDue.onAccount (Laws.dues month law before h.assessed after.assessed (Household.estimates assess month law before h a.elections) h.demanded after.withheld) j Y := by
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

/-- **A month adds only records dated in its tax year**, when its pays and payouts are: the payments and
the withholding after the month are those before it and new ones, each dated in the month's tax year. What
the month contributes and withdraws is dated on the action's date, made only when that is in the month; what
is drawn and given, on the action's day of the month; what is received, on its pay's or payout's day. -/
theorem step_fresh [FinEnum J] [FinEnum P] {Rates : J → Type} {Election : Type}
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (hp : ∀ p ∈ o.pays, p.date.taxYear = month.taxYear) (hpo : ∀ x ∈ o.payouts, x.date.taxYear = month.taxYear) :
    (∃ np, (step plans identical assess month law before h a o).1.paid = h.paid ++ np ∧
      ∀ p ∈ np, p.date.taxYear = month.taxYear) ∧
    ∃ nw, (step plans identical assess month law before h a o).1.withheld = h.withheld ++ nw ∧
      ∀ w ∈ nw, w.date.taxYear = month.taxYear := by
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
  let dues := Laws.dues month law before h.assessed known (Household.estimates assess month law before h a.elections) h.demanded withheld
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
  refine ⟨⟨_, hpaid, fun p hm => ?_⟩, _, hwith, fun w hm => ?_⟩
  · simp only [List.mem_append] at hm
    rcases hm with ((((((hm | hm) | hm) | hm) | hm) | hm) | hm)
    · exact hG p hm
    · exact hT p hm
    · exact rI.1 p hm
    · rw [drawn_dated _ _ _ _ p hm]; exact hday
    · rw [drawn_dated _ _ _ _ p hm]; exact hday
    · rw [cashGifts_dated _ _ _ _ _ p hm]; exact hday
    · exact rL.1 p hm
  · simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact hTW w hm
    · exact rI.2 w hm
    · simp only [List.mem_flatMap, Pay.withholdings, List.mem_map] at hm
      obtain ⟨p, hpm, _, -, rfl⟩ := hm
      exact hpL p hpm

/-- **A month's records are dated in its tax year**, when its pays and payouts are (`step_fresh`): a
household whose records are dated no later than the month's tax year still is after the month. -/
theorem step_dated [FinEnum J] [FinEnum P] {Rates : J → Type} {Election : Type}
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (hp : ∀ p ∈ o.pays, p.date.taxYear = month.taxYear) (hpo : ∀ x ∈ o.payouts, x.date.taxYear = month.taxYear)
    (d : Dated month.taxYear h) :
    Dated month.taxYear (step plans identical assess month law before h a o).1 := by
  obtain ⟨⟨np, hpaid, hnp⟩, nw, hwith, hnw⟩ := step_fresh plans identical assess month law before h a o hp hpo
  refine ⟨fun p hm => ?_, fun w hm => ?_⟩
  · rw [hpaid] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact d.1 p hm
    · rw [hnp p hm]
  · rw [hwith] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact d.2 w hm
    · rw [hnw w hm]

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
* `assessable`, `assessed_late`: in January and February the year before is not yet assessed, so that the
  ledger assesses it in February as the household's is assessed, and from March it is;
* `closed_before`: the year before is closed, by the opening or by the ledger's own close;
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
  assessable : c ≤ 2 → (turned c o).before.assessed = false
  assessed_late : 3 ≤ c → (turned c o).before.assessed = true
  closed_before : (turned c o).before.closed.isSome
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

/-- Before December, the next month is the next in the calendar, of the same tax year. -/
theorem next_month {month : Month} (c12 : calendar month ≠ 12) :
    calendar (month + 1) = calendar month + 1 ∧ (month + 1).taxYear = month.taxYear := by
  unfold calendar at c12 ⊢
  have e : (month + 1).index = month.index + 1 := rfl
  refine ⟨by rw [e]; omega, ?_⟩
  simp only [Month.taxYear, Month.year, e]
  congr 1
  omega

/-! ### The opening's tax owing (`ledger::opening_owing`) -/

/-- **What the opening refuses of a country** (`ledger::opening_left`): its tax of the year before is
above the least `i64`, as a close's is; that less its withholding `t - w`, and that less what was paid
`t - w - pd`, fit `i64`, and so does the base `n`. -/
def LeftFits (t : ℤ) (w pd n : ℕ) : Prop :=
  -2 ^ 63 < t ∧ -2 ^ 63 ≤ t - w ∧ t - w ≤ 2 ^ 63 - 1 ∧ -2 ^ 63 ≤ t - w - pd ∧ t - w - pd ≤ 2 ^ 63 - 1 ∧ n ≤ 2 ^ 63 - 1

/-- **A country's tax of the year before, as the opening states it, less its withholding**
(`ledger::opening_left`): given back exactly when it fits (`LeftFits`). -/
theorem opening_left_spec (t : I64) (w pd n : U64) :
    books.ledger.opening_left t w pd n ⦃ r =>
      (LeftFits t.val w.val pd.val n.val → ∃ l, r = core.result.Result.Ok l) ∧
      ∀ l, r = core.result.Result.Ok l → l.val = t.val - w.val ∧ -2 ^ 63 < t.val ∧ n.val ≤ 2 ^ 63 - 1 ⦄ := by
  unfold books.ledger.opening_left
  simp only [lift, bind_ok]
  have h1 := Year.i128_of_i64 t
  have h2 := Year.i128_of_u64 w
  have h3 := Year.i128_of_u64 pd
  step with IScalar.sub_spec (x := IScalar.cast .I128 t) (y := UScalar.hcast .I128 w)
    (by rw [h1, h2]; scalar_tac) (by rw [h1, h2]; scalar_tac) as ⟨left, hl⟩
  step with IScalar.sub_spec (x := left) (y := UScalar.hcast .I128 pd)
    (by rw [hl, h1, h2, h3]; scalar_tac) (by rw [hl, h1, h2, h3]; scalar_tac) as ⟨bal, hb⟩
  have mx : (IScalar.cast .I128 core.num.I64.MAX).val = 2 ^ 63 - 1 := by decide +kernel
  have mn : (IScalar.cast .I128 core.num.I64.MIN).val = -2 ^ 63 := by decide +kernel
  have mu : (IScalar.hcast .U64 core.num.I64.MAX).val = 2 ^ 63 - 1 := by decide +kernel
  rw [h1, h2] at hl
  rw [hl, h3] at hb
  split_ifs with c0 c1 c2 c3 c4 c5 <;>
    simp only [WP.spec_ok, reduceCtorEq, false_imp_iff, implies_true, and_true, exists_false, imp_false,
      LeftFits, not_and]
  · have : t.val = -2 ^ 63 := by rw [c0]; decide
    omega
  · have : left.val < (IScalar.cast .I128 core.num.I64.MIN).val := c1
    omega
  · have : (IScalar.cast .I128 core.num.I64.MAX).val < left.val := c2
    omega
  · have : bal.val < (IScalar.cast .I128 core.num.I64.MIN).val := c3
    omega
  · have : (IScalar.cast .I128 core.num.I64.MAX).val < bal.val := c4
    omega
  · have : (IScalar.hcast .U64 core.num.I64.MAX).val < n.val := c5
    omega
  refine ⟨fun _ => ⟨_, rfl⟩, ?_⟩
  intro l hl'
  simp only [core.result.Result.Ok.injEq] at hl'
  subst hl'
  have ilo : (IScalar.cast .I128 core.num.I64.MIN).val ≤ left.val := not_lt.mp c1
  have ihi : left.val ≤ (IScalar.cast .I128 core.num.I64.MAX).val := not_lt.mp c2
  rw [mn] at ilo
  rw [mx] at ihi
  have := Year.i64_of_i128 left ⟨by simp only [Merrillfront.Simulator.Ledger.lo]; omega,
    by simp only [Merrillfront.Simulator.Ledger.hi]; omega⟩
  have tmin : t.val ≠ -2 ^ 63 := fun e => c0 (IScalar.eq_of_val_eq (by rw [e]; decide))
  have tlo : -2 ^ 63 ≤ t.val := by scalar_tac
  refine ⟨by rw [this, hl], by omega, ?_⟩
  have h5 : n.val ≤ (IScalar.hcast .U64 core.num.I64.MAX).val := not_lt.mp c5
  rw [mu] at h5
  exact_mod_cast h5

/-- A pair's entry at an index below two. -/
theorem ix2 {α : Type} [Inhabited α] (x : Array α 2#usize) (i : Usize) (hi : i.val < 2) :
    x.index_usize i = .ok x.val[i.val]! := by
  have hl : x.val.length = 2 := by simp
  have : i.val < x.val.length := by omega
  simp [Array.index_usize, List.getElem?_eq_getElem this, getElem!_pos x.val i.val this]

/-- Two pairs with the same two entries are the same. -/
theorem arr2_ext {α : Type} [Inhabited α] (x y : Array α 2#usize) (h0 : x.val[0]! = y.val[0]!)
    (h1 : x.val[1]! = y.val[1]!) : x = y := by
  apply Aeneas.Std.Array.ext
  have hx : x.val.length = 2 := by simp
  have hy : y.val.length = 2 := by simp
  apply List.ext_getElem (by rw [hx, hy])
  intro i i1 i2
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · rwa [getElem!_pos x.val 0 i1, getElem!_pos y.val 0 i2] at h0
  · rwa [getElem!_pos x.val 1 i1, getElem!_pos y.val 1 i2] at h1

/-- The year before as the opening leaves it in the month `c` (`ledger::opening_owing`). -/
def openedBefore (p : books.ledger.Position) (cl : books.ledger.Closing) (c : ℕ) : books.ledger.Dues :=
  { base := p.base, demanded := p.paid, closed := some cl, assessed := decide (2 < c),
    settled := Array.make 2#usize [decide (2 < c ∧ 4 < c), decide (2 < c ∧ 4 < c)] }

/-- The opening year as the opening leaves it in the month `c`. -/
def openedThis (p : books.ledger.Position) (c : ℕ) : books.ledger.Dues :=
  { base := if 2 < c then p.next else Array.repeat 2#usize 0#u64, demanded := p.paid_this_year,
    closed := none, assessed := false, settled := Array.repeat 2#usize false }

/-- **The tax owing as the run opens** (`ledger::opening_owing`): given back only for a month of the calendar,
and in January only if nothing was paid toward the opening year; as the month's dues read it (`turned`), the
year before is closed with the stated tax less its withholding left, assessed from March, its balances
fallen due after April (`openedBefore`), and this year has the year before's base from March and what was
paid toward it (`openedThis`). -/
theorem opening_owing_spec (m : U32) (p : books.ledger.Position) :
    books.ledger.opening_owing m p ⦃ r => ∀ o, r = core.result.Result.Ok o →
      1 ≤ m.val ∧ m.val ≤ 12 ∧
      (m.val = 1 → ∀ k : Fin 2, (p.paid_this_year.val[k.val]!).val = 0) ∧
      ∃ cl : books.ledger.Closing, cl.withheld = p.withheld ∧ cl.next = p.next ∧
        (∀ k : Fin 2, (cl.left.val[k.val]!).val = (p.tax.val[k.val]!).val - (p.withheld.val[k.val]!).val ∧
          (p.next.val[k.val]!).val ≤ 2 ^ 63 - 1 ∧ -2 ^ 63 < (p.tax.val[k.val]!).val) ∧
        turned m.val o = ⟨openedBefore p cl m.val, openedThis p m.val⟩ ⦄ := by
  unfold books.ledger.opening_owing
  split
  · simp
  split
  · simp
  rename_i c1 c2
  have hm1 : 1 ≤ m.val := by have : (1#u32).val ≤ m.val := not_lt.mp c1; simpa using this
  have hm12 : m.val ≤ 12 := by have : m.val ≤ (12#u32).val := not_lt.mp c2; simpa using this
  have us : books.paying.US.val = 0 := by simp [books.paying.US]
  have ca : books.paying.CANADA.val = 1 := by simp [books.paying.CANADA]
  simp only [ix2 _ books.paying.US (by omega), ix2 _ books.paying.CANADA (by omega), us, ca, bind_ok]
  step with opening_left_spec as ⟨ru, _, hru⟩
  rcases ru with lu | fu
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  obtain ⟨hlu, htu, hnu⟩ := hru lu rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with opening_left_spec as ⟨rc, _, hrc⟩
  rcases rc with lc | fc
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  obtain ⟨hlc, htc, hnc⟩ := hrc lc rfl
  simp only [bind_ok]
  have hc : books.paying.CANADA ≠ books.paying.US := by simp [books.paying.US, books.paying.CANADA]
  simp only [books.paying.of, books.paying.us, books.paying.canada, books.paying.quarter, hc, ↓reduceIte,
    bind_ok, books.paying.ASSESSED_IN]
  have left_k : ∀ k : Fin 2, ((Array.make 2#usize [lu, lc] (by simp)).val[k.val]!).val =
      (p.tax.val[k.val]!).val - (p.withheld.val[k.val]!).val ∧ (p.next.val[k.val]!).val ≤ 2 ^ 63 - 1 ∧
        -2 ^ 63 < (p.tax.val[k.val]!).val := by
    intro k; rcases fin2 k with rfl | rfl
    · exact ⟨by simpa using hlu, hnu, htu⟩
    · exact ⟨by simpa using hlc, hnc, htc⟩
  by_cases h1 : m.val = 1
  · have e1 : m = 1#u32 := by scalar_tac
    have n2 : ¬ m > 2#u32 := by scalar_tac
    have t1 : (m = 1#u32) = True := eq_true e1
    simp only [n2, ↓reduceIte, bind_ok, t1]
    split
    · simp
    split
    · simp
    rename_i z0 z1
    simp only [WP.spec_ok, core.result.Result.Ok.injEq]
    rintro o rfl
    have p0 : (p.paid_this_year.val[0]!).val = 0 := by simpa using z0
    have p1 : (p.paid_this_year.val[1]!).val = 0 := by simpa using z1
    have pz : p.paid_this_year = Array.repeat 2#usize 0#u64 :=
      arr2_ext _ _ (by apply UScalar.eq_of_val_eq; simpa using p0) (by apply UScalar.eq_of_val_eq; simpa using p1)
    refine ⟨hm1, hm12, fun _ k => ?_, ⟨Array.make 2#usize [lu, lc] (by simp), p.withheld, p.next⟩, rfl, rfl,
      left_k, ?_⟩
    · rcases fin2 k with rfl | rfl
      · exact p0
      · exact p1
    · unfold turned openedBefore openedThis
      simp only [h1, ↓reduceIte, pz]
      unfold books.ledger.EMPTY_DUES
      simp
  · have t1 : (m = 1#u32) = False := eq_false (fun e => h1 (by rw [e]; rfl))
    by_cases h2 : 2 < m.val
    · have g2 : m > 2#u32 := by scalar_tac
      simp only [g2, ↓reduceIte, bind_ok, t1, WP.spec_ok, core.result.Result.Ok.injEq]
      rintro o rfl
      refine ⟨hm1, hm12, fun e => absurd e h1, ⟨Array.make 2#usize [lu, lc] (by simp), p.withheld, p.next⟩, rfl, rfl,
        left_k, ?_⟩
      unfold turned openedBefore openedThis
      have g4 : decide (m > 4#u32) = decide (2 < m.val ∧ 4 < m.val) := by
        simp only [decide_eq_decide]; constructor <;> intro h <;> scalar_tac
      simp only [h1, h2, ↓reduceIte, g4, decide_true]
    · have g2 : ¬ m > 2#u32 := by scalar_tac
      simp only [g2, ↓reduceIte, bind_ok, t1, WP.spec_ok, core.result.Result.Ok.injEq]
      rintro o rfl
      refine ⟨hm1, hm12, fun e => absurd e h1, ⟨Array.make 2#usize [lu, lc] (by simp), p.withheld, p.next⟩, rfl, rfl,
        left_k, ?_⟩
      unfold turned openedBefore openedThis
      simp only [h1, h2, ↓reduceIte]
      simp

/-- **What the opening refuses** (`ledger::opening_owing`): it opens in a month of the calendar, in January
with nothing paid toward the opening year, and each country's figures fit (`LeftFits`). -/
def OpeningFits (m : ℕ) (p : books.ledger.Position) : Prop :=
  1 ≤ m ∧ m ≤ 12 ∧ (m = 1 → ∀ k : Fin 2, (p.paid_this_year.val[k.val]!).val = 0) ∧
    ∀ k : Fin 2, LeftFits (p.tax.val[k.val]!).val (p.withheld.val[k.val]!).val (p.paid.val[k.val]!).val
      (p.next.val[k.val]!).val

/-- **The opening refuses only what it says** (`OpeningFits`): otherwise it opens. -/
theorem opening_owing_ok (m : U32) (p : books.ledger.Position) (hf : OpeningFits m.val p) :
    books.ledger.opening_owing m p ⦃ r => ∃ o, r = core.result.Result.Ok o ⦄ := by
  obtain ⟨hm1, hm12, jan, fits⟩ := hf
  unfold books.ledger.opening_owing
  have c1 : ¬ m < 1#u32 := by scalar_tac
  have c2 : ¬ m > 12#u32 := by scalar_tac
  have us : books.paying.US.val = 0 := by simp [books.paying.US]
  have ca : books.paying.CANADA.val = 1 := by simp [books.paying.CANADA]
  simp only [c1, c2, ↓reduceIte, ix2 _ books.paying.US (by omega), ix2 _ books.paying.CANADA (by omega), us,
    ca, bind_ok]
  step with opening_left_spec as ⟨ru, hru, _⟩
  obtain ⟨lu, rfl⟩ := hru (fits 0)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with opening_left_spec as ⟨rc, hrc, _⟩
  obtain ⟨lc, rfl⟩ := hrc (fits 1)
  simp only [bind_ok]
  have hc : books.paying.CANADA ≠ books.paying.US := by simp [books.paying.US, books.paying.CANADA]
  simp only [books.paying.of, books.paying.us, books.paying.canada, books.paying.quarter, hc, ↓reduceIte,
    bind_ok, books.paying.ASSESSED_IN]
  have jan' : m = 1#u32 → p.paid_this_year.val[0]! = 0#u64 ∧ p.paid_this_year.val[1]! = 0#u64 := by
    intro e
    have e' : m.val = 1 := by rw [e]; rfl
    exact ⟨UScalar.eq_of_val_eq (by simpa using jan e' 0), UScalar.eq_of_val_eq (by simpa using jan e' 1)⟩
  split_ifs <;> simp_all

/-- **What the opening makes, when it opens**: the owing as `opening_owing_spec` reads it. -/
theorem opening_owing_opens (m : U32) (p : books.ledger.Position) (hf : OpeningFits m.val p) :
    ∃ o cl, books.ledger.opening_owing m p = Result.ok (core.result.Result.Ok o) ∧
      cl.withheld = p.withheld ∧ cl.next = p.next ∧
      (∀ k : Fin 2, (cl.left.val[k.val]!).val = (p.tax.val[k.val]!).val - (p.withheld.val[k.val]!).val) ∧
      turned m.val o = ⟨openedBefore p cl m.val, openedThis p m.val⟩ := by
  obtain ⟨r, hr, ⟨o, rfl⟩, H⟩ :=
    Journal.ok_of_spec (WP.spec_and (opening_owing_ok m p hf) (opening_owing_spec m p))
  obtain ⟨-, -, -, cl, hw, hn, hl, ht⟩ := H o rfl
  exact ⟨o, cl, hr, hw, hn, fun k => (hl k).1, ht⟩

/-- **What an opening after January makes**, given its closes' left `left`: the year before closed with
that left, its withholding and base, as `openedBefore`; this year as `openedThis`. -/
theorem opening_owing_eq (m : U32) (p : books.ledger.Position) (hf : OpeningFits m.val p) (h1 : m.val ≠ 1)
    (left : Array I64 2#usize)
    (hl : ∀ k : Fin 2, (left.val[k.val]!).val = (p.tax.val[k.val]!).val - (p.withheld.val[k.val]!).val) :
    books.ledger.opening_owing m p = Result.ok (core.result.Result.Ok
      ⟨openedBefore p ⟨left, p.withheld, p.next⟩ m.val, openedThis p m.val⟩) := by
  obtain ⟨o, ⟨l, w, n⟩, hb, hw, hn, hl', ht⟩ := opening_owing_opens m p hf
  simp only at hw hn hl'
  subst hw hn
  have e : l = left := arr2_ext _ _ (IScalar.eq_of_val_eq ((hl' 0).trans (hl 0).symm))
    (IScalar.eq_of_val_eq ((hl' 1).trans (hl 1).symm))
  subst e
  have t : turned m.val o = o := by unfold turned; simp [h1]
  rw [t] at ht
  rw [hb, ht]

/-- A figure scaled by a level over itself is itself, when it fits `i64` and is not its least. -/
theorem scaledI_same (v : ℤ) (d : ℕ) (hd : 0 < d) (lo : -2 ^ 63 < v) (hi : v ≤ 2 ^ 63 - 1) :
    Year.scaledI v d d = some v := by
  have hq : ratioV (v.natAbs * d) d = some v.natAbs := by
    unfold ratioV
    rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hd), nearest_mul _ _ hd, ite_eq_left (by unfold top; omega)]
  have t3 : ¬ ((v.natAbs : ℤ) > Merrillfront.Simulator.Ledger.hi) := by
    unfold Merrillfront.Simulator.Ledger.hi; omega
  unfold Year.scaledI Year.scaleU
  rw [hq]
  dsimp only
  rw [ite_eq_right t3]
  congr 1
  split <;> omega

/-- **At the unit level a figure is nominal as it is** (`Closes.nominalV`). -/
theorem nominalV_rate (v : ℤ) (lo : -2 ^ 63 < v) (hi : v ≤ 2 ^ 63 - 1) : Closes.nominalV v rate = some v := by
  have hr : 0 < rate := by unfold rate; positivity
  rw [Closes.nominalV, Year.postBill, Year.inflate, scaledI_same v rate hr lo hi, Option.map_some]
  congr 1
  unfold clampV Merrillfront.Simulator.Ledger.hi Merrillfront.Simulator.Ledger.lo
  omega

/-- **The scope of the opening, for its tax**, at the opening month `now`, the ledger's owing `o` being
what the opening's tax position `p` makes:
* `built`: the shell opens the owing by the proved rule (`ledger::opening_owing`), in the opening's
  month of the calendar;
* `assessed_before`: from March the household's year before is assessed at the stated tax less its refund
  and base; before March it is not yet assessed;
* `base_before`: the year before's own base is the one the year before it made;
* `this_unassessed`: the opening year is not assessed;
* `withheld_before`, `paid_before`, `paid_this`: what was withheld toward the year before, and what was
  demanded on account of it and of the opening year, are the stated figures; an overpayment of the year
  before applied to the opening year, after April, is part of what was demanded on account of the opening
  year;
* `nothing_later`: no later year is assessed or was demanded anything on account;
* `dated`: the household's records are dated no later than the opening year. -/
structure OpeningIn (country : Fin 2 → J) (now : Month) (h : Household J P (Fin N) Sec W Status Item Carry)
    (p : books.ledger.Position) (o : books.ledger.Owing) : Prop where
  built : ∃ m : U32, m.val = calendar now ∧ books.ledger.opening_owing m p = Result.ok (core.result.Result.Ok o)
  assessed_before : ∀ k : Fin 2, h.assessed (country k) now.taxYear.before =
    if 3 ≤ calendar now then
      some ⟨(p.tax.val[k.val]!).val.toNat, (-(p.tax.val[k.val]!).val).toNat, (p.next.val[k.val]!).val⟩
    else none
  base_before : ∀ k : Fin 2,
    (h.assessed (country k) now.taxYear.before.before).elim 0 (·.base) = (p.base.val[k.val]!).val
  this_unassessed : ∀ k : Fin 2, h.assessed (country k) now.taxYear = none
  withheld_before : ∀ k : Fin 2,
    Withheld.toward h.withheld (country k) now.taxYear.before = (p.withheld.val[k.val]!).val
  paid_before : ∀ k : Fin 2,
    TaxDue.onAccount h.demanded (country k) now.taxYear.before = (p.paid.val[k.val]!).val
  paid_this : ∀ k : Fin 2,
    TaxDue.onAccount h.demanded (country k) now.taxYear = (p.paid_this_year.val[k.val]!).val
  nothing_later : ∀ j Y, now.taxYear.year < Y.year → h.assessed j Y = none ∧ TaxDue.onAccount h.demanded j Y = 0
  dated : Dated now.taxYear h

/-- **At the opening the tax owing stands for the household's tax**: the ledger opens owing what the
opening's tax position makes (`ledger::opening_owing`), and the household opens as `OpeningIn` says. A
close the opening states is made from its own tax at the unit level (`closed_from`). -/
theorem opening (country : Fin 2 → J) {now : Month} {h : Household J P (Fin N) Sec W Status Item Carry}
    {p : books.ledger.Position} {o : books.ledger.Owing} (oin : OpeningIn country now h p o) :
    DuesCorr country now h o := by
  obtain ⟨m, hm, hb⟩ := oin.built
  have spec := opening_owing_spec m p
  rw [hb, WP.spec_ok] at spec
  obtain ⟨-, -, jan, cl, hw, hn, hl, ht⟩ := spec o rfl
  unfold DuesCorr
  rw [← hm]
  have hab := oin.assessed_before
  rw [← hm] at hab
  refine ⟨?_, ?_, fun k => ?_, fun k => ?_, fun hc => ?_, fun hc => ?_, ?_, fun k c hc => ?_, fun k c hc a ha => ?_,
    fun c hc => ?_, ?_, oin.nothing_later⟩ <;> simp only [ht] at *
  · refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun _ => rfl⟩
    · exact (oin.paid_before k).symm
    · exact (oin.base_before k).symm
    · simp only [openedBefore, hab k]
      by_cases h3 : 3 ≤ m.val <;> simp [h3] <;> omega
  · refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, ?_⟩
    · exact (oin.paid_this k).symm
    · simp only [openedThis, hab k]
      by_cases h3 : 3 ≤ m.val
      · simp [show 2 < m.val by omega, h3]
      · simp only [show ¬ 2 < m.val by omega, h3, ↓reduceIte, Option.elim_none]
        rcases fin2 k with rfl | rfl <;> rfl
    · simp [openedThis, oin.this_unassessed k]
    · simp [openedThis]
  · rcases fin2 k with rfl | rfl <;> simp [openedBefore]
  · rcases fin2 k with rfl | rfl <;> simp [openedThis]
  · simp [openedBefore]; omega
  · simp [openedBefore]; omega
  · simp [openedBefore]
  · simp only [openedBefore, Option.some.injEq] at hc
    subst hc
    rw [hw]; exact (oin.withheld_before k).symm
  · simp only [openedBefore, Option.some.injEq] at hc
    subst hc
    rw [hab k] at ha
    split at ha
    · cases ha
      rw [(hl k).1, oin.withheld_before k, Int.toNat_sub_toNat_neg]
    · cases ha
  · simp only [openedBefore, Option.some.injEq] at hc
    subst hc
    refine ⟨⟨0#i64, p.tax, p.next, Array.repeat 2#usize 0#u64, Array.repeat 2#usize (Array.repeat 3#usize 0#u64)⟩,
      rate, fun k => ⟨(p.tax.val[k.val]!).val, (p.next.val[k.val]!).val, ?_, ?_, ?_, ?_⟩⟩
    · exact nominalV_rate _ (hl k).2.2 (by have := (p.tax.val[k.val]!).hBounds; scalar_tac)
    · dsimp only
      rw [Year.i64_of_u64 _ (by unfold Merrillfront.Simulator.Ledger.hi; have := (hl k).2.1; omega)]
      exact nominalV_rate _ (by omega) (by have := (hl k).2.1; omega)
    · have b := (cl.left.val[k.val]!).hBounds
      rw [(hl k).1] at b
      rw [(hl k).1, hw]
      unfold Year.dueP clampV Merrillfront.Simulator.Ledger.hi Merrillfront.Simulator.Ledger.lo
      simp only [IScalarTy.numBits] at b
      omega
    · rw [hn]; simp
  · rfl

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

/-- **The correspondence reads only the household's assessments, what was demanded and what was
withheld**: another household with the same stands for it too. -/
theorem DuesAt.records {country : Fin 2 → J} {c : ℕ} {Y : TaxYear} {h h' : Household J P (Fin N) Sec W Status Item Carry}
    {o : books.ledger.Owing} (d : DuesAt country c Y h o) (ha : h'.assessed = h.assessed)
    (hd : h'.demanded = h.demanded) (hw : h'.withheld = h.withheld) : DuesAt country c Y h' o := by
  obtain ⟨b, t, st, un, asb, al, cb, cw, cl, cf, op, lt⟩ := d
  have dof : ∀ Y d, DuesOf country h Y d → DuesOf country h' Y d := fun Y d hd' =>
    ⟨fun k => by rw [hd'.demanded k, hd], fun k => by rw [hd'.base k, ha], fun k => by rw [hd'.assessed k, ha],
      hd'.closed⟩
  exact ⟨dof _ _ b, dof _ _ t, st, un, asb, al, cb, fun k cl' e => by rw [hw]; exact cw k cl' e,
    fun k cl' e a' e' => by rw [hw]; exact cl k cl' e a' (by rw [← ha]; exact e'), cf, op,
    fun j Y' hY => by rw [ha, hd]; exact lt j Y' hY⟩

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro _; rw [t1]; exact op
  · intro h; omega
  · rw [t1]; simp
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

/-! ### The year before awaiting its assessment -/

/-- **The year before, closed and not yet assessed, is the law's**: in January and February (`calendar`
at most 2), the year before's close as the month reads it (`turned`) is made from an assessor's tax at a
price level (`IndexedLaw.ClosedFrom`) which, indexed, is the year's assessment (`assess`) of the household
`h` under any law of the year and any elections (`IndexedLaw.TodaysLawIndexed`), `country k` being the
ledger's country `k`. December's close makes it, January keeps it and February's assessment reads it. -/
def Awaiting {Election : Type} {Rates : J → Type} (country : Fin 2 → J)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (now : Month)
    (h : Household J P (Fin N) Sec W Status Item Carry) (o : books.ledger.Owing) : Prop :=
  calendar now ≤ 2 → ∀ cl, (turned (calendar now) o).before.closed = some cl →
    ∃ tax level, IndexedLaw.ClosedFrom cl tax level ∧
      ∀ (law : Laws J P W Status Rates now.taxYear.before) (el : Election),
        IndexedLaw.TodaysLawIndexed country (assess now.taxYear.before law h el).tax tax level

end Merrillfront.Simulator.Ledger.TieDues
