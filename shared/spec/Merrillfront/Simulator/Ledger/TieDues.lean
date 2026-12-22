module

public import Merrillfront.Simulator.Ledger.Corr

/-!
# The ledger's tax owing against the household's tax

The ledger keeps what of each of two tax years' tax has fallen due (`ledger::Owing`: the year before's
dues and this year's, `ledger::Dues`); the specification keeps the household's assessments
(`Household.assessed`), what it paid toward each year (`Household.taxPaid`) and what it still owes
(`Household.owed`). `DuesCorr` says that the two stand for each other at the start of a month: what each
country's instalments have demanded toward a year is what the household paid and still owes on account of
it, each base is the year before's assessed base, a year is assessed exactly when the household's is, and
each balance has fallen due exactly when its month has passed.

* Section 1: the specification's month keeps what it demands on account (`step_onAccount`): what the
  household paid and still owes on account of each year after a month is what it paid and owed before,
  and what the month demanded; and a month that assesses nothing keeps the assessments
  (`step_assessed`).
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

/-- **What a list of tax payments paid and left unpaid on account of a year is what they were due on
account of it**, each payment's due being its paid and unpaid parts. -/
theorem onAccount_paid (j : J) (Y : TaxYear) (next : Date) :
    ∀ ps : List (TaxPaid J), (∀ p ∈ ps, p.spent.due = p.owed.amount.toNat) →
      TaxPaid.onAccount ps j Y + TaxDue.onAccount (ps.filterMap (TaxPaid.left next)) j Y =
        TaxDue.onAccount (ps.map (·.owed)) j Y
  | [], _ => by simp [TaxPaid.onAccount, TaxDue.onAccount]
  | p :: rest, hps => by
    have ih := onAccount_paid j Y next rest fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have hp := hps p List.mem_cons_self
    simp only [Spent.due] at hp
    by_cases h1 : p.owed.jurisdiction = j <;> by_cases h2 : p.owed.year = Y <;>
      cases h3 : p.owed.balance <;> by_cases h0 : p.spent.unpaid = 0 <;>
      simp [TaxPaid.onAccount, TaxDue.onAccount, TaxPaid.left, h1, h2, h3, h0] at ih ⊢
    all_goals omega

section Step

variable [FinEnum J] [FinEnum P]
  {Rates : J → Type} {Election : Type}
  (plans : Plans J W) (identical : J → Sec → Sec → Bool)
  (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
  (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
  (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
  (o : Outside J P (Fin N) Sec W Status Rates Item)

/-- **A month keeps what it demands on account.** What the household paid and still owes on account of
country `j`'s tax for `Y` after the month is what it paid and owed before, and what the month's fresh dues
demanded on account of it. -/
theorem step_onAccount (j : J) (Y : TaxYear) :
    let after := (step plans identical assess month law before h a o).1
    TaxPaid.onAccount after.taxPaid j Y + TaxDue.onAccount after.owed j Y =
      TaxPaid.onAccount h.taxPaid j Y + TaxDue.onAccount h.owed j Y +
        TaxDue.onAccount (Laws.dues month law before h.assessed after.assessed h.taxPaid after.withheld h.owed) j Y := by
  intro after
  obtain ⟨each, taxes, -, -⟩ := step_tax plans identical assess month law before h a o
  obtain ⟨arrears, owed⟩ := step_owed plans identical assess month law before h a o
  have kept := (step_taxKept plans identical assess month law before h a o).1
  have paid := onAccount_paid j Y (month + 1).first _ fun p mem => (each p mem).1
  show TaxPaid.onAccount after.taxPaid j Y + TaxDue.onAccount after.owed j Y = _
  rw [kept, owed, TaxPaid.onAccount_append, Nat.add_assoc, paid, List.map_append, arrears, taxes,
    TaxDue.onAccount_append, Nat.add_assoc]

/-- **A month that assesses nothing keeps the assessments.** -/
theorem step_assessed (hassess : Laws.assessing month before = false) :
    (step plans identical assess month law before h a o).1.assessed = h.assessed := by
  obtain ⟨-, -, known, -⟩ := step_tax plans identical assess month law before h a o
  rw [known]
  simp only [hassess, Bool.false_eq_true, ↓reduceIte]
  rfl

end Step

/-! ## 2. The tax owing against the household's tax -/

theorem fin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

/-- A month's place in its year: 1 for January, up to 12 for December. -/
def calendar (month : Month) : ℕ := month.index % 12 + 1

/-- The ledger's dues as `fall_due` reads them in the month `c` of the year: in January the year turns
first, this year's dues becoming the year before's. -/
def turned (c : ℕ) (o : books.ledger.Owing) : books.ledger.Owing :=
  if c = 1 then { before := o.this, this := books.ledger.EMPTY_DUES } else o

/-- **The ledger's dues of a tax year stand for the household's tax of the year `Y`**, toward each
country, `country k` being the ledger's country `k`:
* `demanded`: what the instalments demanded is what the household paid and still owes on account of it;
* `base`: the base of its instalments is the year before's assessed base, nothing if that is not assessed;
* `assessed`: it is assessed exactly when the household's is, and only once the ledger has closed it. -/
structure DuesOf (country : Fin 2 → J) (h : Household J P (Fin N) Sec W Status Item Carry) (Y : TaxYear)
    (d : books.ledger.Dues) : Prop where
  demanded : ∀ k : Fin 2, (d.demanded.val[k.val]!).val =
    TaxPaid.onAccount h.taxPaid (country k) Y + TaxDue.onAccount h.owed (country k) Y
  base : ∀ k : Fin 2, (d.base.val[k.val]!).val = (h.assessed (country k) Y.before).elim 0 (·.base)
  assessed : ∀ k : Fin 2, d.assessed = (h.assessed (country k) Y).isSome
  closed : d.assessed = true → d.closed.isSome

/-- **The ledger's tax owing `o` stands for the household's tax at the start of `month`**, its dues read
as `fall_due` reads them in the month (`turned`):
* `before`, `this`: the year before's and this year's dues stand for the household's tax of those years;
* `settled`: each balance of the year before has fallen due exactly when the year is assessed and April,
  each balance's month (`paying::us`, `paying::canada`), has passed;
* `unsettled`: no balance of this year has fallen due;
* `assessable`: in February the year before is closed, so that the ledger assesses it as the household's
  is assessed. -/
structure DuesCorr (country : Fin 2 → J) (month : Month) (h : Household J P (Fin N) Sec W Status Item Carry)
    (o : books.ledger.Owing) : Prop where
  before : DuesOf country h month.taxYear.before (turned (calendar month) o).before
  this : DuesOf country h month.taxYear (turned (calendar month) o).this
  settled : ∀ k : Fin 2, (turned (calendar month) o).before.settled.val[k.val]! = true ↔
    ((turned (calendar month) o).before.assessed = true ∧ 4 < calendar month)
  unsettled : ∀ k : Fin 2, (turned (calendar month) o).this.settled.val[k.val]! = false
  assessable : calendar month = 2 → (turned (calendar month) o).before.closed.isSome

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

/-- The month after a month with no tax day is in the same tax year, and its place is one later. -/
theorem away_next {month : Month} (away : Away month) :
    calendar (month + 1) = calendar month + 1 ∧ (month + 1).taxYear = month.taxYear := by
  unfold Away calendar at away
  unfold calendar
  have e : (month + 1).index = month.index + 1 := rfl
  refine ⟨by rw [e]; omega, ?_⟩
  simp only [Month.taxYear, Month.year, e]
  congr 1
  omega

/-- **The correspondence carries over a month with no tax day** to the household after it, if that keeps
the assessments and what was paid and owed on account of each year, the ledger's tax owing being as it
was. -/
theorem DuesCorr.next {country : Fin 2 → J} {month : Month} {h h' : Household J P (Fin N) Sec W Status Item Carry}
    {o : books.ledger.Owing} (dc : DuesCorr country month h o) (away : Away month)
    (assessed : h'.assessed = h.assessed)
    (onAccount : ∀ j Y, TaxPaid.onAccount h'.taxPaid j Y + TaxDue.onAccount h'.owed j Y =
      TaxPaid.onAccount h.taxPaid j Y + TaxDue.onAccount h.owed j Y) :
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
  rw [t1] at b th st un
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [t2, ey]; exact dof _ _ b
  · rw [t2, ey]; exact dof _ _ th
  · intro k
    rw [t2, st k, ec]
    unfold Away at away
    constructor <;> rintro ⟨ha, -⟩ <;> exact ⟨ha, by omega⟩
  · intro k; rw [t2]; exact un k
  · intro h2; rw [ec] at h2; unfold Away at away; omega

/-- **The scope of the opening, for its tax**, at the opening month `now`:
* `late`: the opening month is after February, so that no month of the run assesses the year before the
  opening, whose tax the ledger is not told;
* `none_assessed`: the household has no assessed year;
* `nothing_paid`: it has paid nothing on account of the opening year's tax or the year before's. -/
structure OpeningIn (now : Month) (h : Household J P (Fin N) Sec W Status Item Carry) : Prop where
  late : 3 ≤ calendar now
  none_assessed : ∀ j Y, h.assessed j Y = none
  nothing_paid : ∀ j, TaxPaid.onAccount h.taxPaid j now.taxYear = 0 ∧
    TaxPaid.onAccount h.taxPaid j now.taxYear.before = 0

/-- **At the opening the tax owing stands for the household's tax**: the ledger opens owing nothing of
either year (`ledger::EMPTY_DUES`), and the household opens as `OpeningIn` says, owing nothing. -/
theorem opening (country : Fin 2 → J) {month : Month} {h : Household J P (Fin N) Sec W Status Item Carry}
    (oin : OpeningIn month h) (nothing_owed : h.owed = []) :
    DuesCorr country month h { before := books.ledger.EMPTY_DUES, this := books.ledger.EMPTY_DUES } := by
  obtain ⟨late, none_assessed, nothing_paid⟩ := oin
  have t : turned (calendar month) { before := books.ledger.EMPTY_DUES, this := books.ledger.EMPTY_DUES } =
      { before := books.ledger.EMPTY_DUES, this := books.ledger.EMPTY_DUES } := by
    unfold turned; have : calendar month ≠ 1 := by omega
    simp only [this, ↓reduceIte]
  have empty : ∀ Y, (∀ j, TaxPaid.onAccount h.taxPaid j Y = 0) →
      DuesOf country h Y books.ledger.EMPTY_DUES := fun Y hy =>
    ⟨fun k => by
        rcases fin2 k with rfl | rfl <;> unfold books.ledger.EMPTY_DUES <;>
          simp [hy, nothing_owed, TaxDue.onAccount],
      fun k => by rcases fin2 k with rfl | rfl <;> unfold books.ledger.EMPTY_DUES <;> simp [none_assessed],
      fun k => by unfold books.ledger.EMPTY_DUES; simp [none_assessed],
      fun ha => by unfold books.ledger.EMPTY_DUES at ha; simp at ha⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [t]; exact empty _ fun j => (nothing_paid j).2
  · rw [t]; exact empty _ fun j => (nothing_paid j).1
  · intro k; rw [t]; rcases fin2 k with rfl | rfl <;> unfold books.ledger.EMPTY_DUES <;> simp
  · intro k; rw [t]; rcases fin2 k with rfl | rfl <;> unfold books.ledger.EMPTY_DUES <;> simp
  · intro h2; omega

/-- **The correspondence carries over a month with no tax day, no assessment and no fresh dues** to the
household the specification's month gives, the ledger's tax owing being as it was. -/
theorem step_next [FinEnum J] [FinEnum P] {Rates : J → Type} {Election : Type}
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) {country : Fin 2 → J} {ow : books.ledger.Owing}
    (dc : DuesCorr country month h ow) (away : Away month) (hassess : Laws.assessing month before = false)
    (fresh : ∀ paid withheld owed, Laws.dues month law before h.assessed h.assessed paid withheld owed = []) :
    DuesCorr country (month + 1) (step plans identical assess month law before h a o).1 ow := by
  have ka := step_assessed plans identical assess month law before h a o hassess
  refine dc.next away ka fun j Y => ?_
  rw [step_onAccount, ka, fresh]
  simp [TaxDue.onAccount]

end Merrillfront.Simulator.Ledger.TieDues
