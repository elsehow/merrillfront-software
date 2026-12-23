module

public import Merrillfront.Simulator.Ledger.LotsListed
public import Merrillfront.Law.US.HoldingPeriod
public import Merrillfront.Core.Time.Calendar

/-!
# The terms of a sale are the law's holding period

The shell gives each sale the terms `books::lots::SaleDay`, the sale's day counted from 1 January of
year 0. They call a lot acquired on a day long term by `taxes::holding::long_term_days`, which the
books translate with the rest of `taxes/src/holding.rs` (`Core/Extracted/Books.lean`). Here that
translation is shown to be the law's holding period on the dates whose day counts they are
(`long_term_days_spec`), so the lots' terms agree with `Law.US.classifyHoldingPeriod`
(`saleDay_longAgrees`) and the listed sale needs no fact about the shell's dates.

1. **A day count names its date** (`date_of_day_spec`): the year from an estimate at most a year
   off (`year_estimate`), then the month from what is left (`month_of_rest`).
2. **The anniversary is 365 or 366 days on** (`anniversary_days`), so only a sale 366 days after
   the start reads the calendar, and there the anniversary is the law's (`long_term_spec`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Lots.SaleTerms

/-- A Rust date, as the books translate it, has the year, month and day of `d`. -/
def Reads (r : books.taxes.Date) (d : Date) : Prop :=
  r.year.val = d.year ∧ r.month.val = d.month ∧ r.day.val = d.day

/-! ## The arithmetic -/

/-- **The anniversary of a holding period is 365 or 366 days after its start.** -/
theorem anniversary_days (s : Date) :
    s.days + 365 ≤ (Law.US.holdingAnniversary s).days ∧ (Law.US.holdingAnniversary s).days ≤ s.days + 366 := by
  obtain ⟨y, m, d, ⟨m1, m2⟩, ⟨d1, d2⟩⟩ := s
  simp only [Law.US.holdingAnniversary, Date.withYear, Date.days, yearStart_succ] at *
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  all_goals simp [monthsDays, daysIn, daysInYear] at *
  all_goals cases hy : leap y <;> cases hy' : leap (y + 1) <;> simp [hy, hy'] at * <;> omega

/-- **The year's estimate is at most a year off**: `d * 400 / 146097` years have at most one year
too many or too few days for `d`. -/
theorem year_estimate (d : ℕ) :
    (yearStart (d * 400 / 146097 + 1) ≤ d → d < yearStart (d * 400 / 146097 + 2)) ∧
      (d < yearStart (d * 400 / 146097) →
        1 ≤ d * 400 / 146097 ∧ yearStart (d * 400 / 146097 - 1) ≤ d) := by
  unfold yearStart
  omega

/-- The months from March are `(5 * k + 2) / 153` on, `k` days into them. -/
theorem march_div (k j : ℕ) (lo : 153 * j ≤ 5 * k + 2) (hi : 5 * k + 2 < 153 * (j + 1)) :
    (5 * k + 2) / 153 = j :=
  Nat.div_eq_of_lt_le (by omega) (by omega)

set_option hygiene false in
local macro "month_case" j:term : tactic =>
  `(tactic| (simp only [monthsDays, daysIn, Nat.reduceSub, Nat.reduceAdd] at *
             cases hy : leap y <;> simp only [hy] at * <;> simp at * <;>
               (try rw [march_div _ $j (by omega) (by omega)]) <;> omega))

/-- **What is left of a day count after its year names its month and day**: in January the first
31 days, in February the next 28 or 29, and from March on months whose lengths repeat 31, 30, 31,
30, 31 every 153 days. -/
theorem month_of_rest (y m d : ℕ) (m1 : 1 ≤ m) (m2 : m ≤ 12) (d1 : 1 ≤ d) (d2 : d ≤ daysIn y m) :
    let rest := monthsDays y (m - 1) + (d - 1)
    let l := if leap y then 1 else 0
    (rest < 31 → m = 1 ∧ d = rest + 1) ∧ (31 ≤ rest → rest < 59 + l → m = 2 ∧ d = rest - 30) ∧
      (31 ≤ rest → 59 + l ≤ rest →
        m = (5 * (rest - 59 - l) + 2) / 153 + 3 ∧
          d = rest - 59 - l - (153 * ((5 * (rest - 59 - l) + 2) / 153) + 2) / 5 + 1) := by
  intro rest l
  simp only [rest, l]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 ∨
    m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  · month_case 0
  · month_case 0
  · month_case 0
  · month_case 1
  · month_case 2
  · month_case 3
  · month_case 4
  · month_case 5
  · month_case 6
  · month_case 7
  · month_case 8
  · month_case 9

/-! ## The translation -/

@[step]
theorem is_leap_spec (year : U128) : books.taxes.holding.is_leap year ⦃ r => r = leap year.val ⦄ := by
  unfold books.taxes.holding.is_leap
  step as ⟨a, a_eq⟩
  split
  · step as ⟨b, b_eq⟩
    split
    · simp_all [leap]
    · step as ⟨c, c_eq⟩
      have same : (c = 0#u128) ↔ year.val % 400 = 0 := by scalar_tac
      simp_all [leap]
      rw [Bool.eq_iff_iff]
      simp
  · simp_all [leap]

@[step]
theorem days_in_spec (year month : U128) :
    books.taxes.holding.days_in year month ⦃ r => r.val = daysIn year.val month.val ⦄ := by
  unfold books.taxes.holding.days_in
  split
  · step as ⟨b, b_eq⟩
    split <;> simp_all [daysIn]
  · split <;> (try split) <;> (try split) <;> (try split) <;> simp_all [daysIn]

@[step]
theorem min_spec (a b : U128) : books.taxes.min a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold books.taxes.min
  split <;> simp only [WP.spec_ok] <;> scalar_tac

theorem before_spec (a b : books.taxes.Date) {x y : Date} (ha : Reads a x) (hb : Reads b y) :
    books.taxes.holding.before a b ⦃ r => (r = true ↔ x.days < y.days) ⦄ := by
  unfold books.taxes.holding.before
  rw [Date.days_lt_iff]
  obtain ⟨ay, am, ad⟩ := ha
  obtain ⟨by', bm, bd⟩ := hb
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all

theorem anniversary_spec (start : books.taxes.Date) {x : Date} (h : Reads start x) (room : x.year < U128.max) :
    books.taxes.holding.holding_anniversary start ⦃ r => Reads r (Law.US.holdingAnniversary x) ⦄ := by
  unfold books.taxes.holding.holding_anniversary
  obtain ⟨y, m, d⟩ := h
  have notMax : ¬ start.year = core.num.U128.MAX := by
    intro same
    rw [same] at y
    simp only [core.num.U128.MAX, U128.rMax] at y
    scalar_tac
  rw [ite_eq_right notMax]
  step as ⟨year, year_eq⟩
  step as ⟨days, days_eq⟩
  step as ⟨day, day_eq⟩
  simp only [Reads, Law.US.holdingAnniversary, Date.withYear]
  refine ⟨by omega, m, ?_⟩
  simp [day_eq, days_eq, year_eq, y, m, d]

theorem long_term_spec (start sold : books.taxes.Date) {x y : Date} (hx : Reads start x) (hy : Reads sold y)
    (room : x.year < U128.max) :
    books.taxes.holding.long_term start sold ⦃ r =>
      (r = true ↔ Law.US.classifyHoldingPeriod x y = .longTerm) ⦄ := by
  unfold books.taxes.holding.long_term
  step with anniversary_spec start hx room as ⟨a, a_eq⟩
  refine WP.spec_mono (before_spec a sold a_eq hy) fun r h => ?_
  rw [h, Law.US.longTerm_iff]

@[step]
theorem year_start_spec (year : U64) : books.taxes.holding.year_start year ⦃ r => r.val = yearStart year.val ⦄ := by
  unfold books.taxes.holding.year_start
  step*
  simp only [yearStart]
  scalar_tac

/-- **The date of a day count**: the date whose day count it is. -/
theorem date_of_day_spec (day : U64) (x : Date) (hx : x.days = day.val) :
    books.taxes.holding.date_of_day day ⦃ r => Reads r x ⦄ := by
  have inYear := x.days_in_year
  rw [hx] at inYear
  have est := year_estimate day.val
  have fits : day.val * 400 / 146097 + 1 < U64.size := by scalar_tac
  have stairs (y : ℕ) (lo : yearStart y ≤ day.val) (hi : day.val < yearStart (y + 1)) : y = x.year :=
    stair_unique yearStart_mono lo hi inYear.1 inYear.2
  unfold books.taxes.holding.date_of_day
  step*
  have dv : i5.val = day.val := by simp [i5_post]
  have gv : guess.val = day.val * 400 / 146097 := by
    have : i2.val < U64.size := by scalar_tac
    simp only [guess_post, UScalar.cast_val_eq, i2_post, i1_post]
    scalar_tac
  have hy : (if i4 ≤ i5 then Result.ok i3 else do
      let i6 ← lift (UScalar.cast UScalarTy.U128 day)
      let i7 ← books.taxes.holding.year_start guess
      if i6 < i7 then guess - 1#u64 else Result.ok guess) ⦃ y => y.val = x.year ⦄ := by
    split
    · rename_i c1
      simp only [WP.spec_ok]
      have : yearStart (day.val * 400 / 146097 + 1) ≤ day.val := by scalar_tac
      have hi := est.1 this
      exact stairs _ (by rw [i3_post, gv]; exact this) (by rw [i3_post, gv]; exact hi)
    · rename_i c1
      step as ⟨i6, i6_post⟩
      step as ⟨i7, i7_post⟩
      have d6 : i6.val = day.val := by simp [i6_post]
      split
      · rename_i c2
        have : day.val < yearStart (day.val * 400 / 146097) := by scalar_tac
        obtain ⟨g1, lo⟩ := est.2 this
        step as ⟨g, g_post⟩
        exact stairs _ (by rw [g_post, gv]; exact lo) (by rw [g_post, gv, Nat.sub_add_cancel g1]; exact this)
      · rename_i c2
        simp only [WP.spec_ok]
        exact stairs _ (by rw [gv]; scalar_tac) (by rw [gv]; scalar_tac)
  step with hy as ⟨year, year_eq⟩
  step*
  have yv : year_u.val = x.year := by simp [year_u_post, year_eq]
  have rv : rest.val = monthsDays x.year (x.month - 1) + (x.day - 1) := by
    have : i6.val = day.val := by simp [i6_post]
    rw [rest_post, this, i7_post, year_eq, ← hx]
    unfold Date.days
    omega
  have mr := month_of_rest x.year x.month x.day x.month_valid.1 x.month_valid.2 x.day_valid.1 x.day_valid.2
  simp only at mr
  rw [← rv] at mr
  have hl : (if b = true then Result.ok 1#u128 else Result.ok 0#u128) ⦃ l =>
      l.val = if leap x.year then 1 else 0 ⦄ := by
    rw [b_post, yv]
    split <;> simp_all
  step with hl as ⟨l, l_eq⟩
  rw [← l_eq] at mr
  obtain ⟨jan, feb, later⟩ := mr
  clear hy hl est stairs inYear i1_post i2_post guess_post i3_post i4_post i5_post dv gv fits i_post
  have lle : l.val ≤ 1 := by rw [l_eq]; split <;> simp
  split
  · rename_i c
    obtain ⟨m1, d1⟩ := jan (by scalar_tac)
    step as ⟨i8, i8_post⟩
    simp only [Reads]
    exact ⟨yv, by rw [m1]; rfl, by rw [i8_post, d1]⟩
  · rename_i c
    step as ⟨i8, i8_post⟩
    split
    · rename_i c'
      obtain ⟨m2, d2⟩ := feb (by scalar_tac) (by scalar_tac)
      step as ⟨i9, i9_post⟩
      simp only [Reads]
      exact ⟨yv, by rw [m2]; rfl, by rw [i9_post, d2]⟩
    · rename_i c'
      have r31 : 31 ≤ rest.val := by scalar_tac
      have r59 : 59 + l.val ≤ rest.val := by scalar_tac
      have e : i6.val = day.val := by simp [i6_post]
      have rd : rest.val ≤ day.val := by omega
      have dmax : day.val ≤ U64.max := by scalar_tac
      clear c c' jan feb
      step as ⟨i9, i9_post⟩
      step as ⟨fm, fm_post⟩
      step as ⟨i10, i10_post⟩
      step as ⟨i11, i11_post⟩
      step as ⟨months, months_post⟩
      step as ⟨i12, i12_post⟩
      step as ⟨i13, i13_post⟩
      step as ⟨i14, i14_post⟩
      step as ⟨i15, i15_post⟩
      step as ⟨i16, i16_post⟩
      have small : i16.val + 1 ≤ U128.max := by
        have : i16.val ≤ day.val := by
          rw [i16_post]
          refine le_trans (Nat.sub_le _ _) ?_
          rw [fm_post]
          refine le_trans (Nat.sub_le _ _) ?_
          rw [i9_post]
          exact le_trans (Nat.sub_le _ _) rd
        have h64 : U64.max + 1 ≤ U128.max := by simp [U64.max, U128.max, U64.numBits, U128.numBits]
        exact le_trans (Nat.add_le_add_right (le_trans this dmax) 1) h64
      step as ⟨i17, i17_post⟩
      obtain ⟨m3, d3⟩ := later r31 r59
      simp only [Reads]
      refine ⟨yv, ?_, ?_⟩
      · rw [m3, i12_post, months_post, i11_post, i10_post, fm_post, i9_post]
      · rw [d3, i17_post, i16_post, i15_post, i14_post, i13_post, months_post, i11_post, i10_post, fm_post,
          i9_post]

/-- **The terms of a sale on day counts are the law's holding period**: a holding started on the
day `start` is long term at a sale on the day `sold` exactly when the law's holding period, on the
dates of those days, says so. -/
theorem long_term_days_spec (start sold : U64) (x y : Date) (hx : x.days = start.val) (hy : y.days = sold.val) :
    books.taxes.holding.long_term_days start sold ⦃ r =>
      r = (Law.US.classifyHoldingPeriod x y == .longTerm) ⦄ := by
  have ann := anniversary_days x
  have iff := Law.US.longTerm_iff x y
  have short (no : ¬ (Law.US.holdingAnniversary x).days < y.days) :
      false = (Law.US.classifyHoldingPeriod x y == .longTerm) := by
    rw [← iff] at no
    cases c : Law.US.classifyHoldingPeriod x y <;> simp_all
  unfold books.taxes.holding.long_term_days
  split
  · simp only [WP.spec_ok]
    exact short (by scalar_tac)
  · step as ⟨g, g_post⟩
    split
    · simp only [WP.spec_ok]
      exact short (by scalar_tac)
    · split
      · simp only [WP.spec_ok]
        have long : (Law.US.holdingAnniversary x).days < y.days := by scalar_tac
        rw [← iff] at long
        simp [long]
      · step with date_of_day_spec start x hx as ⟨a, ha⟩
        step with date_of_day_spec sold y hy as ⟨b, hb⟩
        have room : x.year < U128.max := by
          have := x.days_in_year.1
          have : x.year ≤ yearStart x.year := by unfold yearStart; omega
          have : start.val ≤ U64.max := by scalar_tac
          have h64 : U64.max < U128.max := by simp [U64.max, U128.max, U64.numBits, U128.numBits]
          omega
        refine WP.spec_mono (long_term_spec a b ha hb room) fun r h => ?_
        cases r <;> cases c : Law.US.classifyHoldingPeriod x y <;> simp_all

/-- The books' terms of a sale on a day (`books::lots::SaleDay`), which the shell gives each sale. -/
abbrev saleTerms : books.lots.Terms books.lots.SaleDay := ⟨books.lots.SaleDay.Insts.BooksLotsTerms.long⟩

/-- **The shell's terms are the law's** (`SaleLift.LongAgrees`): the books' terms of a sale on a
day call a lot acquired on a day long term exactly when the law's holding period does, on the dates
of those days. So the listed sale's tie needs no fact about the shell's dates. -/
theorem saleDay_longAgrees : SaleLift.LongAgrees saleTerms id := by
  intro d day date acq hd hacq
  have := spec_with_result (long_term_days_spec day d acq date hacq hd)
  obtain ⟨r, ⟨eq, is⟩⟩ := WP.spec_exists this
  show books.taxes.holding.long_term_days day d = _
  rw [eq, is]

/-- The books' terms of a sale never fail. -/
theorem saleDay_long (d day : U64) : ∃ b, saleTerms.long (id d) day = Result.ok b := by
  obtain ⟨acq, hacq⟩ := Date.days_bijective.2 day.val
  obtain ⟨date, hd⟩ := Date.days_bijective.2 d.val
  exact ⟨_, saleDay_longAgrees d day date acq hd hacq⟩

end Merrillfront.Simulator.Ledger.Lots.SaleTerms
