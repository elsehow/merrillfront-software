module

public import Merrillfront.Program.Domain
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Fin

/-! # The forecast

A forecast is a function of five things, and it has no settings of its own.

- The **world**: how each numbered life turns out, whatever the household does.
- The **law**.
- The **policy**.
- The **household** today.
- Which **lives** to live. -/

@[expose] public section

namespace Domain
variable {Word : Type} [DecidableEq Word]

/-! ## The world, drawn

What a month brings is read off one month of history, and off throws for what history does not say: a death, a lost job.

A life reads history in blocks, months one after another. In any month there is one chance in `length` that a new block begins,
wherever in history a throw says, so blocks are `length` months long on average (Politis and Romano's stationary bootstrap, 1994).
After the last month of history comes the first.

A forecast by date is a history that has not happened: every life reads its months in their order. -/

/-- Whether something happens that has `chances` chances in `of`. -/
def happens {of : ℕ} (chances : ℕ) (throw : Fin of) : Bool := throw < chances

/-- **A life's luck** is all the throws it will ever need. For each month: whether a block begins, where in history it would, and a
number below a billion for each other thing that may happen. It depends on the life's number, and on nothing else. -/
structure Luck (T length : ℕ) where
  begins : (month : ℕ) → Fin length
  start : (month : ℕ) → Fin T
  throw : (month thing : ℕ) → Fin (10 ^ 9)

/-- The month of history that a month of a life reads. -/
def reads {T length : ℕ} [NeZero T] (begins : ℕ → Fin length) (start : ℕ → Fin T) : (month : ℕ) → Fin T
  | 0 => start 0
  | month + 1 => if happens 1 (begins (month + 1)) then start (month + 1) else reads begins start month + 1

/-- **The world of each life.** `brings` says what a month of history and a month's throws bring to a household. -/
def drawn {T length : ℕ} [NeZero T] (luck : ℕ → Luck T length) (brings : Fin T → (ℕ → Fin (10 ^ 9)) → World Word) (n : ℕ) : World Word :=
  fun h => brings (reads (luck n).begins (luck n).start h.month) ((luck n).throw h.month) h

/-! ## The forecast -/

/-- **The forecast**: how each life ends. -/
def forecast (world : ℕ → World Word) (law : Law Word) (policy : Policy Word) (start : Household Word) (months : ℕ)
    (lives : Finset ℕ) : lives → Household Word :=
  fun n => life (world n) law policy start months

/-- A policy may be fitted to some lives. Then it is judged on others. -/
def judge (world : ℕ → World Word) (law : Law Word) (fit : (seen : Finset ℕ) → (seen → World Word) → Policy Word) (start : Household Word)
    (months : ℕ) (seen unseen : Finset ℕ) (_ : Disjoint seen unseen) : unseen → Household Word :=
  forecast world law (fit seen fun n => world n) start months unseen

/-- In what share of lives something came true. -/
def share {lives : Finset ℕ} (ends : lives → Household Word) (good : Household Word → Prop) [DecidablePred good] : ℚ :=
  (Finset.univ.filter fun n => good (ends n)).card / lives.card

/-! # What is proved -/

/-- **1. Every month of history is equally likely, at every point in a life.** Wherever the block it is in began, exactly one throw
for that start leads to each, so a life expects of every month what history did on average. -/
theorem evenly {T length : ℕ} [NeZero T] (begins : ℕ → Fin length) (month : ℕ) :
    ∃ began ≤ month, ∀ start : ℕ → Fin T, Function.Bijective fun throw => reads begins (Function.update start began throw) month := by
  induction month with
  | zero => exact ⟨0, le_rfl, fun start => by simp [reads]⟩
  | succ month before =>
    by_cases new : happens 1 (begins (month + 1))
    · exact ⟨month + 1, le_rfl, fun start => by simp [reads, new]⟩
    · obtain ⟨began, le, each⟩ := before
      exact ⟨began, by omega, fun start => by simpa [reads, new] using (Equiv.addRight (1 : Fin T)).bijective.comp (each start)⟩

/-- **2. A chance is what it says.** Something with `chances` chances in `of` happens on exactly that many of the `of` throws. -/
theorem chance {of : ℕ} (chances : ℕ) (most : chances ≤ of) : (Finset.univ.filter fun t : Fin of => happens chances t).card = chances := by
  simp only [happens, decide_eq_true_eq]; rw [Fin.card_filter_val_lt]; omega

end Domain
#print axioms Domain.evenly
#print axioms Domain.chance
