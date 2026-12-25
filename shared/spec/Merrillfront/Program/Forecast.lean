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

A life reads history in blocks: runs of so many months one after another, each starting where a throw says. After the last
month of history comes the first. -/

/-- **A life's luck** is all the throws it will ever need: where each block starts in history, and a number below a billion for each
other thing that may happen in a month. It depends on the life's number, and on nothing else. -/
structure Luck (T : ℕ) where
  start : (block : ℕ) → Fin T
  throw : (month thing : ℕ) → Fin (10 ^ 9)

/-- The month of history that a month of a life reads. -/
def reads {T : ℕ} [NeZero T] (length : ℕ) (start : ℕ → Fin T) (month : ℕ) : Fin T :=
  start (month / length) + Fin.ofNat T (month % length)

/-- Whether something happens that has so many chances in a billion. -/
def happens (chances : ℕ) (throw : Fin (10 ^ 9)) : Prop := throw < chances

/-- **The world of each life.** `brings` says what a month of history and a month's throws bring to a household. -/
def drawn {T : ℕ} [NeZero T] (luck : ℕ → Luck T) (length : ℕ) (brings : Fin T → (ℕ → Fin (10 ^ 9)) → World Word) (n : ℕ) : World Word :=
  fun h => brings (reads length (luck n).start h.month) ((luck n).throw h.month) h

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

/-- **1. Every month of history is equally likely, at every point in a life.** Exactly one throw leads to each, so a life
expects of every month what history did on average. -/
theorem evenly {T : ℕ} [NeZero T] (length month : ℕ) (start : ℕ → Fin T) :
    Function.Bijective fun throw => reads length (Function.update start (month / length) throw) month := by
  have : (fun throw => reads length (Function.update start (month / length) throw) month) = (· + Fin.ofNat T (month % length)) := by
    funext throw; simp [reads]
  rw [this]; exact (Equiv.addRight (Fin.ofNat T (month % length))).bijective

/-- **2. A chance is what it says.** Of a billion throws, something with so many chances in a billion happens on exactly that many. -/
theorem chance (chances : ℕ) (most : chances ≤ 10 ^ 9) : (Finset.univ.filter fun t : Fin (10 ^ 9) => (t : ℕ) < chances).card = chances := by
  rw [Fin.card_filter_val_lt]; omega

end Domain
#print axioms Domain.evenly
#print axioms Domain.chance
