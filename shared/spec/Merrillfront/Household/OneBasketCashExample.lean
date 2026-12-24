module

public import Merrillfront.Household.OneBasketCash
public import Mathlib.Algebra.BigOperators.Fin

/-!
# An invented household raises the cash to keep

Its sleeve holds one share of one security worth 5,000 cents and five of another worth
60 each, and an order costs 100 at least. The first share leaves 4,900. A share of the
second security leaves 40 less, for it is a new order; the next three leave 60 more
each. So for 4,870 cents to keep the first share is enough, that share with one of the
other is not, and that share with two again is: the rule sells the first share alone.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice
open books.broker_cash (Charges)

namespace Merrillfront.OneBasketCashExample

open Merrillfront.OneBasket

/-- A hundred cents an order at least, ten units to a share. -/
def charges : Charges := ⟨100#u128, 0#u128, 2#u32, 0#u128, 0#u32, 10#u64⟩

def place (i : Usize) : Rank := ⟨false, 0#u128, false, 0#u64, i⟩

def lots : List Offer :=
  [⟨place 0#usize, 0#usize, 500000000000000000000000#u128, 10#u64, true⟩,
   ⟨place 1#usize, 1#usize, 6000000000000000000000#u128, 50#u64, true⟩]

abbrev lot (a : Fin 2) : Offer := lots[a]

/-- No orders before this one. -/
def none_ (_ : Fin 2) : Sold := ⟨0#u64, 0#u128⟩

def pieces_ : List Item :=
  [⟨place 0#usize, 1#u64, 5000000000000000000000000#u128, 0#u128⟩,
   ⟨place 1#usize, 5#u64, 60000000000000000000000#u128, 0#u128⟩]

abbrev item (a : Fin 2) : Item := pieces_[a]

theorem are_pieces : ∀ a, IsPiece lot 10 a (item a) := by
  intro a
  constructor <;> fin_cases a <;>
    simp [item, pieces_, lot, lots, Closes, late, OneBasket.along, part, Same, Fin.forall_fin_succ,
      Fin.sum_univ_succ]

/-- What the books show once `sold` units are sold: what comes in, less the charges. -/
private theorem covers_iff (keep : ℕ) (sold : Fin 2 → ℕ) :
    Covers lot none_ charges 0 keep sold ↔
      keep + ((if sold 0 = 0 then 0 else 100) + if sold 1 = 0 then 0 else 100) ≤
        500 * sold 0 + 6 * sold 1 := by
  have g : ∀ k m : ℕ, nearest (m * cent * k) cent = m * k := by
    intro k m
    rw [show m * cent * k = m * k * cent by ring]
    have pos : 0 < cent := by simp [cent]
    generalize cent = C at pos
    simp [nearest, Nat.mul_div_cancel _ pos]
    omega
  have g0 : nearest (500000000000000000000000 * sold 0) cent = 500 * sold 0 := by
    rw [← g (sold 0) 500]; norm_num [cent]
  have g1 : nearest (6000000000000000000000 * sold 1) cent = 6 * sold 1 := by
    rw [← g (sold 1) 6]; norm_num [cent]
  have least : nearest 100000 1000 = 100 := by decide
  have free : ∀ d, nearest 0 d = 0 := fun d => by simp [nearest]
  simp [Covers, charged, brought, orderUnits, orderWorth, ofSecurity, gross, charge, none_,
    Fin.sum_univ_succ, lot, lots, charges, g0, g1, least, free]

theorem one_is_enough : Covers lot none_ charges 0 4870 ![10, 0] := by
  rw [covers_iff]; simp

/-- One more share is not, and two are again. -/
theorem one_more_is_not : ¬ Covers lot none_ charges 0 4870 ![10, 10] ∧
    Covers lot none_ charges 0 4870 ![10, 20] := by
  constructor <;> rw [covers_iff] <;> simp

theorem start : IsStart item ![1, 0] := by
  constructor
  · intro a; fin_cases a <;> simp [item, pieces_]
  · intro a b; fin_cases a <;> fin_cases b <;>
      simp [item, pieces_, place, Before, key, Prod.Lex.toLex_lt_toLex]

private theorem units (z : Fin 2 → ℕ) (h : z 0 ≤ 1) (h1 : z 1 = 0) :
    unitsOf lot 10 z = ![10 * z 0, 0] := by
  have c : z 0 = 0 ∨ z 0 = 1 := by omega
  funext a
  fin_cases a <;> rcases c with c | c <;>
    simp [unitsOf, Gone, Same, lot, lots, Fin.forall_fin_succ, Fin.exists_fin_succ, c, h1]

/-- **The first share alone is sold.** -/
theorem raises : Raises lot none_ charges 10 0 4870 ![10, 0] := by
  have u : unitsOf lot 10 ![1, 0] = ![10, 0] := by
    rw [units _ (by simp) (by simp)]; simp
  refine ⟨item, ![1, 0], are_pieces, ⟨start, Or.inl (u ▸ one_is_enough), ?_⟩, u.symm⟩
  intro z _ le ne enough
  have l0 : z 0 ≤ 1 := le 0
  have l1 : z 1 = 0 := Nat.le_zero.mp (le 1)
  rw [units z l0 l1, covers_iff] at enough
  have : z 0 = 1 := by
    by_contra c
    have : z 0 = 0 := by omega
    simp [this] at enough
  apply ne
  funext a
  fin_cases a
  · exact this
  · exact l1

/-- Whatever the translated function answers for this sleeve, it is that. -/
theorem raise_answers (offers : Slice Offer) (before : Slice Sold) (x : Raised)
    (run : raise offers 10#u64 before 0#u64 4870#u64 charges = ok (some x))
    (s : Fin offers.val.length → ℕ)
    (same : Raises (lotsOf offers) (ordersOf before) charges 10 0 4870 s) :
    s = takenOf x.sold.val := by
  have right := raise_spec offers 10#u64 before 0#u64 4870#u64 charges
  rw [run, WP.spec_ok] at right
  exact (right x rfl).2.2.1 s same

/-- An order that brought 5,000 cents and cost 100, 1,200 of them for bonds, sets 3,700
aside. -/
theorem sets_aside :
    aside (fun _ : Fin 1 => ⟨10#u64, 5000000000000000000000000#u128⟩) charges
      1200000000000000000000000 = 3700 := by
  simp [aside, gross, charge, charges, nearest, cent]

end Merrillfront.OneBasketCashExample
