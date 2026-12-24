module

public import Merrillfront.Household.OneBasketBand
public import Mathlib.Algebra.BigOperators.Fin

/-!
# An invented household outside its band

A household of 10,000 cents holds stock between a half and seven tenths, and
trades to 55 or 65 percent. With 7,100 of stock a review sells 600; its sheltered
accounts move 50 of it, and the taxable account sells the other 550.

Its sleeve has four lots, with ten share units to a share worth 100: two shares and
a half of one security, three shares of another, a share and four tenths of the
first, and half a share of a third. The first two lots bring 500. The third has the
last whole share of its security, so it brings its own part and the first lot's
along: 690 in all. With 4,900 of stock a review buys 600 instead: 100 in the
sheltered accounts, 200 from spare cash, 300 from bonds. The household meets every
hypothesis of the theorems of `OneBasketBand.lean`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice

namespace Merrillfront.OneBasketBandExample

open Merrillfront.OneBasket

def band : Array U32 4#usize :=
  Array.make 4#usize [500000#u32, 550000#u32, 650000#u32, 700000#u32]

theorem in_order : InOrder band := by simp [InOrder, bound, band]

private theorem ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ r => p r ⦄) :
    ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- Too much stock: 600 to sell. -/
theorem above : ∃ r, shift band 10000#u64 7100#u64 = ok r ∧ r.1.val = 600 ∧ r.2.val = 0 := by
  obtain ⟨r, run, right⟩ := ok_of_spec (shift_spec band 10000#u64 7100#u64 in_order)
  refine ⟨r, run, shift_unique right ⟨fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · simp [bound, band]
  · rintro n ⟨h1, h2⟩
    simp [bound, band] at h1 h2
    omega
  all_goals simp [bound, band]

/-- Too little: 600 to buy. -/
theorem below : ∃ r, shift band 10000#u64 4900#u64 = ok r ∧ r.1.val = 0 ∧ r.2.val = 600 := by
  obtain ⟨r, run, right⟩ := ok_of_spec (shift_spec band 10000#u64 4900#u64 in_order)
  refine ⟨r, run, shift_unique right ⟨?_, fun _ => ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · simp [bound, band]
  · simp [bound, band]
  · intro n h
    simp [bound, band] at h
    omega
  all_goals simp [bound, band]

/-- The taxable account sells the 550 the sheltered accounts did not move. -/
theorem asked_above : ∃ a, asked (600#u64, 0#u64) 50#u64 0#u64 true = ok (some a) ∧
    a.stock.val = 550 ∧ a.cash.val = 0 ∧ a.bonds.val = 0 := by
  obtain ⟨_ | a, run, right, never⟩ := ok_of_spec (asked_spec 600#u64 0#u64 50#u64 0#u64 true)
  · simp at never
  · exact ⟨a, run, asks_unique (right a rfl)
      ⟨by simp, fun _ => by simp, fun h => by simp at h, fun h => by simp at h⟩⟩

/-- Below the band it spends its spare 200, then sells bonds for 300. -/
theorem asked_below : ∃ a, asked (0#u64, 600#u64) 100#u64 200#u64 true = ok (some a) ∧
    a.stock.val = 0 ∧ a.cash.val = 200 ∧ a.bonds.val = 300 := by
  obtain ⟨_ | a, run, right, never⟩ := ok_of_spec (asked_spec 0#u64 600#u64 100#u64 200#u64 true)
  · simp at never
  · exact ⟨a, run, asks_unique (right a rfl)
      ⟨by simp, fun h => by simp at h, fun _ _ => by simp, fun _ _ => by simp⟩⟩

/-- A lot's place in the walk: the lots are listed in order. -/
def place (under : Bool) (i : Usize) : Rank := ⟨under, 0#u128, false, 0#u64, i⟩

def lots : List Offer :=
  [⟨place false 0#usize, 0#usize, 10#u128, 25#u64, true⟩,
   ⟨place false 1#usize, 1#usize, 10#u128, 30#u64, true⟩,
   ⟨place false 2#usize, 0#usize, 10#u128, 14#u64, true⟩,
   ⟨place true 3#usize, 2#usize, 10#u128, 5#u64, true⟩]

abbrev lot (a : Fin 4) : Offer := lots[a]

/-- The lots can be sold down through, so `sell_down` answers. -/
theorem ready : Ready lots := by
  constructor
  · simp [lots, place, Before, key, Prod.Lex.toLex_lt_toLex]
  · intro a
    show (lot a).security.val < Usize.max
    fin_cases a <;> simp [lot, lots] <;> scalar_tac
  · show ∑ a : Fin 4, (lot a).price.val * (lot a).left.val ≤ U128.max
    simp [lot, lots, Fin.sum_univ_succ, U128.max, U128.numBits]

theorem in_walk : ∀ a b : Fin 4, a < b → Before (lot a).rank (lot b).rank := by
  intro a b lt
  exact List.pairwise_iff_getElem.mp ready.ordered a.val b.val a.isLt b.isLt lt

/-- What a walk takes of each lot. -/
def pieces_ : List Item :=
  [⟨place false 0#usize, 2#u64, 100#u128, 0#u128⟩,
   ⟨place false 1#usize, 3#u64, 100#u128, 0#u128⟩,
   ⟨place false 2#usize, 1#u64, 100#u128, 90#u128⟩,
   ⟨place true 3#usize, 1#u64, 50#u128, 0#u128⟩]

abbrev item (a : Fin 4) : Item := pieces_[a]

theorem are_pieces : ∀ a, IsPiece lot 10 a (item a) := by
  intro a
  constructor <;> fin_cases a <;>
    simp [item, pieces_, lot, lots, Closes, late, OneBasket.along, part, Same, Fin.forall_fin_succ,
      Fin.sum_univ_succ]

def taken : Fin 4 → ℕ := ![2, 3, 1, 0]
def sold : Fin 4 → ℕ := ![25, 30, 14, 0]

theorem start : IsStart item taken := by
  constructor
  · intro a; fin_cases a <;> simp [item, pieces_, taken]
  · intro a b; fin_cases a <;> fin_cases b <;>
      simp [item, pieces_, taken, place, Before, key, Prod.Lex.toLex_lt_toLex]

/-- The pieces are the units sold, the first security's parts among them. -/
theorem units : unitsOf lot 10 taken = sold := by
  funext a
  fin_cases a <;>
    simp [unitsOf, Gone, Same, lot, lots, taken, sold, Fin.forall_fin_succ, Fin.exists_fin_succ]

/-- Three lots are the first point worth 550. -/
theorem sells : SellsDown lot 10 550 sold := by
  refine ⟨item, taken, are_pieces, FirstEnough.congr (E := fun z => 550 ≤ worth item z)
    ⟨start, Or.inl ?_, ?_⟩ fun z hz => by
      rw [worth_units (by omega) in_walk are_pieces hz], units.symm⟩
  · simp [worth, Fin.sum_univ_succ, item, pieces_, taken, pieces]
  · intro z hz le ne enough
    have l0 : z 0 ≤ 2 := le 0
    have l1 : z 1 ≤ 3 := le 1
    have l2 : z 2 ≤ 1 := le 2
    have l3 : z 3 ≤ 0 := le 3
    have before : ∀ a b : Fin 4, a < b → Before (item a).rank (item b).rank := by
      intro a b lt
      rw [(are_pieces a).rank, (are_pieces b).rank]
      exact in_walk a b lt
    have e1 : 0 < z 2 → z 0 = 2 := hz.entire 0 2 (before 0 2 (by decide))
    have e2 : 0 < z 2 → z 1 = 3 := hz.entire 1 2 (before 1 2 (by decide))
    have total : worth item z = pieces (item 0) (z 0) + pieces (item 1) (z 1) +
        pieces (item 2) (z 2) + pieces (item 3) (z 3) := by
      simp [worth, Fin.sum_univ_succ, add_assoc]
    rw [total] at enough
    simp [pieces, item, pieces_] at enough
    have all : z 0 = 2 ∧ z 1 = 3 ∧ z 2 = 1 ∧ z 3 = 0 := by
      split at enough <;> omega
    apply ne
    funext a
    fin_cases a
    · exact all.1
    · exact all.2.1
    · exact all.2.2.1
    · exact all.2.2.2

/-- No more than is left, in the order of the walk, and the first security goes entire. -/
example : ∀ a, sold a ≤ (lot a).left.val := (sells_means (by omega) in_walk sells).1

/-- The translated function sells those units. -/
theorem sell_down_answers (s : Slice Offer) (h : s.val = lots) :
    ∃ v, sell_down s 10#u64 550#u128 = ok (some v) ∧ v.val.map (·.val) = [25, 30, 14, 0] := by
  obtain ⟨r, run, answers, right⟩ := ok_of_spec (sell_down_spec s 10#u64 550#u128)
  obtain _ | v := r
  · exact absurd rfl (answers (by simp) (h ▸ ready))
  obtain ⟨len, -, sole⟩ := right v rfl
  have lined : ∀ l : List Offer, l = lots → ∃ u : Fin l.length → ℕ,
      SellsDown (fun a : Fin l.length => l[a]) 10 550 u ∧
        ∀ m (hm : m < l.length) (hm4 : m < 4), u ⟨m, hm⟩ = sold ⟨m, hm4⟩ := by
    rintro l rfl
    exact ⟨sold, sells, fun _ _ _ => rfl⟩
  obtain ⟨u, hu, same⟩ := lined s.val h
  have e := sole u hu
  have four : s.val.length = 4 := by rw [h]; rfl
  refine ⟨v, run, ?_⟩
  have at_ : ∀ (m : ℕ) (hm : m < 4), sold ⟨m, hm⟩ = (v.val[m]?.getD 0#u64).val := by
    intro m hm
    rw [← same m (by omega) hm, e]
  have a0 := at_ 0 (by omega)
  have a1 := at_ 1 (by omega)
  have a2 := at_ 2 (by omega)
  have a3 := at_ 3 (by omega)
  rw [four] at len
  generalize v.val = l at len a0 a1 a2 a3 ⊢
  match l, len with
  | [a, b, c, d], _ =>
    simp [sold] at a0 a1 a2 a3
    simp [← a0, ← a1, ← a2, ← a3]

end Merrillfront.OneBasketBandExample
