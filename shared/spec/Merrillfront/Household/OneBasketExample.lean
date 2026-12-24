module

public import Merrillfront.Household.OneBasket
public import Mathlib.Algebra.BigOperators.Fin

/-!
# An invented book, walked

Three lots of stock, with ten share units to a share and money in cents: three
shares worth 700 each that cost 1,800; a share and a half of another security,
worth 1,050, that cost 1,000; and four shares of the first that cost 2,680.
By distance from cost the walk reaches the third, then the second, then the
first. The household needs 2,900: the four shares of the third lot bring 2,800,
and the whole share of the second, the last its security has, brings its half
along. The book and the items meet every hypothesis of the theorems of
`OneBasket.lean`, so none of them speaks of nothing.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice

namespace Merrillfront.OneBasketExample

open Merrillfront.OneBasket

def first : Lot := ⟨0#usize, false, 30#u64, 70#u128, 1800#u128, false, 200#u64⟩
def second : Lot := ⟨1#usize, false, 15#u64, 70#u128, 1000#u128, true, 900#u64⟩
def third : Lot := ⟨0#usize, false, 40#u64, 70#u128, 2680#u128, false, 300#u64⟩

def book : Book :=
  { unit := 10#u64, household := 5950#u64, stock := 5950#u64, cash := 0#u64, review := true
    lots := alloc.vec.Vec.from [first, second, third] (by simp; scalar_tac)
    sheltered := alloc.vec.Vec.from [] (by simp) }

/-- The three items, in the order of the walk. -/
def items : List Item :=
  [⟨⟨false, 42857142857#u128, false, 300#u64, 2#usize⟩, 4#u64, 700#u128, 0#u128⟩,
   ⟨⟨false, 47619047619#u128, true, 900#u64, 1#usize⟩, 1#u64, 700#u128, 350#u128⟩,
   ⟨⟨false, 142857142857#u128, false, 200#u64, 0#usize⟩, 3#u64, 700#u128, 0#u128⟩]

/-- Every lot's figures fit, so each has a rank (`rank_spec`). -/
example : ∀ lot ∈ book.lots.val, Fine lot := by
  simp [book, first, second, third, Fine, apart, U128.max, U128.numBits]

/-- A walk can go down the items, so `walk` answers (`walk_spec`). -/
theorem walkable : Walkable items := by
  constructor
  · simp [items, Before, key, Prod.Lex.toLex_lt_toLex]
  · simp [items, OneBasket.Small, pieces, U128.max, U128.numBits]

/-- The items are at their lots' places in the walk. -/
theorem places : items.map (fun x => key x.rank) =
    [walkKey 10 third 2, walkKey 10 second 1, walkKey 10 first 0] := by
  simp [items, key, walkKey, third, second, first, apart]

/-- What the household sells, by lot: the walk's answer, with the half share. -/
def sold : ℕ → ℕ
  | 1 => 15
  | 2 => 40
  | _ => 0

/-- What the walk's answer is, item by item. -/
def taken : ℕ → ℕ
  | 0 => 4
  | 1 => 1
  | _ => 0

def item (a : Fin 3) : Item := items[a]

/-- Four shares and one with its half are the first point worth 2,900. -/
theorem enough_first :
    FirstEnough item (fun z => 2900 ≤ worth item z) (fun a => taken a.val) := by
  refine ⟨⟨?_, ?_⟩, Or.inl ?_, ?_⟩
  · intro a; fin_cases a <;> simp [item, items, taken]
  · intro a b; fin_cases a <;> fin_cases b <;>
      simp [item, items, taken, Before, key, Prod.Lex.toLex_lt_toLex]
  · simp [worth, Fin.sum_univ_succ, item, items, taken, pieces]
  · intro z start le ne enough
    have l0 : z 0 ≤ 4 := le 0
    have l1 : z 1 ≤ 1 := le 1
    have l2 : z 2 ≤ 0 := le 2
    have before : Before (item 0).rank (item 1).rank := by
      simp [item, items, Before, key, Prod.Lex.toLex_lt_toLex]
    have entire : 0 < z 1 → z 0 = 4 := start.entire 0 1 before
    have total : worth item z = pieces (item 0) (z 0) + pieces (item 1) (z 1) +
        pieces (item 2) (z 2) := by
      simp [worth, Fin.sum_univ_succ, add_assoc]
    rw [total] at enough
    simp [pieces, item, items] at enough
    have all : z 0 = 4 ∧ z 1 = 1 ∧ z 2 = 0 := by
      split at enough <;> omega
    apply ne
    funext a
    fin_cases a
    · exact all.1
    · exact all.2.1
    · exact all.2.2

private theorem ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ r => p r ⦄) :
    ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- The translated walk gives that answer. -/
theorem walk_answers (s : Slice Item) (h : s.val = items) :
    ∃ t, walk s 2900#u128 = ok (some t) ∧ t.val.map (·.val) = [4, 1, 0] := by
  obtain ⟨r, run, answers, right⟩ := ok_of_spec (walk_spec s 2900#u128)
  obtain _ | t := r
  · exact absurd rfl (answers (h ▸ walkable))
  obtain ⟨-, len, -, sole⟩ := right t rfl
  have is_first : ∀ l : List Item, l = items →
      FirstEnough (fun a : Fin l.length => l[a])
        (fun z => 2900 ≤ worth (fun a : Fin l.length => l[a]) z) (fun a => taken a.val) := by
    rintro l rfl
    exact enough_first
  have e := sole _ (is_first s.val h)
  have three : s.val.length = 3 := by rw [h]; rfl
  refine ⟨t, run, ?_⟩
  have at_ : ∀ m < 3, taken m = (t.val[m]?.getD 0#u64).val := fun m hm =>
    congrFun e ⟨m, by omega⟩
  have a0 := at_ 0 (by omega)
  have a1 := at_ 1 (by omega)
  have a2 := at_ 2 (by omega)
  rw [three] at len
  generalize t.val = l at len a0 a1 a2 ⊢
  match l, len with
  | [a, b, c], _ =>
    simp [taken] at a0 a1 a2
    simp [← a0, ← a1, ← a2]

/-- The rows of what is sold, so `rows_unique` speaks of something. -/
theorem rows : Rows book sold [⟨2, 40, 2800, 120⟩, ⟨1, 15, 1050, 50⟩] := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro i n pos
    match i with
    | 0 => simp [sold]; omega
    | 1 => simp [sold]
    | 2 => simp [sold]
    | i + 3 => simp [sold]; omega
  · simp [book, first, second, third]; norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨fun lot _ part => absurd (by simp [book]) part, fun lot at_ _ i other hi same => ?_⟩
    simp [book] at at_
    subst at_
    match i with
    | 0 => simp [book] at hi; subst hi; simp [first, second] at same
    | 1 => simp [book] at hi; subst hi; simp [sold, second]
    | 2 => simp [book] at hi; subst hi; simp [third, second] at same
    | i + 3 => simp [book] at hi

/-- The lots the household offers: all three. -/
def offered (i : ℕ) : Prop := i < 3

/-- The items without what the last share brings are the lots' whole shares, so
`starts_walk` applies: what is sold is the start of the sleeve's walk. -/
theorem starts : StartsWalk book offered sold := by
  let shares : Fin 3 → Item := fun a => { item a with last := 0#u128 }
  apply starts_walk (x := shares) (t := fun a => taken a.val) (by simp [book])
  · intro i lot _ hi
    match i with
    | 0 => simp [sold]
    | 1 => simp [book] at hi; subst hi; simp [sold, second]
    | 2 => simp [book] at hi; subst hi; simp [sold, third]
    | i + 3 => simp [book] at hi
  · intro i lot _ hi _
    match i with
    | 0 =>
      simp [book] at hi; subst hi
      refine ⟨2, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp [shares, item, items, key, walkKey, first, apart, book, sold, taken]
    | 1 =>
      simp [book] at hi; subst hi
      refine ⟨1, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp [shares, item, items, key, walkKey, second, apart, book, sold, taken]
    | 2 =>
      simp [book] at hi; subst hi
      refine ⟨0, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp [shares, item, items, key, walkKey, third, apart, book, sold, taken]
    | i + 3 => simp [book] at hi
  · exact ⟨enough_first.start.within, enough_first.start.entire⟩

end Merrillfront.OneBasketExample
