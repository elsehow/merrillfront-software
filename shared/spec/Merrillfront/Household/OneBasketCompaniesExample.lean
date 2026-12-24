module

public import Merrillfront.Household.OneBasketCompanies
public import Mathlib.Algebra.BigOperators.Fin

/-!
# An invented household of two companies sells stock

The benchmark holds half of each company. The household has 14,000 cents of the first
and 6,000 of the second, all its stock, and its policy asks for 19,000. It offers two
lots of the first company's stock at 1,000 cents a share: two shares at their cost and
three a tenth from it.

The band needs 1,000 cents: one share of the first lot. The other share of that lot is
within the price for the excess, and the second lot is not. The order is large enough,
and the band wants no more. The first company is then
3,000 cents above its part, 1,000 past the cap, and two shares of the second lot bring
it back, for each dollar sold moves it by half.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice books.companies

namespace Merrillfront.OneBasketCompaniesExample

open Merrillfront.OneBasket

def list_ {α : Type} (a b : α) : alloc.vec.Vec α := .from [a, b] (by simp; scalar_tac)

def household : Companies where
  of := .from [list_ 1000000000000#u64 0#u64] (by simp; scalar_tac)
  direct := .from [some 0#usize] (by simp; scalar_tac)
  benchmark := list_ 500000000000#u64 500000000000#u64
  has := list_ 14000000000000000#u128 6000000000000000#u128
  stock := 20000#u64
  policy := 19000#u64

def terms : Terms where
  price := 150000000000#u64
  floor := 100000000000#u64
  trading := 1000000000#u64
  order := 500000000000000000000000#u128
  cap := some 2000#u64
  buys := true

def lots : List Offer :=
  [⟨⟨false, 0#u128, false, 0#u64, 0#usize⟩, 0#usize, 100000000000000000000000#u128, 20#u64, true⟩,
   ⟨⟨false, 100000000000#u128, false, 0#u64, 1#usize⟩, 0#usize, 100000000000000000000000#u128,
    30#u64, true⟩]

abbrev lot (a : Fin 2) : Offer := lots[a]

private theorem gone_ (x y : ℕ) : OneBasket.gone lot ![x, y] 0 = 100 * (x + y) := by
  simp only [OneBasket.gone, ofSecurity, Fin.sum_univ_two, lot, lots]
  norm_num [cent]
  omega

/-- What is sold brings the first company down, and the second up, by half of it. -/
private theorem above_ (x y : ℕ) :
    above lot household 20000 ![x, y] 0 = (4000 - 50 * (x + y : ℤ)) * 10 ^ 12 ∧
    above lot household 20000 ![x, y] 1 = -((4000 - 50 * (x + y : ℤ)) * 10 ^ 12) := by
  constructor <;>
    simp [above, household, list_, gone_, OneBasket.target, holding] <;> ring

private theorem removes_ {x y : ℕ} (h : x + y < 80) :
    removes lot household ![x, y] 0 = 500000000000 := by
  have a0 : 0 < above lot household 20000 ![x, y] 0 := by rw [(above_ x y).1]; omega
  have a1 : ¬ 0 < above lot household 20000 ![x, y] 1 := by rw [(above_ x y).2]; omega
  have stock : household.stock.val = 20000 := rfl
  have two : household.benchmark.val.length = 2 := rfl
  have share : OneBasket.target household 0 = 500000000000 := rfl
  have holds : holding household 0 0 = 1000000000000 := rfl
  have one : 0 < household.of.val.length := Nat.zero_lt_one
  simp only [removes, shareAbove, stock, two, one, ite_true, Finset.sum_range_succ,
    Finset.sum_range_zero, a0, a1, ite_false, share, holds]
  norm_num

private theorem moves_ : moves household 0 True 0 = 500000000000 := by
  simp [moves, household, list_, OneBasket.target, holding]

private theorem left_ (x y : ℕ) : (leftOf lot ![x, y] 0).left.val = 20 - x ∧
    (leftOf lot ![x, y] 1).left.val = 30 - y :=
  ⟨left_of _ _ _, left_of _ _ _⟩

/-- A sale that leaves a share sells the shares alone. -/
private theorem units {s t : Fin 2 → ℕ} (a : Fin 2)
    (h : t a < (leftOf lot s a).left.val / 10) :
    unitsOf (leftOf lot s) 10 t = fun b => t b * 10 := by
  funext b
  rw [unitsOf, ite_eq_right]
  rintro ⟨all, -⟩
  have same : Same (leftOf lot s) a b := by fin_cases a <;> fin_cases b <;> rfl
  exact absurd (all a same).2 (not_le.mpr h)

/-- With a share left of it the first lot is the cheapest, whatever it moves. -/
private theorem first_lot {x y floor m : ℕ} {move : ℕ → ℕ} (hm : move 0 = m) (pos : 0 < m)
    (hf : floor ≤ m) (h : 10 ≤ 20 - x) :
    Cheapest (leftOf lot ![x, y]) 10 move floor 1000000000 0 := by
  refine ⟨⟨by rw [(left_ x y).1]; exact h, ?_, ?_, ?_⟩, fun b lt => absurd lt (by omega), ?_⟩
  · exact hm ▸ pos
  · exact hm ▸ hf
  · simp [leftOf, lot, lots, U64.max, U64.numBits]
  · intro b _
    fin_cases b
    · exact le_refl _
    · show (0 + 1000000000) * move 0 ≤ (100000000000 + 1000000000) * move 0
      exact Nat.mul_le_mul_right _ (by norm_num)

/-- With none left of it the second is. -/
private theorem second_lot {floor m : ℕ} {move : ℕ → ℕ} (hm : move 0 = m) (pos : 0 < m)
    (hf : floor ≤ m) : Cheapest (leftOf lot ![20, 0]) 10 move floor 1000000000 1 := by
  have none_ : ¬ CanMove 10 move floor 1000000000 (leftOf lot ![20, 0] 0) := fun h => by
    have := h.1; rw [(left_ 20 0).1] at this; norm_num at this
  refine ⟨⟨by rw [(left_ 20 0).2]; norm_num, hm ▸ pos, hm ▸ hf, ?_⟩, ?_, ?_⟩
  · simp [leftOf, lot, lots, U64.max, U64.numBits]
  · intro b lt can
    obtain rfl : b = 0 := by omega
    exact absurd can none_
  · intro b can
    fin_cases b
    · exact absurd can none_
    · exact le_refl _

private theorem worth_ (x y : ℕ) : dollars lot ![x, y] = 100000000000000000000000 * (x + y) := by
  simp [dollars, lot, lots, Fin.sum_univ_two]; ring

/-- One share of the first lot is the next sale for excess, when a share is wanted. -/
private theorem step {x need : ℕ} {price : Option ℕ} (hx : x = 0 ∨ x = 10)
    (more : 100000000000000000000000 * (x + 1) ≤ need)
    (least : x = 0 → need = 1000000000000000000000000)
    (within : ∀ p ∈ price, p = 150000000000) :
    ExcessStep lot household 10 terms need price ![x, 0] ![x + 10, 0] := by
  have d := worth_ x 0
  have r := removes_ (x := x) (y := 0) (by omega)
  refine ⟨by omega, 0, first_lot r (by norm_num) (by norm_num [terms]) (by omega), ?_, ?_⟩
  · intro p hp
    rw [within p hp]
    show (0 + 1000000000) * 10 ^ 12 ≤ 150000000000 * removes lot household ![x, 0] 0
    rw [r]; norm_num
  · have a0 := (above_ x 0).1
    have w : excessWorth lot household ![x, 0] 0 (need - dollars lot ![x, 0]) =
        min ((4000 - 50 * x) * 1000000000000000000000) (need - dollars lot ![x, 0]) := by
      show min (overUp (above lot household 20000 ![x, 0] 0).toNat whole * cent) _ = _
      rw [a0]
      rcases hx with rfl | rfl <;> norm_num [overUp, whole, cent]
    have one : min (overUp (excessWorth lot household ![x, 0] 0 (need - dollars lot ![x, 0]))
        ((lot 0).price.val * 10)) (((lot 0).left.val - x) / 10) = 1 := by
      rw [w, d]
      show min (overUp _ (100000000000000000000000 * 10)) ((20 - x) / 10) = 1
      rcases hx with rfl | rfl
      · rw [least rfl]; norm_num [overUp]
      · have : 0 < overUp (min ((4000 - 50 * 10) * 1000000000000000000000)
            (need - 100000000000000000000000 * (10 + 0))) (100000000000000000000000 * 10) := by
          unfold overUp
          split <;> omega
        omega
    funext b
    show _ = ![x, 0] b + unitsOf (leftOf lot ![x, 0]) 10 (fun d => if d = 0 then min (overUp
      (excessWorth lot household ![x, 0] 0 (need - dollars lot ![x, 0]))
        ((lot 0).price.val * 10)) (((lot 0).left.val - x) / 10) else 0) b
    rw [one, units 1 (by rw [(left_ x 0).2]; norm_num)]
    fin_cases b <;> simp

/-- **What the review sells**: a share for the band, another for the excess, and two of
the dearer lot for the cap. No company is left past it. -/
theorem trims : Trims lot household 10 terms 1000 ![10, 0] ![20, 0] ![20, 0] ![20, 0]
    ![20, 20]
    fun _ => false := by
  have start : (fun _ => 0 : Fin 2 → ℕ) = ![0, 0] := by funext b; fin_cases b <;> rfl
  have all : U128.max = 340282366920938463463374607431768211455 := by
    simp [U128.max, U128.numBits]
  refine ⟨⟨![10, 0], ?_, Or.inl ⟨by rw [worth_]; norm_num [cent], rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · rw [start]
    refine .next (step (Or.inl rfl) (by norm_num [cent]) (fun _ => by norm_num [cent]) (by simp))
      (.stop fun s h => ?_)
    have := h.1
    rw [worth_] at this
    norm_num [cent] at this
  · simp only [terms, ite_true]
    refine .next (step (Or.inr rfl) (by rw [all]; norm_num) (by simp) (by simp))
      (.stop fun s ⟨_, a, ca, within, _⟩ => ?_)
    have r := removes_ (x := 20) (y := 0) (by norm_num)
    obtain rfl := cheapest_unique ca (second_lot r (by norm_num) (by norm_num [terms]))
    have := within _ rfl
    replace this : (100000000000 + 1000000000) * 10 ^ 12 ≤
      150000000000 * removes lot household ![20, 0] 0 := this
    rw [r] at this
    norm_num at this
  · funext a
    have same : (lot a).security.val = 0 := by fin_cases a <;> rfl
    have large : ¬ worthOf lot ![20, 0] 0 < terms.order.val := by
      simp [worthOf, ofSecurity, Fin.sum_univ_two, lot, lots, terms]
    rw [withoutSmall, same, ite_eq_right large]
  · have enough : 1000 * cent ≤ dollars lot ![20, 0] := by rw [worth_]; norm_num [cent]
    refine ⟨_, ⟨_, .stop fun _ h => ?_, Or.inl ⟨enough, rfl⟩⟩, Or.inl ⟨fun a => ?_, rfl⟩⟩
    · exact absurd h.1 (not_lt.mpr enough)
    · rw [Nat.sub_eq_zero_of_le enough]
      simp [OneBasket.brings]
  · have aim : household.policy.val + min (dollars lot ![20, 0]) (1000 * cent) / cent = 20000 := by
      rw [worth_]; norm_num [cent, household]
    show Until (CapStep lot household 10 terms 2000 _) _ _
    rw [aim]
    refine .next (b := (![20, 20], fun _ => false)) ⟨0, ⟨by simp [household, list_], rfl, ?_,
      by simp, ?_⟩, ?_⟩ (.stop fun x ⟨k, far, _⟩ => ?_)
    · rw [(above_ 20 0).1]; norm_num
    · intro j hj _
      replace hj : j < 2 := by simpa [household, list_] using hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact le_refl _
      · rw [(above_ 20 0).1, (above_ 20 0).2, Int.natAbs_neg]
    · have over : 0 < above lot household 20000 ![20, 0] 0 := by
        rw [(above_ 20 0).1]; norm_num
      have m : moves household 0 (0 < above lot household 20000 ![20, 0] 0) 0 = 500000000000 := by
        rw [← moves_]; simp only [over]
      refine Or.inl ⟨rfl, rfl, 1, second_lot m (by norm_num) (Nat.zero_le _), ?_⟩
      have two : min (overUp (overUp ((above lot household 20000 ![20, 0] 0).natAbs - 2000 * whole)
          (moves household 0 (0 < above lot household 20000 ![20, 0] 0) 0) * cent)
          ((lot 1).price.val * 10)) (((lot 1).left.val - 0) / 10) = 2 := by
        rw [m, (above_ 20 0).1]
        show min (overUp _ (100000000000000000000000 * 10)) ((30 - 0) / 10) = 2
        norm_num [overUp, whole, cent]
      funext b
      show _ = ![20, 0] b + unitsOf (leftOf lot ![20, 0]) 10 (fun d => if d = 1 then
        min (overUp (overUp ((above lot household 20000 ![20, 0] 0).natAbs - 2000 * whole)
          (moves household 0 (0 < above lot household 20000 ![20, 0] 0) 0) * cent)
          ((lot 1).price.val * 10)) (((lot 1).left.val - 0) / 10) else 0) b
      rw [two, units 1 (by rw [(left_ 20 0).2]; norm_num)]
      fin_cases b <;> simp
    · have hk : k < 2 := by simpa [household, list_] using far.known
      have past := far.past
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · rw [(above_ 20 20).1] at past; norm_num at past
      · rw [(above_ 20 20).2] at past; norm_num at past

/-- The two lots are in the order of a walk, so nothing else would do. -/
theorem nothing_else {b x e f s : Fin 2 → ℕ} {y : ℕ → Bool}
    (h : Trims lot household 10 terms 1000 b x e f s y) :
    s = ![20, 20] := by
  refine (trims_unique ?_ h trims).2.2.2.2.1
  intro a b lt
  fin_cases a <;> fin_cases b <;>
    simp_all [lot, lots, Before, key, Prod.Lex.toLex_lt_toLex]

end Merrillfront.OneBasketCompaniesExample
