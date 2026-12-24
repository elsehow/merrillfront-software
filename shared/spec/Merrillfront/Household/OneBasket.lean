module

public import Merrillfront.Core.Extracted.Books

/-!
# One basket

What the household's rule must answer, said of a basket and not of a search, so
that no two different baskets satisfy it. So far: the rows of the taxable
account's sales (`Rows`, and `rows_unique`), the order in which the rule reaches
the lots of a sleeve (`walkKey`), and that what it sells of a sleeve is the
start of that order (`StartsWalk`).

Most of the rule goes down an ordered list and stops at the first point that is
enough (`FirstEnough`). Whatever "enough" means, there is only one such point
(`first_enough_unique`). The translated `walk` gives it where enough is a worth
to reach (`walk_spec`), `rank` gives a lot its place in the order (`rank_spec`),
and a lot's whole shares are an item a walk can take (`whole_shares_spec`,
`starts_walk`).

Not stated here: which lots may be sold, how much is needed, what a sale brings
along when it takes a security's last whole share, and every other part of the
rule. `Household/OneBasketExample.lean` works an invented book through it all.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice

namespace Merrillfront.OneBasket

/-! ## The order of a walk -/

/-- The places an order compares, first to last. -/
abbrev Key := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

/-- A rank's place in the order: under one share, the distance from cost,
short-term, the day acquired, the reference. -/
def key (r : Rank) : Key :=
  toLex (r.under.toNat, toLex (r.distance.val, toLex (r.short.toNat,
    toLex (r.acquired.val, r.reference.val))))

/-- The walk reaches `a` before `b`. -/
def Before (a b : Rank) : Prop := key a < key b

/-- How far `cost` lies from `worth`, in trillionths of `worth`, rounded down. -/
def apart (worth cost : ℕ) : ℕ := ((worth - cost) + (cost - worth)) * 10 ^ 12 / worth

/-- **The order in which the rule reaches lots** (S7): a lot with a whole share
before one without, then the nearer to its cost, above or below, then long-term
before short-term, then the earlier acquired, then the lower reference. -/
def walkKey (unit : ℕ) (lot : Lot) (reference : ℕ) : Key :=
  toLex ((decide (lot.units.val < unit)).toNat,
    toLex (apart (lot.price.val * lot.units.val) lot.cost.val,
      toLex (lot.short.toNat, toLex (lot.acquired.val, reference))))

/-- Ranks with different references are in different places. -/
theorem reference_of_key {a b : Rank} (h : key a = key b) : a.reference = b.reference :=
  UScalar.eq_of_val_eq (congrArg (fun k => (ofLex (ofLex (ofLex (ofLex k).2).2).2).2) h)

/-! ## The rows of the taxable account's sales -/

/-- A sale as a basket reports it: the lot, by its place in the book, the units
sold, and the worth and the gain in the book's unit of money. -/
structure Row where
  lot : ℕ
  units : ℕ
  worth : ℕ
  gain : ℚ

/-- **The rows say what is sold and nothing more** (S0). `sold` is the units sold
of each lot. A lot has at most one row; each row names a lot, sells some of it
and no more than it holds, at its exact worth and gain; and part of a share is
sold only from a security sold entire. The order of the rows says nothing. -/
structure Rows (b : Book) (sold : ℕ → ℕ) (rows : List Row) : Prop where
  once : (rows.map Row.lot).Nodup
  reads : ∀ i n, 0 < n → (sold i = n ↔ ∃ r ∈ rows, r.lot = i ∧ r.units = n)
  exact : ∀ r ∈ rows, ∃ lot, b.lots.val[r.lot]? = some lot ∧
    0 < r.units ∧ r.units ≤ lot.units.val ∧ r.worth = lot.price.val * r.units ∧
    r.gain = r.worth - (lot.cost.val * r.units : ℚ) / lot.units.val
  entire : ∀ r ∈ rows, ∀ lot, b.lots.val[r.lot]? = some lot → ¬ b.unit.val ∣ r.units →
    ∀ (i : ℕ) (other : Lot), b.lots.val[i]? = some other → other.security = lot.security →
      sold i = other.units.val

/-- **What is sold has one set of rows**, up to their order. -/
theorem rows_unique {b : Book} {sold : ℕ → ℕ} {p q : List Row}
    (hp : Rows b sold p) (hq : Rows b sold q) : p.Perm q := by
  have inside : ∀ {p q : List Row}, Rows b sold p → Rows b sold q → ∀ r ∈ p, r ∈ q := by
    intro p q hp hq r hr
    obtain ⟨lot, at_, pos, -, worth, gain⟩ := hp.exact r hr
    obtain ⟨r', hr', same, units⟩ := (hq.reads r.lot r.units pos).mp
      ((hp.reads r.lot r.units pos).mpr ⟨r, hr, rfl, rfl⟩)
    obtain ⟨lot', at', -, -, worth', gain'⟩ := hq.exact r' hr'
    rw [same, at_] at at'
    cases at'
    rw [units] at worth' gain'
    have w : r'.worth = r.worth := worth'.trans worth.symm
    rw [w] at gain'
    have : r = r' := by
      cases r; cases r'
      simp_all
    rw [this]; exact hr'
  exact (List.perm_ext_iff_of_nodup hp.once.of_map hq.once.of_map).mpr
    fun r => ⟨inside hp hq r, inside hq hp r⟩

/-! ## The start of a sleeve's walk -/

/-- **What is sold of a sleeve is the start of its walk** (S8). `offered` are the
sleeve's lots that may be sold. Before a whole share of one of them is sold,
every lot the walk reaches earlier has sold all of its whole shares. -/
def StartsWalk (b : Book) (offered : ℕ → Prop) (sold : ℕ → ℕ) : Prop :=
  ∀ (i j : ℕ) (earlier later : Lot), offered i → offered j →
    b.lots.val[i]? = some earlier → b.lots.val[j]? = some later →
    walkKey b.unit.val earlier i < walkKey b.unit.val later j → b.unit.val ≤ sold j →
    sold i / b.unit.val = earlier.units.val / b.unit.val

/-- An item is the whole shares of `lot`, whose place in the book is `i`. -/
structure SharesOf (unit : ℕ) (lot : Lot) (i : ℕ) (x : Item) : Prop where
  place : key x.rank = walkKey unit lot i
  reference : x.rank.reference.val = i
  some_whole : 0 < x.count.val
  count : x.count.val = lot.units.val / unit
  each : x.each.val = lot.price.val * unit
  last : x.last.val = 0

/-! ## The first point that is enough -/

/-- What `n` pieces of an item are worth, with what the last brings along. -/
def pieces (x : Item) (n : ℕ) : ℕ := n * x.each.val + if n = x.count.val then x.last.val else 0

/-- What is taken of some items is the start of the walk over them: an item is
taken entire before any of a later one is. -/
structure IsStart {n : ℕ} (x : Fin n → Item) (t : Fin n → ℕ) : Prop where
  within : ∀ a, t a ≤ (x a).count.val
  entire : ∀ a b, Before (x a).rank (x b).rank → 0 < t b → t a = (x a).count.val

/-- `t` goes down the walk to the first point that is enough: it is enough, or
takes everything there is, and no shorter start is enough. -/
structure FirstEnough {n : ℕ} (x : Fin n → Item) (enough : (Fin n → ℕ) → Prop)
    (t : Fin n → ℕ) : Prop where
  start : IsStart x t
  reached : enough t ∨ ∀ a, t a = (x a).count.val
  least : ∀ z, IsStart x z → (∀ a, z a ≤ t a) → z ≠ t → ¬ enough z

/-- What is taken is worth `∑` its pieces. -/
def worth {n : ℕ} (x : Fin n → Item) (t : Fin n → ℕ) : ℕ := ∑ a, pieces (x a) (t a)

/-- Of two starts of one walk, one goes no further than the other. -/
theorem starts_comparable {n : ℕ} {x : Fin n → Item}
    (distinct : ∀ a b, key (x a).rank = key (x b).rank → a = b)
    {s t : Fin n → ℕ} (hs : IsStart x s) (ht : IsStart x t) :
    (∀ a, s a ≤ t a) ∨ ∀ a, t a ≤ s a := by
  by_contra h
  simp only [not_or, not_forall, not_le] at h
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  have ne : a ≠ b := by rintro rfl; omega
  have sa := hs.within a
  have tb := ht.within b
  rcases lt_or_gt_of_ne (fun e => ne (distinct a b e)) with lt | lt
  · have := ht.entire a b lt (by omega)
    omega
  · have := hs.entire b a lt (by omega)
    omega

/-- **There is only one first point that is enough**, whatever "enough" is. -/
theorem first_enough_unique {n : ℕ} {x : Fin n → Item}
    (distinct : ∀ a b, key (x a).rank = key (x b).rank → a = b)
    {enough : (Fin n → ℕ) → Prop} {s t : Fin n → ℕ}
    (hs : FirstEnough x enough s) (ht : FirstEnough x enough t) : s = t := by
  have short : ∀ {s t : Fin n → ℕ}, FirstEnough x enough s → FirstEnough x enough t →
      (∀ a, s a ≤ t a) → s = t := by
    intro s t hs ht le
    by_contra ne
    rcases hs.reached with e | all
    · exact ht.least s hs.start le ne e
    · exact ne (funext fun a => le_antisymm (le a) (by rw [all a]; exact ht.start.within a))
  rcases starts_comparable distinct hs.start ht.start with le | le
  · exact short hs ht le
  · exact (short ht hs le).symm

/-- **A start over the items of a sleeve is a start of the sleeve's walk**: `x` holds
the whole shares of every lot offered that has one, and `t` the shares sold of
each. -/
theorem starts_walk {b : Book} {offered : ℕ → Prop} {sold : ℕ → ℕ} {n : ℕ}
    {x : Fin n → Item} {t : Fin n → ℕ} (unit : 0 < b.unit.val)
    (within : ∀ (i : ℕ) (lot : Lot), offered i → b.lots.val[i]? = some lot →
      sold i ≤ lot.units.val)
    (all : ∀ (i : ℕ) (lot : Lot), offered i → b.lots.val[i]? = some lot →
      b.unit.val ≤ lot.units.val →
      ∃ a, SharesOf b.unit.val lot i (x a) ∧ sold i / b.unit.val = t a)
    (start : IsStart x t) : StartsWalk b offered sold := by
  intro i j earlier later oi oj hi hj lt some_sold
  have wi := within i earlier oi hi
  have wj := within j later oj hj
  by_cases whole : b.unit.val ≤ earlier.units.val
  · obtain ⟨a, ha, ta⟩ := all i earlier oi hi whole
    obtain ⟨c, hc, tc⟩ := all j later oj hj (by omega)
    rw [ta, ← ha.count]
    apply start.entire a c
    · show key _ < key _
      rw [ha.place, hc.place]; exact lt
    · rw [← tc]; exact Nat.div_pos some_sold unit
  · rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

private theorem pieces_mono {x : Item} {v w : ℕ} (h : v ≤ w) (hw : w ≤ x.count.val) :
    pieces x v ≤ pieces x w := by
  have := Nat.mul_le_mul_right x.each.val h
  unfold pieces
  split <;> split <;> omega

/-! ## Filling a need, item by item -/

/-- What one step of the walk takes of an item when `left` is still needed. -/
private def Takes (x : Item) (left n rest : ℕ) : Prop :=
  (x.count.val = 0 → x.last.val = 0) ∧ ((left = 0 ∧ n = 0 ∧ rest = 0) ∨
    (0 < left ∧ (0 < n ∨ x.count.val = 0) ∧ n ≤ x.count.val ∧ (∀ v < n, pieces x v < left) ∧
      ((rest = 0 ∧ left ≤ pieces x n) ∨
        (0 < rest ∧ n = x.count.val ∧ left = pieces x n + rest))))

/-- What the first `i` items, in the order of the walk, give toward a need. -/
private def given (X : ℕ → Item) (T : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ m ∈ Finset.range i, pieces (X m) (T m)

private structure Filled (X : ℕ → Item) (need i : ℕ) (T : ℕ → ℕ) (left : ℕ) : Prop where
  bare : ∀ m < i, (X m).count.val = 0 → (X m).last.val = 0
  within : ∀ m < i, T m ≤ (X m).count.val
  far : (0 < left ∧ need = given X T i + left ∧ ∀ m < i, T m = (X m).count.val) ∨
    (left = 0 ∧ need ≤ given X T i ∧ ((need = 0 ∧ ∀ m < i, T m = 0) ∨
      ∃ m < i, 0 < T m ∧ (∀ k < m, T k = (X k).count.val) ∧ (∀ k, m < k → k < i → T k = 0) ∧
        ∀ v < T m, given X T m + pieces (X m) v < need))

private theorem given_congr {X : ℕ → Item} {T U : ℕ → ℕ} {i : ℕ} (h : ∀ m < i, T m = U m) :
    given X T i = given X U i :=
  Finset.sum_congr rfl fun m hm => by rw [h m (Finset.mem_range.mp hm)]

private theorem Filled.step {X : ℕ → Item} {need i left n rest : ℕ} {T : ℕ → ℕ}
    (h : Filled X need i T left) (k : Takes (X i) left n rest) :
    Filled X need (i + 1) (Function.update T i n) rest := by
  obtain ⟨pos, k⟩ := k
  have old : ∀ m < i, Function.update T i n m = T m := fun m hm =>
    Function.update_of_ne (by omega) _ _
  have new : Function.update T i n i = n := Function.update_self _ _ _
  have sum : given X (Function.update T i n) (i + 1) = given X T i + pieces (X i) n := by
    unfold given
    rw [Finset.sum_range_succ, new]
    exact congrArg (· + _) (given_congr old)
  have npos : n ≤ (X i).count.val := by
    rcases k with ⟨-, rfl, -⟩ | ⟨-, -, le, -⟩ <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with lt | rfl
    · exact h.bare m lt
    · exact pos
  · intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with lt | rfl
    · rw [old m lt]; exact h.within m lt
    · rw [new]; exact npos
  rw [sum]
  rcases k with ⟨l0, rfl, rfl⟩ | ⟨lpos, n0, -, least, e⟩
  · right
    rcases h.far with ⟨p, -⟩ | ⟨-, enough, stop⟩
    · omega
    refine ⟨rfl, by omega, ?_⟩
    rcases stop with ⟨z, none⟩ | ⟨m, hm, tm, before, after, least⟩
    · left
      refine ⟨z, fun m hm => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with lt | rfl
      · rw [old m lt]; exact none m lt
      · exact new
    · right
      refine ⟨m, by omega, by rw [old m hm]; exact tm, ?_, ?_, ?_⟩
      · intro k hk; rw [old k (by omega)]; exact before k hk
      · intro k mk hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
        · rw [old k lt]; exact after k mk lt
        · exact new
      · rw [old m hm, given_congr (fun k hk => old k (by omega))]
        exact least
  · rcases h.far with ⟨-, total, all⟩ | ⟨z, -⟩
    swap
    · omega
    rcases e with ⟨r0, enough⟩ | ⟨rpos, full, eq⟩
    · right
      have n0 : 0 < n := by
        rcases n0 with p | none_
        · exact p
        · have := pos none_
          simp only [pieces, show n = 0 by omega, none_, this] at enough
          simp at enough
          omega
      refine ⟨r0, by omega, Or.inr ⟨i, by omega, by rw [new]; exact n0, ?_, ?_, ?_⟩⟩
      · intro k hk; rw [old k hk]; exact all k hk
      · intro k ik hk; omega
      · rw [new, given_congr old]
        intro v hv
        have := least v hv
        omega
    · left
      refine ⟨rpos, by omega, fun m hm => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with lt | rfl
      · rw [old m lt]; exact all m lt
      · rw [new]; exact full

/-- Steps in order visit every item. -/
private theorem steps_onto {n : ℕ} {x : Fin n → Item} (σ : Fin n → Fin n)
    (up : ∀ m k : Fin n, m < k → Before (x (σ m)).rank (x (σ k)).rank) :
    Function.Bijective σ := by
  apply Finite.injective_iff_bijective.mp
  intro m k e
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact absurd (e ▸ up m k lt) (lt_irrefl _)
  · exact absurd (e ▸ up k m lt) (lt_irrefl _)

/-- A need filled down the whole order is filled to the first point that is enough. -/
private theorem Filled.first {n need left : ℕ} {x : Fin n → Item} {t : Fin n → ℕ}
    {X : ℕ → Item} {T : ℕ → ℕ} (σ : Fin n → Fin n)
    (hX : ∀ m : Fin n, X m = x (σ m)) (hT : ∀ m : Fin n, t (σ m) = T m)
    (up : ∀ m k : Fin n, m < k → Before (x (σ m)).rank (x (σ k)).rank)
    (h : Filled X need n T left) :
    FirstEnough x (fun z => need ≤ worth x z) t := by
  have bij := steps_onto σ up
  have total : ∀ z : Fin n → ℕ, worth x z =
      ∑ m : Fin n, pieces (X m) (z (σ m)) := by
    intro z
    unfold worth
    rw [← (Equiv.ofBijective σ bij).sum_comp]
    exact Finset.sum_congr rfl fun m _ => by rw [hX]; rfl
  have asked : worth x t = given X T n := by
    rw [total, given, ← Fin.sum_univ_eq_sum_range (fun m => pieces (X m) (T m))]
    exact Finset.sum_congr rfl fun m _ => by rw [hT]
  have within : ∀ a, t a ≤ (x a).count.val := by
    intro a
    obtain ⟨m, rfl⟩ := bij.2 a
    rw [hT, ← hX]
    exact h.within m m.isLt
  have order : ∀ m k : Fin n, Before (x (σ m)).rank (x (σ k)).rank → m < k := by
    intro m k lt
    by_contra ge
    rcases lt_or_eq_of_le (not_lt.mp ge) with gt | rfl
    · exact lt_asymm lt (up k m gt)
    · exact lt_irrefl _ lt
  refine ⟨⟨within, ?_⟩, ?_, ?_⟩
  · intro a b lt pos
    obtain ⟨m, rfl⟩ := bij.2 a
    obtain ⟨k, rfl⟩ := bij.2 b
    have mk : m.val < k.val := order m k lt
    rw [hT] at pos ⊢
    rw [← hX]
    rcases h.far with ⟨-, -, all⟩ | ⟨-, -, ⟨-, none⟩ | ⟨j, hj, -, before, after, -⟩⟩
    · exact all m m.isLt
    · have := none k k.isLt; omega
    · apply before
      by_contra ge
      have := after k (by omega) k.isLt
      omega
  · show need ≤ worth x t ∨ _
    rw [asked]
    rcases h.far with ⟨-, -, all⟩ | ⟨-, enough, -⟩
    · right
      intro a
      obtain ⟨m, rfl⟩ := bij.2 a
      rw [hT, ← hX]
      exact all m m.isLt
    · exact Or.inl enough
  · intro z hz le ne
    show ¬ need ≤ worth x z
    rw [not_le]
    rcases h.far with ⟨pos, eq, -⟩ | ⟨-, -, ⟨-, none⟩ | ⟨j, hj, tj, before, after, least⟩⟩
    · have : worth x z ≤ worth x t :=
        Finset.sum_le_sum fun a _ => pieces_mono (le a) (within a)
      omega
    · exfalso
      apply ne
      funext a
      obtain ⟨m, rfl⟩ := bij.2 a
      have := le (σ m)
      rw [hT, none m m.isLt] at this
      rw [hT, none m m.isLt]
      omega
    · -- The start `z` takes less of the last item reached.
      let q : Fin n := ⟨j, hj⟩
      have less : z (σ q) < T j := by
        obtain ⟨a, ha⟩ := Function.ne_iff.mp ne
        obtain ⟨m, rfl⟩ := bij.2 a
        have lt : z (σ m) < T m := by have := le (σ m); rw [hT] at this ha; omega
        rcases Nat.lt_trichotomy m.val j with mj | mj | mj
        · by_contra ge
          have := hz.entire (σ m) (σ q) (up m q mj) (by omega)
          rw [← hX, ← before m mj] at this
          omega
        · have : m = q := Fin.ext mj
          rw [← this, ← mj]; exact lt
        · have := after m mj m.isLt; omega
      let Z : ℕ → ℕ := fun m => if hm : m < n then z (σ ⟨m, hm⟩) else 0
      have hZ : ∀ m : Fin n, Z m = z (σ m) := fun m => by simp [Z]
      have sumZ : worth x z = given X Z n := by
        rw [total, given, ← Fin.sum_univ_eq_sum_range (fun m => pieces (X m) (Z m))]
        exact Finset.sum_congr rfl fun m _ => by rw [hZ]
      have zero : ∀ m ∈ Finset.range n, m ∉ Finset.range (j + 1) → pieces (X m) (Z m) = 0 := by
        intro m hm hj'
        rw [Finset.mem_range] at hm hj'
        have a0 := after m (by omega) hm
        have := le (σ ⟨m, hm⟩)
        rw [hT, a0] at this
        have z0 : Z m = 0 := by rw [hZ ⟨m, hm⟩]; omega
        have := h.bare m hm
        simp only [pieces, z0, zero_mul, zero_add, ite_eq_right_iff]
        exact fun e => this e.symm
      have cut : given X Z n = given X Z (j + 1) :=
        (Finset.sum_subset (Finset.range_mono (by omega)) zero).symm
      have front : given X Z j ≤ given X T j := by
        apply Finset.sum_le_sum
        intro m hm
        rw [Finset.mem_range] at hm
        have hn : m < n := by omega
        apply pieces_mono _ (h.within m hn)
        rw [hZ ⟨m, hn⟩]
        have := le (σ ⟨m, hn⟩)
        rwa [hT] at this
      have last := least (Z j) (by rw [hZ q]; exact less)
      have split : given X Z (j + 1) = given X Z j + pieces (X j) (Z j) :=
        Finset.sum_range_succ _ _
      omega

/-! ## The translated functions -/

theorem plus128 {a b c : U128} (h : a.checked_add b = some c) : c.val = a.val + b.val := by
  have spec := U128.checked_add_bv_spec a b
  rw [h] at spec
  exact spec.2.1

theorem add128_none {a b : U128} (h : a.checked_add b = none) :
    U128.max < a.val + b.val := by
  have spec := U128.checked_add_bv_spec a b
  rw [h] at spec
  scalar_tac

theorem times128 {a b c : U128} (h : a.checked_mul b = some c) : c.val = a.val * b.val := by
  have spec := U128.checked_mul_bv_spec a b
  rw [h] at spec
  exact spec.2.1

theorem mul128_none {a b : U128} (h : a.checked_mul b = none) :
    U128.max < a.val * b.val := by
  have spec := U128.checked_mul_bv_spec a b
  rw [h] at spec
  scalar_tac

/-- The order never fails, and is `Before`. -/
theorem reached_before_spec (a b : Rank) :
    reached_before a b ⦃ r => (r = true ↔ Before a b) ⦄ := by
  unfold reached_before
  simp only [Before, key, Prod.Lex.toLex_lt_toLex]
  have val128 : ∀ {u v : U128}, u.val = v.val ↔ u = v :=
    ⟨UScalar.eq_of_val_eq, fun e => by rw [e]⟩
  have val64 : ∀ {u v : U64}, u.val = v.val ↔ u = v :=
    ⟨UScalar.eq_of_val_eq, fun e => by rw [e]⟩
  split
  · rename_i h
    revert h
    cases a.under <;> cases b.under <;> simp
  · rename_i h
    have e : a.under = b.under := by simpa using h
    split
    · rename_i h2
      have ne : a.distance ≠ b.distance := by simpa using h2
      simp [e, val128, ne, UScalar.lt_equiv]
    · rename_i h2
      have e2 : a.distance = b.distance := UScalar.eq_of_val_eq (by simpa using h2)
      split
      · rename_i h3
        revert h3
        cases a.short <;> cases b.short <;> simp [e, e2]
      · rename_i h3
        have e3 : a.short = b.short := by simpa using h3
        split
        · rename_i h4
          have ne : a.acquired ≠ b.acquired := by simpa using h4
          simp [e, e2, e3, val64, ne, UScalar.lt_equiv]
        · rename_i h4
          have e4 : a.acquired = b.acquired := UScalar.eq_of_val_eq (by simpa using h4)
          simp [e, e2, e3, e4, UScalar.lt_equiv]

/-- Long division by four digits: four more of `d * 10 ^ k / w`. -/
private theorem digit (d w k : ℕ) (pos : 0 < w) :
    d * 10 ^ (k + 4) / w = d * 10 ^ k / w * 10000 + d * 10 ^ k % w * 10000 / w ∧
    d * 10 ^ (k + 4) % w = d * 10 ^ k % w * 10000 % w := by
  set n := d * 10 ^ k
  have e : d * 10 ^ (k + 4) = n % w * 10000 + w * (n / w * 10000) := by
    have := Nat.mod_add_div n w
    calc d * 10 ^ (k + 4) = n * 10000 := by rw [pow_add, ← mul_assoc]; simp only [n]; norm_num
      _ = (n % w + w * (n / w)) * 10000 := by rw [this]
      _ = _ := by ring
  rw [e]
  exact ⟨by rw [Nat.add_mul_div_left _ _ pos]; ring, by rw [Nat.add_mul_mod_self_left]⟩

/-- The distance never fails. When it gives one it is `apart`; it gives none only
when the worth is nothing, or ten thousand times the worth or the distance is more than 128 bits
hold. -/
theorem distance_spec (w c : U128) :
    distance w c ⦃ r => (∀ d, r = some d → 0 < w.val ∧ d.val = apart w.val c.val) ∧
      (r = none → w.val = 0 ∨ U128.max < 10000 * w.val ∨ U128.max < apart w.val c.val) ⦄ := by
  unfold distance
  split
  · rename_i z
    simp [z]
  · rename_i nz
    have pos : 0 < w.val := by
      rcases Nat.eq_zero_or_pos w.val with z | p
      · exact absurd (UScalar.eq_of_val_eq (by simpa using z)) nz
      · exact p
    step with U128.div_spec core.num.U128.MAX (y := 10000#u128) (by simp) as ⟨tenth, ht⟩
    replace ht : tenth.val = U128.max / 10000 := by
      rw [ht]; simp [U128.max, U128.numBits, U128.rMax]
    split
    · rename_i big
      simp only [WP.spec_ok]
      refine ⟨by simp, fun _ => Or.inr (Or.inl ?_)⟩
      have : tenth.val < w.val := big
      omega
    · rename_i small
      have fit : w.val * 10000 ≤ U128.max := by
        have : ¬ tenth.val < w.val := small
        omega
      have gap : (if w > c then w - c else c - w) ⦃ g =>
          g.val = (w.val - c.val) + (c.val - w.val) ⦄ := by
        split
        · rename_i gt
          have : c.val < w.val := gt
          step as ⟨g, hg⟩
          omega
        · rename_i gt
          have : ¬ c.val < w.val := gt
          step as ⟨g, hg⟩
          omega
      apply WP.spec_bind gap
      intro g hg
      step with U128.div_spec g (y := w) (by omega) as ⟨q0, hq0⟩
      step with U128.rem_spec g (y := w) (by omega) as ⟨r0, hr0⟩
      have goal : apart w.val c.val = g.val * 10 ^ 12 / w.val := by rw [apart, hg]
      rw [goal]
      unfold distance_loop
      apply loop.spec_decr_nat
        (measure := fun (x : U128 × U128 × U32) => 3 - x.2.2.val)
        (inv := fun (x : U128 × U128 × U32) => x.2.2.val ≤ 3 ∧
          x.1.val = g.val * 10 ^ (4 * x.2.2.val) / w.val ∧ x.2.1.val = g.val * 10 ^ (4 * x.2.2.val) % w.val)
      · rintro ⟨q, r, k⟩ ⟨le, hq, hr⟩
        replace le : k.val ≤ 3 := le
        replace hq : q.val = g.val * 10 ^ (4 * k.val) / w.val := hq
        replace hr : r.val = g.val * 10 ^ (4 * k.val) % w.val := hr
        simp only [distance_loop.body]
        split
        · rename_i lt
          have hk : k.val < 3 := by simpa using lt
          have rlt : r.val < w.val := by rw [hr]; exact Nat.mod_lt _ pos
          obtain ⟨dq, dr⟩ := digit g.val w.val (4 * k.val) pos
          have far : g.val * 10 ^ (4 * k.val + 4) / w.val ≤ g.val * 10 ^ 12 / w.val :=
            Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
          have times : r.val * (10000#u128 : U128).val ≤ U128.max :=
            (Nat.mul_le_mul_right _ rlt.le).trans fit
          step with U128.mul_spec (x := r) (y := 10000#u128) times as ⟨next, hnext⟩
          have hnext' : next.val = r.val * 10000 := by simpa using hnext
          simp only [lift, bind_ok]
          cases h1 : q.checked_mul 10000#u128 with
          | none =>
            have := mul128_none h1
            simp at this
            simp only [WP.spec_ok]
            refine ⟨by simp, fun _ => Or.inr (Or.inr ?_)⟩
            exact lt_of_lt_of_le this
              (le_trans (by rw [dq, ← hq]; exact Nat.le_add_right _ _) far)
          | some q1 =>
            have v1 : q1.val = q.val * 10000 := by simpa using times128 h1
            simp only
            step with U128.div_spec next (y := w) (by omega) as ⟨d, hd⟩
            cases h2 : q1.checked_add d with
            | none =>
              have := add128_none h2
              simp only [WP.spec_ok]
              refine ⟨by simp, fun _ => Or.inr (Or.inr ?_)⟩
              rw [← hq, ← hr, ← hnext', ← hd] at dq
              exact lt_of_lt_of_le this (by rw [v1, ← dq]; exact far)
            | some q2 =>
              have v2 := plus128 h2
              simp only
              step with U128.rem_spec next (y := w) (by omega) as ⟨r1, hr1⟩
              step as ⟨k1, hk1⟩
              refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
              · rw [hk1, show 4 * (k.val + 1) = 4 * k.val + 4 by ring, dq, ← hq, ← hr, ← hnext', ← hd]; omega
              · rw [hk1, show 4 * (k.val + 1) = 4 * k.val + 4 by ring, dr, ← hr, ← hnext', ← hr1]
        · rename_i ge
          have hk : k.val = 3 := by
            have : ¬ k.val < 3 := by simpa using ge
            omega
          simp only [WP.spec_ok]
          refine ⟨?_, by simp⟩
          rintro d hd
          cases hd
          exact ⟨pos, by rw [hq, hk]⟩
      · simp [hq0, hr0]

/-- A lot whose figures the order can hold: it is worth something, and neither ten
thousand times its worth nor its distance from cost passes 128 bits. -/
def Fine (lot : Lot) : Prop :=
  0 < lot.price.val * lot.units.val ∧ 10000 * (lot.price.val * lot.units.val) ≤ U128.max ∧
    apart (lot.price.val * lot.units.val) lot.cost.val ≤ U128.max

/-- **A rank is the lot's place in the walk** (S7), and every lot whose figures fit
has one. -/
theorem rank_spec (lot : Lot) (unit : U64) (reference : Usize) :
    rank lot unit reference ⦃ r => (∀ k, r = some k →
      key k = walkKey unit.val lot reference.val ∧ k.reference = reference) ∧
      (r = none → ¬ Fine lot) ⦄ := by
  unfold rank
  simp only [lift, bind_ok]
  cases h : lot.price.checked_mul (UScalar.cast .U128 lot.units) with
  | none =>
    have := mul128_none h
    simp at this
    simp only [WP.spec_ok]
    refine ⟨by simp, fun _ fine => ?_⟩
    have := fine.2.1
    omega
  | some w =>
    have hw : w.val = lot.price.val * lot.units.val := by simpa using times128 h
    simp only
    apply WP.spec_bind (distance_spec w lot.cost)
    rintro (_ | d) ⟨hd, hn⟩
    · simp only [WP.spec_ok]
      refine ⟨by simp, fun _ fine => ?_⟩
      obtain ⟨f1, f2, f3⟩ := fine
      rw [← hw] at f1 f2 f3
      rcases hn rfl with h | h | h <;> omega
    · simp only [WP.spec_ok]
      refine ⟨?_, by simp⟩
      rintro k hk
      cases hk
      have := (hd d rfl).2
      refine ⟨?_, rfl⟩
      simp only [key, walkKey, this, hw]
      rfl

/-- A lot's whole shares: as many pieces as it has, each worth a share, at the
lot's place in the walk. Every lot with a whole share whose figures fit has them. -/
theorem whole_shares_spec (lot : Lot) (unit : U64) (reference : Usize) :
    whole_shares lot unit reference ⦃ r =>
      (∀ x, r = some x → SharesOf unit.val lot reference.val x) ∧
      (r = none → ¬ (0 < unit.val ∧ unit.val ≤ lot.units.val ∧ Fine lot)) ⦄ := by
  unfold whole_shares
  split
  · rename_i z
    simp [z]
  · rename_i nz
    have pos : 0 < unit.val := by
      rcases Nat.eq_zero_or_pos unit.val with z | p
      · exact absurd (UScalar.eq_of_val_eq (by simpa using z)) nz
      · exact p
    split
    · rename_i under
      have : lot.units.val < unit.val := under
      simp only [WP.spec_ok]
      exact ⟨by simp, fun _ h => by omega⟩
    · rename_i has
      have le : unit.val ≤ lot.units.val := by
        have : ¬ lot.units.val < unit.val := has
        omega
      simp only [lift, bind_ok]
      cases h : lot.price.checked_mul (UScalar.cast .U128 unit) with
      | none =>
        have big := mul128_none h
        simp at big
        have := Nat.mul_le_mul_left lot.price.val le
        simp only [WP.spec_ok]
        refine ⟨by simp, fun _ h => ?_⟩
        have := h.2.2.2.1
        omega
      | some each =>
        have he : each.val = lot.price.val * unit.val := by simpa using times128 h
        simp only
        apply WP.spec_bind (rank_spec lot unit reference)
        rintro (_ | k) ⟨hk, hn⟩
        · simp only [WP.spec_ok]
          exact ⟨by simp, fun _ h => hn rfl h.2.2⟩
        · obtain ⟨hk1, hk2⟩ := hk k rfl
          simp only
          step with U64.div_spec lot.units (y := unit) (by omega) as ⟨n, hn⟩
          refine ⟨?_, by simp⟩
          rintro x hx
          cases hx
          exact ⟨hk1, by rw [hk2], by rw [hn]; exact Nat.div_pos le pos, hn, he, by simp⟩

/-- An item a walk can take: with no piece it brings nothing, and all of it is worth
no more than 128 bits hold. -/
def Small (x : Item) : Prop :=
  (x.count.val = 0 → x.last.val = 0) ∧ pieces x x.count.val ≤ U128.max

private theorem take_all (x : Item) (left c : U128) (cv : c.val = x.count.val)
    (lpos : 0 < left.val) (cpos : 0 < x.count.val)
    (less : ∀ v < x.count.val, v * x.each.val < left.val) :
    (do
      let o ← lift (U128.checked_mul x.each c)
      match o with
      | none => ok none
      | some worth =>
        let o1 ← lift (U128.checked_add worth x.last)
        match o1 with
        | none => ok none
        | some all =>
          if all < left
          then let i ← left - all
               ok (some (x.count, i))
          else ok (some (x.count, 0#u128)) : Result (Option (U64 × U128)))
      ⦃ r => (∀ n rest, r = some (n, rest) → Takes x left.val n.val rest.val) ∧
        (r = none → ¬ Small x) ⦄ := by
  simp only [lift, bind_ok]
  cases h1 : x.each.checked_mul c with
  | none =>
    have big := mul128_none h1
    rw [cv, mul_comm] at big
    simp only [WP.spec_ok]
    refine ⟨by simp, fun _ h => ?_⟩
    have := h.2
    simp only [pieces, ↓reduceIte] at this
    omega
  | some w =>
    have v1 : w.val = x.each.val * x.count.val := by rw [times128 h1, cv]
    simp only
    cases h2 : w.checked_add x.last with
    | none =>
      have big := add128_none h2
      rw [v1, mul_comm] at big
      simp only [WP.spec_ok]
      refine ⟨by simp, fun _ h => ?_⟩
      have := h.2
      simp only [pieces, ↓reduceIte] at this
      omega
    | some all =>
      have v2 := plus128 h2
      have full : pieces x x.count.val = all.val := by
        simp only [pieces, ↓reduceIte]
        rw [v2, v1, mul_comm]
      have under : ∀ v < x.count.val, pieces x v < left.val := by
        intro v hv
        have ne : v ≠ x.count.val := by omega
        simpa [pieces, ne] using less v hv
      simp only
      split
      · rename_i lt
        have : all.val < left.val := lt
        step as ⟨i, hi⟩
        refine ⟨?_, by simp⟩
        rintro n rest hn
        cases hn
        exact ⟨by omega, Or.inr ⟨lpos, Or.inl cpos, le_refl _, under,
          Or.inr ⟨by omega, rfl, by omega⟩⟩⟩
      · rename_i ge
        have : ¬ all.val < left.val := ge
        simp only [WP.spec_ok]
        refine ⟨?_, by simp⟩
        rintro n rest hn
        cases hn
        exact ⟨by omega, Or.inr ⟨lpos, Or.inl cpos, le_refl _, under, Or.inl ⟨by simp, by omega⟩⟩⟩

private theorem take_spec (x : Item) (left : U128) :
    take x left ⦃ r => (∀ n rest, r = some (n, rest) → Takes x left.val n.val rest.val) ∧
        (r = none → ¬ Small x) ⦄ := by
  unfold take
  split
  · rename_i z
    have c0 : x.count.val = 0 := by simp [z]
    split
    · rename_i l0
      have last0 : x.last.val = 0 := by simp [l0]
      simp only [WP.spec_ok]
      refine ⟨?_, by simp⟩
      rintro n rest h
      cases h
      refine ⟨fun _ => last0, ?_⟩
      rcases Nat.eq_zero_or_pos left.val with e | p
      · exact Or.inl ⟨e, by simp, e⟩
      · exact Or.inr ⟨p, Or.inr c0, by simp, by simp,
          Or.inr ⟨p, by simp [c0], by simp [pieces, last0]⟩⟩
    · rename_i l0
      simp only [WP.spec_ok]
      refine ⟨by simp, fun _ h => l0 (UScalar.eq_of_val_eq ?_)⟩
      simpa using h.1 c0
  · rename_i nz
    have cpos : 0 < x.count.val := by
      rcases Nat.eq_zero_or_pos x.count.val with z | p
      · exact absurd (UScalar.eq_of_val_eq (by simpa using z)) nz
      · exact p
    split
    · rename_i l0
      simp only [WP.spec_ok]
      refine ⟨?_, by simp⟩
      rintro n rest h
      cases h
      exact ⟨by omega, Or.inl ⟨by simp [l0], by simp, by simp⟩⟩
    · rename_i l0
      have lpos : 0 < left.val := by
        rcases Nat.eq_zero_or_pos left.val with z | p
        · exact absurd (UScalar.eq_of_val_eq (by simpa using z)) l0
        · exact p
      simp only [lift, bind_ok]
      have cv : (UScalar.cast .U128 x.count : U128).val = x.count.val := by simp
      have cmax : x.count.val ≤ U64.max := by scalar_tac
      generalize UScalar.cast .U128 x.count = c at cv ⊢
      have least : (if x.each = 0#u128 then ok c
          else do
            let i ← left % x.each
            if i = 0#u128 then left / x.each
            else
              let i1 ← left / x.each
              i1 + 1#u128 : Result U128) ⦃ m => 0 < m.val ∧
            (m.val < x.count.val → left.val ≤ m.val * x.each.val) ∧
            ∀ v < m.val, v * x.each.val < left.val ⦄ := by
        split
        · rename_i e0
          have ez : x.each.val = 0 := by simp [e0]
          simp only [WP.spec_ok]
          exact ⟨by omega, by omega, fun v _ => by rw [ez]; omega⟩
        · rename_i e0
          have epos : 0 < x.each.val := by
            rcases Nat.eq_zero_or_pos x.each.val with z | p
            · exact absurd (UScalar.eq_of_val_eq (by simpa using z)) e0
            · exact p
          step with U128.rem_spec left (y := x.each) (by omega) as ⟨part, hpart⟩
          have whole := Nat.div_add_mod' left.val x.each.val
          have small := Nat.mod_lt left.val epos
          rw [← hpart] at whole small
          split
          · rename_i p0
            have pz : part.val = 0 := by simp [p0]
            step with U128.div_spec left (y := x.each) (by omega) as ⟨fit, hfit⟩
            rw [← hfit, pz, add_zero] at whole
            refine ⟨?_, fun _ => by omega, fun v hv => ?_⟩
            · rcases Nat.eq_zero_or_pos fit.val with z | p
              · rw [z] at whole; omega
              · exact p
            · rw [← whole]; exact Nat.mul_lt_mul_of_pos_right hv epos
          · rename_i p0
            have ppos : 0 < part.val := by
              rcases Nat.eq_zero_or_pos part.val with z | p
              · exact absurd (UScalar.eq_of_val_eq (by simpa using z)) p0
              · exact p
            step with U128.div_spec left (y := x.each) (by omega) as ⟨fit, hfit⟩
            rw [← hfit] at whole
            have twice : fit.val * 2 ≤ fit.val * x.each.val := Nat.mul_le_mul_left _ (by omega)
            have lmax : left.val ≤ U128.max := by scalar_tac
            have room : fit.val + 1 ≤ U128.max := by omega
            step as ⟨m, hm⟩
            have grown : m.val * x.each.val = fit.val * x.each.val + x.each.val := by
              rw [hm]; ring
            refine ⟨by omega, fun _ => by omega, fun v hv => ?_⟩
            have := Nat.mul_le_mul_right x.each.val (show v ≤ fit.val by omega)
            omega
      apply WP.spec_bind least
      rintro m ⟨mpos, enough, less⟩
      split
      · rename_i lt
        have mlt : m.val < x.count.val := by rw [← cv]; exact lt
        have mv : (UScalar.cast .U64 m : U64).val = m.val :=
          UScalar.cast_val_mod_pow_of_inBounds_eq .U64 m (by scalar_tac)
        simp only [WP.spec_ok]
        refine ⟨?_, by simp⟩
        rintro n rest h
        cases h
        have ne : m.val ≠ x.count.val := by omega
        refine ⟨by omega, Or.inr ⟨lpos, Or.inl (by omega), by omega, fun v hv => ?_,
          Or.inl ⟨by simp, ?_⟩⟩⟩
        · have nv : v ≠ x.count.val := by omega
          simpa [pieces, nv] using less v (by omega)
        · rw [mv]; simpa [pieces, ne] using enough mlt
      · rename_i ge
        have mge : ¬ m.val < x.count.val := by rw [← cv]; exact ge
        have := take_all x left c cv lpos cpos (fun v hv => less v (by omega))
        simp only [lift, bind_ok] at this
        exact this

/-! ## The walk -/

private def noItem : Item := ⟨⟨false, 0#u128, false, 0#u64, 0#usize⟩, 0#u64, 0#u128, 0#u128⟩

private def itemAt (items : List Item) (m : ℕ) : Item := (items[m]?).getD noItem

private def takenAt (taken : List U64) (m : ℕ) : ℕ := ((taken[m]?).getD 0#u64).val

private theorem Filled.congr {X : ℕ → Item} {need i left : ℕ} {T U : ℕ → ℕ}
    (h : Filled X need i T left) (e : ∀ m < i, U m = T m) : Filled X need i U left := by
  have g : ∀ j ≤ i, given X U j = given X T j := fun j hj => given_congr fun m hm => e m (by omega)
  refine ⟨h.bare, fun m hm => by rw [e m hm]; exact h.within m hm, ?_⟩
  rcases h.far with ⟨p, eq, all⟩ | ⟨z, enough, stop⟩
  · exact Or.inl ⟨p, by rw [g i le_rfl]; exact eq, fun m hm => by rw [e m hm]; exact all m hm⟩
  · refine Or.inr ⟨z, by rw [g i le_rfl]; exact enough, ?_⟩
    rcases stop with ⟨n0, none⟩ | ⟨m, hm, tm, before, after, least⟩
    · exact Or.inl ⟨n0, fun m hm => by rw [e m hm]; exact none m hm⟩
    · refine Or.inr ⟨m, hm, by rw [e m hm]; exact tm, ?_, ?_, ?_⟩
      · intro k hk; rw [e k (by omega)]; exact before k hk
      · intro k mk hk; rw [e k hk]; exact after k mk hk
      · rw [e m hm, g m (by omega)]; exact least

/-- Items each before the next are in order throughout. -/
private theorem chain {X : ℕ → Item} {i : ℕ}
    (h : ∀ m, m + 1 < i → Before (X m).rank (X (m + 1)).rank) :
    ∀ k m, m < k → k < i → Before (X m).rank (X k).rank := by
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with lt | rfl
    · exact lt_trans (ih m lt (by omega)) (h k hk)
    · exact h m hk

/-- What has been done after `i` steps of the walk. -/
private structure Walked (items : List Item) (need i : ℕ) (taken : List U64) (left : ℕ) :
    Prop where
  steps : i ≤ items.length
  size : taken.length = i
  up : ∀ m, m + 1 < i → Before (itemAt items m).rank (itemAt items (m + 1)).rank
  filled : Filled (itemAt items) need i (takenAt taken) left

/-- The step's question: whether an item follows the one before it. -/
private theorem follows_spec (items : Slice Item) (i : Usize) (hi : i.val < items.val.length) :
    (if i = 0#usize then ok true
      else do
        let i2 ← i - 1#usize
        let i3 ← Slice.index_usize items i2
        let i4 ← Slice.index_usize items i
        reached_before i3.rank i4.rank : Result Bool) ⦃ b => b = true ↔ (0 < i.val →
          Before (itemAt items.val (i.val - 1)).rank (itemAt items.val i.val).rank) ⦄ := by
  split
  · rename_i z
    simp [z]
  · rename_i nz
    have ipos : 0 < i.val := by
      rcases Nat.eq_zero_or_pos i.val with z | p
      · exact absurd (UScalar.eq_of_val_eq (by simpa using z)) nz
      · exact p
    step as ⟨j, hj⟩
    have hj' : j.val = i.val - 1 := by scalar_tac
    have hjl : j.val < items.val.length := by omega
    step with Slice.index_usize_spec items j hjl as ⟨y, hy⟩
    step with Slice.index_usize_spec items i hi as ⟨x, hx⟩
    have hY : itemAt items.val (i.val - 1) = y := by
      rw [← hj']; simp [itemAt, List.getElem?_eq_getElem hjl, hy]
    have hX : itemAt items.val i.val = x := by
      simp [itemAt, List.getElem?_eq_getElem hi, hx]
    rw [hY, hX]
    exact WP.spec_mono (reached_before_spec y.rank x.rank) fun r h =>
      ⟨fun e _ => h.mp e, fun e => h.mpr (e ipos)⟩

/-- Items a walk can go down: each in its place, and each one it can take. -/
structure Walkable (items : List Item) : Prop where
  ordered : items.Pairwise fun a b => Before a.rank b.rank
  small : ∀ x ∈ items, Small x

/-- **The walk gives the first point worth the need, and the only one.** It never
fails. It answers whenever the items are in order, none with no piece brings
anything, and the worth of each fits, and only when they are in order. Its answer
goes down the items to the first point worth `need`, or takes them all, and nothing
else does. -/
theorem walk_spec (items : Slice Item) (need : U128) :
    walk items need ⦃ r => (Walkable items.val → r ≠ none) ∧
      ∀ t, r = some t → items.val.Pairwise (fun a b => Before a.rank b.rank) ∧
        t.val.length = items.val.length ∧
        let x := fun a : Fin items.val.length => items.val[a]
        let enough := fun z => need.val ≤ worth x z
        FirstEnough x enough (fun a => (t.val[a.val]?.getD 0#u64).val) ∧
        ∀ s, FirstEnough x enough s → s = fun a => (t.val[a.val]?.getD 0#u64).val ⦄ := by
  unfold walk walk_loop
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec U64 × U128 × Usize) => items.val.length - x.2.2.val)
    (inv := fun (x : alloc.vec.Vec U64 × U128 × Usize) =>
      Walked items.val need.val x.2.2.val x.1.val x.2.1.val)
  · rintro ⟨t, left, i⟩ inv
    replace inv : Walked items.val need.val i.val t.val left.val := inv
    have steps := inv.steps
    have size := inv.size
    simp only [walk_loop.body]
    split
    · rename_i lt
      have hi : i.val < items.val.length := by simpa using lt
      have hX : itemAt items.val i.val = items.val[i.val] := by
        simp [itemAt, List.getElem?_eq_getElem hi]
      apply WP.spec_bind (follows_spec items i hi)
      intro b hb
      split
      · rename_i yes
        apply WP.spec_bind (Slice.index_usize_spec items i hi)
        intro x hx
        apply WP.spec_bind (take_spec x left)
        rintro (_ | ⟨n, rest⟩) ⟨takes, none_when⟩
        · simp only [WP.spec_ok]
          refine ⟨fun w => ?_, by simp⟩
          exact absurd (w.small x (by rw [hx]; exact List.getElem_mem hi)) (none_when rfl)
        · replace takes := takes n rest rfl
          have most : items.val.length ≤ Usize.max := items.property
          have room : t.val.length < Usize.max := by omega
          apply WP.spec_bind (alloc.vec.Vec.push_spec t n room)
          intro t1 ht1
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          intro i1 hi1
          replace hi1 : i1.val = i.val + 1 := by simpa using hi1
          rw [WP.spec_ok]
          show Walked items.val need.val i1.val t1.val rest.val ∧
            items.val.length - i1.val < items.val.length - i.val
          refine ⟨⟨by omega, by simp [ht1, size, hi1], ?_, ?_⟩, by omega⟩
          · rw [hi1]
            intro m hm
            rcases Nat.lt_succ_iff_lt_or_eq.mp hm with lt' | e
            · exact inv.up m lt'
            · have := hb.mp yes (by omega)
              rwa [← e, Nat.add_sub_cancel] at this
          · rw [hi1]
            refine (inv.filled.step (by rw [hX, ← hx]; exact takes)).congr ?_
            intro m hm
            rcases Nat.lt_succ_iff_lt_or_eq.mp hm with lt' | rfl
            · rw [Function.update_of_ne (by omega)]
              simp [takenAt, ht1, List.getElem?_append_left (show m < t.val.length by omega)]
            · rw [Function.update_self]
              simp [takenAt, ht1, ← size]
      · rename_i no
        simp only [WP.spec_ok]
        refine ⟨fun w => absurd (hb.mpr fun ipos => ?_) no, by simp⟩
        have hp : i.val - 1 < items.val.length := by omega
        rw [hX, show itemAt items.val (i.val - 1) = items.val[i.val - 1] by
          simp [itemAt, List.getElem?_eq_getElem hp]]
        exact List.pairwise_iff_getElem.mp w.ordered _ _ hp hi (by omega)
    · rename_i ge
      have done : i.val = items.val.length := by
        have : ¬ i.val < items.val.length := by simpa using ge
        omega
      simp only [WP.spec_ok]
      refine ⟨by simp, ?_⟩
      rintro r hr
      cases hr
      set x := fun a : Fin items.val.length => items.val[a]
      rw [done] at inv
      have hX : ∀ m : Fin items.val.length, itemAt items.val m = x m := by
        intro m
        simp [itemAt, x]
      have up : ∀ m k : Fin items.val.length, m < k → Before (x m).rank (x k).rank := by
        intro m k lt
        rw [← hX, ← hX]
        exact chain inv.up k.val m.val lt k.isLt
      have first := inv.filled.first (t := fun a => (t.val[a.val]?.getD 0#u64).val) id hX
        (fun m => rfl) up
      refine ⟨List.pairwise_iff_getElem.mpr fun m k hm hk lt => up ⟨m, hm⟩ ⟨k, hk⟩ lt,
        by omega, first, fun s hs => first_enough_unique ?_ hs first⟩
      intro a b e
      rcases lt_trichotomy a b with lt | rfl | lt
      · exact absurd e (ne_of_lt (up a b lt))
      · rfl
      · exact absurd e.symm (ne_of_lt (up b a lt))
  · refine ⟨by simp, by simp, by simp, ⟨by simp, by simp, ?_⟩⟩
    rcases Nat.eq_zero_or_pos need.val with z | p
    · exact Or.inr ⟨z, by omega, Or.inl ⟨z, by simp⟩⟩
    · exact Or.inl ⟨p, by simp [given], by simp⟩

end Merrillfront.OneBasket
