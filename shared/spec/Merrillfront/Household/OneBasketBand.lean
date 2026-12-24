module

public import Merrillfront.Household.OneBasket
public import Merrillfront.Household.BrokerBandMeasure

/-!
# One basket: the band

What the household's rule answers when stock is outside its band, said of the
answer: how much a review moves (`Shift`, S5), what of that is left for the
taxable account (`Asks`, S5), and what it then sells of a sleeve (`SellsDown`,
S9 to S11): the first point of the sleeve's walk whose shares are worth the
need, where the last whole share of a security brings its parts of a share
along. Each has one answer, and the translated Rust gives it (`shift_spec`,
`asked_spec`, `sell_down_spec`). `sells_means` says of the lots themselves
what a sleeve's sales are.

Not stated here: which lots may be sold, the dollars a cent of need stands for,
and what the company steps sell before the walk begins.
`Household/OneBasketBandExample.lean` works an invented household through it all.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice
open Merrillfront.BrokerCash.Native (outside_spec)

namespace Merrillfront.OneBasket

/-! ## How much the band moves -/

/-- A bound of a band, in millionths of the household: the lower trigger, the lower
destination, the upper destination and the upper trigger. -/
abbrev bound (band : Array U32 4#usize) (k : Fin 4) : ℕ :=
  (band.val[k.val]'(by rw [band.property]; exact k.isLt)).val

/-- The bounds of a band in order. -/
def InOrder (band : Array U32 4#usize) : Prop :=
  bound band 0 ≤ bound band 1 ∧ bound band 1 ≤ bound band 2 ∧
    bound band 2 ≤ bound band 3 ∧ bound band 3 ≤ 1000000

/-- **What a review moves** (S5), in cents. Stock over the upper trigger sells the
least that brings it to the upper destination; under the lower trigger it buys the
least that brings it to the lower destination; else nothing moves. -/
structure Shift (band : Array U32 4#usize) (household stock sell buy : ℕ) : Prop where
  above : bound band 3 * household < 1000000 * stock →
    IsLeast {n | n ≤ stock ∧ 1000000 * (stock - n) ≤ bound band 2 * household} sell
  below : 1000000 * stock < bound band 0 * household →
    IsLeast {n | bound band 1 * household ≤ 1000000 * (stock + n)} buy
  not_above : ¬ bound band 3 * household < 1000000 * stock → sell = 0
  not_below : ¬ 1000000 * stock < bound band 0 * household → buy = 0

/-- There is one shift. -/
theorem shift_unique {band : Array U32 4#usize} {household stock s b s' b' : ℕ}
    (h : Shift band household stock s b) (h' : Shift band household stock s' b') :
    s = s' ∧ b = b' := by
  constructor
  · by_cases c : bound band 3 * household < 1000000 * stock
    · exact (h.above c).unique (h'.above c)
    · rw [h.not_above c, h'.not_above c]
  · by_cases c : 1000000 * stock < bound band 0 * household
    · exact (h.below c).unique (h'.below c)
    · rw [h.not_below c, h'.not_below c]

/-- **What the band asks of the taxable account** (S5), once the sheltered accounts
have moved `moved` of the shift: above the band the rest of the stock to sell; below
it, when the stock fund can be bought, the rest from spare cash first and then from
bonds. -/
structure Asks (sell buy moved spare : ℕ) (buys : Prop) (stock cash bonds : ℕ) : Prop where
  stock : stock + (if 0 < sell then moved else 0) = sell
  below : 0 < sell ∨ ¬ buys → cash = 0 ∧ bonds = 0
  rest : ¬ 0 < sell → buys → cash + bonds + moved = buy
  first : ¬ 0 < sell → buys → cash = min spare (buy - moved)

theorem asks_unique {sell buy moved spare s c b s' c' b' : ℕ} {buys : Prop}
    (h : Asks sell buy moved spare buys s c b) (h' : Asks sell buy moved spare buys s' c' b') :
    s = s' ∧ c = c' ∧ b = b' := by
  have e := h.stock
  have e' := h'.stock
  refine ⟨by omega, ?_⟩
  by_cases k : 0 < sell ∨ ¬ buys
  · have := h.below k
    have := h'.below k
    omega
  · simp only [not_or, not_not] at k
    have := h.rest k.1 k.2
    have := h'.rest k.1 k.2
    have := h.first k.1 k.2
    have := h'.first k.1 k.2
    omega

/-! ## What is sold of a sleeve

`o` are the lots of a sleeve that the rule may sell, in the order of its walk. -/

section Sleeve

variable {n : ℕ} (o : Fin n → Offer) (unit : ℕ)

/-- Two lots of one security. -/
abbrev Same (a b : Fin n) : Prop := (o a).security = (o b).security

/-- The worth of a lot's part of a share. -/
def part (a : Fin n) : ℕ := (o a).price.val * ((o a).left.val % unit)

/-- The worth of all the parts of a share of a lot's security. -/
def along (a : Fin n) : ℕ := ∑ b, if Same o b a then part o unit b else 0

/-- Which lot of a security its parts of a share go with, the highest: the last one
with a whole share, or the first one when none has any. -/
def late (a : Fin n) : ℕ := if unit ≤ (o a).left.val then n + a.val else n - 1 - a.val

/-- The parts of a share of the security go with this lot, and may be sold: every
lot of the security may go entire. -/
def Closes (a : Fin n) : Prop :=
  ∀ b, Same o b a → (o b).entire = true ∧ late o unit b ≤ late o unit a

open Classical in
/-- What a walk takes of a lot: its whole shares, the last of which brings the
security's parts of a share along when they go with this lot; and those parts as one
piece when the security has no whole share. -/
structure IsPiece (a : Fin n) (x : Item) : Prop where
  rank : x.rank = (o a).rank
  count : x.count.val = if unit ≤ (o a).left.val then (o a).left.val / unit
    else if Closes o unit a ∧ 0 < along o unit a then 1 else 0
  each : x.each.val = if unit ≤ (o a).left.val then (o a).price.val * unit
    else if Closes o unit a then along o unit a else 0
  last : x.last.val =
    if unit ≤ (o a).left.val ∧ Closes o unit a then along o unit a else 0

/-- Taking `t` leaves the lot's security no whole share, and every lot of it may go
entire. -/
def Gone (t : Fin n → ℕ) (a : Fin n) : Prop :=
  (∀ b, Same o b a → (o b).entire = true ∧ (o b).left.val / unit ≤ t b) ∧
    ∃ b, Same o b a ∧ 0 < t b

open Classical in
/-- The share units sold when `t` pieces of each lot are taken: whole shares, and all
that is left of a security that then has no whole share. -/
noncomputable def unitsOf (t : Fin n → ℕ) (a : Fin n) : ℕ :=
  if Gone o unit t a then (o a).left.val else t a * unit

/-- What `sold` share units of each lot are worth. -/
def dollars (sold : Fin n → ℕ) : ℕ := ∑ a, (o a).price.val * sold a

/-- **What a walk sells of a sleeve**: the units of the first point of the walk whose
sales are enough, or of all of it. -/
def Sells (enough : (Fin n → ℕ) → Prop) (sold : Fin n → ℕ) : Prop :=
  ∃ (x : Fin n → Item) (t : Fin n → ℕ), (∀ a, IsPiece o unit a (x a)) ∧
    FirstEnough x (fun z => enough (unitsOf o unit z)) t ∧ sold = unitsOf o unit t

/-- **What the band sells of a sleeve** (S9 to S11): the first point worth `need`. -/
abbrev SellsDown (need : ℕ) : (Fin n → ℕ) → Prop :=
  Sells o unit fun sold => need ≤ dollars o sold

variable {o unit}

private theorem piece_unique {a : Fin n} {x y : Item} (hx : IsPiece o unit a x)
    (hy : IsPiece o unit a y) : x = y := by
  have r := hx.rank.trans hy.rank.symm
  have c := UScalar.eq_of_val_eq (hx.count.trans hy.count.symm)
  have e := UScalar.eq_of_val_eq (hx.each.trans hy.each.symm)
  have l := UScalar.eq_of_val_eq (hx.last.trans hy.last.symm)
  cases x; cases y
  simp_all

/-- **A sleeve is sold down in one way**, whatever is enough. -/
theorem sells_unique {enough : (Fin n → ℕ) → Prop} {s s' : Fin n → ℕ}
    (up : ∀ a b : Fin n, a < b → Before (o a).rank (o b).rank)
    (h : Sells o unit enough s) (h' : Sells o unit enough s') : s = s' := by
  obtain ⟨x, t, hx, ht, rfl⟩ := h
  obtain ⟨y, u, hy, hu, rfl⟩ := h'
  obtain rfl : x = y := funext fun a => piece_unique (hx a) (hy a)
  rw [first_enough_unique ?_ ht hu]
  intro a b e
  rw [(hx a).rank, (hx b).rank] at e
  rcases lt_trichotomy a b with lt | rfl | lt
  · exact absurd e (ne_of_lt (up a b lt))
  · rfl
  · exact absurd e.symm (ne_of_lt (up b a lt))

private theorem gone_same {t : Fin n → ℕ} {a b : Fin n} (s : Same o b a)
    (g : Gone o unit t a) : Gone o unit t b := by
  obtain ⟨all, c, sc, pos⟩ := g
  exact ⟨fun d sd => all d (sd.trans s), c, sc.trans s.symm, pos⟩

/-- **What the sales of a sleeve are, lot by lot.** No more is sold of a lot than is
left. Before a whole share of a lot is sold, every earlier lot has sold all of its own.
A part of a share is sold only when all that is left of its security is; and when a
sale leaves a security no whole share, and every lot of it may go entire, they do. -/
theorem sells_means {enough : (Fin n → ℕ) → Prop} {s : Fin n → ℕ} (pos : 0 < unit)
    (up : ∀ a b : Fin n, a < b → Before (o a).rank (o b).rank)
    (h : Sells o unit enough s) :
    (∀ a, s a ≤ (o a).left.val) ∧
    (∀ a b, a < b → unit ≤ s b → s a / unit = (o a).left.val / unit) ∧
    (∀ a, ¬ unit ∣ s a → ∀ b, Same o b a → (o b).entire = true ∧ s b = (o b).left.val) ∧
    (∀ a, (∀ b, Same o b a → (o b).entire = true ∧ s b / unit = (o b).left.val / unit) →
      (∃ b, Same o b a ∧ 0 < s b) → s a = (o a).left.val) := by
  classical
  obtain ⟨x, t, hx, ht, rfl⟩ := h
  -- A piece of a lot with no whole share is all its security has.
  have lone : ∀ a, ¬ unit ≤ (o a).left.val → 0 < t a → Gone o unit t a := by
    intro a no some_
    have w := ht.start.within a
    rw [(hx a).count, ite_eq_right no] at w
    have c : Closes o unit a := by
      by_contra c
      rw [ite_eq_right (fun h => c h.1)] at w
      omega
    refine ⟨fun b sb => ⟨(c b sb).1, ?_⟩, a, rfl, some_⟩
    have := (c b sb).2
    have none_ : ¬ unit ≤ (o b).left.val := by
      intro yes
      simp only [late, ite_eq_right no, ite_eq_left yes] at this
      omega
    rw [Nat.div_eq_of_lt (by omega)]
    exact Nat.zero_le _
  have within : ∀ a, ¬ Gone o unit t a → t a ≤ (o a).left.val / unit := by
    intro a g
    by_cases yes : unit ≤ (o a).left.val
    · have := ht.start.within a
      rwa [(hx a).count, ite_eq_left yes] at this
    · rw [Nat.eq_zero_of_not_pos fun p => g (lone a yes p)]
      exact Nat.zero_le _
  have most : ∀ a, unitsOf o unit t a ≤ (o a).left.val := by
    intro a
    unfold unitsOf
    split
    · exact le_rfl
    · rename_i g
      exact (Nat.mul_le_mul_right _ (within a g)).trans (Nat.div_mul_le_self _ _)
  refine ⟨most, ?_, ?_, ?_⟩
  · intro a b lt has
    by_cases g : Gone o unit t a
    · simp [unitsOf, g]
    have bw : unit ≤ (o b).left.val := has.trans (most b)
    have tb : 0 < t b := by
      by_cases gb : Gone o unit t b
      · have := (gb.1 b rfl).2
        have := Nat.div_pos bw pos
        omega
      · rw [unitsOf, ite_eq_right gb] at has
        exact Nat.pos_of_ne_zero (by rintro z; simp [z] at has; omega)
    have full := ht.start.entire a b (by rw [(hx a).rank, (hx b).rank]; exact up a b lt) tb
    rw [unitsOf, ite_eq_right g, Nat.mul_div_cancel _ pos]
    refine le_antisymm (within a g) ?_
    rw [full, (hx a).count]
    split
    · exact le_rfl
    · rw [Nat.div_eq_of_lt (by omega)]; exact Nat.zero_le _
  · intro a no b sb
    have g : Gone o unit t a := by
      by_contra g
      exact no (by rw [unitsOf, ite_eq_right g]; exact Nat.dvd_mul_left _ _)
    exact ⟨(g.1 b sb).1, ite_eq_left (gone_same sb g)⟩
  · rintro a all ⟨b, sb, some_⟩
    refine ite_eq_left ⟨fun c sc => ⟨(all c sc).1, ?_⟩, ?_⟩
    · have e := (all c sc).2
      by_cases g : Gone o unit t c
      · exact (g.1 c rfl).2
      · rw [unitsOf, ite_eq_right g, Nat.mul_div_cancel _ pos] at e
        exact e.ge
    · by_cases g : Gone o unit t b
      · obtain ⟨c, sc, p⟩ := g.2
        exact ⟨c, sc.trans sb, p⟩
      · rw [unitsOf, ite_eq_right g] at some_
        exact ⟨b, sb, Nat.pos_of_mul_pos_right some_⟩

/-! ## A piece is worth the units it stands for -/

private theorem late_inj {a b : Fin n} (h : late o unit a = late o unit b) : a = b := by
  unfold late at h
  apply Fin.ext
  split at h <;> split at h <;> omega

private theorem closer {a : Fin n} (free : ∀ b, Same o b a → (o b).entire = true) :
    ∃ c, Same o c a ∧ Closes o unit c := by
  classical
  obtain ⟨c, hc, best⟩ := Finset.exists_max_image (Finset.univ.filter fun b => Same o b a)
    (late o unit) ⟨a, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc best
  exact ⟨c, hc, fun b sb => ⟨free b (sb.trans hc), best b (sb.trans hc)⟩⟩

/-- The parts of a security go with one lot of it. -/
private theorem closes_unique {a b : Fin n} (s : Same o a b) (ha : Closes o unit a)
    (hb : Closes o unit b) : a = b :=
  late_inj (le_antisymm (hb a s).2 (ha b s.symm).2)

/-- **What is taken is worth what is sold.** -/
theorem worth_units {x : Fin n → Item} {t : Fin n → ℕ} (pos : 0 < unit)
    (up : ∀ a b : Fin n, a < b → Before (o a).rank (o b).rank)
    (hx : ∀ a, IsPiece o unit a (x a)) (ht : IsStart x t) :
    worth x t = dollars o (unitsOf o unit t) := by
  classical
  -- The lot whose last piece brings its security's parts along.
  let K : Fin n → Prop := fun a => Closes o unit a ∧ 0 < t a ∧ t a = (x a).count.val
  have gone_of : ∀ c, K c → Gone o unit t c := by
    rintro c ⟨cl, tc, full⟩
    refine ⟨fun b sb => ⟨(cl b sb).1, ?_⟩, c, rfl, tc⟩
    by_cases bw : unit ≤ (o b).left.val
    swap
    · rw [Nat.div_eq_of_lt (by omega)]; exact Nat.zero_le _
    have count : (x b).count.val = (o b).left.val / unit := by rw [(hx b).count, ite_eq_left bw]
    have l := (cl b sb).2
    rcases lt_trichotomy b c with lt | rfl | gt
    · have := ht.entire b c (by rw [(hx b).rank, (hx c).rank]; exact up b c lt) tc
      omega
    · omega
    · exfalso
      simp only [late, ite_eq_left bw] at l
      split at l <;> omega
  have of_gone : ∀ a, Gone o unit t a → ∃ c, Same o c a ∧ K c := by
    intro a g
    obtain ⟨c, sc, cl⟩ := closer (unit := unit) (fun b sb => (g.1 b sb).1)
    refine ⟨c, sc, cl, ?_⟩
    have w := ht.within c
    by_cases cw : unit ≤ (o c).left.val
    · have := (g.1 c sc).2
      have := Nat.div_pos cw pos
      rw [(hx c).count, ite_eq_left cw] at w ⊢
      omega
    · obtain ⟨b, sb, tb⟩ := g.2
      have bw : ¬ unit ≤ (o b).left.val := by
        intro yes
        have := (cl b (sb.trans sc.symm)).2
        simp only [late, ite_eq_left yes, ite_eq_right cw] at this
        omega
      have wb := ht.within b
      rw [(hx b).count, ite_eq_right bw] at wb
      have clb : Closes o unit b ∧ 0 < along o unit b := by
        by_contra no
        rw [ite_eq_right no] at wb
        omega
      obtain rfl := closes_unique (sb.trans sc.symm) clb.1 cl
      rw [(hx b).count, ite_eq_right cw, ite_eq_left clb] at w ⊢
      omega
  -- What each lot's pieces and units are worth.
  have piece : ∀ a, pieces (x a) (t a) =
      (if unit ≤ (o a).left.val then (o a).price.val * (t a * unit) else 0) +
        if K a then along o unit a else 0 := by
    intro a
    have w := ht.within a
    have hc := (hx a).count
    unfold pieces
    rw [(hx a).each, (hx a).last]
    by_cases aw : unit ≤ (o a).left.val
    · have := Nat.div_pos aw pos
      simp only [aw, true_and, ite_true] at hc ⊢
      congr 1
      · ring
      by_cases full : t a = (x a).count.val
      · by_cases cl : Closes o unit a
        · rw [ite_eq_left full, ite_eq_left cl, ite_eq_left ⟨cl, by omega, full⟩]
        · rw [ite_eq_left full, ite_eq_right cl, ite_eq_right (fun k => cl k.1)]
      · rw [ite_eq_right full, ite_eq_right (fun k => full k.2.2)]
    · simp only [aw, false_and, ite_false] at hc ⊢
      by_cases cl : Closes o unit a
      · by_cases al : 0 < along o unit a
        · rw [ite_eq_left ⟨cl, al⟩] at hc
          rcases Nat.eq_zero_or_pos (t a) with z | p
          · simp [K, z]
          · have one : t a = 1 := by omega
            rw [ite_eq_left (show K a from ⟨cl, p, by omega⟩), one]
            simp [cl]
        · have z : along o unit a = 0 := by omega
          simp [z]
      · rw [ite_eq_right (fun h => cl h.1)] at hc
        have z : t a = 0 := by omega
        simp [K, z]
  have sale : ∀ a, (o a).price.val * unitsOf o unit t a =
      (if unit ≤ (o a).left.val then (o a).price.val * (t a * unit) else 0) +
        if Gone o unit t a then part o unit a else 0 := by
    intro a
    unfold unitsOf
    by_cases g : Gone o unit t a
    · rw [ite_eq_left g, ite_eq_left g]
      have split_ := Nat.div_add_mod' (o a).left.val unit
      by_cases aw : unit ≤ (o a).left.val
      · have le := (g.1 a rfl).2
        have w := ht.within a
        rw [(hx a).count, ite_eq_left aw] at w
        rw [ite_eq_left aw, le_antisymm w le, part, ← Nat.mul_add, split_]
      · rw [ite_eq_right aw, part, Nat.mod_eq_of_lt (by omega), Nat.zero_add]
    · rw [ite_eq_right g, ite_eq_right g]
      by_cases aw : unit ≤ (o a).left.val
      · rw [ite_eq_left aw, Nat.add_zero]
      · have w := ht.within a
        rw [(hx a).count, ite_eq_right aw] at w
        have z : t a = 0 := by
          by_contra ne
          by_cases c : Closes o unit a ∧ 0 < along o unit a
          · rw [ite_eq_left c] at w
            exact g (gone_of a ⟨c.1, by omega, by rw [(hx a).count, ite_eq_right aw, ite_eq_left c]; omega⟩)
          · rw [ite_eq_right c] at w; omega
        simp [z, aw]
  unfold worth dollars
  rw [Finset.sum_congr rfl fun a _ => piece a, Finset.sum_congr rfl fun a _ => sale a,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  -- Each security's parts are counted once, with the lot they go with.
  have open_ : ∀ a, (if K a then along o unit a else 0) =
      ∑ b, if K a ∧ Same o b a then part o unit b else 0 := by
    intro a
    by_cases k : K a
    · simp only [k, true_and, ite_true]; rfl
    · simp [k]
  rw [Finset.sum_congr rfl fun a _ => open_ a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases g : Gone o unit t b
  · obtain ⟨c, sc, kc⟩ := of_gone b g
    rw [ite_eq_left g, Finset.sum_eq_single c, ite_eq_left ⟨kc, sc.symm⟩]
    · intro a _ ne
      exact ite_eq_right fun h => ne (closes_unique (h.2.symm.trans sc.symm) h.1.1 kc.1)
    · simp
  · rw [ite_eq_right g]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right fun h => g (gone_same h.2 (gone_of a h.1))

end Sleeve

/-! ## The translated functions -/

/-- The lots of a slice, by place. -/
abbrev lotsOf (offers : Slice Offer) (a : Fin offers.val.length) : Offer := offers.val[a]

/-- The pieces a list takes of each lot. -/
abbrev takenOf {n : ℕ} (l : List U64) (a : Fin n) : ℕ := (l[a.val]?.getD 0#u64).val

/-- What `g` adds up to over the first `j`. -/
def first {n : ℕ} (g : Fin n → ℕ) (j : ℕ) : ℕ := ∑ a, if a.val < j then g a else 0

theorem first_succ {n : ℕ} (g : Fin n → ℕ) {j : ℕ} (h : j < n) :
    first g (j + 1) = first g j + g ⟨j, h⟩ := by
  have each : ∀ a : Fin n, (if a.val < j + 1 then g a else 0) =
      (if a.val < j then g a else 0) + if a = ⟨j, h⟩ then g a else 0 := by
    intro a
    rcases lt_trichotomy a.val j with lt | e | gt
    · have : a ≠ ⟨j, h⟩ := fun e => by simp [e] at lt
      simp [lt, this, show a.val < j + 1 by omega]
    · have : a = ⟨j, h⟩ := Fin.ext e
      simp [this]
    · have : a ≠ ⟨j, h⟩ := fun e => by simp [e] at gt
      simp [this, show ¬ a.val < j + 1 by omega, show ¬ a.val < j by omega]
  unfold first
  rw [Finset.sum_congr rfl fun a _ => each a, Finset.sum_add_distrib]
  simp

theorem first_all {n : ℕ} (g : Fin n → ℕ) {j : ℕ} (h : n ≤ j) : first g j = ∑ a, g a :=
  Finset.sum_congr rfl fun a _ => ite_eq_left (lt_of_lt_of_le a.isLt h)

theorem taken_at {n : ℕ} {sold : Slice U64} {j : Usize} (hj : j.val < n)
    (len : sold.val.length = n) :
    Slice.index_usize sold j ⦃ x => x.val = takenOf sold.val (⟨j.val, hj⟩ : Fin n) ⦄ := by
  have h : j.val < sold.val.length := by omega
  refine WP.spec_mono (Slice.index_usize_spec sold j h) fun x hx => ?_
  rw [hx]
  simp [takenOf, List.getElem?_eq_getElem h]

theorem lot_at {offers : Slice Offer} {j : Usize} (h : j.val < offers.val.length) :
    Slice.index_usize offers j ⦃ x => x = lotsOf offers ⟨j.val, h⟩ ⦄ :=
  WP.spec_mono (Slice.index_usize_spec offers j h) fun _ e => e

theorem next_ {j : Usize} {n : ℕ} (h : j.val < n) (most : n ≤ Usize.max) :
    (j + 1#usize : Result Usize) ⦃ j1 => j1.val = j.val + 1 ⦄ :=
  WP.spec_mono (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac)) fun _ e => by simpa using e

/-- A loop that goes down `n` things, one a step. -/
theorem down {β ρ : Type} {n : ℕ} (I : ℕ → β → Prop) (Q : ρ → Prop)
    (body : β × Usize → Result (ControlFlow (β × Usize) ρ)) (b0 : β) (start : I 0 b0)
    (each : ∀ (b : β) (i : Usize), i.val ≤ n → I i.val b → body (b, i) ⦃ r => match r with
      | .cont x => i.val < n ∧ x.2.val = i.val + 1 ∧ I (i.val + 1) x.1
      | .done r => Q r ⦄) :
    loop body (b0, 0#usize) ⦃ Q ⦄ := by
  apply loop.spec_decr_nat (measure := fun (x : β × Usize) => n - x.2.val)
    (inv := fun (x : β × Usize) => x.2.val ≤ n ∧ I x.2.val x.1)
  · rintro ⟨b, i⟩ ⟨le, so_far⟩
    refine WP.spec_mono (each b i le so_far) ?_
    rintro (⟨b', i'⟩ | r) h
    · obtain ⟨lt, hi, h⟩ := h
      simp only at lt hi h ⊢
      exact ⟨⟨by omega, hi ▸ h⟩, by omega⟩
    · exact h
  · exact ⟨by simp, start⟩

theorem pushed_at {α : Type} {l : List α} {i j : ℕ} {x y : α} (size : l.length = i)
    (h : (l ++ [y])[j]? = some x) : l[j]? = some x ∨ (j = i ∧ y = x) := by
  rw [List.getElem?_append] at h
  split at h
  · exact Or.inl h
  · rename_i ge
    have : j - l.length = 0 := by
      by_contra ne
      rw [List.getElem?_eq_none (by simp; omega)] at h
      simp at h
    rw [this] at h
    exact Or.inr ⟨by omega, by simpa using h⟩

/-- A loop that notes one figure for each of `n` things. -/
theorem listed {α : Type} {n : ℕ} (P : ℕ → α → Prop)
    (body : alloc.vec.Vec α × Usize →
      Result (ControlFlow (alloc.vec.Vec α × Usize) (Option (alloc.vec.Vec α))))
    (each : ∀ (v : alloc.vec.Vec α) (i : Usize), i.val ≤ n → v.val.length = i.val →
      body (v, i) ⦃ r => match r with
        | .cont x => i.val < n ∧ x.2.val = i.val + 1 ∧
            ∃ y, x.1.val = v.val ++ [y] ∧ P i.val y
        | .done none => True
        | .done (some w) => n ≤ i.val ∧ w = v ⦄) :
    loop body (alloc.vec.Vec.new α, 0#usize) ⦃ r => ∀ w, r = some w →
      w.val.length = n ∧ ∀ j x, w.val[j]? = some x → P j x ⦄ := by
  apply down (n := n) (fun i v => v.val.length = i ∧ ∀ j x, v.val[j]? = some x → P j x)
  · simp
  rintro v i le ⟨size, so_far⟩
  refine WP.spec_mono (each v i le size) ?_
  rintro (⟨v', i'⟩ | (_ | w)) h
  · obtain ⟨lt, hi, y, hy, py⟩ := h
    simp only at lt hi hy ⊢
    refine ⟨lt, hi, by simp [hy, size], fun j x hj => ?_⟩
    rw [hy] at hj
    rcases pushed_at size hj with h | ⟨rfl, rfl⟩
    · exact so_far j x h
    · exact py
  · simp
  · rintro w' e
    cases e
    obtain ⟨ge, rfl⟩ := h
    exact ⟨by omega, so_far⟩

theorem push_ {α : Type} {n : ℕ} {v : alloc.vec.Vec α} {i : Usize}
    (size : v.val.length = i.val) (lt : i.val < n) (most : n ≤ Usize.max) (y : α) :
    v.push y ⦃ v' => v'.val = v.val ++ [y] ⦄ :=
  alloc.vec.Vec.push_spec v y (by omega)

theorem deref_val {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-- Whether a security's parts of a share go with another lot instead. -/
private theorem goes_with_spec {offers : Slice Offer} {unit : U64} {i j : Usize}
    (hi : i.val < offers.val.length) (hj : j.val < offers.val.length) :
    goes_with i (decide ((lotsOf offers ⟨i.val, hi⟩).left ≥ unit)) j
      (decide ((lotsOf offers ⟨j.val, hj⟩).left ≥ unit)) ⦃ r => (r = true ↔
      late (lotsOf offers) unit.val ⟨i.val, hi⟩ < late (lotsOf offers) unit.val ⟨j.val, hj⟩) ⦄ := by
  have ge : ∀ u : U64, (u ≥ unit) ↔ unit.val ≤ u.val := fun u => Iff.rfl
  have lt : ∀ a b : Usize, (a < b) ↔ a.val < b.val := fun a b => Iff.rfl
  unfold goes_with
  simp only [late, ge, lt]
  generalize (lotsOf offers ⟨i.val, hi⟩).left = x
  generalize (lotsOf offers ⟨j.val, hj⟩).left = y
  by_cases a : unit.val ≤ x.val <;> by_cases b : unit.val ≤ y.val <;> simp [a, b] <;> omega

/-- The security of the `j`-th lot, by number. -/
abbrev numberOf (offers : Slice Offer) (a : Fin offers.val.length) : ℕ :=
  (lotsOf offers a).security.val

/-- How many securities there are to note: a number past every lot's. -/
theorem securities_spec (offers : Slice Offer) :
    securities offers ⦃ r => (∀ m, r = some m → ∀ a, numberOf offers a < m.val) ∧
      (r = none → ∃ a, Usize.max ≤ numberOf offers a) ⦄ := by
  unfold securities securities_loop
  refine WP.spec_mono (down (n := offers.val.length)
    (fun j (m : Usize) => ∀ a, a.val < j → numberOf offers a < m.val)
    (fun r => (∀ m, r = some m → ∀ a, numberOf offers a < m.val) ∧
      (r = none → ∃ a, Usize.max ≤ numberOf offers a)) _ _ (by simp) ?_) fun _ h => h
  intro m j le so_far
  simp only [securities_loop.body]
  split
  · rename_i lt
    have hj : j.val < offers.val.length := by simpa using lt
    have grow : ∀ m' : Usize, m.val ≤ m'.val → numberOf offers ⟨j.val, hj⟩ < m'.val →
        ∀ a, a.val < j.val + 1 → numberOf offers a < m'.val := fun m' ge new a la => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp la with l | e
      · exact (so_far a l).trans_le ge
      · rwa [show a = ⟨j.val, hj⟩ from Fin.ext e]
    apply WP.spec_bind (lot_at hj)
    rintro lot rfl
    split
    · rename_i past
      have past : m.val ≤ numberOf offers ⟨j.val, hj⟩ := past
      simp only [lift, bind_ok]
      have spec := Usize.checked_add_bv_spec (lotsOf offers ⟨j.val, hj⟩).security 1#usize
      cases e : (lotsOf offers ⟨j.val, hj⟩).security.checked_add 1#usize with
      | none =>
        rw [e] at spec
        simp only [WP.spec_ok]
        exact ⟨by simp, fun _ => ⟨⟨j.val, hj⟩, by simp [numberOf] at spec ⊢; scalar_tac⟩⟩
      | some more =>
        rw [e] at spec
        have new : more.val = numberOf offers ⟨j.val, hj⟩ + 1 := by simpa [numberOf] using spec.2.1
        simp only
        apply WP.spec_bind (next_ hj offers.property)
        intro j' hj'
        simp only [WP.spec_ok]
        exact ⟨hj, hj', grow more (by omega) (by omega)⟩
    · rename_i known
      have known : numberOf offers ⟨j.val, hj⟩ < m.val := not_le.mp known
      apply WP.spec_bind (next_ hj offers.property)
      intro j' hj'
      simp only [WP.spec_ok]
      exact ⟨hj, hj', grow m le_rfl known⟩
  · rename_i ge
    have ge : offers.val.length ≤ j.val := by simpa using ge
    simp only [WP.spec_ok]
    refine ⟨?_, by simp⟩
    rintro m' e
    cases e
    exact fun a => so_far a (by omega)

/-- One more lot is noted with its security, and the notes of the others stand. -/
theorem noted {α : Type} {v : alloc.vec.Vec α} {i : Usize} {y : α} {P Q : ℕ → α → Prop}
    (so_far : ∀ (s : ℕ) x, v.val[s]? = some x → P s x) (here : Q i.val y)
    (others : ∀ s x, s ≠ i.val → P s x → Q s x) :
    ∀ (s : ℕ) x, (v.set i y).val[s]? = some x → Q s x := by
  intro s x h
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at h
  split at h
  · rename_i e
    split at h
    · cases h; rwa [← e]
    · simp at h
  · rename_i ne
    exact others s x (fun e => ne e.symm) (so_far s x h)

/-- The worth of a lot's part of a share, when it is of security `s`. -/
private def partOf {n : ℕ} (o : Fin n → Offer) (unit s : ℕ) (b : Fin n) : ℕ :=
  if (o b).security.val = s then part o unit b else 0

private theorem along_eq {n : ℕ} {o : Fin n → Offer} {unit : ℕ} (a : Fin n) :
    along o unit a = ∑ b, partOf o unit (o a).security.val b :=
  Finset.sum_congr rfl fun _ _ => if_congr (UScalar.eq_equiv _ _) rfl rfl

/-- What is noted of security `s` after the first `j` lots: what its parts of a share are
worth so far, whether each of its lots may go entire, and where they go. -/
private def Noted {n : ℕ} (o : Fin n → Offer) (unit j s : ℕ) (p : Parts) : Prop :=
  p.worth.val = first (partOf o unit s) j ∧
    (p.entire = true ↔ ∀ b, b.val < j → (o b).security.val = s → (o b).entire = true) ∧
    ((n ≤ p.lot.val ∧ ∀ b, b.val < j → (o b).security.val ≠ s) ∨
      ∃ l : Fin n, p.lot.val = l.val ∧ (o l).security.val = s ∧
        ∀ b, b.val < j → (o b).security.val = s → late o unit b ≤ late o unit l)

private theorem upto {n j : ℕ} (hj : j < n) (b : Fin n) :
    b.val < j + 1 ↔ b.val < j ∨ b = ⟨j, hj⟩ :=
  Nat.lt_succ_iff_lt_or_eq.trans (or_congr Iff.rfl ⟨fun e => Fin.ext e, fun e => by rw [e]⟩)

private theorem Noted.other {n : ℕ} {o : Fin n → Offer} {unit j s : ℕ} {p : Parts}
    (hj : j < n) (ne : (o ⟨j, hj⟩).security.val ≠ s) (h : Noted o unit j s p) :
    Noted o unit (j + 1) s p := by
  have before : ∀ b : Fin n, b.val < j + 1 → (o b).security.val = s → b.val < j := by
    rintro b lb e
    rcases (upto hj b).mp lb with l | rfl
    · exact l
    · exact absurd e ne
  obtain ⟨w, ent, place⟩ := h
  refine ⟨?_, ent.trans ⟨fun h b lb e => h b (before b lb e) e, fun h b lb => h b (by omega)⟩,
    place.imp (fun h => ⟨h.1, fun b lb e => h.2 b (before b lb e) e⟩)
      fun ⟨l, hl, own, most⟩ => ⟨l, hl, own, fun b lb e => most b (before b lb e) e⟩⟩
  rw [first_succ _ hj, partOf, ite_eq_right ne, w, Nat.add_zero]

private theorem with_part_spec (offers : Slice Offer) (unit : U64) (q : Parts) (j : Usize)
    (pos : 0 < unit.val) (hj : j.val < offers.val.length)
    (h : Noted (lotsOf offers) unit.val j.val (numberOf offers ⟨j.val, hj⟩) q) :
    with_part offers unit q j ⦃ r =>
      (∀ p, r = some p →
        Noted (lotsOf offers) unit.val (j.val + 1) (numberOf offers ⟨j.val, hj⟩) p) ∧
      (r = none → U128.max < along (lotsOf offers) unit.val ⟨j.val, hj⟩) ⦄ := by
  let o := lotsOf offers
  let me : Fin offers.val.length := ⟨j.val, hj⟩
  let g := partOf o unit.val (o me).security.val
  obtain ⟨w, ent, place⟩ := h
  replace w : q.worth.val = first g j.val := w
  have next : first g (j.val + 1) = first g j.val + part o unit.val me := by
    rw [first_succ g hj]; exact congrArg _ (ite_eq_left rfl)
  have fit : first g (j.val + 1) ≤ along o unit.val me := by
    rw [along_eq]
    refine Finset.sum_le_sum fun b _ => ?_
    split
    · exact le_rfl
    · exact Nat.zero_le _
  unfold with_part
  apply WP.spec_bind (lot_at hj)
  rintro lot rfl
  apply WP.spec_bind (U64.rem_spec (lotsOf offers ⟨j.val, hj⟩).left (y := unit) (by omega))
  intro p hp
  simp only [lift, bind_ok]
  cases e1 : (lotsOf offers ⟨j.val, hj⟩).price.checked_mul (UScalar.cast .U128 p) with
  | none =>
    have big := mul128_none e1
    simp only [WP.spec_ok]
    refine ⟨by simp, fun _ => lt_of_lt_of_le big (le_trans ?_ fit)⟩
    rw [next, part, ← hp]
    simp [o, me]
  | some more =>
  have hm : more.val = part o unit.val me := by
    rw [times128 e1, part, ← hp]; simp [o, me]
  simp only
  cases e2 : q.worth.checked_add more with
  | none =>
    have big := add128_none e2
    simp only [WP.spec_ok]
    exact ⟨by simp, fun _ => lt_of_lt_of_le big (le_trans (by rw [next, w, hm]) fit)⟩
  | some sum =>
  have worth_ : sum.val = first g (j.val + 1) := by rw [next, plus128 e2, w, hm]
  simp only
  apply WP.spec_bind (Pₘ := fun later : Bool =>
    if later = true then ∀ b : Fin offers.val.length, b.val < j.val →
        (o b).security.val = (o me).security.val → late o unit.val b ≤ late o unit.val me
      else ∃ l : Fin offers.val.length, q.lot.val = l.val ∧
        (o l).security.val = (o me).security.val ∧ late o unit.val me ≤ late o unit.val l ∧
        ∀ b : Fin offers.val.length, b.val < j.val →
          (o b).security.val = (o me).security.val → late o unit.val b ≤ late o unit.val l)
  · split
    · rename_i lt
      have hq : q.lot.val < offers.val.length := by simpa using lt
      obtain ⟨ge, -⟩ | ⟨l, hl, own, most⟩ := place
      · exact absurd hq (not_lt.mpr ge)
      have lq : (⟨q.lot.val, hq⟩ : Fin offers.val.length) = l := Fin.ext hl
      apply WP.spec_bind (lot_at hq)
      rintro other rfl
      refine WP.spec_mono (goes_with_spec hq hj) fun later hlater => ?_
      rw [lq] at hlater
      split <;> rename_i y
      · exact fun b lb s => (most b lb s).trans (hlater.mp y).le
      · exact ⟨l, hl, own, not_lt.mp fun h => y (hlater.mpr h), most⟩
    · rename_i ge
      have ge : ¬ q.lot.val < offers.val.length := by simpa using ge
      obtain ⟨-, no⟩ | ⟨l, hl, -⟩ := place
      · rw [WP.spec_ok, ite_eq_left rfl]
        exact fun b lb s => absurd s (no b lb)
      · exact absurd (hl ▸ l.isLt) ge
  intro later hlater
  apply WP.spec_bind (Pₘ := fun at_ : Usize => ∃ l : Fin offers.val.length, at_.val = l.val ∧
    (o l).security.val = (o me).security.val ∧ ∀ b : Fin offers.val.length, b.val < j.val + 1 →
      (o b).security.val = (o me).security.val → late o unit.val b ≤ late o unit.val l)
  · split at hlater <;> rename_i y <;> simp only [y, WP.spec_ok, ite_true, Bool.false_eq_true, ite_false]
    · refine ⟨me, rfl, rfl, fun b lb s => ?_⟩
      rcases (upto hj b).mp lb with l | rfl
      · exact hlater b l s
      · exact le_rfl
    · obtain ⟨l, hl, own, here, most⟩ := hlater
      refine ⟨l, hl, own, fun b lb s => ?_⟩
      rcases (upto hj b).mp lb with l | rfl
      · exact most b l s
      · exact here
  intro at_ holds
  split <;> rename_i mine <;> simp only [WP.spec_ok] <;> refine ⟨?_, by simp⟩ <;> rintro q' e <;>
    cases e <;> refine ⟨worth_, ?_, Or.inr holds⟩
  · refine ent.trans ⟨fun h b lb s => ?_, fun h b lb => h b (by omega)⟩
    rcases (upto hj b).mp lb with l | rfl
    · exact h b l s
    · exact mine
  · exact ⟨by simp, fun h => absurd (h me (by simp [me]) rfl) mine⟩

/-- **The parts of a share, by security**: after the last lot, `Noted` says all of them. It
fails only when a security's do not fit, or its number. -/
private theorem parts_spec (offers : Slice Offer) (unit : U64) (pos : 0 < unit.val) :
    parts offers unit ⦃ r =>
      (∀ v, r = some v → (∀ a, numberOf offers a < v.val.length) ∧ ∀ (s : ℕ) x,
        v.val[s]? = some x → Noted (lotsOf offers) unit.val offers.val.length s x) ∧
      (r = none → ∃ a, U128.max < along (lotsOf offers) unit.val a ∨
        Usize.max ≤ numberOf offers a) ⦄ := by
  unfold parts
  apply WP.spec_bind (securities_spec offers)
  rintro (_ | m) ⟨known, over⟩
  · simp only [WP.spec_ok]
    exact ⟨by simp, fun _ => (over rfl).imp fun _ => Or.inr⟩
  have known := known m rfl
  simp only
  apply WP.spec_bind (alloc.vec.from_elem_global_spec _ _ m rfl)
  rintro start ⟨hs, -⟩
  unfold parts_loop
  apply down (n := offers.val.length) (fun j (v : alloc.vec.Vec Parts) =>
    v.val.length = m.val ∧ ∀ (s : ℕ) x, v.val[s]? = some x → Noted (lotsOf offers) unit.val j s x)
  · refine ⟨by simp [hs], fun s x h => ?_⟩
    rw [hs, List.getElem?_replicate] at h
    split at h
    · cases h; exact ⟨by simp [first], by simp, Or.inl ⟨by simp, by simp⟩⟩
    · simp at h
  rintro v j le ⟨size, so_far⟩
  simp only [parts_loop.body]
  split
  · rename_i lt
    have hj : j.val < offers.val.length := by simpa using lt
    have hi : (lotsOf offers ⟨j.val, hj⟩).security.val < v.val.length := by
      rw [size]; exact known _
    apply WP.spec_bind (lot_at hj)
    rintro lot rfl
    rw [alloc.vec.Vec.index_slice_index]
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec v _ hi)
    intro x hx
    apply WP.spec_bind (with_part_spec offers unit x j pos hj
      (so_far _ x (by rw [List.getElem?_eq_getElem hi, hx])))
    rintro (_ | p) ⟨good, bad⟩
    · simp only [WP.spec_ok]
      exact ⟨by simp, fun _ => ⟨_, Or.inl (bad rfl)⟩⟩
    simp only
    rw [alloc.vec.Vec.index_mut_slice_index]
    apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec v _ hi)
    rintro ⟨was, back⟩ ⟨-, rfl⟩
    apply WP.spec_bind (next_ hj offers.property)
    intro j' hj'
    simp only [WP.spec_ok]
    exact ⟨hj, hj', by simp [size], noted so_far (good p rfl) fun s x ne h =>
      h.other hj ne.symm⟩
  · rename_i ge
    have ge : offers.val.length ≤ j.val := by simpa using ge
    have e : j.val = offers.val.length := le_antisymm le ge
    simp only [WP.spec_ok]
    refine ⟨?_, by simp⟩
    rintro w h
    cases h
    rw [e] at so_far
    exact ⟨fun a => by rw [size]; exact known a, so_far⟩

open Classical in
/-- A lot is given its security's parts when they go with it. -/
private theorem along_spec {offers : Slice Offer} {unit : U64} {p : Parts} {i : Usize}
    (hi : i.val < offers.val.length) (h : Noted (lotsOf offers) unit.val offers.val.length
      (numberOf offers ⟨i.val, hi⟩) p) :
    books.choice.along p i ⦃ w => w.val = if Closes (lotsOf offers) unit.val ⟨i.val, hi⟩ then
      Merrillfront.OneBasket.along (lotsOf offers) unit.val ⟨i.val, hi⟩ else 0 ⦄ := by
  let me : Fin offers.val.length := ⟨i.val, hi⟩
  obtain ⟨w, ent, ⟨-, no⟩ | ⟨l, hl, own, most⟩⟩ := h
  · exact absurd rfl (no me hi)
  have closes : Closes (lotsOf offers) unit.val me ↔ p.entire = true ∧ p.lot = i := by
    constructor
    · intro c
      refine ⟨ent.mpr fun b _ s => (c b (UScalar.eq_of_val_eq s)).1, UScalar.eq_of_val_eq ?_⟩
      have : l = me := late_inj (le_antisymm (c l (UScalar.eq_of_val_eq own)).2 (most me hi rfl))
      rw [hl, this]
    · rintro ⟨e, rfl⟩ b s
      have : l = me := Fin.ext hl.symm
      exact ⟨ent.mp e b b.isLt (congrArg UScalar.val s), this ▸ most b b.isLt (congrArg _ s)⟩
  unfold books.choice.along
  split
  · rename_i e
    split <;> rename_i at_ <;> simp only [WP.spec_ok]
    · rw [ite_eq_left (closes.mpr ⟨e, at_⟩), w, first_all _ le_rfl, along_eq]
    · rw [ite_eq_right fun c => at_ (closes.mp c).2]; rfl
  · rename_i e
    simp only [WP.spec_ok]
    rw [ite_eq_right fun c => e (closes.mp c).1]; rfl

/-- **A piece is what a walk takes of the lot**, given the `parts` of each security. It is
found whenever what the lot is worth fits. -/
private theorem piece_spec (offers : Slice Offer) (unit : U64) (parts : Slice Parts)
    (i : Usize) (pos : 0 < unit.val) (hi : i.val < offers.val.length)
    (known : numberOf offers ⟨i.val, hi⟩ < parts.val.length)
    (all : ∀ (s : ℕ) x, parts.val[s]? = some x →
      Noted (lotsOf offers) unit.val offers.val.length s x) :
    piece offers unit parts i ⦃ r =>
      (∀ x, r = some x → IsPiece (lotsOf offers) unit.val ⟨i.val, hi⟩ x) ∧
      (r = none → unit.val ≤ (lotsOf offers ⟨i.val, hi⟩).left.val ∧
          U128.max < (lotsOf offers ⟨i.val, hi⟩).price.val * unit.val) ⦄ := by
  classical
  let o := lotsOf offers
  let me : Fin offers.val.length := ⟨i.val, hi⟩
  unfold piece
  apply WP.spec_bind (lot_at hi)
  rintro lot rfl
  apply WP.spec_bind (U64.div_spec (lotsOf offers ⟨i.val, hi⟩).left (y := unit) (by omega))
  intro count hc
  apply WP.spec_bind (Slice.index_usize_spec parts _ known)
  intro x hx
  apply WP.spec_bind (along_spec hi (all _ x (by rw [List.getElem?_eq_getElem known, hx])))
  intro v e0
  replace e0 : v.val = if Closes o unit.val me then along o unit.val me else 0 := e0
  have yes : Closes o unit.val me → v.val = along o unit.val me := fun c => by
    rw [e0, ite_eq_left c]
  have no : ¬ Closes o unit.val me → v.val = 0 := fun c => by rw [e0, ite_eq_right c]
  have whole : 0 < count.val ↔ unit.val ≤ (o me).left.val := by
    rw [hc]; exact Nat.div_pos_iff.trans ⟨fun h => h.2, fun h => ⟨pos, h⟩⟩
  split
  · rename_i some1
    have w1 : unit.val ≤ (o me).left.val := whole.mp (by simpa using some1)
    simp only [lift, bind_ok]
    cases e1 : (lotsOf offers ⟨i.val, hi⟩).price.checked_mul (UScalar.cast .U128 unit) with
    | none =>
      have big := mul128_none e1
      simp only [WP.spec_ok]
      exact ⟨by simp, fun _ => ⟨w1, by simpa using big⟩⟩
    | some each =>
      have he := times128 e1
      simp only [WP.spec_ok]
      refine ⟨?_, by simp⟩
      rintro x hx
      cases hx
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [ite_eq_left w1]; exact hc
      · rw [ite_eq_left w1]; simpa using he
      · by_cases c : Closes o unit.val me
        · rw [ite_eq_left ⟨w1, c⟩]; exact yes c
        · rw [ite_eq_right fun h => c h.2]; exact no c
  · rename_i none1
    have w0 : ¬ unit.val ≤ (o me).left.val := fun h => none1 (by simpa using whole.mpr h)
    split
    · rename_i p
      have p : 0 < v.val := by simpa using p
      have c : Closes o unit.val me := by
        by_contra c
        have := no c
        omega
      simp only [WP.spec_ok]
      refine ⟨?_, by simp⟩
      rintro x hx
      cases hx
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [ite_eq_right w0, ite_eq_left ⟨c, by rw [← yes c]; exact p⟩]; rfl
      · rw [ite_eq_right w0]; exact e0
      · rw [ite_eq_right fun h => w0 h.1]; rfl
    · rename_i p
      have p : ¬ 0 < v.val := by simpa using p
      simp only [WP.spec_ok]
      refine ⟨?_, by simp⟩
      rintro x hx
      cases hx
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [ite_eq_right w0, ite_eq_right fun h => p (by rw [yes h.1]; exact h.2)]; rfl
      · rw [ite_eq_right w0]; exact e0
      · rw [ite_eq_right fun h => w0 h.1]; rfl

/-- What `gone` notes of security `s` after the first `j` lots: whether each of its lots may go
entire and is left no whole share, and whether any of it is sold. -/
private def Emptied {n : ℕ} (o : Fin n → Offer) (unit : ℕ) (t : Fin n → ℕ) (j s : ℕ)
    (x : Bool × Bool) : Prop :=
  (x.1 = true ↔ ∀ b, b.val < j → (o b).security.val = s →
    (o b).entire = true ∧ (o b).left.val / unit ≤ t b) ∧
  (x.2 = true ↔ ∃ b, b.val < j ∧ (o b).security.val = s ∧ 0 < t b)

private theorem emptied_succ {n : ℕ} {o : Fin n → Offer} {unit : ℕ} {t : Fin n → ℕ} {j s : ℕ}
    {x y : Bool × Bool} (hj : j < n) (h : Emptied o unit t j s x)
    (h1 : y.1 = true ↔ x.1 = true ∧ ((o ⟨j, hj⟩).security.val = s →
      (o ⟨j, hj⟩).entire = true ∧ (o ⟨j, hj⟩).left.val / unit ≤ t ⟨j, hj⟩))
    (h2 : y.2 = true ↔ x.2 = true ∨ ((o ⟨j, hj⟩).security.val = s ∧ 0 < t ⟨j, hj⟩)) :
    Emptied o unit t (j + 1) s y := by
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · rw [h.1]
    simp only [upto hj]
    exact ⟨fun ⟨a, c⟩ b lb => lb.elim (a b) (by rintro rfl; exact c),
      fun a => ⟨fun b lb => a b (Or.inl lb), a _ (Or.inr rfl)⟩⟩
  · rw [h.2]
    simp only [upto hj]
    constructor
    · rintro (⟨b, lb, e⟩ | e)
      · exact ⟨b, Or.inl lb, e⟩
      · exact ⟨_, Or.inr rfl, e⟩
    · rintro ⟨b, lb | rfl, e⟩
      · exact Or.inl ⟨b, lb, e⟩
      · exact Or.inr e

private theorem gone_spec (offers : Slice Offer) (unit : U64) (taken : Slice U64)
    (pos : 0 < unit.val) (len : taken.val.length = offers.val.length) :
    gone offers unit taken ⦃ r =>
      (∀ v, r = some v → (∀ a, numberOf offers a < v.val.length) ∧ ∀ (s : ℕ) x,
        v.val[s]? = some x →
          Emptied (lotsOf offers) unit.val (takenOf taken.val) offers.val.length s x) ∧
      (r = none → ∃ a, Usize.max ≤ numberOf offers a) ⦄ := by
  let o := lotsOf offers
  let t : Fin offers.val.length → ℕ := takenOf taken.val
  unfold gone
  apply WP.spec_bind (securities_spec offers)
  rintro (_ | m) ⟨known, over⟩
  · simp only [WP.spec_ok]
    exact ⟨by simp, fun _ => over rfl⟩
  have known := known m rfl
  simp only
  apply WP.spec_bind (alloc.vec.from_elem_global_spec _ (true, false) m
    (by simp [core.clone.CloneTuple2.clone]))
  rintro start ⟨hs, -⟩
  apply WP.spec_bind (Pₘ := fun v : alloc.vec.Vec (Bool × Bool) => v.val.length = m.val ∧
    ∀ (s : ℕ) x, v.val[s]? = some x → Emptied o unit.val t offers.val.length s x)
  · unfold gone_loop
    apply down (n := offers.val.length) (fun j (v : alloc.vec.Vec (Bool × Bool)) =>
      v.val.length = m.val ∧ ∀ (s : ℕ) x, v.val[s]? = some x → Emptied o unit.val t j s x)
    · refine ⟨by simp [hs], fun s x h => ?_⟩
      rw [hs, List.getElem?_replicate] at h
      split at h
      · cases h; simp [Emptied]
      · simp at h
    rintro v j le ⟨size, so_far⟩
    simp only [gone_loop.body]
    split
    · rename_i lt
      have hj : j.val < offers.val.length := by simpa using lt
      have hi : (o ⟨j.val, hj⟩).security.val < v.val.length := by rw [size]; exact known _
      apply WP.spec_bind (lot_at hj)
      rintro lot rfl
      rw [alloc.vec.Vec.index_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec v _ hi)
      rintro ⟨x1, x2⟩ hx
      have prior := so_far _ (x1, x2) (by rw [List.getElem?_eq_getElem hi, hx])
      apply WP.spec_bind (Pₘ := fun b : Bool => b = true ↔ (o ⟨j.val, hj⟩).entire = true ∧
        (o ⟨j.val, hj⟩).left.val / unit.val ≤ t ⟨j.val, hj⟩)
      · split
        · rename_i e
          apply WP.spec_bind (U64.div_spec (o ⟨j.val, hj⟩).left (y := unit) (by omega))
          intro w hw
          apply WP.spec_bind (taken_at hj len)
          intro k hk
          replace hk : k.val = t ⟨j.val, hj⟩ := hk
          rw [WP.spec_ok, ← hw, decide_eq_true_iff]
          exact ⟨fun h => ⟨e, by rw [← hk]; exact h⟩, fun h => show w.val ≤ k.val by rw [hk]; exact h.2⟩
        · rename_i e
          rw [WP.spec_ok]
          exact ⟨by simp, fun h => absurd h.1 e⟩
      intro b0 h0
      apply WP.spec_bind (taken_at hj len)
      intro k hk
      replace hk : k.val = t ⟨j.val, hj⟩ := hk
      apply WP.spec_bind (Pₘ := fun b : Bool => b = true ↔ x2 = true ∨ 0 < t ⟨j.val, hj⟩)
      · rw [← hk]
        split <;> rename_i y <;> rw [WP.spec_ok]
        · exact ⟨fun _ => Or.inr (by simpa using y), fun _ => rfl⟩
        · exact ⟨Or.inl, fun h => h.elim id fun z => absurd (by simpa using z) y⟩
      intro b2 h2
      apply WP.spec_bind (Pₘ := fun b : Bool => b = true ↔ x1 = true ∧ b0 = true)
      · split <;> simp_all
      intro b1 h1
      rw [alloc.vec.Vec.index_mut_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec v _ hi)
      rintro ⟨was, back⟩ ⟨-, rfl⟩
      apply WP.spec_bind (next_ hj offers.property)
      intro j' hj'
      simp only [WP.spec_ok]
      refine ⟨hj, hj', by simp [size], noted so_far (emptied_succ hj prior ?_ ?_)
        fun s x ne h => emptied_succ hj h ?_ ?_⟩
      · simp only [h1, h0]; exact and_congr Iff.rfl ⟨fun h _ => h, fun h => h trivial⟩
      · simp only [h2]; exact or_congr Iff.rfl ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
      · exact ⟨fun h => ⟨h, fun e => absurd e.symm ne⟩, fun h => h.1⟩
      · exact ⟨Or.inl, fun h => h.elim id fun e => absurd e.1.symm ne⟩
    · rename_i ge
      have ge : offers.val.length ≤ j.val := by simpa using ge
      have e : j.val = offers.val.length := le_antisymm le ge
      simp only [WP.spec_ok]
      rw [e] at so_far
      exact ⟨size, so_far⟩
  rintro v ⟨size, all⟩
  simp only [WP.spec_ok]
  refine ⟨?_, by simp⟩
  rintro w e
  cases e
  exact ⟨fun a => by rw [size]; exact known a, all⟩

private theorem emptied_all {n : ℕ} {o : Fin n → Offer} {unit : ℕ} {t : Fin n → ℕ} {a : Fin n}
    {x : Bool × Bool} (h : Emptied o unit t n (o a).security.val x) :
    (x.1 = true ∧ x.2 = true) ↔ Gone o unit t a := by
  rw [h.1, h.2]
  exact ⟨fun ⟨p, b, _, s, q⟩ => ⟨fun b s => p b b.isLt (congrArg _ s), b, UScalar.eq_of_val_eq s, q⟩,
    fun ⟨p, b, s, q⟩ => ⟨fun b _ s => p b (UScalar.eq_of_val_eq s), b, b.isLt, congrArg _ s, q⟩⟩

/-- **The units sold are the pieces taken, and what they bring along.** They are
found whenever a share has units, every lot has its pieces, and the figures fit. -/
theorem units_sold_spec (offers : Slice Offer) (unit : U64) (taken : Slice U64) :
    units_sold offers unit taken ⦃ r =>
      (∀ s, r = some s → 0 < unit.val ∧ s.val.length = offers.val.length ∧
        ∀ a, takenOf s.val a = unitsOf (lotsOf offers) unit.val (takenOf taken.val) a) ∧
      (r = none → unit.val = 0 ∨ taken.val.length ≠ offers.val.length ∨
        ∃ a, U64.max < unitsOf (lotsOf offers) unit.val (takenOf taken.val) a ∨
          Usize.max ≤ numberOf offers a) ⦄ := by
  unfold units_sold
  split
  · rename_i z
    simp [z]
  rename_i nz
  have pos : 0 < unit.val := by
    rcases Nat.eq_zero_or_pos unit.val with z | p
    · exact absurd (UScalar.eq_of_val_eq (by simpa using z)) nz
    · exact p
  simp only
  split
  · rename_i ne
    simp only [WP.spec_ok]
    refine ⟨by simp, fun _ => Or.inr (Or.inl fun e => ?_)⟩
    simp [UScalar.neq_to_neq_val, e] at ne
  rename_i eq
  have len : taken.val.length = offers.val.length := by
    by_contra ne
    apply eq
    simp [ne]
  let u := unitsOf (lotsOf offers) unit.val (takenOf taken.val)
  apply WP.spec_bind (gone_spec offers unit taken pos len)
  rintro (_ | gone_) ⟨good, bad⟩
  · simp only [WP.spec_ok]
    exact ⟨by simp, fun _ => Or.inr (Or.inr ((bad rfl).imp fun _ => Or.inr))⟩
  obtain ⟨known, all⟩ := good gone_ rfl
  simp only
  unfold units_sold_loop
  apply down (n := offers.val.length) (fun i (s : alloc.vec.Vec U64) => s.val.length = i ∧
    ∀ (j : ℕ) (x : U64), s.val[j]? = some x → ∀ h : j < offers.val.length, x.val = u ⟨j, h⟩)
  · simp
  rintro s i le ⟨size, so_far⟩
  simp only [units_sold_loop.body]
  split
  · rename_i lt
    have hi : i.val < offers.val.length := by simpa using lt
    have pushed : ∀ (v : U64) (s1 : alloc.vec.Vec U64), v.val = u ⟨i.val, hi⟩ →
        s1.val = s.val ++ [v] → s1.val.length = i.val + 1 ∧ ∀ (j : ℕ) (x : U64),
          s1.val[j]? = some x → ∀ h : j < offers.val.length, x.val = u ⟨j, h⟩ := by
      intro v s1 hv hs
      refine ⟨by simp [hs, size], fun j x hx h => ?_⟩
      rw [hs] at hx
      rcases pushed_at size hx with hx | ⟨rfl, rfl⟩
      · exact so_far j x hx h
      · exact hv
    apply WP.spec_bind (lot_at hi)
    rintro lot rfl
    rw [alloc.vec.Vec.index_slice_index]
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec gone_ _ (known ⟨i.val, hi⟩))
    rintro ⟨x1, x2⟩ hx
    have mine := emptied_all (all _ (x1, x2) (by
      rw [List.getElem?_eq_getElem (known ⟨i.val, hi⟩), hx]))
    simp only at mine ⊢
    -- Its pieces, when its security does not go entire.
    have pieces_ : ¬ Gone (lotsOf offers) unit.val (takenOf taken.val) ⟨i.val, hi⟩ →
        (do
          let i2 ← Slice.index_usize taken i
          let o1 ← lift (U64.checked_mul i2 unit)
          match o1 with
          | none => ok (ControlFlow.done none)
          | some units => do
            let sold1 ← alloc.vec.Vec.push s units
            let i3 ← i + 1#usize
            ok (ControlFlow.cont (sold1, i3)) :
          Result (ControlFlow (alloc.vec.Vec U64 × Usize) (Option (alloc.vec.Vec U64)))) ⦃ r =>
        match r with
        | .cont x => i.val < offers.val.length ∧ x.2.val = i.val + 1 ∧
            x.1.val.length = i.val + 1 ∧ ∀ (j : ℕ) (y : U64), x.1.val[j]? = some y →
              ∀ h : j < offers.val.length, y.val = u ⟨j, h⟩
        | .done r => (∀ s, r = some s → 0 < unit.val ∧ s.val.length = offers.val.length ∧
              ∀ a, takenOf s.val a = u a) ∧
            (r = none → unit.val = 0 ∨ taken.val.length ≠ offers.val.length ∨
              ∃ a, U64.max < u a ∨ Usize.max ≤ numberOf offers a) ⦄ := by
      intro stays
      have ut : u ⟨i.val, hi⟩ = takenOf taken.val ⟨i.val, hi⟩ * unit.val := ite_eq_right stays
      apply WP.spec_bind (taken_at hi len)
      intro k kt
      simp only [lift, bind_ok]
      have spec := U64.checked_mul_bv_spec k unit
      cases e1 : k.checked_mul unit with
      | none =>
        rw [e1] at spec
        simp only [WP.spec_ok]
        refine ⟨by simp, fun _ => Or.inr (Or.inr ⟨⟨i.val, hi⟩, Or.inl ?_⟩)⟩
        rw [ut, ← kt]
        scalar_tac
      | some v =>
        rw [e1] at spec
        simp only
        apply WP.spec_bind (push_ size hi offers.property _)
        intro s1 hs1
        apply WP.spec_bind (next_ hi offers.property)
        intro i1 hi1
        simp only [WP.spec_ok]
        exact ⟨hi, hi1, pushed v s1 (by rw [ut, ← kt]; exact spec.2.1) hs1⟩
    change WP.spec (if x1 = true then (if x2 = true then _ else _) else _) _
    split
    · split
      · rename_i y1 y2
        apply WP.spec_bind (push_ size hi offers.property _)
        intro s1 hs1
        apply WP.spec_bind (next_ hi offers.property)
        intro i1 hi1
        simp only [WP.spec_ok]
        exact ⟨hi, hi1, pushed _ s1 (ite_eq_left (mine.mp ⟨y1, y2⟩)).symm hs1⟩
      · rename_i y1 y2
        exact WP.spec_mono (pieces_ fun g => y2 (mine.mpr g).2) fun r h => by cases r <;> exact h
    · rename_i y1
      exact WP.spec_mono (pieces_ fun g => y1 (mine.mpr g).1) fun r h => by cases r <;> exact h
  · rename_i ge
    have ge : offers.val.length ≤ i.val := by simpa using ge
    simp only [WP.spec_ok]
    refine ⟨?_, by simp⟩
    rintro v hv
    cases hv
    refine ⟨pos, by omega, fun a => ?_⟩
    have ha : a.val < s.val.length := by omega
    refine Eq.trans ?_ (so_far a.val _ (List.getElem?_eq_getElem ha) a.isLt)
    simp [takenOf, List.getElem?_eq_getElem ha]

/-- Lots a sleeve can be sold down through: each before the next in the walk, each of a security
whose number is not the last there is, and all that is left of them worth no more than 128 bits
hold. -/
structure Ready (offers : List Offer) : Prop where
  ordered : offers.Pairwise fun a b => Before a.rank b.rank
  numbered : ∀ a : Fin offers.length, offers[a].security.val < Usize.max
  fits : ∑ a : Fin offers.length, offers[a].price.val * offers[a].left.val ≤ U128.max

theorem FirstEnough.congr {n : ℕ} {x : Fin n → Item} {E F : (Fin n → ℕ) → Prop}
    {t : Fin n → ℕ} (h : FirstEnough x E t) (same : ∀ z, IsStart x z → (E z ↔ F z)) :
    FirstEnough x F t :=
  ⟨h.start, h.reached.imp_left (same t h.start).mp,
    fun z hz le ne f => h.least z hz le ne ((same z hz).mpr f)⟩

/-- A list of pieces, one for each lot, is walked as the pieces of the lots. -/
private theorem lined_up {n : ℕ} {l : List Item} {E : ℕ → Prop} {t : ℕ → ℕ} (hl : l.length = n)
    (h : FirstEnough (fun a : Fin l.length => l[a])
      (fun z => E (worth (fun a : Fin l.length => l[a]) z)) (fun a => t a.val)) :
    FirstEnough (fun a : Fin n => l[a.val]'(hl ▸ a.isLt))
      (fun z => E (worth (fun a : Fin n => l[a.val]'(hl ▸ a.isLt)) z)) (fun a => t a.val) := by
  subst hl
  exact h

private theorem part_le {n : ℕ} {o : Fin n → Offer} {unit : ℕ} (a : Fin n) :
    (o a).price.val * ((o a).left.val / unit * unit) + part o unit a =
      (o a).price.val * (o a).left.val := by
  rw [part, ← Nat.mul_add, Nat.div_add_mod']

/-- What a lot's whole shares and its security's parts are worth is part of what all
lots are worth. -/
private theorem carried_le {n : ℕ} {o : Fin n → Offer} {unit : ℕ} (a : Fin n) :
    (o a).price.val * ((o a).left.val / unit * unit) + along o unit a ≤
      ∑ b, (o b).price.val * (o b).left.val := by
  have each : ∀ b, (o b).price.val * (o b).left.val =
      (o b).price.val * ((o b).left.val / unit * unit) + part o unit b := fun b => (part_le b).symm
  rw [Finset.sum_congr rfl fun b _ => each b, Finset.sum_add_distrib]
  exact Nat.add_le_add
    (Finset.single_le_sum (f := fun b => (o b).price.val * ((o b).left.val / unit * unit))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    (Finset.sum_le_sum fun b _ => by split <;> omega)

/-- What a walk takes of each lot of a sleeve, as a list. -/
abbrev Pieces (offers : Slice Offer) (unit : ℕ) (items : List Item) : Prop :=
  ∃ size : items.length = offers.val.length, ∀ a : Fin offers.val.length,
    IsPiece (lotsOf offers) unit a (items[a.val]'(by have := a.isLt; omega))

/-- **The pieces of a sleeve**, found whenever what is left of its lots fits. -/
theorem sleeve_spec (offers : Slice Offer) (unit : U64) (pos : 0 < unit.val) :
    sleeve offers unit ⦃ r => (Ready offers.val → r ≠ none) ∧
      ∀ items, r = some items → Pieces offers unit.val items.val ⦄ := by
  let o := lotsOf offers
  unfold sleeve
  apply WP.spec_bind (parts_spec offers unit pos)
  rintro (_ | parts_) ⟨good, bad⟩
  · simp only [WP.spec_ok]
    refine ⟨fun ready => ?_, by simp⟩
    exfalso
    obtain ⟨a, big | big⟩ := bad rfl
    · have all : ∑ b, (o b).price.val * (o b).left.val ≤ U128.max := ready.fits
      have carried := carried_le (o := o) (unit := unit.val) a
      exact absurd big (not_lt.mpr ((Nat.le_add_left _ _).trans (carried.trans all)))
    · exact absurd big (not_le.mpr (ready.numbered a))
  obtain ⟨known, noted_⟩ := good parts_ rfl
  simp only
  unfold sleeve_loop
  apply down (n := offers.val.length) (fun i (items : alloc.vec.Vec Item) =>
    items.val.length = i ∧ ∀ (j : ℕ) x, items.val[j]? = some x →
      ∀ h : j < offers.val.length, IsPiece o unit.val ⟨j, h⟩ x)
  · simp
  rintro items i le ⟨size, so_far⟩
  simp only [sleeve_loop.body]
  split
  · rename_i lt
    have hi : i.val < offers.val.length := by simpa using lt
    apply WP.spec_bind (piece_spec offers unit _ i pos hi (by rw [deref_val]; exact known _)
      (by rw [deref_val]; exact noted_))
    rintro (_ | x) ⟨found, none_⟩
    · simp only [WP.spec_ok]
      refine ⟨fun ready => ?_, by simp⟩
      exfalso
      obtain ⟨has, big⟩ := none_ rfl
      have all : ∑ b, (o b).price.val * (o b).left.val ≤ U128.max := ready.fits
      have carried := carried_le (o := o) (unit := unit.val) ⟨i.val, hi⟩
      have one : unit.val ≤ (o ⟨i.val, hi⟩).left.val / unit.val * unit.val :=
        Nat.le_mul_of_pos_left _ (Nat.div_pos has pos)
      have := Nat.mul_le_mul_left (o ⟨i.val, hi⟩).price.val one
      have : (o ⟨i.val, hi⟩).price.val * unit.val ≤ U128.max := by omega
      exact absurd big (not_lt.mpr this)
    · simp only
      apply WP.spec_bind (push_ size hi offers.property _)
      intro items1 h1
      apply WP.spec_bind (next_ hi offers.property)
      intro i1 hi1
      simp only [WP.spec_ok]
      refine ⟨hi, hi1, by simp [h1, size], fun j y hy h => ?_⟩
      rw [h1] at hy
      rcases pushed_at size hy with hy | ⟨rfl, rfl⟩
      · exact so_far j y hy h
      · exact found _ rfl
  · rename_i ge
    have ge : offers.val.length ≤ i.val := by simpa using ge
    simp only [WP.spec_ok]
    refine ⟨by simp, ?_⟩
    rintro v e
    cases e
    exact ⟨by omega, fun a => so_far a.val _ (List.getElem?_eq_getElem (by omega)) a.isLt⟩

/-- **Selling down through the pieces of a sleeve** goes to the first point worth
`need`: `t` are the pieces taken. It answers whenever the lots are in the order of the
walk and what is left of them fits. -/
theorem sell_spec (offers : Slice Offer) (unit : U64) (items : Slice Item) (need : U128)
    (pos : 0 < unit.val) (hx : Pieces offers unit.val items.val) :
    sell offers unit items need ⦃ r => (Ready offers.val → r ≠ none) ∧
      ∀ s, r = some s → s.val.length = offers.val.length ∧
        (∀ a b : Fin offers.val.length, a < b →
          Before (lotsOf offers a).rank (lotsOf offers b).rank) ∧
        ∃ t, FirstEnough (fun a : Fin offers.val.length =>
            items.val[a.val]'(by have := a.isLt; have := hx.choose; omega))
          (fun z => need.val ≤ dollars (lotsOf offers) (unitsOf (lotsOf offers) unit.val z)) t ∧
          takenOf s.val = unitsOf (lotsOf offers) unit.val t ⦄ := by
  let o := lotsOf offers
  obtain ⟨full, pieces_⟩ := hx
  let x : Fin offers.val.length → Item := fun a =>
    items.val[a.val]'(by have := a.isLt; omega)
  have hx : ∀ a, IsPiece o unit.val a (x a) := pieces_
  have total : Ready offers.val → ∑ b, (o b).price.val * (o b).left.val ≤ U128.max :=
    fun h => h.fits
  unfold sell
  apply WP.spec_bind (walk_spec items need)
  rintro (_ | taken) ⟨answers, right⟩
  · simp only [WP.spec_ok]
    refine ⟨fun ready => absurd rfl (answers ⟨?_, ?_⟩), by simp⟩
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb lt
      replace ha : a < items.val.length := ha
      replace hb : b < items.val.length := hb
      have ra := (hx ⟨a, by omega⟩).rank
      have rb := (hx ⟨b, by omega⟩).rank
      have := List.pairwise_iff_getElem.mp ready.ordered a b (by omega) (by omega) lt
      show Before (x ⟨a, by omega⟩).rank (x ⟨b, by omega⟩).rank
      rw [ra, rb]
      exact this
    · intro y hy
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
      replace hm : m < items.val.length := hm
      let a : Fin offers.val.length := ⟨m, by omega⟩
      have p := hx a
      show Small (x a)
      have all := total ready
      have carried := carried_le (o := o) (unit := unit.val) a
      constructor
      · intro z
        rw [p.last]
        rw [p.count] at z
        split at z
        · rename_i w
          have := Nat.div_pos w pos
          omega
        · rename_i w
          rw [ite_eq_right fun h => w h.1]
      · unfold pieces
        rw [ite_eq_left rfl, p.each, p.last, p.count]
        by_cases w : unit.val ≤ (o a).left.val
        · simp only [w, ite_true, true_and]
          have e : (o a).left.val / unit.val * ((o a).price.val * unit.val) =
              (o a).price.val * ((o a).left.val / unit.val * unit.val) := by ring
          rw [e]
          split <;> omega
        · simp only [w, ite_false, false_and]
          split <;> split <;> omega
  · obtain ⟨ordered, len, first, -⟩ := right taken rfl
    have up : ∀ a b : Fin offers.val.length, a < b → Before (o a).rank (o b).rank := by
      intro a b lt
      rw [← (hx a).rank, ← (hx b).rank]
      exact List.pairwise_iff_getElem.mp ordered _ _ _ _ lt
    have first' := lined_up (E := fun w => need.val ≤ w)
      (t := fun m => (taken.val[m]?.getD 0#u64).val) full first
    let t : Fin offers.val.length → ℕ := takenOf taken.val
    have first_ : FirstEnough x (fun z => need.val ≤ dollars o (unitsOf o unit.val z)) t :=
      FirstEnough.congr first' fun z hz => by rw [worth_units pos up hx hz]
    simp only
    apply WP.spec_mono (units_sold_spec offers unit (alloc.vec.Vec.deref taken))
    rintro r ⟨some_, none_⟩
    rw [deref_val] at some_ none_
    constructor
    · rintro ready rfl
      rcases none_ rfl with z | ne | ⟨a, big | big⟩
      · omega
      · exact ne (len.trans full)
      · have := (sells_means pos up (enough := fun s => need.val ≤ dollars o s)
          ⟨x, t, hx, first_, rfl⟩).1 a
        have : unitsOf o unit.val t a ≤ U64.max := this.trans (by scalar_tac)
        exact absurd big (not_lt.mpr this)
      · exact absurd big (not_le.mpr (ready.numbered a))
    · rintro s hs
      obtain ⟨-, size', units⟩ := some_ s hs
      exact ⟨size', up, t, first_, funext units⟩

/-- **The band sells a sleeve down to the first point that is enough, and there is no
other** (S9 to S11). The function never fails. It answers whenever the lots are in the
order of the walk and what is left of them fits. -/
theorem sell_down_spec (offers : Slice Offer) (unit : U64) (need : U128) :
    sell_down offers unit need ⦃ r =>
      (0 < unit.val → Ready offers.val → r ≠ none) ∧
      ∀ s, r = some s → s.val.length = offers.val.length ∧
        SellsDown (lotsOf offers) unit.val need.val (takenOf s.val) ∧
        ∀ s', SellsDown (lotsOf offers) unit.val need.val s' → s' = takenOf s.val ⦄ := by
  unfold sell_down
  split
  · rename_i z
    simp [z]
  rename_i nz
  have pos : 0 < unit.val := by
    rcases Nat.eq_zero_or_pos unit.val with z | p
    · exact absurd (UScalar.eq_of_val_eq (by simpa using z)) nz
    · exact p
  apply WP.spec_bind (sleeve_spec offers unit pos)
  rintro (_ | items) ⟨answers, found⟩
  · simp only [WP.spec_ok]
    exact ⟨fun _ ready => absurd rfl (answers ready), by simp⟩
  have hx := found items rfl
  rw [← deref_val] at hx
  apply WP.spec_mono (sell_spec offers unit _ need pos hx)
  rintro r ⟨answers, right⟩
  refine ⟨fun _ => answers, fun s hs => ?_⟩
  obtain ⟨size, up, t, first, e⟩ := right s hs
  have right_ : SellsDown (lotsOf offers) unit.val need.val (takenOf s.val) :=
    ⟨_, t, hx.choose_spec, first, e⟩
  exact ⟨size, right_, fun s' h' => sells_unique up h' right_⟩

/-- **The shift is the band's** (S5), for bounds in order. It never fails. -/
theorem shift_spec (band : Array U32 4#usize) (household stock : U64) (order : InOrder band) :
    shift band household stock ⦃ r => Shift band household.val stock.val r.1.val r.2.val ⦄ := by
  obtain ⟨o1, o2, o3, o4⟩ := order
  have p1 := Nat.mul_le_mul_right household.val o1
  have p2 := Nat.mul_le_mul_right household.val o2
  have p3 := Nat.mul_le_mul_right household.val o3
  have m : books.basket.MILLION.val = 1000000 := by simp [books.basket.MILLION]
  have in_ : bound band 3 * household.val ≤ 1000000 * household.val :=
    Nat.mul_le_mul_right _ o4
  -- The distance over a bound, and under one.
  have over : ∀ u : U32, u.val ≤ 1000000 → books.basket.outside household stock 0#u32 u ⦃ d =>
      (0 < d.val ↔ u.val * household.val < 1000000 * stock.val) ∧
      (u.val * household.val < 1000000 * stock.val →
        IsLeast {n | n ≤ stock.val ∧ 1000000 * (stock.val - n) ≤ u.val * household.val}
          d.val) ⦄ := by
    intro u hu
    refine WP.spec_mono (outside_spec household stock 0#u32 u (by simp) hu) ?_
    rintro d ⟨z, -, up⟩
    simp only [UScalar.ofNatCore_val_eq, zero_mul, zero_le, true_and] at z
    refine ⟨by omega, fun h => ?_⟩
    obtain ⟨u1, u2, u3⟩ := up h
    refine ⟨⟨u1, u2⟩, fun n hn => ?_⟩
    obtain ⟨n1, n2⟩ := hn
    omega
  have under : ∀ l : U32, l.val ≤ 1000000 → l.val * household.val ≤ 1000000 * household.val →
      books.basket.outside household stock l books.basket.MILLION ⦃ d =>
      (1000000 * stock.val ≤ 1000000 * household.val →
        (0 < d.val ↔ 1000000 * stock.val < l.val * household.val)) ∧
      (1000000 * stock.val < l.val * household.val →
        IsLeast {n | l.val * household.val ≤ 1000000 * (stock.val + n)} d.val) ⦄ := by
    intro l hl _
    refine WP.spec_mono (outside_spec household stock l _ (by omega) (by omega)) ?_
    rintro d ⟨z, low, -⟩
    rw [m] at z
    refine ⟨fun _ => by omega, fun h => ?_⟩
    obtain ⟨l1, l2⟩ := low h
    refine ⟨l1, fun n hn => ?_⟩
    replace hn : l.val * household.val ≤ 1000000 * (stock.val + n) := hn
    omega
  unfold shift
  apply WP.spec_bind (Array.index_usize_spec band 3#usize (by simp))
  rintro u3 h3
  replace h3 : u3.val = bound band 3 := by rw [h3]; rfl
  apply WP.spec_bind (over u3 (by omega))
  rintro d ⟨z, -⟩
  rw [h3] at z
  split
  · rename_i pos
    have above := z.mp (by simpa using pos)
    apply WP.spec_bind (Array.index_usize_spec band 2#usize (by simp))
    rintro u2 h2
    replace h2 : u2.val = bound band 2 := by rw [h2]; rfl
    apply WP.spec_bind (over u2 (by omega))
    rintro s ⟨-, least⟩
    rw [h2] at least
    simp only [WP.spec_ok]
    exact ⟨fun _ => least (by omega), fun h => by omega, fun h => absurd above h, fun _ => by simp⟩
  · rename_i none_
    have within : ¬ bound band 3 * household.val < 1000000 * stock.val :=
      fun h => none_ (by simpa using z.mpr h)
    apply WP.spec_bind (Array.index_usize_spec band 0#usize (by simp))
    rintro u0 h0
    replace h0 : u0.val = bound band 0 := by rw [h0]; rfl
    apply WP.spec_bind (under u0 (by omega) (by rw [h0]; omega))
    rintro e ⟨z0, -⟩
    rw [h0] at z0
    replace z0 := z0 (by omega)
    split
    · rename_i pos
      have below := z0.mp (by simpa using pos)
      apply WP.spec_bind (Array.index_usize_spec band 1#usize (by simp))
      rintro u1 h1
      replace h1 : u1.val = bound band 1 := by rw [h1]; rfl
      apply WP.spec_bind (under u1 (by omega) (by rw [h1]; omega))
      rintro b ⟨-, least⟩
      rw [h1] at least
      simp only [WP.spec_ok]
      exact ⟨fun h => absurd h within, fun _ => least (by omega), fun _ => by simp,
        fun h => absurd below h⟩
    · rename_i none0
      have inside : ¬ 1000000 * stock.val < bound band 0 * household.val :=
        fun h => none0 (by simpa using z0.mpr h)
      simp only [WP.spec_ok]
      exact ⟨fun h => absurd h within, fun h => absurd h inside, fun _ => by simp,
        fun _ => by simp⟩

/-- **What is asked of the taxable account** (S5), whenever the sheltered accounts moved
no more than the shift. -/
theorem asked_spec (sell buy moved spare : U64) (buys : Bool) :
    asked (sell, buy) moved spare buys ⦃ r =>
      (∀ a, r = some a → Asks sell.val buy.val moved.val spare.val (buys = true) a.stock.val
        a.cash.val a.bonds.val) ∧
      (r = none → (if 0 < sell.val then sell.val else buy.val) < moved.val) ⦄ := by
  unfold asked
  simp only [lift, bind_ok]
  show (if sell > 0#u64 then _ else _ : Result (Option Asked)) ⦃ _ ⦄
  by_cases pos : sell > 0#u64
  · rw [ite_eq_left pos]
    replace pos : 0 < sell.val := by simpa using pos
    have spec := U64.checked_sub_bv_spec sell moved
    cases e : sell.checked_sub moved with
    | none =>
      rw [e] at spec
      simp only [WP.spec_ok]
      exact ⟨by simp, fun _ => by rw [ite_eq_left pos]; scalar_tac⟩
    | some rest =>
      rw [e] at spec
      simp only [WP.spec_ok]
      refine ⟨?_, by simp⟩
      rintro a ha
      cases ha
      exact ⟨by rw [ite_eq_left pos]; scalar_tac, fun _ => by simp, fun h => absurd pos h,
        fun h => absurd pos h⟩
  · rw [ite_eq_right pos]
    have zero : ¬ 0 < sell.val := by simpa using pos
    have spec := U64.checked_sub_bv_spec buy moved
    cases e : buy.checked_sub moved with
    | none =>
      rw [e] at spec
      simp only [WP.spec_ok]
      exact ⟨by simp, fun _ => by rw [ite_eq_right zero]; scalar_tac⟩
    | some rest =>
      rw [e] at spec
      have hr : rest.val + moved.val = buy.val := by scalar_tac
      simp only
      split
      · rename_i b
        have least : (if spare < rest then ok spare else ok rest : Result U64) ⦃ c =>
            c.val = min spare.val rest.val ⦄ := by
          split
          · rename_i l
            have : spare.val < rest.val := l
            simp only [WP.spec_ok]; omega
          · rename_i l
            have : ¬ spare.val < rest.val := l
            simp only [WP.spec_ok]; omega
        apply WP.spec_bind least
        intro c hc
        apply WP.spec_bind (U64.sub_spec (x := rest) (y := c) (by omega))
        intro d hd
        simp only [WP.spec_ok]
        refine ⟨?_, by simp⟩
        rintro a ha
        cases ha
        exact ⟨by simp [zero]; omega, fun h => absurd b (h.resolve_left zero),
          fun _ _ => by show c.val + d.val + _ = _; omega, fun _ _ => by show c.val = _; omega⟩
      · rename_i b
        simp only [WP.spec_ok]
        refine ⟨?_, by simp⟩
        rintro a ha
        cases ha
        exact ⟨by simp [zero]; omega, fun _ => by simp, fun _ y => absurd y b,
          fun _ y => absurd y b⟩

end Merrillfront.OneBasket
