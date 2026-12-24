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

/-- What `g` adds up to over the lots from the `j`-th on. -/
private def from_ {n : ℕ} (g : Fin n → ℕ) (j : ℕ) : ℕ := ∑ a, if j ≤ a.val then g a else 0

private theorem from_succ {n : ℕ} (g : Fin n → ℕ) {j : ℕ} (h : j < n) :
    from_ g j = from_ g (j + 1) + g ⟨j, h⟩ := by
  have each : ∀ a : Fin n, (if j ≤ a.val then g a else 0) =
      (if j + 1 ≤ a.val then g a else 0) + if a = ⟨j, h⟩ then g a else 0 := by
    intro a
    rcases lt_trichotomy a.val j with lt | e | gt
    · have : a ≠ ⟨j, h⟩ := fun e => by simp [e] at lt
      simp [this, show ¬ j ≤ a.val by omega, show ¬ j + 1 ≤ a.val by omega]
    · have : a = ⟨j, h⟩ := Fin.ext e
      simp [this]
    · have : a ≠ ⟨j, h⟩ := fun e => by simp [e] at gt
      simp [this, show j ≤ a.val by omega, show j + 1 ≤ a.val by omega]
  unfold from_
  rw [Finset.sum_congr rfl fun a _ => each a, Finset.sum_add_distrib]
  simp

private theorem from_le {n : ℕ} (g : Fin n → ℕ) (j : ℕ) : from_ g j ≤ ∑ a, g a :=
  Finset.sum_le_sum fun a _ => by split <;> omega

/-- The lots of a slice, by place. -/
abbrev lotsOf (offers : Slice Offer) (a : Fin offers.val.length) : Offer := offers.val[a]

private theorem at_ {offers : Slice Offer} {j : Usize} (h : j.val < offers.val.length) :
    Slice.index_usize offers j ⦃ x => x = lotsOf offers ⟨j.val, h⟩ ⦄ :=
  WP.spec_mono (Slice.index_usize_spec offers j h) fun _ e => e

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

open Classical in
/-- The scan of a lot's security, from its end: what its parts of a share are worth
when they go with the lot. It fails only when that does not fit. -/
private theorem parts_spec (offers : Slice Offer) (unit : U64) (i : Usize) (pos : 0 < unit.val)
    (hi : i.val < offers.val.length) :
    parts offers unit i ⦃ r =>
      (∀ w, r = some w → w.val = if Closes (lotsOf offers) unit.val ⟨i.val, hi⟩ then
        along (lotsOf offers) unit.val ⟨i.val, hi⟩ else 0) ∧
      (r = none → U128.max < along (lotsOf offers) unit.val ⟨i.val, hi⟩) ⦄ := by
  let o := lotsOf offers
  let me : Fin offers.val.length := ⟨i.val, hi⟩
  let g : Fin offers.val.length → ℕ := fun b => if Same o b me then part o unit.val b else 0
  have whole_ : along o unit.val me = ∑ b, g b := rfl
  unfold parts
  apply WP.spec_bind (at_ hi)
  rintro lot rfl
  unfold parts_loop
  apply loop.spec_decr_nat (measure := fun (x : U128 × Usize) => x.2.val)
    (inv := fun (x : U128 × Usize) => x.2.val ≤ offers.val.length ∧
      (∀ b : Fin offers.val.length, x.2.val ≤ b.val → Same o b me →
        (o b).entire = true ∧ late o unit.val b ≤ late o unit.val me) ∧
      x.1.val = from_ g x.2.val)
  · rintro ⟨w, j⟩ ⟨le, hh, hw⟩
    replace le : j.val ≤ offers.val.length := le
    replace hh : ∀ b : Fin offers.val.length, j.val ≤ b.val → Same o b me →
        (o b).entire = true ∧ late o unit.val b ≤ late o unit.val me := hh
    replace hw : w.val = from_ g j.val := hw
    simp only [parts_loop.body]
    split
    · rename_i lt
      have lt : 0 < j.val := by simpa using lt
      apply WP.spec_bind (Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
      rintro j1 ⟨hj1, -⟩
      replace hj1 : j.val = j1.val + 1 := by scalar_tac
      have hj : j1.val < offers.val.length := by omega
      let c : Fin offers.val.length := ⟨j1.val, hj⟩
      have next : from_ g j1.val = from_ g (j1.val + 1) + g c := from_succ g hj
      -- One more lot: what holds of all from it on is what holds past it and of it.
      have grow : ∀ P : Fin offers.val.length → Prop, P c →
          (∀ b : Fin offers.val.length, j.val ≤ b.val → P b) →
          ∀ b : Fin offers.val.length, j1.val ≤ b.val → P b := by
        intro P pc h b lb
        rcases Nat.eq_or_lt_of_le lb with e | l
        · rwa [show b = c from Fin.ext e.symm]
        · exact h b (by omega)
      apply WP.spec_bind (at_ hj)
      rintro other rfl
      split
      · rename_i same
        have sm : Same o c me := same
        have gj : g c = part o unit.val c := ite_eq_left sm
        -- The parts go with another lot, or with none.
        have elsewhere : ∀ no : ¬ Closes o unit.val me,
            (ok (ControlFlow.done (some 0#u128)) :
              Result (ControlFlow (U128 × Usize) (Option U128))) ⦃ r => match r with
              | ControlFlow.done y => (∀ w, y = some w → w.val =
                  if Closes o unit.val me then along o unit.val me else 0) ∧
                  (y = none → U128.max < along o unit.val me)
              | ControlFlow.cont _ => False ⦄ := by
          intro no
          simp only [WP.spec_ok]
          refine ⟨?_, by simp⟩
          rintro w h
          cases h
          rw [ite_eq_right no]
          rfl
        apply WP.spec_bind (goes_with_spec hi hj)
        intro r hr
        split
        · rename_i y
          refine WP.spec_mono (elsewhere fun cl => ?_) ?_
          · exact absurd (cl c sm).2 (not_le.mpr (hr.mp y))
          · rintro (_ | _) h
            · exact h.elim
            · exact h
        rename_i y
        have low : late o unit.val c ≤ late o unit.val me := not_lt.mp fun h => y (hr.mpr h)
        split
        swap
        · rename_i e
          refine WP.spec_mono (elsewhere fun cl => ?_) ?_
          · exact absurd (cl c sm).1 e
          · rintro (_ | _) h
            · exact h.elim
            · exact h
        rename_i e
        apply WP.spec_bind (U64.rem_spec (lotsOf offers ⟨j1.val, hj⟩).left (y := unit) (by omega))
        intro p hp
        simp only [lift, bind_ok]
        have fit := (from_le g j1.val).trans_eq whole_.symm
        cases e1 : (lotsOf offers ⟨j1.val, hj⟩).price.checked_mul (UScalar.cast .U128 p) with
        | none =>
          have big := mul128_none e1
          simp only [WP.spec_ok]
          refine ⟨by simp, fun _ => lt_of_lt_of_le big (le_trans ?_ fit)⟩
          rw [next, gj, part, ← hp]
          simp [o, c]
        | some more =>
          have hm : more.val = part o unit.val c := by
            rw [times128 e1, part, ← hp]; simp [o, c]
          simp only
          cases e2 : w.checked_add more with
          | none =>
            have big := add128_none e2
            simp only [WP.spec_ok]
            refine ⟨by simp, fun _ => lt_of_lt_of_le big (le_trans ?_ fit)⟩
            rw [next, gj, hw, hm, hj1]
          | some sum =>
            have hs := plus128 e2
            simp only [WP.spec_ok]
            refine ⟨⟨by omega, grow _ (fun _ => ⟨e, low⟩) hh, ?_⟩, by omega⟩
            rw [next, gj, hs, hw, hm, hj1]
      · rename_i other_
        have gj : g c = 0 := ite_eq_right other_
        simp only [WP.spec_ok]
        refine ⟨⟨by omega, grow _ (fun s => absurd s other_) hh, ?_⟩, by omega⟩
        rw [next, gj, hw, Nat.add_zero, hj1]
    · rename_i ge
      have done_ : j.val = 0 := by
        have : ¬ 0 < j.val := by simpa using ge
        omega
      simp only [WP.spec_ok]
      refine ⟨?_, by simp⟩
      rintro v e
      cases e
      have cl : Closes o unit.val me := fun b sb => hh b (by omega) sb
      rw [ite_eq_left cl, hw, done_, whole_]
      simp [from_]
  · exact ⟨le_rfl, fun b h => absurd b.isLt (not_lt.mpr h), by
      have : ∀ a : Fin offers.val.length, ¬ offers.val.length ≤ a.val := fun a => by omega
      simp [from_, this]⟩

/-- **A piece is what a walk takes of the lot.** It is found whenever what the lot
and its security's parts are worth fits. -/
private theorem piece_spec (offers : Slice Offer) (unit : U64) (i : Usize) (pos : 0 < unit.val)
    (hi : i.val < offers.val.length) :
    piece offers unit i ⦃ r =>
      (∀ x, r = some x → IsPiece (lotsOf offers) unit.val ⟨i.val, hi⟩ x) ∧
      (r = none → U128.max < along (lotsOf offers) unit.val ⟨i.val, hi⟩ ∨
        (unit.val ≤ (lotsOf offers ⟨i.val, hi⟩).left.val ∧
          U128.max < (lotsOf offers ⟨i.val, hi⟩).price.val * unit.val)) ⦄ := by
  classical
  let o := lotsOf offers
  let me : Fin offers.val.length := ⟨i.val, hi⟩
  unfold piece
  apply WP.spec_bind (at_ hi)
  rintro lot rfl
  apply WP.spec_bind (U64.div_spec (lotsOf offers ⟨i.val, hi⟩).left (y := unit) (by omega))
  intro count hc
  apply WP.spec_bind (parts_spec offers unit i pos hi)
  rintro (_ | v) ⟨some_, none_⟩
  · simp only [WP.spec_ok]
    exact ⟨by simp, fun _ => Or.inl (none_ rfl)⟩
  have e0 : v.val = if Closes o unit.val me then along o unit.val me else 0 := some_ v rfl
  have yes : Closes o unit.val me → v.val = along o unit.val me := fun c => by
    rw [e0, ite_eq_left c]
  have no : ¬ Closes o unit.val me → v.val = 0 := fun c => by rw [e0, ite_eq_right c]
  have whole : 0 < count.val ↔ unit.val ≤ (o me).left.val := by
    rw [hc]; exact Nat.div_pos_iff.trans ⟨fun h => h.2, fun h => ⟨pos, h⟩⟩
  simp only
  split
  · rename_i some1
    have w1 : unit.val ≤ (o me).left.val := whole.mp (by simpa using some1)
    simp only [lift, bind_ok]
    cases e1 : (lotsOf offers ⟨i.val, hi⟩).price.checked_mul (UScalar.cast .U128 unit) with
    | none =>
      have big := mul128_none e1
      simp only [WP.spec_ok]
      exact ⟨by simp, fun _ => Or.inr ⟨w1, by simpa using big⟩⟩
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

/-- The pieces a list takes of each lot. -/
abbrev takenOf {n : ℕ} (l : List U64) (a : Fin n) : ℕ := (l[a.val]?.getD 0#u64).val

private theorem leaves_spec (offers : Slice Offer) (unit : U64) (taken : Slice U64) (i : Usize)
    (pos : 0 < unit.val) (hi : i.val < offers.val.length)
    (len : taken.val.length = offers.val.length) :
    leaves offers unit taken i ⦃ r =>
      (r = true ↔ Gone (lotsOf offers) unit.val (takenOf taken.val) ⟨i.val, hi⟩) ⦄ := by
  let o := lotsOf offers
  let t : Fin offers.val.length → ℕ := takenOf taken.val
  let me : Fin offers.val.length := ⟨i.val, hi⟩
  -- The pieces taken of a lot, and the whole shares it holds.
  have pieces_ : ∀ (j : Usize) (hj : j.val < offers.val.length),
      Slice.index_usize taken j ⦃ k => k.val = t ⟨j.val, hj⟩ ⦄ := by
    intro j hj
    have ht : j.val < taken.val.length := by omega
    refine WP.spec_mono (Slice.index_usize_spec taken j ht) fun k hk => ?_
    rw [hk]
    simp [t, takenOf, List.getElem?_eq_getElem ht]
  have shares_ : ∀ (j : Usize) (hj : j.val < offers.val.length),
      ((lotsOf offers ⟨j.val, hj⟩).left / unit : Result U64) ⦃ w =>
        w.val = (o ⟨j.val, hj⟩).left.val / unit.val ⦄ := fun j hj =>
    WP.spec_mono (U64.div_spec (lotsOf offers ⟨j.val, hj⟩).left (y := unit) (by omega))
      fun _ h => h
  unfold leaves
  apply WP.spec_bind (pieces_ i hi)
  intro k hk
  apply WP.spec_bind (at_ hi)
  rintro lot rfl
  apply WP.spec_bind (shares_ i hi)
  intro w hw
  split
  · rename_i l
    have l : k.val < w.val := l
    simp only [WP.spec_ok]
    exact ⟨by simp, fun g => absurd (hw ▸ hk ▸ (g.1 me rfl).2) (not_le.mpr l)⟩
  unfold leaves_loop
  apply loop.spec_decr_nat (measure := fun (x : Bool × Usize) => offers.val.length - x.2.val)
    (inv := fun (x : Bool × Usize) => x.2.val ≤ offers.val.length ∧
      (∀ b : Fin offers.val.length, b.val < x.2.val → Same o b me →
        (o b).entire = true ∧ (o b).left.val / unit.val ≤ t b) ∧
      (x.1 = true ↔ ∃ b : Fin offers.val.length, b.val < x.2.val ∧ Same o b me ∧ 0 < t b))
  · rintro ⟨some_, j⟩ ⟨le, ha, hs⟩
    replace le : j.val ≤ offers.val.length := le
    replace ha : ∀ b : Fin offers.val.length, b.val < j.val → Same o b me →
        (o b).entire = true ∧ (o b).left.val / unit.val ≤ t b := ha
    replace hs : some_ = true ↔
        ∃ b : Fin offers.val.length, b.val < j.val ∧ Same o b me ∧ 0 < t b := hs
    simp only [leaves_loop.body]
    split
    · rename_i lt
      have hj : j.val < offers.val.length := by simpa using lt
      let c : Fin offers.val.length := ⟨j.val, hj⟩
      have below : ∀ b : Fin offers.val.length, b.val < j.val + 1 ↔ b.val < j.val ∨ b = c := by
        intro b
        rw [Nat.lt_succ_iff_lt_or_eq]
        exact or_congr Iff.rfl ⟨fun e => Fin.ext e, fun e => by rw [e]⟩
      -- One more lot, of which some is taken or not.
      have more : ∀ (some1 : Bool), (Same o c me →
            (o c).entire = true ∧ (o c).left.val / unit.val ≤ t c) →
          (some1 = true ↔ some_ = true ∨ (Same o c me ∧ 0 < t c)) → ∀ j1 : Usize,
          j1.val = j.val + 1 → j1.val ≤ offers.val.length ∧
          (∀ b : Fin offers.val.length, b.val < j1.val → Same o b me →
            (o b).entire = true ∧ (o b).left.val / unit.val ≤ t b) ∧
          (some1 = true ↔
            ∃ b : Fin offers.val.length, b.val < j1.val ∧ Same o b me ∧ 0 < t b) := by
        intro some1 hc h1 j1 hj1
        refine ⟨by omega, fun b lb => ?_, ?_⟩
        · rcases (below b).mp (hj1 ▸ lb) with l | rfl
          · exact ha b l
          · exact hc
        · rw [h1, hs, hj1]
          constructor
          · rintro (⟨b, lb, h⟩ | h)
            · exact ⟨b, by omega, h⟩
            · exact ⟨c, by simp [c], h⟩
          · rintro ⟨b, lb, h⟩
            rcases (below b).mp lb with l | rfl
            · exact Or.inl ⟨b, l, h⟩
            · exact Or.inr h
      apply WP.spec_bind (at_ hj)
      rintro other rfl
      split
      · rename_i sm
        replace sm : Same o c me := sm
        split
        · rename_i e
          replace e : (o c).entire = true := e
          apply WP.spec_bind (pieces_ j hj)
          intro k hk
          replace hk : k.val = t c := hk
          apply WP.spec_bind (shares_ j hj)
          intro w hw
          replace hw : w.val = (o c).left.val / unit.val := hw
          split
          · rename_i l
            have : k.val < w.val := l
            simp only [WP.spec_ok]
            exact ⟨by simp, fun g => absurd (hw ▸ hk ▸ (g.1 c sm).2) (not_le.mpr this)⟩
          · rename_i l
            have l : ¬ k.val < w.val := l
            have any : (if k > 0#u64 then ok true else ok some_ : Result Bool) ⦃ r =>
                (r = true ↔ some_ = true ∨ (Same o c me ∧ 0 < t c)) ⦄ := by
              split
              · rename_i l
                have : 0 < k.val := by simpa using l
                simp only [WP.spec_ok]
                exact ⟨fun _ => Or.inr ⟨sm, by omega⟩, fun _ => trivial⟩
              · rename_i l
                have : ¬ 0 < k.val := by simpa using l
                simp only [WP.spec_ok]
                exact ⟨Or.inl, fun h => h.elim id fun p => by omega⟩
            apply WP.spec_bind any
            intro some1 h1
            apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
            intro j1 hj1
            replace hj1 : j1.val = j.val + 1 := by simpa using hj1
            simp only [WP.spec_ok]
            exact ⟨more some1 (fun _ => ⟨e, by omega⟩) h1 j1 hj1, by omega⟩
        · rename_i e
          simp only [WP.spec_ok]
          exact ⟨by simp, fun g => absurd (g.1 c sm).1 e⟩
      · rename_i sm
        apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
        intro j1 hj1
        replace hj1 : j1.val = j.val + 1 := by simpa using hj1
        simp only [WP.spec_ok]
        exact ⟨more some_ (fun s => absurd s sm)
          ⟨Or.inl, fun h => h.elim id fun p => absurd p.1 sm⟩ j1 hj1, by omega⟩
    · rename_i ge
      have done_ : j.val = offers.val.length := by
        have : ¬ j.val < offers.val.length := by simpa using ge
        omega
      simp only [WP.spec_ok]
      exact hs.trans ⟨fun ⟨b, _, h⟩ => ⟨fun b => ha b (by omega), b, h⟩,
        fun ⟨_, b, h⟩ => ⟨b, by omega, h⟩⟩
  · exact ⟨by simp, by simp, by simp⟩

/-- No second look at a lot of a security known to go entire. -/
private theorem goes_spec (offers : Slice Offer) (unit : U64) (taken : Slice U64) (i : Usize)
    (gone : Option Usize) (pos : 0 < unit.val) (hi : i.val < offers.val.length)
    (len : taken.val.length = offers.val.length)
    (known : ∀ a, gone = some (lotsOf offers a).security →
      Gone (lotsOf offers) unit.val (takenOf taken.val) a) :
    goes offers unit taken i gone ⦃ r =>
      (r = true ↔ Gone (lotsOf offers) unit.val (takenOf taken.val) ⟨i.val, hi⟩) ⦄ := by
  unfold goes
  cases gone with
  | none => exact leaves_spec offers unit taken i pos hi len
  | some security =>
    simp only
    apply WP.spec_bind (at_ hi)
    rintro lot rfl
    split
    · rename_i same
      simp only [WP.spec_ok, true_iff]
      exact known _ (congrArg some same)
    · exact leaves_spec offers unit taken i pos hi len

/-- **The units sold are the pieces taken, and what they bring along.** They are
found whenever a share has units, every lot has its pieces, and the units fit. -/
theorem units_sold_spec (offers : Slice Offer) (unit : U64) (taken : Slice U64) :
    units_sold offers unit taken ⦃ r =>
      (∀ s, r = some s → 0 < unit.val ∧ s.val.length = offers.val.length ∧
        ∀ a, takenOf s.val a = unitsOf (lotsOf offers) unit.val (takenOf taken.val) a) ∧
      (r = none → unit.val = 0 ∨ taken.val.length ≠ offers.val.length ∨
        ∃ a, U64.max < unitsOf (lotsOf offers) unit.val (takenOf taken.val) a) ⦄ := by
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
  unfold units_sold_loop
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec U64 × Option Usize × Usize) =>
      offers.val.length - x.2.2.val)
    (inv := fun (x : alloc.vec.Vec U64 × Option Usize × Usize) =>
      (x.2.2.val ≤ offers.val.length ∧ x.1.val.length = x.2.2.val ∧
      ∀ a : Fin offers.val.length, a.val < x.2.2.val → takenOf x.1.val a = u a) ∧
      ∀ a, x.2.1 = some (lotsOf offers a).security →
        Gone (lotsOf offers) unit.val (takenOf taken.val) a)
  · rintro ⟨s, gone, i⟩ ⟨⟨le, size, so_far⟩, known⟩
    replace le : i.val ≤ offers.val.length := le
    replace size : s.val.length = i.val := size
    replace so_far : ∀ a : Fin offers.val.length, a.val < i.val → takenOf s.val a = u a := so_far
    simp only [units_sold_loop.body]
    split
    · rename_i lt
      have hi : i.val < offers.val.length := by simpa using lt
      have most : offers.val.length ≤ Usize.max := offers.property
      have room : s.val.length < Usize.max := by omega
      -- One more lot's units, pushed.
      have pushed : ∀ (v : U64) (s1 : alloc.vec.Vec U64) (i1 : Usize), v.val = u ⟨i.val, hi⟩ →
          s1.val = s.val ++ [v] → i1.val = i.val + 1 → i1.val ≤ offers.val.length ∧
          s1.val.length = i1.val ∧
          ∀ a : Fin offers.val.length, a.val < i1.val → takenOf s1.val a = u a := by
        intro v s1 i1 hv hs hi1
        refine ⟨by omega, by simp [hs, size, hi1], fun a la => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hi1 ▸ la) with l | e
        · rw [← so_far a l]
          simp [takenOf, hs, List.getElem?_append_left (show a.val < s.val.length by omega)]
        · have : a = ⟨i.val, hi⟩ := Fin.ext e
          subst this
          simp [takenOf, hs, ← size, hv]
      apply WP.spec_bind (goes_spec offers unit taken i gone pos hi len known)
      intro all ha
      split
      · rename_i y
        apply WP.spec_bind (at_ hi)
        rintro lot rfl
        apply WP.spec_bind (alloc.vec.Vec.push_spec s _ room)
        intro s1 hs1
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        intro i1 hi1
        replace hi1 : i1.val = i.val + 1 := by simpa using hi1
        simp only [WP.spec_ok]
        exact ⟨⟨pushed _ s1 i1 (ite_eq_left (ha.mp y)).symm hs1 hi1,
          fun a e => gone_same (Option.some.inj e).symm (ha.mp y)⟩, by omega⟩
      · rename_i y
        have ut : u ⟨i.val, hi⟩ = takenOf taken.val ⟨i.val, hi⟩ * unit.val :=
          ite_eq_right fun g => y (ha.mpr g)
        have ht : i.val < taken.val.length := by omega
        apply WP.spec_bind (Slice.index_usize_spec taken i ht)
        intro k hk
        have kt : k.val = takenOf taken.val (⟨i.val, hi⟩ : Fin offers.val.length) := by
          rw [hk]; simp [takenOf, List.getElem?_eq_getElem ht]
        simp only [lift, bind_ok]
        cases e1 : k.checked_mul unit with
        | none =>
          simp only [WP.spec_ok]
          refine ⟨by simp, fun _ => Or.inr (Or.inr ⟨⟨i.val, hi⟩, ?_⟩)⟩
          have spec := U64.checked_mul_bv_spec k unit
          rw [e1] at spec
          show U64.max < u ⟨i.val, hi⟩
          rw [ut, ← kt]
          scalar_tac
        | some v =>
          have spec := U64.checked_mul_bv_spec k unit
          rw [e1] at spec
          have hv : v.val = u ⟨i.val, hi⟩ := by rw [ut, ← kt]; exact spec.2.1
          simp only
          apply WP.spec_bind (alloc.vec.Vec.push_spec s _ room)
          intro s1 hs1
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          intro i1 hi1
          replace hi1 : i1.val = i.val + 1 := by simpa using hi1
          simp only [WP.spec_ok]
          exact ⟨⟨pushed v s1 i1 hv hs1 hi1, known⟩, by omega⟩
    · rename_i ge
      have done_ : i.val = offers.val.length := by
        have : ¬ i.val < offers.val.length := by simpa using ge
        omega
      simp only [WP.spec_ok]
      refine ⟨?_, by simp⟩
      rintro v hv
      cases hv
      exact ⟨pos, by omega, fun a => so_far a (by omega)⟩
  · exact ⟨⟨by simp, by simp, by simp⟩, by simp⟩

/-- Lots a sleeve can be sold down through: each before the next in the walk, and all
that is left of them worth no more than 128 bits hold. -/
structure Ready (offers : List Offer) : Prop where
  ordered : offers.Pairwise fun a b => Before a.rank b.rank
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

private theorem deref_val {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-- What a walk takes of each lot of a sleeve, as a list. -/
abbrev Pieces (offers : Slice Offer) (unit : ℕ) (items : List Item) : Prop :=
  ∃ size : items.length = offers.val.length, ∀ a : Fin offers.val.length,
    IsPiece (lotsOf offers) unit a (items[a.val]'(by have := a.isLt; omega))

/-- **The pieces of a sleeve**, found whenever what is left of its lots fits. -/
theorem sleeve_spec (offers : Slice Offer) (unit : U64) (pos : 0 < unit.val) :
    sleeve offers unit ⦃ r => (Ready offers.val → r ≠ none) ∧
      ∀ items, r = some items → Pieces offers unit.val items.val ⦄ := by
  let o := lotsOf offers
  unfold sleeve sleeve_loop
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Item × Usize) => offers.val.length - x.2.val)
    (inv := fun (x : alloc.vec.Vec Item × Usize) => x.2.val ≤ offers.val.length ∧
      ∃ size : x.1.val.length = x.2.val, ∀ (a : Fin offers.val.length) (h : a.val < x.2.val),
        IsPiece o unit.val a (x.1.val[a.val]'(size ▸ h)))
  · rintro ⟨items, i⟩ ⟨le, size, so_far⟩
    replace le : i.val ≤ offers.val.length := le
    replace size : items.val.length = i.val := size
    replace so_far : ∀ (a : Fin offers.val.length) (h : a.val < i.val),
      IsPiece o unit.val a (items.val[a.val]'(size ▸ h)) := so_far
    simp only [sleeve_loop.body]
    split
    · rename_i lt
      have hi : i.val < offers.val.length := by simpa using lt
      have most : offers.val.length ≤ Usize.max := offers.property
      have room : items.val.length < Usize.max := by omega
      apply WP.spec_bind (piece_spec offers unit i pos hi)
      rintro (_ | x) ⟨found, none_⟩
      · simp only [WP.spec_ok]
        refine ⟨fun ready => ?_, by simp⟩
        exfalso
        have all : ∑ b, (o b).price.val * (o b).left.val ≤ U128.max := ready.fits
        have carried := carried_le (o := o) (unit := unit.val) ⟨i.val, hi⟩
        rcases none_ rfl with big | ⟨has, big⟩
        · have : along o unit.val ⟨i.val, hi⟩ ≤ U128.max := by omega
          exact absurd big (not_lt.mpr this)
        · have one : unit.val ≤ (o ⟨i.val, hi⟩).left.val / unit.val * unit.val :=
            Nat.le_mul_of_pos_left _ (Nat.div_pos has pos)
          have := Nat.mul_le_mul_left (o ⟨i.val, hi⟩).price.val one
          have : (o ⟨i.val, hi⟩).price.val * unit.val ≤ U128.max := by omega
          exact absurd big (not_lt.mpr this)
      · simp only
        apply WP.spec_bind (alloc.vec.Vec.push_spec items x room)
        intro items1 h1
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        intro i1 hi1
        replace hi1 : i1.val = i.val + 1 := by simpa using hi1
        simp only [WP.spec_ok]
        refine ⟨⟨by omega, by simp [h1, size, hi1], fun a ha => ?_⟩, by omega⟩
        simp only [h1]
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hi1 ▸ ha) with l | e
        · rw [List.getElem_append_left (by omega)]
          exact so_far a l
        · have : a = ⟨i.val, hi⟩ := Fin.ext e
          subst this
          rw [List.getElem_append_right (by omega)]
          simp only [size, Nat.sub_self, List.getElem_cons_zero]
          exact found x rfl
    · rename_i ge
      have done_ : i.val = offers.val.length := by
        have : ¬ i.val < offers.val.length := by simpa using ge
        omega
      simp only [WP.spec_ok]
      refine ⟨by simp, ?_⟩
      rintro v e
      cases e
      exact ⟨size.trans done_, fun a => so_far a (by rw [done_]; exact a.isLt)⟩
  · exact ⟨by simp, by simp, by simp⟩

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
      rcases none_ rfl with z | ne | ⟨a, big⟩
      · omega
      · exact ne (len.trans full)
      · have := (sells_means pos up (enough := fun s => need.val ≤ dollars o s)
          ⟨x, t, hx, first_, rfl⟩).1 a
        have : unitsOf o unit.val t a ≤ U64.max := this.trans (by scalar_tac)
        exact absurd big (not_lt.mpr this)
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
