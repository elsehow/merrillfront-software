module

public import Merrillfront.Household.OneBasketCash
import all Aeneas.Std.Scalar.SaturatingOps

/-!
# One basket: the companies

What a review sells of its stock when the household's stock is of several companies,
each with a target: its part of the benchmark fund (S9, S12, S13).

Every step sells one lot, the cheapest there is for what it moves (`Cheapest`): the
least distance from its cost, with a cost of trading, for each dollar the sale moves.
Steps are taken until none is left (`Until`), and each has one outcome, so what is
sold in the end has one value, whatever the household holds.

* The band (`BandSells`): lots that remove excess, for no more than the band needs,
  whatever the price; and past the last of them the lots nearest their cost.
* The excess (`ExcessStep`): lots that remove excess within the price, all of each, a
  direct stock's no further than its company's excess.
* The small orders (`withoutSmall`): a security of which less than an order is sold is
  left out, once. What the band is then short of it sells of the securities that stay,
  as before, and of one other when those run out (`SellsEnough`).
* The cap (`CapStep`): the company furthest past it is brought back to it by the
  fewest shares of the cheapest lot that moves it. One that no lot moves is named, and
  the rest goes on.

`trims_unique` proves that these conditions leave one answer, and `trim_spec` that
the translated Rust gives it. `one_small_order` proves that before the cap one security at
most is sold for less than an order. Dollars are in cents, rounded down for each security;
weights are in trillionths. What the household holds of each company is given, and
so are the weights: the household's look-through is not in the proof.
`Household/OneBasketCompaniesExample.lean` works an invented household through it.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice books.companies
open Merrillfront.BrokerCash.Native (narrow_spec clipped)

namespace Merrillfront.OneBasket

/-! ## Steps until none is left -/

/-- `b` is where the steps from `a` end: no step leads on from it. -/
inductive Until {α : Type} (step : α → α → Prop) : α → α → Prop
  | stop {a : α} : (∀ b, ¬ step a b) → Until step a a
  | next {a b c : α} : step a b → Until step b c → Until step a c

/-- **Steps that each have one outcome end in one place.** -/
theorem until_unique {α : Type} {step : α → α → Prop}
    (one : ∀ a b b', step a b → step a b' → b = b') {a b c : α}
    (hb : Until step a b) (hc : Until step a c) : b = c := by
  induction hb with
  | stop none_ =>
    cases hc with
    | stop _ => rfl
    | next s _ => exact absurd s (none_ _)
  | next s _ ih =>
    cases hc with
    | stop none_ => exact absurd s (none_ _)
    | next s' r => exact ih (one _ _ _ s s' ▸ r)

/-! ## What the household has of each company -/

/-- The parts in which a weight states a dollar. -/
abbrev whole : ℕ := 10 ^ 12

/-- `a` over `b`, rounded up. -/
def overUp (a b : ℕ) : ℕ := a / b + if a % b = 0 then 0 else 1

/-- What a dollar of security `s` holds of company `k`. -/
def holding (c : Companies) (s k : ℕ) : ℕ :=
  (((c.of.val[s]?.map (·.val)).getD [])[k]?.getD 0#u64).val

/-- What a dollar of the benchmark fund holds of company `k`. -/
def target (c : Companies) (k : ℕ) : ℕ := (c.benchmark.val[k]?.getD 0#u64).val

section Steps

variable {n : ℕ} (o : Fin n → Offer) (c : Companies) (unit : ℕ)

/-- What has been sold of security `s`, in cents, rounded down. -/
def gone (sold : Fin n → ℕ) (s : ℕ) : ℕ :=
  ofSecurity o s (fun a => (o a).price.val) sold / cent

/-- **How far company `k` is above its part of `aim` cents of stock** once `sold` is
sold for the benchmark fund, in cents times `whole`: what the household had of it, with
what the fund bought holds of it, less what was sold of it, less its target. -/
def above (aim : ℕ) (sold : Fin n → ℕ) (k : ℕ) : ℤ :=
  ((c.has.val[k]?.getD 0#u128).val : ℤ) +
    (∑ s ∈ Finset.range c.of.val.length, gone o sold s : ℕ) * target c k -
    (∑ s ∈ Finset.range c.of.val.length, gone o sold s * holding c s k : ℕ) -
    aim * target c k

/-- What part of a dollar that holds `weight` is of companies above their targets. -/
def shareAbove (sold : Fin n → ℕ) (weight : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range c.benchmark.val.length,
    if 0 < above o c c.stock.val sold k then weight k else 0

/-- How much excess a dollar of security `s` sold for the benchmark fund removes. -/
def removes (sold : Fin n → ℕ) (s : ℕ) : ℕ :=
  if s < c.of.val.length then
    shareAbove o c sold (holding c s) - shareAbove o c sold (target c) else 0

/-- How far a dollar of security `s` sold for the benchmark fund moves company `k`
toward its target, down when it is `over` it and up when it is under. -/
def moves (k : ℕ) (over : Prop) [Decidable over] (s : ℕ) : ℕ :=
  if s < c.of.val.length then
    if over then holding c s k - target c k else target c k - holding c s k else 0

/-- The lots once `sold` is sold. -/
def leftOf (sold : Fin n → ℕ) (a : Fin n) : Offer :=
  { o a with left := ⟨BitVec.ofNat _ ((o a).left.val - sold a)⟩ }

/-! ## One lot at a time -/

/-- A lot that can be sold for what `move` says a dollar of its security moves: it has
a whole share left, and it moves `floor` or more. -/
def CanMove (move : ℕ → ℕ) (floor trading : ℕ) (x : Offer) : Prop :=
  unit ≤ x.left.val ∧ 0 < move x.security.val ∧ floor ≤ move x.security.val ∧
    x.rank.distance.val + trading ≤ U64.max

/-- **The lot that costs least for what it moves**, the first of those that cost the
same: `cost / move` of it is less than that of every lot before it that can be sold, and
no more than that of any. -/
structure Cheapest (move : ℕ → ℕ) (floor trading : ℕ) (a : Fin n) : Prop where
  can : CanMove unit move floor trading (o a)
  before : ∀ b < a, CanMove unit move floor trading (o b) →
    ((o a).rank.distance.val + trading) * move (o b).security.val <
      ((o b).rank.distance.val + trading) * move (o a).security.val
  least : ∀ b, CanMove unit move floor trading (o b) →
    ((o a).rank.distance.val + trading) * move (o b).security.val ≤
      ((o b).rank.distance.val + trading) * move (o a).security.val

variable {o c unit}

theorem cheapest_unique {move : ℕ → ℕ} {floor trading : ℕ} {a b : Fin n}
    (ha : Cheapest o unit move floor trading a) (hb : Cheapest o unit move floor trading b) :
    a = b := by
  rcases lt_trichotomy a b with lt | e | lt
  · exact absurd (hb.before a lt ha.can) (not_lt.mpr (ha.least b hb.can))
  · exact e
  · exact absurd (ha.before b lt hb.can) (not_lt.mpr (hb.least a ha.can))

variable (o c unit)

/-- What is sold after `sold` when the fewest whole shares of lot `a` worth `worth`, or
all it has, are sold too, and what they bring along. -/
noncomputable def sellOne (sold : Fin n → ℕ) (a : Fin n) (worth : ℕ) (b : Fin n) : ℕ :=
  sold b + unitsOf (leftOf o sold) unit (fun d => if d = a then
    min (overUp worth ((o a).price.val * unit)) (((o a).left.val - sold a) / unit) else 0) b

/-- The worth that may be sold of security `s`: of a direct stock no more than its
company is above its target, to the cent above, and of any no more than `rest`. -/
def excessWorth (sold : Fin n → ℕ) (s rest : ℕ) : ℕ :=
  match (c.direct.val[s]?).getD none with
  | none => rest
  | some k => min (overUp (above o c c.stock.val sold k.val).toNat whole * cent) rest

/-- **A sale for excess**: while less than `need` is sold, the cheapest lot that removes
excess, if it is within `price` for each dollar removed. -/
def ExcessStep (t : Terms) (need : ℕ) (price : Option ℕ) (sold sold' : Fin n → ℕ) : Prop :=
  dollars o sold < need ∧ ∃ a,
    Cheapest (leftOf o sold) unit (removes o c sold) t.floor.val t.trading.val a ∧
    (∀ p ∈ price, ((o a).rank.distance.val + t.trading.val) * whole ≤
      p * removes o c sold (o a).security.val) ∧
    sold' = sellOne o unit sold a
      (excessWorth o c sold (o a).security.val (need - dollars o sold))

/-- **What the band sells** beside `start` to reach `need`: for excess, whatever the
price; and when that comes to less, the lots nearest their cost of what is left. -/
def BandSells (t : Terms) (need : ℕ) (start sold : Fin n → ℕ) : Prop :=
  ∃ first, Until (ExcessStep o c unit t need none) start first ∧
    ((need ≤ dollars o first ∧ sold = first) ∨ (dollars o first < need ∧
      ∃ more, SellsDown (leftOf o first) unit (need - dollars o first) more ∧
        sold = fun a => first a + more a))

/-- What `sold` of security `s` is worth. -/
def worthOf (sold : Fin n → ℕ) (s : ℕ) : ℕ := ofSecurity o s (fun a => (o a).price.val) sold

/-- `sold` without the securities of which less than an `order` is sold. -/
def withoutSmall (sold : Fin n → ℕ) (order : ℕ) (a : Fin n) : ℕ :=
  if worthOf o sold (o a).security.val < order then 0 else sold a

/-- The lots with nothing left of any security but those `meant`. -/
def onlyOf (meant : ℕ → Prop) [DecidablePred meant] (a : Fin n) : Offer :=
  { o a with left := if meant (o a).security.val then (o a).left else 0#u64 }

/-- What security `s` can bring of `need` when nothing of it is in `basket`. -/
def brings (basket : Fin n → ℕ) (need s : ℕ) : ℕ :=
  if 0 < worthOf o basket s then 0 else min (worthOf o (fun a => (o a).left.val) s) need

/-- **The security that brings the most**, by its lot nearest its cost: the first lot with
something left of those whose securities bring as much. A lot held back has nothing left, and so
does not speak for its security. -/
structure BringsMost (basket : Fin n → ℕ) (need : ℕ) (a : Fin n) : Prop where
  has : 0 < (o a).left.val
  some_ : 0 < brings o basket need (o a).security.val
  before : ∀ b < a, 0 < (o b).left.val → brings o basket need (o b).security.val <
    brings o basket need (o a).security.val
  most : ∀ b, 0 < (o b).left.val →
    brings o basket need (o b).security.val ≤ brings o basket need (o a).security.val

/-- **What the band sells once the small orders are out of the `basket`**: more of the
securities in it; and when that comes to less than `need`, of one other. -/
def SellsEnough (t : Terms) (need : ℕ) (basket sold : Fin n → ℕ) : Prop :=
  ∃ more, BandSells (onlyOf o fun s => 0 < worthOf o basket s) c unit t need basket more ∧
    (((∀ a, 0 < (o a).left.val → brings o basket (need - dollars o more) (o a).security.val = 0) ∧
        sold = more) ∨
      ∃ a x, BringsMost o basket (need - dollars o more) a ∧
        SellsDown (onlyOf o (· = (o a).security.val)) unit (need - dollars o more) x ∧
        sold = fun b => more b + x b)

/-- **The company furthest from its target**, over or under it, of those past the cap
and not yet found `beyond` help: the first of those as far. -/
structure Furthest (cap aim : ℕ) (sold : Fin n → ℕ) (beyond : ℕ → Bool) (k : ℕ) : Prop where
  known : k < c.benchmark.val.length
  open_ : beyond k = false
  past : cap * whole < (above o c aim sold k).natAbs
  before : ∀ j < k, beyond j = false → (above o c aim sold j).natAbs < (above o c aim sold k).natAbs
  most : ∀ j < c.benchmark.val.length, beyond j = false →
    (above o c aim sold j).natAbs ≤ (above o c aim sold k).natAbs

/-- **A step for the cap**, for the furthest company: the fewest shares of the cheapest
lot that moves it to bring it back to the cap; or, when no lot moves it or the benchmark
fund cannot be bought, the company is `beyond` help and nothing is sold. -/
def CapStep (t : Terms) (cap aim : ℕ) (x x' : (Fin n → ℕ) × (ℕ → Bool)) : Prop :=
  ∃ k, Furthest o c cap aim x.1 x.2 k ∧
    let move := moves c k (0 < above o c aim x.1 k)
    ((t.buys = true ∧ x'.2 = x.2 ∧ ∃ a, Cheapest (leftOf o x.1) unit move 0 t.trading.val a ∧
        x'.1 = sellOne o unit x.1 a (overUp ((above o c aim x.1 k).natAbs - cap * whole)
          (move (o a).security.val) * cent)) ∨
      ((t.buys = true → ∀ a, ¬ CanMove unit move 0 t.trading.val (leftOf o x.1 a)) ∧
        x'.1 = x.1 ∧ x'.2 = Function.update x.2 k true))

/-- **What a review sells of its stock**, of which the band needs `need` cents: for the
band; with what is chosen for excess; without its small orders; with what the band sells
instead; and in all, with what the cap asks and the companies beyond help. Stock sold for bonds is not bought again, so
the policy's stock is that much less than the household's. -/
structure Trims (t : Terms) (need : ℕ) (band chosen excess enough sold : Fin n → ℕ)
    (beyond : ℕ → Bool) : Prop where
  for_band : BandSells o c unit t (need * cent) (fun _ => 0) band
  for_excess : if t.buys = true then
    Until (ExcessStep o c unit t U128.max (some t.price.val)) band chosen else chosen = band
  no_small : excess = withoutSmall o chosen t.order.val
  instead : SellsEnough o c unit t (need * cent) excess enough
  for_cap : match t.cap with
    | none => sold = enough ∧ beyond = fun _ => false
    | some cap => Until (CapStep o c unit t cap.val
        (c.policy.val + min (dollars o enough) (need * cent) / cent))
        (enough, fun _ => false) (sold, beyond)

/-! ## One answer -/

variable {o c unit}

theorem excess_step_one {t : Terms} {need : ℕ} {price : Option ℕ} (s r r' : Fin n → ℕ)
    (h : ExcessStep o c unit t need price s r) (h' : ExcessStep o c unit t need price s r') :
    r = r' := by
  obtain ⟨-, a, ca, -, rfl⟩ := h
  obtain ⟨-, b, cb, -, rfl⟩ := h'
  rw [cheapest_unique ca cb]

theorem furthest_unique {cap aim j k : ℕ} {s : Fin n → ℕ} {b : ℕ → Bool}
    (hj : Furthest o c cap aim s b j) (hk : Furthest o c cap aim s b k) : j = k := by
  rcases lt_trichotomy j k with lt | e | lt
  · exact absurd (hk.before j lt hj.open_) (not_lt.mpr (hj.most k hk.known hk.open_))
  · exact e
  · exact absurd (hj.before k lt hk.open_) (not_lt.mpr (hk.most j hj.known hj.open_))

theorem cap_step_one {t : Terms} {cap aim : ℕ} (x y y' : (Fin n → ℕ) × (ℕ → Bool))
    (h : CapStep o c unit t cap aim x y) (h' : CapStep o c unit t cap aim x y') : y = y' := by
  obtain ⟨k, fk, h⟩ := h
  obtain ⟨j, fj, h'⟩ := h'
  obtain rfl := furthest_unique fk fj
  simp only at h h'
  rcases h with ⟨yes, e2, a, ca, e1⟩ | ⟨no, e1, e2⟩ <;>
    rcases h' with ⟨yes', e2', b, cb, e1'⟩ | ⟨no', e1', e2'⟩
  · obtain rfl := cheapest_unique ca cb
    exact Prod.ext (e1.trans e1'.symm) (e2.trans e2'.symm)
  · exact absurd ca.can (no' yes a)
  · exact absurd cb.can (no yes' b)
  · exact Prod.ext (e1.trans e1'.symm) (e2.trans e2'.symm)

theorem band_unique {t : Terms} {need : ℕ} {s b b' : Fin n → ℕ}
    (up : ∀ a b : Fin n, a < b → Before (o a).rank (o b).rank)
    (h : BandSells o c unit t need s b) (h' : BandSells o c unit t need s b') : b = b' := by
  obtain ⟨f, hf, hb⟩ := h
  obtain ⟨f', hf', hb'⟩ := h'
  obtain rfl := until_unique excess_step_one hf hf'
  rcases hb with ⟨ge, rfl⟩ | ⟨lt, m, hm, rfl⟩ <;> rcases hb' with ⟨ge', rfl⟩ | ⟨lt', m', hm', rfl⟩
  · rfl
  · omega
  · omega
  · rw [sells_unique (o := leftOf o f) up hm hm']

theorem enough_unique {t : Terms} {need : ℕ} {s b b' : Fin n → ℕ}
    (up : ∀ a b : Fin n, a < b → Before (o a).rank (o b).rank)
    (h : SellsEnough o c unit t need s b) (h' : SellsEnough o c unit t need s b') : b = b' := by
  obtain ⟨m, hm, hb⟩ := h
  obtain ⟨m', hm', hb'⟩ := h'
  obtain rfl := band_unique (o := onlyOf o _) up hm hm'
  rcases hb with ⟨none_, rfl⟩ | ⟨a, x, ha, hx, rfl⟩ <;>
    rcases hb' with ⟨none', rfl⟩ | ⟨a', x', ha', hx', rfl⟩
  · rfl
  · exact absurd (none_ a' ha'.has) ha'.some_.ne'
  · exact absurd (none' a ha.has) ha.some_.ne'
  · have e : a = a' := by
      rcases lt_trichotomy a a' with lt | e | lt
      · exact absurd (ha'.before a lt ha.has) (not_lt.mpr (ha.most a' ha'.has))
      · exact e
      · exact absurd (ha.before a' lt ha'.has) (not_lt.mpr (ha'.most a ha.has))
    subst e
    rw [sells_unique (o := onlyOf o _) up hx hx']

/-- **These conditions leave one answer.** `up` is that the lots are in the order of a
walk. -/
theorem trims_unique {t : Terms} {need : ℕ} {b x e f s b' x' e' f' s' : Fin n → ℕ}
    {y y' : ℕ → Bool} (up : ∀ a b : Fin n, a < b → Before (o a).rank (o b).rank)
    (h : Trims o c unit t need b x e f s y) (h' : Trims o c unit t need b' x' e' f' s' y') :
    b = b' ∧ x = x' ∧ e = e' ∧ f = f' ∧ s = s' ∧ y = y' := by
  obtain ⟨hb, hx, he, hf, hs⟩ := h
  obtain ⟨hb', hx', he', hf', hs'⟩ := h'
  obtain rfl := band_unique up hb hb'
  have ex : x = x' := by
    split at hx <;> rename_i buys
    · rw [ite_eq_left buys] at hx'
      exact until_unique excess_step_one hx hx'
    · rw [ite_eq_right buys] at hx'
      exact hx.trans hx'.symm
  subst ex
  obtain rfl : e = e' := he.trans he'.symm
  obtain rfl := enough_unique up hf hf'
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  split at hs <;> rename_i cap
  · simp only [cap] at hs'
    exact ⟨hs.1.trans hs'.1.symm, hs.2.trans hs'.2.symm⟩
  · simp only [cap] at hs'
    exact Prod.mk.inj (until_unique cap_step_one hs hs')

/-! ## Small orders -/

theorem left_of (o : Fin n → Offer) (sold : Fin n → ℕ) (a : Fin n) :
    (leftOf o sold a).left.val = (o a).left.val - sold a := by
  show (BitVec.ofNat _ ((o a).left.val - sold a)).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (o a).left.bv.isLt)

/-- Nothing is sold of a security of which nothing is taken. -/
theorem units_none {t : Fin n → ℕ} {b : Fin n} (none_ : ∀ d, Same o d b → t d = 0) :
    unitsOf o unit t b = 0 := by
  rw [unitsOf, ite_eq_right, none_ b rfl, Nat.zero_mul]
  rintro ⟨-, d, same, pos⟩
  exact absurd (none_ d same) pos.ne'

/-- A sleeve sells nothing of a security with nothing left. -/
theorem sells_none {enough : (Fin n → ℕ) → Prop} {x : Fin n → ℕ} (h : Sells o unit enough x)
    {b : Fin n} (none_ : ∀ d, Same o d b → (o d).left.val = 0) : x b = 0 := by
  obtain ⟨i, t, piece, first_, rfl⟩ := h
  refine units_none fun d same => ?_
  have none_along : along o unit d = 0 := Finset.sum_eq_zero fun e _ => by
    split
    · rename_i se
      simp [part, none_ e (se.trans same)]
    · rfl
  have count : (i d).count.val = 0 := by
    rw [(piece d).count, none_along, none_ d same]
    simp
  have := first_.start.within d
  omega

/-- What the band sells beside `s` is more, but of a security with nothing left. -/
theorem band_adds {t : Terms} {need : ℕ} {s r : Fin n → ℕ} (h : BandSells o c unit t need s r)
    (b : Fin n) : s b ≤ r b ∧ ((∀ d, Same o d b → (o d).left.val = 0) → r b = s b) := by
  obtain ⟨f, hf, hr⟩ := h
  have steps : s b ≤ f b ∧ ((∀ d, Same o d b → (o d).left.val = 0) → f b = s b) := by
    clear hr
    induction hf with
    | stop _ => exact ⟨le_rfl, fun _ => rfl⟩
    | next one _ ih =>
      obtain ⟨-, a, -, -, rfl⟩ := one
      refine ⟨(Nat.le_add_right _ _).trans ih.1, fun none_ => (ih.2 none_).trans ?_⟩
      refine Nat.add_eq_left.mpr (units_none fun d same => ?_)
      split
      · rename_i e
        rw [← e, none_ d same]
        simp
      · rfl
  rcases hr with ⟨-, rfl⟩ | ⟨-, m, hm, rfl⟩
  · exact steps
  · refine ⟨steps.1.trans (Nat.le_add_right _ _), fun none_ => ?_⟩
    have := sells_none hm fun d same => by rw [left_of, none_ d same, Nat.zero_sub]
    show f b + m b = s b
    rw [this, steps.2 none_, Nat.add_zero]

theorem worth_mono {p q : Fin n → ℕ} {s : ℕ} (le : ∀ a, (o a).security.val = s → p a ≤ q a) :
    worthOf o p s ≤ worthOf o q s := by
  unfold worthOf ofSecurity
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · rename_i e
    exact Nat.mul_le_mul_left _ (le a e)
  · exact le_rfl

theorem worth_congr {p q : Fin n → ℕ} {s : ℕ} (eq : ∀ a, (o a).security.val = s → p a = q a) :
    worthOf o p s = worthOf o q s :=
  le_antisymm (worth_mono fun a e => (eq a e).le) (worth_mono fun a e => (eq a e).ge)

/-- **Before the cap one security at most is sold for less than an order.** -/
theorem one_small_order {t : Terms} {need : ℕ} {b x e f s : Fin n → ℕ} {y : ℕ → Bool}
    (h : Trims o c unit t need b x e f s y) :
    ∃ last, ∀ k ≠ last, worthOf o f k = 0 ∨ t.order.val ≤ worthOf o f k := by
  obtain ⟨m, hm, hf⟩ := h.instead
  have kept : ∀ k, worthOf o e k = 0 ∨ t.order.val ≤ worthOf o e k := fun k => by
    have each : worthOf o e k = if worthOf o x k < t.order.val then 0 else worthOf o x k := by
      rw [h.no_small]
      split <;> rename_i small
      · rw [worth_congr (q := fun _ => 0) fun a e => by simp [withoutSmall, e, small]]
        simp [worthOf, ofSecurity]
      · exact worth_congr fun a e => by simp [withoutSmall, e, small]
    rw [each]
    split <;> omega
  have more : ∀ k, worthOf o m k = 0 ∨ t.order.val ≤ worthOf o m k := fun k => by
    rcases kept k with z | ge
    · refine Or.inl (Nat.le_zero.mp (z ▸ worth_mono fun a ha => ?_))
      refine le_of_eq ((band_adds hm a).2 fun d same => ?_)
      have same : (o d).security.val = k := (congrArg (·.val) same).trans ha
      simp [onlyOf, same, z]
    · exact Or.inr (ge.trans (worth_mono fun a _ => (band_adds hm a).1))
  rcases hf with ⟨-, rfl⟩ | ⟨a, z, -, hz, rfl⟩
  · exact ⟨0, fun k _ => more k⟩
  · refine ⟨(o a).security.val, fun k ne => ?_⟩
    have same : worthOf o (fun b => m b + z b) k = worthOf o m k :=
      worth_congr fun b hb => by
        have : z b = 0 := sells_none hz fun d same => by
          have same : (o d).security.val = k := (congrArg (·.val) same).trans hb
          simp [onlyOf, same, ne]
        rw [this, Nat.add_zero]
    rw [same]
    exact more k

end Steps

/-! ## The translated rule -/

/-- `offers` are the lots `o`. -/
def Reads {n : ℕ} (offers : Slice Offer) (o : Fin n → Offer) : Prop :=
  ∃ h : offers.val.length = n, ∀ a : Fin n, offers.val[a.val]'(h ▸ a.isLt) = o a

theorem reads_eq {offers : Slice Offer} {o : Fin offers.val.length → Offer}
    (h : Reads offers o) : o = lotsOf offers := funext fun a => (h.2 a).symm

theorem checked_sub_ {x y : U64} {z : U64} (h : x.checked_sub y = some z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have spec := U64.checked_sub_bv_spec x y
  rw [h] at spec
  exact ⟨spec.1, spec.2.1⟩

theorem checked_add_ {x y : U64} {z : U64} (h : x.checked_add y = some z) :
    z.val = x.val + y.val := by
  have spec := U64.checked_add_bv_spec x y
  rw [h] at spec
  exact spec.2.1

theorem remaining_spec (offers : Slice Offer) (sold : Slice U64) :
    remaining offers sold ⦃ r => ∀ l, r = some l → sold.val.length = offers.val.length ∧
      Reads (alloc.vec.Vec.deref l) (leftOf (lotsOf offers) (takenOf sold.val)) ⦄ := by
  unfold remaining remaining_loop
  simp only
  split
  · simp
  rename_i eq
  have len : sold.val.length = offers.val.length := by simpa [bne_iff_ne] using eq
  refine WP.spec_mono (listed (n := offers.val.length) (fun j x => ∀ h : j < offers.val.length,
    x = leftOf (lotsOf offers) (takenOf sold.val) ⟨j, h⟩) _ ?_) ?_
  · intro v i le size
    simp only [remaining_loop.body]
    split
    · rename_i lt
      have hi : i.val < offers.val.length := by simpa using lt
      apply WP.spec_bind (lot_at hi)
      rintro lot rfl
      apply WP.spec_bind (taken_at hi len)
      intro x hx
      simp only [lift, bind_ok]
      cases e : (lotsOf offers ⟨i.val, hi⟩).left.checked_sub x with
      | none => simp
      | some rest =>
      obtain ⟨-, hr⟩ := checked_sub_ e
      simp only
      apply WP.spec_bind (push_ size hi offers.property _)
      intro v' hv
      apply WP.spec_bind (next_ hi offers.property)
      intro i' hi'
      simp only [WP.spec_ok]
      refine ⟨hi, hi', _, hv, fun _ => ?_⟩
      have : rest = (leftOf (lotsOf offers) (takenOf sold.val) ⟨i.val, hi⟩).left :=
        UScalar.eq_of_val_eq (by rw [left_of, hr, hx])
      rw [this]
      rfl
    · rename_i ge
      simp only [WP.spec_ok]
      exact ⟨by simpa using ge, by trivial⟩
  · rintro r h l e
    obtain ⟨size, all⟩ := h l e
    refine ⟨len, by rw [deref_val]; exact size, fun a => ?_⟩
    have ha : a.val < l.val.length := by have := a.isLt; omega
    have := all a.val l.val[a.val] (List.getElem?_eq_getElem ha) a.isLt
    simpa [deref_val] using this

theorem with_spec (sold more : Slice U64) :
    books.companies.with sold more ⦃ r => ∀ l : alloc.vec.Vec U64, r = some l →
      sold.val.length = more.val.length ∧ l.val.length = sold.val.length ∧
      ∀ j : ℕ, (l.val[j]?.getD 0#u64).val =
        (sold.val[j]?.getD 0#u64).val + (more.val[j]?.getD 0#u64).val ⦄ := by
  unfold books.companies.with with_loop
  simp only
  split
  · simp
  rename_i eq
  have len : sold.val.length = more.val.length := by simpa [bne_iff_ne] using eq
  refine WP.spec_mono (listed (n := sold.val.length) (fun j x => x.val =
    (sold.val[j]?.getD 0#u64).val + (more.val[j]?.getD 0#u64).val) _ ?_) ?_
  · intro v i le size
    simp only [with_loop.body]
    split
    · rename_i lt
      have hi : i.val < sold.val.length := by simpa using lt
      apply WP.spec_bind (Slice.index_usize_spec sold i hi)
      intro x hx
      apply WP.spec_bind (Slice.index_usize_spec more i (show i.val < more.val.length by omega))
      intro y hy
      simp only [lift, bind_ok]
      cases e : x.checked_add y with
      | none => simp
      | some units =>
      simp only
      apply WP.spec_bind (push_ size hi sold.property _)
      intro v' hv
      apply WP.spec_bind (next_ hi sold.property)
      intro i' hi'
      simp only [WP.spec_ok]
      refine ⟨hi, hi', _, hv, ?_⟩
      rw [checked_add_ e, hx, hy, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (show i.val < more.val.length by omega)]
      rfl
    · rename_i ge
      simp only [WP.spec_ok]
      exact ⟨by simpa using ge, by trivial⟩
  · rintro r h l e
    obtain ⟨size, all⟩ := h l e
    refine ⟨len, size, fun j => ?_⟩
    by_cases hj : j < l.val.length
    · rw [List.getElem?_eq_getElem hj]
      exact all j _ (List.getElem?_eq_getElem hj)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by omega)]
      rfl

private theorem by_security_spec (offers : Slice Offer) (sold : Slice U64) (m : Usize) :
    by_security offers sold m ⦃ r => ∀ v, r = some v → v.val.length = m.val ∧
      ∀ (s : ℕ) y, v.val[s]? = some y →
        y.worth.val = worthOf (lotsOf offers) (takenOf sold.val) s ⦄ := by
  unfold by_security
  simp only
  split
  · simp
  rename_i eq
  have len : sold.val.length = offers.val.length := by simpa [bne_iff_ne] using eq
  apply WP.spec_bind (alloc.vec.from_elem_global_spec _ _ m rfl)
  rintro start ⟨hs, -⟩
  refine WP.spec_mono (joined_spec offers sold _ len) ?_
  rintro r h v e
  obtain ⟨size, each⟩ := h v e
  rw [deref_val, hs] at size each
  refine ⟨by simpa using size, fun s y hy => ?_⟩
  obtain ⟨b, hb, -, w⟩ := each s y hy
  rw [List.getElem?_replicate] at hb
  split at hb
  · cases hb; rw [w]; simp [worthOf]
  · simp at hb

theorem worth_all_spec (offers : Slice Offer) (sold : Slice U64) :
    worth_all offers sold ⦃ r => ∀ w, r = some w →
      w.val = dollars (lotsOf offers) (takenOf sold.val) ⦄ := by
  let g : Fin offers.val.length → ℕ := fun a =>
    (lotsOf offers a).price.val * takenOf sold.val a
  unfold worth_all worth_all_loop
  simp only
  split
  · simp
  rename_i eq
  have len : sold.val.length = offers.val.length := by simpa [bne_iff_ne] using eq
  apply down (n := offers.val.length) (fun i (sum : U128) => sum.val = first g i)
  · simp [first]
  intro sum i le so_far
  simp only [worth_all_loop.body]
  split
  · rename_i lt
    have hi : i.val < offers.val.length := by simpa using lt
    apply WP.spec_bind (lot_at hi)
    rintro lot rfl
    apply WP.spec_bind (taken_at hi len)
    intro x hx
    simp only [lift, bind_ok]
    cases e2 : U128.checked_mul (lotsOf offers ⟨i.val, hi⟩).price (UScalar.cast .U128 x) with
    | none => simp
    | some more =>
    have a2 := times128 e2
    simp only [U64.cast_U128_val_eq] at a2
    simp only
    cases e3 : sum.checked_add more with
    | none => simp
    | some next =>
    simp only
    apply WP.spec_bind (next_ hi offers.property)
    intro i' hi'
    simp only [WP.spec_ok]
    refine ⟨hi, hi', ?_⟩
    rw [first_succ g hi, plus128 e3, a2, so_far, hx]
  · rename_i ge
    simp only [WP.spec_ok]
    rintro w e
    cases e
    rw [so_far, first_all _ (by simpa using ge)]
    rfl

theorem cent_val : CENT.val = cent := by simp [CENT, cent]

private theorem cents_sold_spec (offers : Slice Offer) (sold : Slice U64) (m : Usize) :
    cents_sold offers sold m ⦃ r => ∀ v t, r = some (v, t) → v.val.length = m.val ∧
      (∀ (j : ℕ) (x : U64), v.val[j]? = some x →
        x.val = gone (lotsOf offers) (takenOf sold.val) j) ∧
      t.val = ∑ s ∈ Finset.range m.val, gone (lotsOf offers) (takenOf sold.val) s ⦄ := by
  let G := gone (lotsOf offers) (takenOf sold.val)
  unfold cents_sold
  apply WP.spec_bind (by_security_spec offers sold m)
  rintro (_ | orders) hall
  · simp
  obtain ⟨known, worth_⟩ := hall orders rfl
  simp only
  unfold cents_sold_loop
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec U64 × U64 × Usize) => m.val - x.2.2.val)
    (inv := fun (x : alloc.vec.Vec U64 × U64 × Usize) => x.2.2.val ≤ m.val ∧
      x.1.val.length = x.2.2.val ∧ (∀ (j : ℕ) (y : U64), x.1.val[j]? = some y → y.val = G j) ∧
      x.2.1.val = ∑ s ∈ Finset.range x.2.2.val, G s)
  · rintro ⟨v, t, s⟩ ⟨le, size, each, sum⟩
    simp only at le size each sum
    simp only [cents_sold_loop.body]
    split
    · rename_i lt
      have hs' : s.val < orders.val.length := by simpa using lt
      have hs : s.val < m.val := known ▸ hs'
      have most : m.val ≤ Usize.max := by scalar_tac
      rw [alloc.vec.Vec.index_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec orders s hs')
      intro all ha
      have hw := worth_ s.val all (by rw [List.getElem?_eq_getElem hs', ha])
      apply WP.spec_bind (U128.div_spec all.worth (y := CENT) (by rw [cent_val]; simp [cent]))
      intro d hd
      apply WP.spec_bind (narrow_spec d)
      rintro (_ | cents) hc
      · simp
      have hc : cents.val = G s.val := by rw [hc cents rfl, hd, hw, cent_val]; rfl
      simp only [lift, bind_ok]
      cases e : t.checked_add cents with
      | none => simp
      | some t' =>
      simp only
      apply WP.spec_bind (push_ size hs most _)
      intro v' hv
      apply WP.spec_bind (next_ hs most)
      intro s' hs'
      simp only [WP.spec_ok]
      refine ⟨⟨by omega, by simp [hv, size, hs'], fun j y hj => ?_, ?_⟩, by omega⟩
      · rw [hv] at hj
        rcases pushed_at size hj with h | ⟨rfl, rfl⟩
        · exact each j y h
        · exact hc
      · rw [hs', Finset.sum_range_succ, checked_add_ e, sum, hc]
    · rename_i ge
      simp only [WP.spec_ok]
      rintro v' t' e
      cases e
      have e : s.val = m.val := le_antisymm le (by rw [← known]; simpa using ge)
      rw [e] at size sum
      exact ⟨size, each, sum⟩
  · simp

private theorem weight_of_spec (c : Companies) (s k : Usize) :
    weight_of c s k ⦃ r => ∀ w, r = some w →
      s.val < c.of.val.length ∧ w.val = holding c s.val k.val ⦄ := by
  unfold weight_of
  extract_lets n
  split
  · simp
  rename_i hs
  have hs : s.val < c.of.val.length := by simpa [n] using hs
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec c.of s hs)
  intro v hv
  simp only
  split
  · simp
  rename_i hk
  have hk : k.val < v.val.length := by simpa using hk
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec v k hk)
  intro w hw
  simp only [WP.spec_ok]
  rintro w' e
  cases e
  refine ⟨hs, ?_⟩
  subst hv
  simp [holding, List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hk, hw]

theorem clipped128 (x y : U128) :
    (core.num.U128.saturating_sub x y).val = x.val - y.val := by
  unfold core.num.U128.saturating_sub UScalar.saturating_sub
  simp only [UScalar.val]
  rw [BitVec.toNat_ofNat, Nat.max_eq_right (Nat.zero_le _)]
  apply Nat.mod_eq_of_lt
  exact lt_of_le_of_lt (Nat.sub_le _ _) x.bv.isLt

private theorem product_spec (x y : U64) :
    (UScalar.cast .U128 x * UScalar.cast .U128 y : Result U128) ⦃ p =>
      p.val = x.val * y.val ⦄ := by
  have fits : (UScalar.cast .U128 x).val * (UScalar.cast .U128 y).val ≤ U128.max := by
    have := Nat.mul_le_mul (show x.val ≤ 2 ^ 64 - 1 by scalar_tac)
      (show y.val ≤ 2 ^ 64 - 1 by scalar_tac)
    simp only [U64.cast_U128_val_eq]
    scalar_tac
  exact WP.spec_mono (U128.mul_spec fits) fun p hp => by simpa using hp

private theorem narrow_spec_iff (x : U128) :
    books.broker_cash.narrow x ⦃ r => (r = none → U64.max < x.val) ∧
      ∀ v, r = some v → v.val = x.val ⦄ := by
  unfold books.broker_cash.narrow
  split
  · rename_i big
    simp only [WP.spec_ok]
    exact ⟨fun _ => by scalar_tac, by simp⟩
  · rename_i small
    simp only [lift, bind_ok, WP.spec_ok]
    refine ⟨by simp, ?_⟩
    rintro v e
    cases e
    simp at small ⊢
    scalar_tac

theorem add_part_spec (sum : U128) (cents weight : U64) :
    add_part sum cents weight ⦃ r => ∀ v, r = some v →
      v.val = sum.val + cents.val * weight.val ⦄ := by
  unfold add_part
  simp only [lift, bind_ok]
  apply WP.spec_bind (product_spec cents weight)
  intro p hp
  simp only [WP.spec_ok]
  intro v e
  rw [plus128 e, hp]

private theorem holds_spec (c : Companies) (cents : Slice U64) (k : Usize) (start : U128) :
    holds c cents k start ⦃ r => ∀ v, r = some v → v.val = start.val +
      ∑ s ∈ Finset.range cents.val.length,
        (cents.val[s]?.getD 0#u64).val * holding c s k.val ⦄ := by
  unfold holds holds_loop
  apply down (n := cents.val.length) (fun i (sum : U128) => sum.val = start.val +
    ∑ s ∈ Finset.range i, (cents.val[s]?.getD 0#u64).val * holding c s k.val)
  · simp
  intro sum i le so_far
  simp only [holds_loop.body]
  split
  · rename_i lt
    have hi : i.val < cents.val.length := by simpa using lt
    apply WP.spec_bind (weight_of_spec c i k)
    rintro (_ | w) hw
    · simp
    simp only
    apply WP.spec_bind (Slice.index_usize_spec cents i hi)
    intro x hx
    apply WP.spec_bind (add_part_spec sum x w)
    rintro (_ | more) hm
    · simp
    simp only
    apply WP.spec_bind (next_ hi cents.property)
    intro i' hi'
    simp only [WP.spec_ok]
    refine ⟨hi, hi', ?_⟩
    rw [Finset.sum_range_succ, hm more rfl, so_far, (hw w rfl).2, hx,
      List.getElem?_eq_getElem hi, Nat.add_assoc]
    rfl
  · rename_i ge
    simp only [WP.spec_ok]
    rintro v e
    cases e
    rw [so_far, show i.val = cents.val.length from le_antisymm le (by simpa using ge)]

/-- `st` is what the household has of each company and what it is due, once `sold` is
sold. -/
private def Stands {n : ℕ} (o : Fin n → Offer) (c : Companies) (aim : ℕ) (sold : Fin n → ℕ)
    (st : List (U128 × U128)) : Prop :=
  st.length = c.benchmark.val.length ∧ ∀ (k : ℕ) (x : U128 × U128), st[k]? = some x →
    (x.1.val : ℤ) - x.2.val = above o c aim sold k

private theorem standings_spec (c : Companies) (offers : Slice Offer) (sold : Slice U64)
    (aim : U64) :
    standings c offers sold aim ⦃ r => ∀ st, r = some st →
      Stands (lotsOf offers) c aim.val (takenOf sold.val) st.val ⦄ := by
  unfold standings
  simp only
  apply WP.spec_bind (cents_sold_spec offers sold _)
  rintro (_ | ⟨v, t⟩) h
  · simp
  obtain ⟨size, each, sum⟩ := h v t rfl
  simp only [alloc.vec.Vec.len_val] at size sum
  simp only
  unfold standings_loop
  apply WP.spec_mono (listed (n := c.benchmark.val.length) (fun k (x : U128 × U128) =>
    (x.1.val : ℤ) - x.2.val = above (lotsOf offers) c aim.val (takenOf sold.val) k) _ ?_)
  · exact fun r h st e => h st e
  intro found k le len
  simp only [standings_loop.body]
  split
  · rename_i lt
    have hk : k.val < c.benchmark.val.length := by simpa using lt
    have one : standing c (alloc.vec.Vec.deref v) t aim k ⦃ r => ∀ x : U128 × U128, r = some x →
        (x.1.val : ℤ) - x.2.val = above (lotsOf offers) c aim.val (takenOf sold.val) k.val ⦄ := by
      unfold standing
      simp only
      split
      · simp
      split
      · simp
      rename_i hh
      have hh : k.val < c.has.val.length := by simpa using hh
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec c.benchmark k hk)
      intro w hw
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec c.has k hh)
      intro has0 h0
      apply WP.spec_bind (add_part_spec has0 t w)
      rintro (_ | has) h1
      · simp
      simp only [lift, bind_ok]
      apply WP.spec_bind (product_spec aim w)
      intro a ha
      apply WP.spec_bind (holds_spec c _ k a)
      rintro (_ | due) h2
      · simp
      simp only [WP.spec_ok]
      rintro x e
      cases e
      have ew : w.val = target c k.val := by
        simp [target, List.getElem?_eq_getElem hk, hw]
      have e0 : has0.val = (c.has.val[k.val]?.getD 0#u128).val := by
        simp [List.getElem?_eq_getElem hh, h0]
      have sums : ∑ s ∈ Finset.range (alloc.vec.Vec.deref v).val.length,
          ((alloc.vec.Vec.deref v).val[s]?.getD 0#u64).val * holding c s k.val =
          ∑ s ∈ Finset.range c.of.val.length,
            gone (lotsOf offers) (takenOf sold.val) s * holding c s k.val := by
        rw [deref_val, size]
        refine Finset.sum_congr rfl fun s hs => ?_
        have : s < v.val.length := by rw [size]; exact Finset.mem_range.mp hs
        rw [List.getElem?_eq_getElem this]
        rw [← each s _ (List.getElem?_eq_getElem this)]
        rfl
      have f1 := h1 has rfl
      have f2 := h2 due rfl
      rw [sums] at f2
      simp only
      unfold above
      rw [f1, f2, ha, ← sum, ← ew, ← e0]
      push_cast
      ring
    apply WP.spec_bind one
    rintro (_ | x) hx
    · simp
    simp only
    apply WP.spec_bind (push_ len hk c.benchmark.property _)
    intro f' hf
    apply WP.spec_bind (next_ hk c.benchmark.property)
    intro k' hk'
    simp only [WP.spec_ok]
    exact ⟨hk, hk', _, hf, hx x rfl⟩
  · rename_i ge
    simp only [WP.spec_ok]
    exact ⟨by simpa using ge, by trivial⟩

/-- `row` holds what `weight` says of each company. -/
private def Row_ (row : List U64) (weight : ℕ → ℕ) : Prop :=
  ∀ k, (row[k]?.getD 0#u64).val = weight k

private theorem row_at {row : List U64} {weight : ℕ → ℕ} (h : Row_ row weight) {i : ℕ}
    (hi : i < row.length) : row[i].val = weight i := by
  have := h i
  rwa [List.getElem?_eq_getElem hi] at this

/-- A list with a figure for each of the first `n` is that figure everywhere, when it is
nothing from there on. -/
private theorem row_of {row : List U64} {n : ℕ} {weight : ℕ → ℕ} (size : row.length = n)
    (each : ∀ (j : ℕ) (x : U64), row[j]? = some x → x.val = weight j)
    (rest : ∀ j, n ≤ j → weight j = 0) : Row_ row weight := by
  intro k
  by_cases hk : k < row.length
  · rw [List.getElem?_eq_getElem hk]
    exact each k _ (List.getElem?_eq_getElem hk)
  · rw [List.getElem?_eq_none (by omega), rest k (by omega)]
    rfl

section Translated

variable {n : ℕ} {o : Fin n → Offer} {c : Companies} {sold : Fin n → ℕ}

private theorem share_over_spec {row : Slice U64} {st : Slice (U128 × U128)} {weight : ℕ → ℕ}
    (hw : Row_ row.val weight) (hs : Stands o c c.stock.val sold st.val) :
    share_over row st ⦃ r => ∀ v, r = some v → v.val = shareAbove o c sold weight ⦄ := by
  unfold share_over share_over_loop
  simp only
  split
  · simp
  rename_i eq
  have len : row.val.length = c.benchmark.val.length := by
    rw [← hs.1]; simpa [bne_iff_ne] using eq
  apply down (n := c.benchmark.val.length) (fun i (sum : U64) => sum.val =
    ∑ k ∈ Finset.range i, if 0 < above o c c.stock.val sold k then weight k else 0)
  · simp
  intro sum i le so_far
  simp only [share_over_loop.body]
  split
  · rename_i lt
    have hi : i.val < row.val.length := by simpa using lt
    have most : c.benchmark.val.length ≤ Usize.max := c.benchmark.property
    have hi' : i.val < st.val.length := by rw [hs.1]; omega
    apply WP.spec_bind (Slice.index_usize_spec st i hi')
    rintro ⟨has, due⟩ hx
    have diff := hs.2 i.val _ (List.getElem?_eq_getElem hi')
    rw [← hx] at diff
    simp only at diff
    show WP.spec (if due < has then _ else _) _
    split
    · rename_i over
      have over : due.val < has.val := over
      apply WP.spec_bind (Slice.index_usize_spec row i hi)
      intro w hw'
      simp only [lift, bind_ok]
      cases e : sum.checked_add w with
      | none => simp
      | some more =>
      simp only
      apply WP.spec_bind (next_ (len ▸ hi) most)
      intro j hj
      simp only [WP.spec_ok]
      refine ⟨len ▸ hi, hj, ?_⟩
      rw [Finset.sum_range_succ, ite_eq_left (by omega), checked_add_ e, so_far, hw',
        row_at hw hi]
    · rename_i over
      have over : ¬ due.val < has.val := over
      apply WP.spec_bind (next_ (len ▸ hi) most)
      intro j hj
      simp only [WP.spec_ok]
      refine ⟨len ▸ hi, hj, ?_⟩
      rw [Finset.sum_range_succ, ite_eq_right (by omega), so_far, Nat.add_zero]
  · rename_i ge
    have ge : row.val.length ≤ i.val := by simpa using ge
    simp only [WP.spec_ok]
    rintro v e
    cases e
    rw [so_far, show i.val = c.benchmark.val.length by omega]
    rfl

private theorem row_holding (s : ℕ) (hs : s < c.of.val.length) :
    Row_ (c.of.val[s]).val (holding c s) := by
  intro k
  simp [holding, List.getElem?_eq_getElem hs]

private theorem excess_moved_spec {st : Slice (U128 × U128)}
    (hs : Stands o c c.stock.val sold st.val) :
    excess_moved c st ⦃ r => ∀ m, r = some m → Row_ m.val (removes o c sold) ⦄ := by
  unfold excess_moved
  simp only
  apply WP.spec_bind (share_over_spec (weight := target c)
    (by rw [deref_val]; exact fun _ => rfl) hs)
  rintro (_ | replaced) hr
  · simp
  simp only
  unfold excess_moved_loop
  refine WP.spec_mono (listed (n := c.of.val.length)
    (fun s (x : U64) => x.val = removes o c sold s) _ ?_) ?_
  · intro m s le size
    simp only [excess_moved_loop.body]
    split
    · rename_i lt
      have hi : s.val < c.of.val.length := by simpa using lt
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec c.of s hi)
      intro row hrow
      apply WP.spec_bind (share_over_spec (weight := holding c s.val)
        (by rw [deref_val, hrow]; exact row_holding s.val hi) hs)
      rintro (_ | share) hv
      · simp
      simp only [lift, bind_ok]
      apply WP.spec_bind (push_ size hi c.of.property _)
      intro m' hm
      apply WP.spec_bind (next_ hi c.of.property)
      intro s' hs'
      simp only [WP.spec_ok]
      refine ⟨hi, hs', _, hm, ?_⟩
      rw [clipped, hv share rfl, hr replaced rfl, removes, ite_eq_left hi]
    · rename_i ge
      simp only [WP.spec_ok]
      exact ⟨by simpa using ge, by trivial⟩
  · intro r h m e
    obtain ⟨size, each⟩ := h m e
    exact row_of size each fun j hj => ite_eq_right (by omega)

private theorem company_moved_spec (k : Usize) (over : Bool) :
    company_moved c k over ⦃ r => ∀ m, r = some m → Row_ m.val (moves c k.val (over = true)) ⦄ := by
  unfold company_moved
  extract_lets l
  split
  · simp
  rename_i hk
  have hk : k.val < c.benchmark.val.length := by simpa [l] using hk
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec c.benchmark k hk)
  intro replaced hr
  have hr : replaced.val = target c k.val := by simp [target, List.getElem?_eq_getElem hk, hr]
  unfold company_moved_loop
  refine WP.spec_mono (listed (n := c.of.val.length)
    (fun s (x : U64) => x.val = moves c k.val (over = true) s) _ ?_) ?_
  · intro m s le size
    simp only [company_moved_loop.body]
    split
    · rename_i lt
      have hi : s.val < c.of.val.length := by simpa using lt
      apply WP.spec_bind (weight_of_spec c s k)
      rintro (_ | share) hv
      · simp
      simp only
      have way : toward share replaced over ⦃ x => x.val = moves c k.val (over = true) s.val ⦄ := by
        unfold toward moves
        rw [ite_eq_left hi, ← hr, ← (hv share rfl).2]
        split <;> simp only [WP.spec_ok, clipped]
      apply WP.spec_bind way
      intro x hx
      apply WP.spec_bind (push_ size hi c.of.property _)
      intro m' hm
      apply WP.spec_bind (next_ hi c.of.property)
      intro s' hs'
      simp only [WP.spec_ok]
      exact ⟨hi, hs', _, hm, hx⟩
    · rename_i ge
      simp only [WP.spec_ok]
      exact ⟨by simpa using ge, by trivial⟩
  · intro r h m e
    obtain ⟨size, each⟩ := h m e
    exact row_of size each fun j hj => ite_eq_right (by omega)

variable {move : ℕ → ℕ}

private theorem candidate_spec {x : Offer} {unit floor trading : U64} {m : Slice U64}
    (hm : Row_ m.val move) :
    candidate x unit m floor trading ⦃ r =>
      (r = none → ¬ CanMove unit.val move floor.val trading.val x) ∧
      ∀ cost by_, r = some (cost, by_) → CanMove unit.val move floor.val trading.val x ∧
        cost.val = x.rank.distance.val + trading.val ∧ by_.val = move x.security.val ⦄ := by
  unfold candidate
  split
  · rename_i few
    have few : x.left.val < unit.val := few
    simp only [WP.spec_ok]
    exact ⟨fun _ h => by have := h.1; omega, by simp⟩
  rename_i enough
  have enough : ¬ x.left.val < unit.val := enough
  extract_lets l
  split
  · rename_i out
    have out : m.val.length ≤ x.security.val := by simpa [l] using out
    have := hm x.security.val
    rw [List.getElem?_eq_none out] at this
    simp only [WP.spec_ok]
    exact ⟨fun _ h => by have := h.2.1; simp at *; omega, by simp⟩
  rename_i in_
  have in_ : x.security.val < m.val.length := by simpa [l] using in_
  apply WP.spec_bind (Slice.index_usize_spec m x.security in_)
  intro by_ hb
  have hb : by_.val = move x.security.val := by rw [hb]; exact row_at hm in_
  split
  · rename_i z
    simp only [WP.spec_ok]
    exact ⟨fun _ h => by have := h.2.1; rw [← hb, z] at this; simp at this, by simp⟩
  rename_i nz
  have nz : by_.val ≠ 0 := fun h => nz (UScalar.eq_of_val_eq (by simpa using h))
  split
  · rename_i few
    have few : by_.val < floor.val := few
    simp only [WP.spec_ok]
    exact ⟨fun _ h => by have := h.2.2.1; omega, by simp⟩
  rename_i reach
  have reach : ¬ by_.val < floor.val := reach
  simp only [lift, bind_ok]
  have total := U128.checked_add_bv_spec x.rank.distance (UScalar.cast .U128 trading)
  cases e : x.rank.distance.checked_add (UScalar.cast .U128 trading) with
  | none =>
    rw [e] at total
    simp only [WP.spec_ok]
    refine ⟨fun _ h => ?_, by simp⟩
    have := h.2.2.2
    simp only [U64.cast_U128_val_eq] at total
    have : U64.max ≤ U128.max := by scalar_tac
    omega
  | some cost =>
  rw [e] at total
  have total := total.2.1
  simp only [U64.cast_U128_val_eq] at total
  simp only
  apply WP.spec_bind (narrow_spec_iff cost)
  rintro (_ | cost') hc
  · simp only [WP.spec_ok]
    exact ⟨fun _ h => by have := h.2.2.2; have := hc.1 rfl; omega, by simp⟩
  simp only [WP.spec_ok]
  refine ⟨by simp, ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  have := hc.2 cost' rfl
  exact ⟨⟨by omega, by omega, by omega, by scalar_tac⟩, by omega, hb⟩

/-- Of three costs for three moves, the first below the second and the second no more
than the third. -/
private theorem cross {a b c x y z : ℕ} (h1 : a * y < b * x) (h2 : b * z ≤ c * y)
    (hz : 0 < z) : a * z < c * x := by
  have : a * z * y < c * x * y := by
    calc a * z * y = a * y * z := by ring
      _ < b * x * z := Nat.mul_lt_mul_of_pos_right h1 hz
      _ = b * z * x := by ring
      _ ≤ c * y * x := Nat.mul_le_mul_right _ h2
      _ = c * x * y := by ring
  exact lt_of_mul_lt_mul_right this (Nat.zero_le _)

/-- `best` is the cheapest of the first `i` that can be sold, with its cost and its move. -/
private def Best (can : Fin n → Prop) (cost by_ : Fin n → ℕ) (i : ℕ) :
    Option (Usize × U64 × U64) → Prop
  | none => ∀ a : Fin n, a.val < i → ¬ can a
  | some (j, x, y) => ∃ h : j.val < n, j.val < i ∧ can ⟨j.val, h⟩ ∧
      x.val = cost ⟨j.val, h⟩ ∧ y.val = by_ ⟨j.val, h⟩ ∧
      (∀ b < (⟨j.val, h⟩ : Fin n), can b → cost ⟨j.val, h⟩ * by_ b < cost b * by_ ⟨j.val, h⟩) ∧
      ∀ b : Fin n, b.val < i → can b → cost ⟨j.val, h⟩ * by_ b ≤ cost b * by_ ⟨j.val, h⟩

private theorem cheapest_spec {offers : Slice Offer} (ho : Reads offers o)
    {unit floor trading : U64} {m : Slice U64} (hm : Row_ m.val move) :
    cheapest offers unit m floor trading ⦃ r =>
      (r = none → ∀ a, ¬ CanMove unit.val move floor.val trading.val (o a)) ∧
      ∀ at_ cost by_, r = some (at_, cost, by_) → ∃ h : at_.val < n,
        Cheapest o unit.val move floor.val trading.val ⟨at_.val, h⟩ ∧
        cost.val = (o ⟨at_.val, h⟩).rank.distance.val + trading.val ∧
        by_.val = move (o ⟨at_.val, h⟩).security.val ⦄ := by
  obtain ⟨rfl, -⟩ := id ho
  obtain rfl := reads_eq ho
  let o := lotsOf offers
  let C := fun a => CanMove unit.val move floor.val trading.val (o a)
  let cost := fun a => (o a).rank.distance.val + trading.val
  let by_ := fun a => move (o a).security.val
  unfold cheapest cheapest_loop
  apply down (n := offers.val.length) (Best C cost by_)
  · simp [Best]
  intro best i le so_far
  simp only [cheapest_loop.body]
  split
  · rename_i lt
    have hi : i.val < offers.val.length := by simpa using lt
    apply WP.spec_bind (lot_at hi)
    rintro lot rfl
    apply WP.spec_bind (candidate_spec hm)
    intro found hf
    let I : Fin offers.val.length := ⟨i.val, hi⟩
    have last : ∀ b : Fin offers.val.length, b.val < i.val + 1 → b.val < i.val ∨ b = I :=
      fun b hb => (Nat.lt_succ_iff_lt_or_eq.mp hb).imp_right fun e => Fin.ext e
    have keep : ¬ C I → Best C cost by_ (i.val + 1) best := by
      intro no
      rcases best with _ | ⟨j, x, y⟩
      · intro a ha
        rcases last a ha with l | rfl
        · exact so_far a l
        · exact no
      · obtain ⟨h, ji, cj, hx, hy, before, least⟩ := so_far
        refine ⟨h, by omega, cj, hx, hy, before, fun b hb cb => ?_⟩
        rcases last b hb with l | rfl
        · exact least b l cb
        · exact absurd cb no
    have better : cheaper best i found ⦃ Best C cost by_ (i.val + 1) ⦄ := by
      unfold cheaper
      rcases found with _ | ⟨x', y'⟩
      · simp only [WP.spec_ok]
        exact keep (hf.1 rfl)
      obtain ⟨ci, hx', hy'⟩ := hf.2 x' y' rfl
      replace ci : C I := ci
      rcases best with _ | ⟨j, x, y⟩
      · show WP.spec (ok (some (i, x', y'))) _
        simp only [WP.spec_ok]
        refine ⟨hi, by omega, ci, hx', hy', fun b lt cb => absurd cb (so_far b lt), ?_⟩
        intro b hb cb
        rcases last b hb with l | rfl
        · exact absurd cb (so_far b l)
        · exact le_refl _
      obtain ⟨h, ji, cj, hx, hy, before, least⟩ := so_far
      simp only [lift, bind_ok]
      apply WP.spec_bind (product_spec x' y)
      intro p hp
      apply WP.spec_bind (product_spec x y')
      intro q hq
      rw [hx', hy] at hp
      rw [hx, hy'] at hq
      split
      · rename_i less
        have less : p.val < q.val := less
        rw [hp, hq] at less
        have all : ∀ b : Fin offers.val.length, b.val < i.val → C b →
            cost I * by_ b < cost b * by_ I := fun b l cb =>
          cross less (least b l cb) cb.2.1
        simp only [WP.spec_ok]
        refine ⟨hi, by omega, ci, hx', hy', fun b lt cb => all b lt cb, ?_⟩
        intro b hb cb
        rcases last b hb with l | rfl
        · exact (all b l cb).le
        · exact le_refl _
      · rename_i more
        have more : ¬ p.val < q.val := more
        rw [hp, hq] at more
        simp only [WP.spec_ok]
        refine ⟨h, by omega, cj, hx, hy, before, fun b hb cb => ?_⟩
        rcases last b hb with l | rfl
        · exact least b l cb
        · exact not_lt.mp more
    apply WP.spec_bind better
    intro best' hb
    apply WP.spec_bind (next_ hi offers.property)
    intro i' hi'
    simp only [WP.spec_ok]
    exact ⟨hi, hi', hb⟩
  · rename_i ge
    have ge : offers.val.length ≤ i.val := by simpa using ge
    simp only [WP.spec_ok]
    constructor
    · rintro rfl a
      exact so_far a (by have := a.isLt; omega)
    · rintro j x y rfl
      obtain ⟨h, -, cj, hx, hy, before, least⟩ := so_far
      exact ⟨h, ⟨cj, before, fun b cb => least b (by have := b.isLt; omega) cb⟩, hx, hy⟩

theorem zeros (n : ℕ) :
    (takenOf (List.replicate n 0#u64) : Fin n → ℕ) = fun _ => 0 := by
  funext a
  simp [takenOf]

private theorem up_is (figure per : U128) (pos : 0 < per.val) :
    up figure per ⦃ r => r.val = overUp figure.val per.val ⦄ := by
  unfold up overUp
  have rest_ := Nat.mod_lt figure.val pos
  apply WP.spec_bind (U128.div_spec figure (by omega))
  intro d hd
  apply WP.spec_bind (U128.rem_spec figure (by omega))
  intro m hm
  split
  · rename_i z
    have z : m.val = 0 := by simp [z]
    simp only [WP.spec_ok]
    rw [ite_eq_left (by omega), hd, Nat.add_zero]
  · rename_i z
    have z : m.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq (by simpa using h))
    have two : 2 ≤ per.val := by omega
    have half : d.val * 2 ≤ figure.val := by
      rw [hd]
      exact (Nat.mul_le_mul_left _ two).trans (Nat.div_mul_le_self _ _)
    have top := figure.hBounds
    refine WP.spec_mono (U128.add_spec (x := d) (y := 1#u128) (by scalar_tac)) fun k hk => ?_
    rw [ite_eq_right (by omega), hk, hd]
    rfl

private theorem shares_worth_spec (x : Offer) (unit : U64) (worth_ : U128) :
    shares_worth x unit worth_ ⦃ r => ∀ v, r = some v → 0 < unit.val ∧
      v.val = min (overUp worth_.val (x.price.val * unit.val)) (x.left.val / unit.val) ⦄ := by
  unfold shares_worth
  split
  · simp
  rename_i nz
  have nz : unit.val ≠ 0 := fun h => nz (UScalar.eq_of_val_eq (by simpa using h))
  simp only [lift, bind_ok]
  cases e : x.price.checked_mul (UScalar.cast .U128 unit) with
  | none => simp
  | some each =>
  have he := times128 e
  simp only [U64.cast_U128_val_eq] at he
  simp only
  split
  · simp
  rename_i ez
  have ez : each.val ≠ 0 := fun h => ez (UScalar.eq_of_val_eq (by simpa using h))
  apply WP.spec_bind (U64.div_spec x.left (by omega))
  intro all hall
  apply WP.spec_bind (up_is worth_ each (by omega))
  intro least hl
  rw [he] at hl
  have cast_ : (UScalar.cast .U128 all).val = all.val := by simp
  split
  · rename_i lt
    have lt : least.val < (UScalar.cast .U128 all).val := lt
    rw [cast_] at lt
    simp only [WP.spec_ok]
    rintro v e'
    cases e'
    refine ⟨by omega, ?_⟩
    have small : (UScalar.cast .U64 least).val = least.val := by
      have := UScalar.cast_inBounds_spec .U64 least (by scalar_tac)
      rwa [lift, WP.spec_ok] at this
    rw [small]
    omega
  · rename_i ge
    have ge : ¬ least.val < (UScalar.cast .U128 all).val := ge
    rw [cast_] at ge
    simp only [WP.spec_ok]
    rintro v e'
    cases e'
    omega

/-- How many more units the sales could count, which every sale brings down. -/
private def room (n : ℕ) (sold : List U64) : ℕ := ∑ a : Fin n, (U64.max - takenOf sold a)

private theorem sell_one_spec {left : Slice Offer} {sold : Slice U64} (at_ : Usize) (unit : U64)
    (worth_ : U128) (ho : Reads left (leftOf o (takenOf sold.val))) :
    sell_one left unit sold at_ worth_ ⦃ r => ∀ s, r = some s →
      s.val.length = n ∧ room n s.val < room n sold.val ∧
      ∀ h : at_.val < n, takenOf s.val =
        sellOne o unit.val (takenOf sold.val) ⟨at_.val, h⟩ worth_.val ⦄ := by
  obtain ⟨rfl, -⟩ := id ho
  have ho := reads_eq ho
  unfold sell_one
  extract_lets l
  split
  · simp
  rename_i hi
  have hi : at_.val < left.val.length := by simpa [l] using hi
  let A : Fin left.val.length := ⟨at_.val, hi⟩
  apply WP.spec_bind (lot_at hi)
  rintro lot rfl
  apply WP.spec_bind (shares_worth_spec _ unit worth_)
  rintro (_ | count) hc
  · simp
  obtain ⟨pos, hc⟩ := hc count rfl
  rw [← ho, left_of] at hc
  simp only
  split
  · simp
  rename_i nz
  have nz : count.val ≠ 0 := fun h => nz (UScalar.eq_of_val_eq (by simpa using h))
  apply WP.spec_bind (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 _ rfl)
  rintro taken ⟨ht, -⟩
  have size : taken.val.length = left.val.length := by simp [ht, l]
  rw [alloc.vec.Vec.index_mut_slice_index]
  apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec taken at_ (by
    show at_.val < taken.val.length; omega))
  rintro ⟨was, back⟩ ⟨-, rfl⟩
  apply WP.spec_bind (units_sold_spec left unit _)
  rintro (_ | more) ⟨hm, -⟩
  · simp
  obtain ⟨-, len, hm⟩ := hm more rfl
  simp only
  refine WP.spec_mono (with_spec sold _) ?_
  rintro r h s e
  obtain ⟨l1, l2, each⟩ := h s e
  rw [deref_val, len] at l1
  have put : (takenOf (alloc.vec.Vec.deref (taken.set at_ count)).val :
      Fin left.val.length → ℕ) = fun d => if d = A then count.val else 0 := by
    funext d
    rw [deref_val]
    simp only [takenOf, alloc.vec.Vec.set_val_eq, List.getElem?_set, ht]
    by_cases h : d = A
    · subst h
      simp [A, l, hi]
    · have : ¬ at_.val = d.val := fun e => h (Fin.ext e.symm)
      have := d.isLt
      simp [*, l]
  have sum : ∀ a : Fin left.val.length, takenOf s.val a = takenOf sold.val a +
      unitsOf (lotsOf left) unit.val (fun d => if d = A then count.val else 0) a := by
    intro a
    rw [← put, ← hm a]
    have := each a.val
    rwa [deref_val] at this
  have grows : takenOf sold.val A < takenOf s.val A := by
    rw [sum A]
    unfold unitsOf
    split
    · have : (lotsOf left A).left.val = (o A).left.val - takenOf sold.val A := by
        rw [← ho, left_of]
      have full : count.val ≤ ((o A).left.val - takenOf sold.val A) / unit.val := by
        rw [hc]; exact min_le_right _ _
      have : ((o A).left.val - takenOf sold.val A) ≠ 0 := fun z => by
        rw [z, Nat.zero_div] at full; omega
      omega
    · have := Nat.mul_pos (Nat.pos_of_ne_zero nz) pos
      simp only [ite_true]
      omega
  refine ⟨by omega, Finset.sum_lt_sum (fun a _ => ?_) ⟨A, Finset.mem_univ _, ?_⟩, fun h => ?_⟩
  · have := sum a
    omega
  · have : takenOf s.val A ≤ U64.max := by unfold takenOf; scalar_tac
    omega
  · funext a
    rw [sum a, ← ho]
    unfold sellOne
    rw [hc]
    rfl

private theorem within_spec (cost moved : U64) (price : Option U64) :
    within cost moved price ⦃ b => b = true ↔
      ∀ p ∈ price.map (·.val), cost.val * whole ≤ p * moved.val ⦄ := by
  unfold within
  rcases price with _ | price
  · simp
  simp only [lift, bind_ok]
  apply WP.spec_bind (product_spec cost WHOLE)
  intro p hp
  apply WP.spec_bind (product_spec price moved)
  intro q hq
  simp only [WP.spec_ok, decide_eq_true_eq, Option.map_some, Option.mem_some_iff,
    forall_eq']
  rw [UScalar.le_equiv, hp, hq]
  simp [WHOLE, whole]

private theorem most_val : (core.num.U128.MAX).val = U128.max := by
  simp [core.num.U128.MAX, U128.rMax, U128.max, U128.numBits]

private theorem excess_worth_spec {st : Slice (U128 × U128)} (s : Usize)
    (hs : Stands o c c.stock.val sold st.val) :
    excess_worth c s st ⦃ r => ∀ w, r = some w → ∀ rest ≤ U128.max,
      min w.val rest = excessWorth o c sold s.val rest ⦄ := by
  unfold excess_worth
  extract_lets l
  split
  · simp
  rename_i hi
  have hi : s.val < c.direct.val.length := by simpa [l] using hi
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec c.direct s hi)
  intro d hd
  have at_ : (c.direct.val[s.val]?).getD none = d := by
    rw [List.getElem?_eq_getElem hi, hd]; rfl
  rcases d with _ | k
  · simp only [WP.spec_ok]
    rintro w e rest le
    cases e
    simp only [excessWorth, at_, most_val]
    omega
  simp only
  split
  · simp
  rename_i hk
  have hk : k.val < st.val.length := not_le.mp hk
  apply WP.spec_bind (Slice.index_usize_spec st k hk)
  rintro ⟨has, due⟩ hx
  have diff := hs.2 k.val _ (List.getElem?_eq_getElem hk)
  rw [← hx] at diff
  simp only at diff
  simp only [lift, bind_ok]
  apply WP.spec_bind (up_is _ (UScalar.cast .U128 WHOLE) (by simp [WHOLE]))
  intro u hu
  simp only [WP.spec_ok]
  rintro w e rest le
  have hw := times128 e
  simp only [excessWorth, at_]
  rw [hw, hu, cent_val, ← diff, clipped128]
  congr 3
  · omega
  · simp [WHOLE, whole]

end Translated

/-- What a step leaves for the next. -/
private theorem excess_step_spec (c : Companies) (t : Terms) (offers : Slice Offer) (unit : U64)
    (need : U128) (price : Option U64) (sold : Slice U64) :
    excess_step c t offers unit (need, price) sold ⦃ r =>
      (r = some none → ∀ s', ¬ ExcessStep (lotsOf offers) c unit.val t need.val
        (price.map (·.val)) (takenOf sold.val) s') ∧
      ∀ s : alloc.vec.Vec U64, r = some (some s) → s.val.length = offers.val.length ∧
        room offers.val.length s.val < room offers.val.length sold.val ∧
        ExcessStep (lotsOf offers) c unit.val t need.val (price.map (·.val))
          (takenOf sold.val) (takenOf s.val) ⦄ := by
  unfold excess_step
  simp only
  apply WP.spec_bind (worth_all_spec offers sold)
  rintro (_ | worth_) hw
  · simp
  have hw := hw worth_ rfl
  simp only
  split
  · rename_i enough
    have enough : need.val ≤ worth_.val := enough
    simp only [WP.spec_ok]
    exact ⟨fun _ s' h => by have := h.1; omega, by simp⟩
  rename_i short
  have short : worth_.val < need.val := not_le.mp short
  apply WP.spec_bind (U128.sub_spec (x := need) (y := worth_) short.le)
  rintro wanted ⟨hwant, -⟩
  apply WP.spec_bind (remaining_spec offers sold)
  rintro (_ | left) hl
  · simp
  obtain ⟨len, hl⟩ := hl left rfl
  simp only
  apply WP.spec_bind (standings_spec c offers sold c.stock)
  rintro (_ | st) hs
  · simp
  have hs := hs st rfl
  rw [← deref_val] at hs
  simp only
  apply WP.spec_bind (excess_moved_spec hs)
  rintro (_ | m) hm
  · simp
  have hm := hm m rfl
  rw [← deref_val] at hm
  simp only
  apply WP.spec_bind (cheapest_spec hl hm)
  rintro (_ | ⟨at_, cost, by_⟩) ⟨none_, some_⟩
  · simp only [WP.spec_ok]
    exact ⟨fun _ s' ⟨_, a, ca, _⟩ => none_ rfl a ca.can, by simp⟩
  obtain ⟨hi, ca, hcost, hby⟩ := some_ at_ cost by_ rfl
  simp only
  apply WP.spec_bind (within_spec cost by_ price)
  intro b hb
  rw [hcost, hby] at hb
  split
  · rename_i yes
    have cheap := hb.mp yes
    have hi' : at_.val < left.val.length := by rw [← deref_val, hl.1]; exact hi
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec left at_ hi')
    intro lot hlot
    have same : lot = leftOf (lotsOf offers) (takenOf sold.val) ⟨at_.val, hi⟩ := by
      rw [hlot, ← hl.2 ⟨at_.val, hi⟩]
      simp [deref_val]
    apply WP.spec_bind (excess_worth_spec lot.security hs)
    rintro (_ | most) hmost
    · simp
    have hmost := hmost most rfl wanted.val (by scalar_tac)
    simp only
    have least : (if most < wanted then ok most else ok wanted : Result U128) ⦃ w =>
        w.val = min most.val wanted.val ⦄ := by
      split <;> rename_i l
      · have l : most.val < wanted.val := l
        simp only [WP.spec_ok]; omega
      · have l : ¬ most.val < wanted.val := l
        simp only [WP.spec_ok]; omega
    apply WP.spec_bind least
    intro w hw'
    apply WP.spec_bind (sell_one_spec at_ unit w hl)
    rintro (_ | s) h
    · simp
    obtain ⟨size, less, is⟩ := h s rfl
    simp only [WP.spec_ok]
    refine ⟨by simp, ?_⟩
    rintro s' e
    cases e
    refine ⟨size, less, by omega, ⟨at_.val, hi⟩, ca, cheap, ?_⟩
    rw [is hi, hw', hmost, same, hwant, hw]
    rfl
  · rename_i no
    simp only [WP.spec_ok]
    refine ⟨fun _ s' ⟨_, a, ca', ha, _⟩ => ?_, by simp⟩
    obtain rfl := cheapest_unique ca ca'
    exact no (hb.mpr ha)

private theorem sell_excess_spec (c : Companies) (t : Terms) (offers : Slice Offer) (unit : U64)
    (need : U128) (price : Option U64) (start : alloc.vec.Vec U64)
    (size : start.val.length = offers.val.length) :
    sell_excess c t offers unit (need, price) start ⦃ r => ∀ s, r = some s →
      s.val.length = offers.val.length ∧
      Until (ExcessStep (lotsOf offers) c unit.val t need.val (price.map (·.val)))
        (takenOf start.val) (takenOf s.val) ⦄ := by
  let step := ExcessStep (lotsOf offers) c unit.val t need.val (price.map (·.val))
  unfold sell_excess sell_excess_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec U64 => room offers.val.length s.val)
    (inv := fun s : alloc.vec.Vec U64 => s.val.length = offers.val.length ∧
      ∀ e, Until step (takenOf s.val) e → Until step (takenOf start.val) e)
  · rintro s ⟨len, on⟩
    simp only [sell_excess_loop.body]
    apply WP.spec_bind (excess_step_spec c t offers unit need price _)
    rw [deref_val]
    rintro (_ | _ | more) ⟨stop, go⟩
    · simp
    · simp only [WP.spec_ok]
      rintro s' e
      cases e
      exact ⟨len, on _ (.stop (stop rfl))⟩
    · obtain ⟨len', less, one⟩ := go more rfl
      simp only [WP.spec_ok]
      exact ⟨⟨len', fun e h => on e (.next one h)⟩, less⟩
  · exact ⟨size, fun _ h => h⟩

private theorem sell_down_left {n : ℕ} {left : Slice Offer} {L : Fin n → Offer} (unit : U64)
    (need : U128) (hl : Reads left L) :
    sell_down left unit need ⦃ r => ∀ m, r = some m → m.val.length = n ∧
      SellsDown L unit.val need.val (takenOf m.val) ⦄ := by
  obtain ⟨rfl, -⟩ := id hl
  rw [reads_eq hl]
  refine WP.spec_mono (sell_down_spec left unit need) ?_
  rintro r ⟨-, h⟩ m e
  obtain ⟨h1, h2, -⟩ := h m e
  exact ⟨h1, h2⟩

private theorem sell_band_spec (c : Companies) (t : Terms) (offers : Slice Offer) (unit : U64)
    (need : U128) (start : alloc.vec.Vec U64) (size : start.val.length = offers.val.length) :
    sell_band c t offers unit need start ⦃ r => ∀ s, r = some s →
      s.val.length = offers.val.length ∧
      BandSells (lotsOf offers) c unit.val t need.val (takenOf start.val) (takenOf s.val) ⦄ := by
  unfold sell_band
  apply WP.spec_bind (sell_excess_spec c t offers unit need none start size)
  rintro (_ | first_) hf
  · simp
  obtain ⟨len, ends⟩ := hf first_ rfl
  simp only
  apply WP.spec_bind (worth_all_spec offers _)
  rintro (_ | worth_) hw
  · simp
  have hw := hw worth_ rfl
  rw [deref_val] at hw
  simp only
  split
  · rename_i enough
    have enough : need.val ≤ worth_.val := enough
    simp only [WP.spec_ok]
    rintro s e
    cases e
    exact ⟨len, _, ends, Or.inl ⟨by omega, rfl⟩⟩
  rename_i short
  have short : worth_.val < need.val := not_le.mp short
  apply WP.spec_bind (remaining_spec offers _)
  rw [deref_val]
  rintro (_ | left) hl
  · simp
  obtain ⟨-, hl⟩ := hl left rfl
  simp only
  apply WP.spec_bind (U128.sub_spec (x := need) (y := worth_) short.le)
  rintro wanted ⟨hwant, -⟩
  apply WP.spec_bind (sell_down_left unit wanted hl)
  rintro (_ | more) hm
  · simp
  obtain ⟨len', sells⟩ := hm more rfl
  simp only
  refine WP.spec_mono (with_spec _ _) ?_
  rintro r h s e
  obtain ⟨-, l2, each⟩ := h s e
  rw [deref_val] at l2 each
  rw [deref_val] at each
  rw [hwant, hw] at sells
  exact ⟨by omega, _, ends, Or.inr ⟨by omega, _, sells, funext fun a => each a.val⟩⟩

private theorem worths_spec (offers : Slice Offer) (sold : Slice U64) (m : Usize) :
    worths offers sold m ⦃ r => ∀ v, r = some v → v.val.length = m.val ∧
      ∀ (s : ℕ) (x : U128), v.val[s]? = some x →
        x.val = worthOf (lotsOf offers) (takenOf sold.val) s ⦄ := by
  unfold worths
  apply WP.spec_bind (by_security_spec offers sold m)
  rintro (_ | orders) hall
  · simp
  obtain ⟨known, each⟩ := hall orders rfl
  simp only
  apply WP.spec_bind (Pₘ := fun v : alloc.vec.Vec U128 => v.val.length = m.val ∧
    ∀ (s : ℕ) x, v.val[s]? = some x → x.val = worthOf (lotsOf offers) (takenOf sold.val) s)
  · unfold worths_loop
    apply down (n := m.val) (fun i (v : alloc.vec.Vec U128) => v.val.length = i ∧
      ∀ (s : ℕ) x, v.val[s]? = some x → x.val = worthOf (lotsOf offers) (takenOf sold.val) s)
    · simp
    rintro v s le ⟨size, so_far⟩
    simp only [worths_loop.body]
    split
    · rename_i lt
      have hs : s.val < orders.val.length := by simpa using lt
      rw [alloc.vec.Vec.index_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec orders s hs)
      intro y hy
      apply WP.spec_bind (push_ size hs orders.property _)
      intro v' hv
      apply WP.spec_bind (next_ hs orders.property)
      intro s' hs'
      simp only [WP.spec_ok]
      refine ⟨known ▸ hs, hs', by simp [hv, size], fun j x h => ?_⟩
      rw [hv] at h
      rcases pushed_at size h with h | ⟨rfl, rfl⟩
      · exact so_far j x h
      · exact each _ y (by rw [List.getElem?_eq_getElem hs, hy])
    · rename_i ge
      have ge : orders.val.length ≤ s.val := by simpa using ge
      simp only [WP.spec_ok]
      exact ⟨by omega, so_far⟩
  rintro v h
  simp only [WP.spec_ok]
  rintro w e
  cases e
  exact h

private theorem kept_spec (offers : Slice Offer) (sold : Slice U64) (worths : Slice U128)
    (order : U128) (i : Usize) (hi : i.val < offers.val.length)
    (known : ∀ (s : ℕ) (x : U128), worths.val[s]? = some x →
      x.val = worthOf (lotsOf offers) (takenOf sold.val) s) :
    kept offers sold worths order i ⦃ r => ∀ y, r = some y → y.val = withoutSmall (lotsOf offers)
      (takenOf sold.val) order.val ⟨i.val, hi⟩ ⦄ := by
  unfold kept
  extract_lets l l'
  split
  · simp
  split
  · simp
  rename_i hs
  have hs : i.val < sold.val.length := not_le.mp hs
  apply WP.spec_bind (lot_at hi)
  rintro lot rfl
  split
  · simp
  rename_i hw
  have hw : (lotsOf offers ⟨i.val, hi⟩).security.val < worths.val.length := not_le.mp hw
  apply WP.spec_bind (Slice.index_usize_spec worths _ hw)
  intro w e
  have e := known _ w (by rw [List.getElem?_eq_getElem hw, e])
  unfold withoutSmall
  rw [← e]
  split <;> rename_i lt
  · have lt : w.val < order.val := lt
    simp only [WP.spec_ok]
    rintro y e
    cases e
    rw [ite_eq_left lt]; rfl
  · have lt : ¬ w.val < order.val := lt
    apply WP.spec_bind (Slice.index_usize_spec sold i hs)
    intro x hx
    simp only [WP.spec_ok]
    rintro y e
    cases e
    rw [ite_eq_right lt]
    simp [takenOf, List.getElem?_eq_getElem hs, hx]

private theorem without_small_spec (offers : Slice Offer) (sold : Slice U64) (order : U128)
    (m : Usize) : without_small offers sold order m ⦃ r => ∀ s, r = some s →
      s.val.length = offers.val.length ∧ takenOf s.val =
        withoutSmall (lotsOf offers) (takenOf sold.val) order.val ⦄ := by
  unfold without_small
  apply WP.spec_bind (worths_spec offers sold m)
  rintro (_ | worths_) hw
  · simp
  obtain ⟨-, hw⟩ := hw worths_ rfl
  simp only
  unfold without_small_loop
  refine WP.spec_mono (listed (n := offers.val.length) (fun j (x : U64) =>
    ∀ h : j < offers.val.length, x.val =
      withoutSmall (lotsOf offers) (takenOf sold.val) order.val ⟨j, h⟩) _ ?_) ?_
  · intro v i le size
    simp only [without_small_loop.body]
    split
    · rename_i lt
      have hi : i.val < offers.val.length := by simpa using lt
      apply WP.spec_bind (kept_spec offers sold _ order i hi (by rw [deref_val]; exact hw))
      rintro (_ | y) hy
      · simp
      simp only
      apply WP.spec_bind (push_ size hi offers.property _)
      intro v' hv
      apply WP.spec_bind (next_ hi offers.property)
      intro i' hi'
      simp only [WP.spec_ok]
      exact ⟨hi, hi', _, hv, fun _ => hy y rfl⟩
    · rename_i ge
      simp only [WP.spec_ok]
      exact ⟨by simpa using ge, by trivial⟩
  · intro r h s e
    obtain ⟨size, each⟩ := h s e
    refine ⟨size, funext fun a => ?_⟩
    have ha : a.val < s.val.length := by rw [size]; exact a.isLt
    rw [← each a.val _ (List.getElem?_eq_getElem ha) a.isLt]
    simp [takenOf, List.getElem?_eq_getElem ha]

/-- The lots of the securities that `worths` marks, and that it knows every security. -/
private theorem only_spec (offers : Slice Offer) (worths : Slice U128) (meant : ℕ → Prop)
    [DecidablePred meant] (marks : ∀ (s : ℕ) (x : U128), worths.val[s]? = some x →
      (0 < x.val ↔ meant s)) :
    «only» offers worths ⦃ r => ∀ v, r = some v →
      Reads (alloc.vec.Vec.deref v) (onlyOf (lotsOf offers) meant) ∧
      ∀ a, (lotsOf offers a).security.val < worths.val.length ⦄ := by
  unfold «only» only_loop
  refine WP.spec_mono (listed (n := offers.val.length) (fun j (x : Offer) =>
    ∀ h : j < offers.val.length, x = onlyOf (lotsOf offers) meant ⟨j, h⟩ ∧
      (lotsOf offers ⟨j, h⟩).security.val < worths.val.length) _ ?_) ?_
  · intro v i le size
    simp only [only_loop.body]
    split
    · rename_i lt
      have hi : i.val < offers.val.length := by simpa using lt
      apply WP.spec_bind (lot_at hi)
      rintro lot rfl
      split
      · simp
      rename_i known
      have known : (lotsOf offers ⟨i.val, hi⟩).security.val < worths.val.length := not_le.mp known
      apply WP.spec_bind (Slice.index_usize_spec worths _ known)
      intro w hw
      have mark := marks _ w (by rw [List.getElem?_eq_getElem known, hw])
      have one : ∀ y : Offer, (0 < w.val ↔ meant y.security.val) → stays y (w > 0#u128) ⦃ x =>
          x = { y with left := if meant y.security.val then y.left else 0#u64 } ⦄ := by
        intro y mark
        unfold stays
        by_cases m : meant y.security.val
        · have : w > 0#u128 := mark.mpr m
          simp [this, m]
        · have : ¬ w > 0#u128 := fun h => m (mark.mp h)
          simp [this, m]
      apply WP.spec_bind (one _ mark)
      intro x hx
      apply WP.spec_bind (push_ size hi offers.property _)
      intro v' hv
      apply WP.spec_bind (next_ hi offers.property)
      intro i' hi'
      simp only [WP.spec_ok]
      exact ⟨hi, hi', x, hv, fun _ => ⟨hx, known⟩⟩
    · rename_i ge
      simp only [WP.spec_ok]
      exact ⟨by simpa using ge, by trivial⟩
  · intro r h v e
    obtain ⟨size, each⟩ := h v e
    refine ⟨⟨by rw [deref_val]; exact size, fun a => ?_⟩,
      fun a => (each a.val _ (List.getElem?_eq_getElem (by omega)) a.isLt).2⟩
    have := (each a.val _ (List.getElem?_eq_getElem (by omega)) a.isLt).1
    simpa only [deref_val] using this

private theorem lefts_spec (offers : Slice Offer) :
    lefts offers ⦃ v => v.val.length = offers.val.length ∧
      takenOf v.val = fun a => (lotsOf offers a).left.val ⦄ := by
  unfold lefts lefts_loop
  apply down (n := offers.val.length) (fun i (v : alloc.vec.Vec U64) =>
    v.val = (offers.val.take i).map (·.left))
  · simp
  intro v i le so_far
  simp only [lefts_loop.body]
  split
  · rename_i lt
    have hi : i.val < offers.val.length := by simpa using lt
    apply WP.spec_bind (Slice.index_usize_spec offers i hi)
    intro x hx
    apply WP.spec_bind (push_ (by rw [so_far]; simp; omega) hi offers.property _)
    intro v' hv
    apply WP.spec_bind (next_ hi offers.property)
    intro i' hi'
    simp only [WP.spec_ok]
    refine ⟨hi, hi', ?_⟩
    rw [hv, so_far, List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, hx]
    rfl
  · rename_i ge
    simp only [WP.spec_ok]
    rw [so_far, List.take_of_length_le (by simpa using ge)]
    refine ⟨by simp, funext fun a => ?_⟩
    simp [takenOf, lotsOf]

/-- What the scan for the security that brings the most has found of the first `i` lots. -/
private def Foremost {n : ℕ} (o : Fin n → Offer) (g : ℕ → ℕ) (i : ℕ) :
    Option (Usize × U128) → Prop
  | none => ∀ a, a.val < i → 0 < (o a).left.val → g (o a).security.val = 0
  | some (s, m) => 0 < m.val ∧ ∃ a, a.val < i ∧ 0 < (o a).left.val ∧ s = (o a).security ∧
      m.val = g s.val ∧ (∀ b < a, 0 < (o b).left.val → g (o b).security.val < m.val) ∧
      ∀ b, b.val < i → 0 < (o b).left.val → g (o b).security.val ≤ m.val

private theorem more_spec (best : Option (Usize × U128)) (s : Usize) (x : U128) :
    more_of best s x ⦃ r => r =
      if (best.elim 0 fun p => p.2.val) < x.val then some (s, x) else best ⦄ := by
  unfold more_of
  rcases best with _ | ⟨s', m⟩
  · by_cases h : 0 < x.val <;> simp [h]
  · by_cases h : m.val < x.val <;> simp [h]

private theorem brings_most_spec (offers : Slice Offer) (all gone_ : Slice U128) (need : U128)
    (basket : Fin offers.val.length → ℕ) (size : all.val.length = gone_.val.length)
    (known : ∀ a, (lotsOf offers a).security.val < gone_.val.length)
    (hall : ∀ (s : ℕ) (x : U128), all.val[s]? = some x →
      x.val = worthOf (lotsOf offers) (fun a => (lotsOf offers a).left.val) s)
    (hgone : ∀ (s : ℕ) (x : U128), gone_.val[s]? = some x →
      x.val = worthOf (lotsOf offers) basket s) :
    brings_most offers all gone_ need ⦃ r =>
      Foremost (lotsOf offers) (brings (lotsOf offers) basket need.val) offers.val.length r ⦄ := by
  let g := brings (lotsOf offers) basket need.val
  unfold brings_most brings_most_loop
  apply down (n := offers.val.length) (Foremost (lotsOf offers) g)
  · intro a h
    exact absurd h (Nat.not_lt_zero _)
  intro best i le so_far
  simp only [brings_most_loop.body]
  split
  swap
  · rename_i ge
    have ge : offers.val.length ≤ i.val := by simpa using ge
    simp only [WP.spec_ok]
    rwa [show i.val = offers.val.length by omega] at so_far
  rename_i lt
  have hi : i.val < offers.val.length := by simpa using lt
  let A : Fin offers.val.length := ⟨i.val, hi⟩
  apply WP.spec_bind (lot_at hi)
  rintro lot rfl
  have k := known A
  have k' : (lotsOf offers A).security.val < all.val.length := size ▸ k
  have upto : ∀ {b : Fin offers.val.length}, b.val < i.val + 1 → b.val < i.val ∨ b = A :=
    fun h => (Nat.lt_succ_iff_lt_or_eq.mp h).imp_right fun e => Fin.ext e
  apply WP.spec_bind (Pₘ := Foremost (lotsOf offers) g (i.val + 1))
  · by_cases has : 0 < (lotsOf offers A).left.val
    swap
    · rw [ite_eq_right (show ¬ (lotsOf offers A).left > 0#u64 from has)]
      simp only [WP.spec_ok]
      rcases best with _ | ⟨s, m⟩
      · intro b lt left
        rcases upto lt with l | rfl
        · exact so_far b l left
        · exact absurd left has
      · obtain ⟨pos, a, la, ha, e, hm, before, most⟩ := so_far
        refine ⟨pos, a, la.trans (Nat.lt_succ_self _), ha, e, hm, before, fun b lt left => ?_⟩
        rcases upto lt with l | rfl
        · exact most b l left
        · exact absurd left has
    rw [ite_eq_left (show (lotsOf offers A).left > 0#u64 from has),
      ite_eq_left (show (lotsOf offers A).security < Slice.len all from k'),
      ite_eq_left (show (lotsOf offers A).security < Slice.len gone_ from k)]
    apply WP.spec_bind (Slice.index_usize_spec all _ k')
    intro w hw
    have hw := hall _ w (by rw [List.getElem?_eq_getElem k', hw])
    apply WP.spec_bind (Slice.index_usize_spec gone_ _ k)
    intro z hz
    have hz := hgone _ z (by rw [List.getElem?_eq_getElem k, hz])
    have one : books.companies.brings w z need ⦃ (x : U128) => x.val = g (lotsOf offers A).security.val ⦄ := by
      unfold books.companies.brings
      simp only [g, OneBasket.brings, ← hw, ← hz]
      split <;> rename_i h1
      · rw [ite_eq_left (show 0 < z.val from h1)]; simp
      rw [ite_eq_right (show ¬ 0 < z.val from h1)]
      split <;> rename_i h2
      · have : w.val < need.val := h2
        simp only [WP.spec_ok]; omega
      · have : ¬ w.val < need.val := h2
        simp only [WP.spec_ok]; omega
    apply WP.spec_bind one
    intro x hx
    refine WP.spec_mono (more_spec best _ x) ?_
    rintro _ rfl
    rcases best with _ | ⟨s, m⟩
    · split <;> rename_i h
      · have h : 0 < x.val := h
        refine ⟨h, A, Nat.lt_succ_self _, has, rfl, hx, fun b lt left => ?_, fun b lt left => ?_⟩
        · rw [so_far b lt left]; exact h
        · rcases upto lt with l | rfl
          · rw [so_far b l left]; exact h.le
          · exact hx.ge
      · have h : ¬ 0 < x.val := h
        intro b lt left
        rcases upto lt with l | rfl
        · exact so_far b l left
        · show g _ = 0
          omega
    · obtain ⟨pos, a, la, ha, rfl, hm, before, most⟩ := so_far
      split <;> rename_i h
      · have h : m.val < x.val := h
        refine ⟨pos.trans h, A, Nat.lt_succ_self _, has, rfl, hx, fun b lt left => ?_,
          fun b lt left => ?_⟩
        · exact (most b lt left).trans_lt h
        · rcases upto lt with l | rfl
          · exact ((most b l left).trans_lt h).le
          · exact hx.ge
      · have h : ¬ m.val < x.val := h
        refine ⟨pos, a, la.trans (Nat.lt_succ_self _), ha, rfl, hm, before, fun b lt left => ?_⟩
        rcases upto lt with l | rfl
        · exact most b l left
        · show g _ ≤ _
          omega
  · intro best' h
    apply WP.spec_bind (next_ hi offers.property)
    intro i' hi'
    simp only [WP.spec_ok]
    exact ⟨hi, hi', hi' ▸ h⟩

private theorem sell_other_spec (offers : Slice Offer) (unit : U64) (need : U128)
    (gone_ : Slice U128) (more : alloc.vec.Vec U64) (basket : Fin offers.val.length → ℕ)
    (size : more.val.length = offers.val.length)
    (known : ∀ a, (lotsOf offers a).security.val < gone_.val.length)
    (hgone : ∀ (s : ℕ) (x : U128), gone_.val[s]? = some x →
      x.val = worthOf (lotsOf offers) basket s) :
    let o := lotsOf offers
    sell_other offers unit need gone_ more ⦃ r => ∀ s, r = some s →
      s.val.length = offers.val.length ∧
      (((∀ a, 0 < (o a).left.val →
            brings o basket (need.val - dollars o (takenOf more.val)) (o a).security.val = 0) ∧
          (takenOf s.val : Fin offers.val.length → ℕ) = takenOf more.val) ∨
        ∃ a x, BringsMost o basket (need.val - dollars o (takenOf more.val)) a ∧
          SellsDown (onlyOf o (· = (o a).security.val)) unit.val
            (need.val - dollars o (takenOf more.val)) x ∧
          (takenOf s.val : Fin offers.val.length → ℕ) = fun b => takenOf more.val b + x b) ⦄ := by
  intro o
  unfold sell_other
  apply WP.spec_bind (worth_all_spec offers _)
  rintro (_ | worth_) hw
  · simp
  have hw := hw worth_ rfl
  rw [deref_val] at hw
  rw [← hw]
  simp only
  split
  · rename_i enough
    have enough : need.val ≤ worth_.val := enough
    simp only [WP.spec_ok]
    rintro s e
    cases e
    refine ⟨size, Or.inl ⟨fun a _ => ?_, rfl⟩⟩
    rw [Nat.sub_eq_zero_of_le enough, OneBasket.brings]
    simp
  rename_i short
  have short : worth_.val < need.val := not_le.mp short
  apply WP.spec_bind (lefts_spec offers)
  rintro left ⟨-, hleft⟩
  apply WP.spec_bind (worths_spec offers _ _)
  rintro (_ | all) hall
  · simp
  obtain ⟨sall, hall⟩ := hall all rfl
  rw [deref_val, hleft] at hall
  simp only
  apply WP.spec_bind (U128.sub_spec (x := need) (y := worth_) short.le)
  rintro wanted ⟨hwant, -⟩
  apply WP.spec_bind (brings_most_spec offers _ gone_ wanted basket
    (by rw [deref_val, sall]; simp) known (by rwa [deref_val]) hgone)
  rw [hwant]
  rintro (_ | ⟨s, m⟩) hbest
  · simp only [WP.spec_ok]
    rintro s e
    cases e
    exact ⟨size, Or.inl ⟨fun a => hbest a a.isLt, rfl⟩⟩
  obtain ⟨pos, a, -, has, rfl, hm, before, most⟩ := hbest
  show (if (lotsOf offers a).security ≥ Slice.len gone_ then _ else _) ⦃ _ ⦄
  rw [ite_eq_right (show ¬ (lotsOf offers a).security ≥ Slice.len gone_ from
    not_le.mpr (known a))]
  apply WP.spec_bind (alloc.vec.from_elem_global_spec core.clone.CloneU128 0#u128 _ rfl)
  rintro one ⟨h0, -⟩
  have h0 : one.val = List.replicate gone_.val.length 0#u128 := by simpa using h0
  rw [alloc.vec.Vec.index_mut_slice_index]
  apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec one _
    (show (lotsOf offers a).security.val < one.val.length by rw [h0]; simpa using known a))
  rintro ⟨y, back⟩ ⟨-, rfl⟩
  apply WP.spec_bind (only_spec offers _ (· = (o a).security.val) ?_)
  · rintro (_ | lots) hl
    · simp
    obtain ⟨hl, -⟩ := hl lots rfl
    simp only
    apply WP.spec_bind (sell_down_left unit wanted hl)
    rintro (_ | x) hx
    · simp
    obtain ⟨len', sells⟩ := hx x rfl
    simp only
    refine WP.spec_mono (with_spec _ _) ?_
    rintro r h s e
    obtain ⟨-, l2, each⟩ := h s e
    rw [deref_val] at l2 each
    rw [deref_val] at each
    rw [hwant] at sells
    exact ⟨by omega, Or.inr ⟨a, _, ⟨has, hm ▸ pos,
      fun b lt left => hm ▸ before b lt left, fun b left => hm ▸ most b b.isLt left⟩, sells, funext fun b => each b.val⟩⟩
  · intro s x hx
    rw [deref_val, alloc.vec.Vec.set_val_eq, h0, List.getElem?_set] at hx
    split at hx <;> rename_i e
    · split at hx
      · cases hx; exact ⟨fun _ => e.symm, fun _ => by simp⟩
      · simp at hx
    · rw [List.getElem?_replicate] at hx
      split at hx <;> cases hx
      exact ⟨fun h => absurd h (by simp), fun h => absurd h.symm e⟩

/-- The companies a list marks. -/
def marked (l : List Bool) (k : ℕ) : Bool := (l[k]?).getD false

private theorem furthest_spec {n : ℕ} {o : Fin n → Offer} {c : Companies} {aim cap : ℕ}
    {sold : Fin n → ℕ} {st : Slice (U128 × U128)} {beyond : Slice Bool} {least : U128}
    (hs : Stands o c aim sold st.val) (size : beyond.val.length = c.benchmark.val.length)
    (hc : least.val = cap * whole) :
    furthest st beyond least ⦃ r =>
      (r = none → ∀ k, ¬ Furthest o c cap aim sold (marked beyond.val) k) ∧
      ∀ (k : Usize) (off : U128), r = some (k, off) →
        Furthest o c cap aim sold (marked beyond.val) k.val ∧
          off.val = (above o c aim sold k.val).natAbs ⦄ := by
  let far := fun k => (above o c aim sold k).natAbs
  let B := marked beyond.val
  let K := c.benchmark.val.length
  let yet : Option (Usize × U128) → ℕ := fun
    | none => cap * whole
    | some x => x.2.val
  let Inv : ℕ → Option (Usize × U128) → Prop := fun i found =>
    (found = none → ∀ j < i, B j = false → far j ≤ cap * whole) ∧
    ∀ (k : Usize) (off : U128), found = some (k, off) → k.val < i ∧ B k.val = false ∧
      off.val = far k.val ∧ cap * whole < far k.val ∧
      (∀ j < k.val, B j = false → far j < far k.val) ∧
      ∀ j < i, B j = false → far j ≤ far k.val
  have most : K ≤ Usize.max := c.benchmark.property
  unfold furthest furthest_loop
  apply down (n := K) Inv
  · exact ⟨fun _ j hj => absurd hj (Nat.not_lt_zero _), by simp⟩
  intro found k le so_far
  have finish : K ≤ k.val →
      (found = none → ∀ k, ¬ Furthest o c cap aim sold (marked beyond.val) k) ∧
      ∀ (k : Usize) (off : U128), found = some (k, off) →
        Furthest o c cap aim sold (marked beyond.val) k.val ∧
          off.val = (above o c aim sold k.val).natAbs := by
    intro ge
    refine ⟨fun e j h => ?_, fun j off e => ?_⟩
    · have := so_far.1 e j (lt_of_lt_of_le h.known ge) h.open_
      exact absurd h.past (not_lt.mpr this)
    · obtain ⟨lt, op, ho, past, before, all⟩ := so_far.2 j off e
      exact ⟨⟨by omega, op, past, before, fun i hi => all i (lt_of_lt_of_le hi ge)⟩, ho⟩
  simp only [furthest_loop.body]
  split
  · rename_i lt
    have hk : k.val < K := lt_of_lt_of_eq (show k.val < st.val.length from lt) hs.1
    split
    · apply WP.spec_bind (Slice.index_usize_spec st k (lt_of_lt_of_eq hk hs.1.symm))
      rintro ⟨has, due⟩ hx
      have diff := hs.2 k.val _ (List.getElem?_eq_getElem (lt_of_lt_of_eq hk hs.1.symm))
      rw [← hx] at diff
      simp only at diff
      have hb : k.val < beyond.val.length := by omega
      apply WP.spec_bind (Slice.index_usize_spec beyond k hb)
      intro b hb'
      have hb' : b = B k.val := by
        simp only [B, marked, List.getElem?_eq_getElem hb, hb']; rfl
      have next : further found k (has, due) b least ⦃ Inv (k.val + 1) ⦄ := by
        unfold further
        have off_ : (if due < has then has - due else due - has : Result U128) ⦃ off =>
            off.val = far k.val ⦄ := by
          split <;> rename_i l
          · have l : due.val < has.val := l
            refine WP.spec_mono (U128.sub_spec (x := has) (y := due) l.le) fun d hd => ?_
            have := hd.1
            simp only [far]; omega
          · have l : ¬ due.val < has.val := l
            refine WP.spec_mono (U128.sub_spec (x := due) (y := has) (by scalar_tac))
              fun d hd => ?_
            have := hd.1
            simp only [far]; omega
        have keep : (b = false → far k.val ≤ yet found) → Inv (k.val + 1) found := by
          intro no
          rcases found with _ | ⟨j, off⟩
          · refine ⟨fun _ i hi op => ?_, by simp⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
            · exact so_far.1 rfl i l op
            · exact no (hb'.trans op)
          · refine ⟨by simp, ?_⟩
            rintro j' off' e
            cases e
            obtain ⟨lt, op, ho, past, before, all⟩ := so_far.2 j off rfl
            refine ⟨by omega, op, ho, past, before, fun i hi oi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
            · exact all i l oi
            · exact (no (hb'.trans oi)).trans_eq ho
        have take : ∀ off : U128, off.val = far k.val → b = false →
            yet found < far k.val → Inv (k.val + 1) (some (k, off)) := by
          intro off ho open_ more
          refine ⟨by simp, ?_⟩
          rintro j' off' e
          cases e
          have all : cap * whole < far k.val ∧ ∀ i < k.val, B i = false → far i < far k.val := by
            rcases found with _ | ⟨j, off⟩
            · exact ⟨more, fun i hi oi => lt_of_le_of_lt (so_far.1 rfl i hi oi) more⟩
            · obtain ⟨-, -, hoff, past, -, all⟩ := so_far.2 j off rfl
              replace more : off.val < far k.val := more
              rw [hoff] at more
              exact ⟨past.trans more, fun i hi oi => lt_of_le_of_lt (all i hi oi) more⟩
          refine ⟨by omega, hb'.symm.trans open_, ho, all.1, all.2, fun i hi oi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
          · exact (all.2 i l oi).le
          · exact le_refl _
        apply WP.spec_bind off_
        intro off ho
        cases b
        · have last_ : farthest found least ⦃ m => m.val = yet found ⦄ := by
            unfold farthest
            rcases found with _ | ⟨j, last⟩
            · simpa using hc
            · simp [yet]
          simp only [Bool.false_eq_true, ite_false]
          apply WP.spec_bind last_
          intro last same
          split <;> rename_i l <;> simp only [WP.spec_ok]
          · exact take off ho rfl (by rw [← same, ← ho]; exact l)
          · exact keep fun _ => by rw [← same, ← ho]; exact not_lt.mp l
        · simp only [ite_true, WP.spec_ok]
          exact keep (by simp)
      apply WP.spec_bind next
      intro found' hf
      apply WP.spec_bind (next_ hk most)
      intro k' hk'
      simp only [WP.spec_ok]
      exact ⟨hk, hk', hf⟩
    · rename_i ge
      have ge : ¬ k.val < beyond.val.length := ge
      simp only [WP.spec_ok]
      exact finish (by omega)
  · rename_i ge
    have ge : ¬ k.val < st.val.length := ge
    simp only [WP.spec_ok]
    exact finish (by rw [hs.1] at ge; omega)

private theorem moves_congr {c : Companies} {k : ℕ} {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ q) : moves c k p = moves c k q := by
  funext s
  simp only [moves, h]

private theorem cap_step_spec (c : Companies) (t : Terms) (offers : Slice Offer) (unit : U64)
    (cap aim : U64) (sold : Slice U64) (beyond : Slice Bool)
    (size : beyond.val.length = c.benchmark.val.length) :
    let step := CapStep (lotsOf offers) c unit.val t cap.val aim.val
      (takenOf sold.val, marked beyond.val)
    cap_step c t offers unit (cap, aim) sold beyond ⦃ r =>
      (r = some .Done → ∀ x, ¬ step x) ∧
      (∀ s, r = some (.Sold s) → s.val.length = offers.val.length ∧
        room offers.val.length s.val < room offers.val.length sold.val ∧
        step (takenOf s.val, marked beyond.val)) ∧
      ∀ k, r = some (.Beyond k) →
        step (takenOf sold.val, Function.update (marked beyond.val) k.val true) ⦄ := by
  intro step
  unfold cap_step
  simp only
  apply WP.spec_bind (remaining_spec offers sold)
  rintro (_ | left) hl
  · simp
  obtain ⟨len, hl⟩ := hl left rfl
  simp only
  apply WP.spec_bind (standings_spec c offers sold aim)
  rintro (_ | st) hs
  · simp
  have hs := hs st rfl
  simp only [lift, bind_ok]
  apply WP.spec_bind (product_spec cap WHOLE)
  intro least hc
  have hc : least.val = cap.val * whole := by rw [hc]; simp [WHOLE, whole]
  rw [← deref_val] at hs
  apply WP.spec_bind (furthest_spec hs size hc)
  rintro (_ | ⟨k, off⟩) ⟨none_, some_⟩
  · simp only [WP.spec_ok]
    refine ⟨fun _ x ⟨k, hk, _⟩ => none_ rfl k hk, by simp, by simp⟩
  obtain ⟨hk, hoff⟩ := some_ k off rfl
  have hk' : k.val < st.val.length := by rw [← deref_val, hs.1]; exact hk.known
  simp only
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec st k hk')
  rintro ⟨has, due⟩ hx
  have diff := hs.2 k.val (has, due) (by
    rw [deref_val, List.getElem?_eq_getElem hk', hx])
  simp only at diff ⊢
  apply WP.spec_bind (company_moved_spec (c := c) k (decide (due < has)))
  rintro (_ | m) hm
  · simp
  have hm := hm m rfl
  have side : decide (due < has) = true ↔
      0 < above (lotsOf offers) c aim.val (takenOf sold.val) k.val := by
    rw [decide_eq_true_eq, UScalar.lt_equiv]; omega
  rw [moves_congr side, ← deref_val] at hm
  simp only
  -- The company is beyond help when no lot moves it.
  have beyond_ : (t.buys = true → ∀ a, ¬ CanMove unit.val
      (moves c k.val (0 < above (lotsOf offers) c aim.val (takenOf sold.val) k.val)) 0
      t.trading.val (leftOf (lotsOf offers) (takenOf sold.val) a)) →
      (some (books.companies.Step.Beyond k) = some .Done → ∀ x, ¬ step x) ∧
      (∀ s, some (books.companies.Step.Beyond k) = some (.Sold s) →
        s.val.length = offers.val.length ∧
        room offers.val.length s.val < room offers.val.length sold.val ∧
        step (takenOf s.val, marked beyond.val)) ∧
      ∀ j, some (books.companies.Step.Beyond k) = some (.Beyond j) →
        step (takenOf sold.val, Function.update (marked beyond.val) j.val true) := by
    intro no
    refine ⟨by simp, by simp, ?_⟩
    rintro j e
    cases e
    exact ⟨k.val, hk, Or.inr ⟨no, rfl, rfl⟩⟩
  split
  swap
  · rename_i no
    simp only [WP.spec_ok]
    exact beyond_ fun yes => absurd yes no
  rename_i buys
  apply WP.spec_bind (cheapest_spec hl hm)
  rintro (_ | ⟨at_, cost, by_⟩) ⟨none_', some_'⟩
  · simp only [WP.spec_ok]
    exact beyond_ fun _ => none_' rfl
  obtain ⟨hi, ca, -, hby⟩ := some_' at_ cost by_ rfl
  show WP.spec (if by_ = 0#u64 then _ else _) _
  split
  · simp
  rename_i nz
  have nz : by_.val ≠ 0 := fun h => nz (UScalar.eq_of_val_eq (by simpa using h))
  apply WP.spec_bind (up_is _ (UScalar.cast .U128 by_) (by simp; omega))
  intro u hu
  cases e : u.checked_mul CENT with
  | none => simp
  | some worth_ =>
  have hw := times128 e
  simp only
  apply WP.spec_bind (sell_one_spec at_ unit worth_ hl)
  rintro (_ | s) h
  · simp
  obtain ⟨size', less, is⟩ := h s rfl
  simp only [WP.spec_ok]
  refine ⟨by simp, ?_, by simp⟩
  rintro s' e
  cases e
  refine ⟨size', less, k.val, hk, Or.inl ⟨buys, rfl, ⟨at_.val, hi⟩, ca, ?_⟩⟩
  simp only
  rw [is hi, hw, hu, cent_val, clipped128, hoff, hc, U64.cast_U128_val_eq, hby]
  rfl

private theorem sell_cap_spec (c : Companies) (t : Terms) (offers : Slice Offer) (unit : U64)
    (cap aim : U64) (start : alloc.vec.Vec U64) (size : start.val.length = offers.val.length) :
    sell_cap c t offers unit (cap, aim) start ⦃ r => ∀ s b, r = some (s, b) →
      s.val.length = offers.val.length ∧
      Until (CapStep (lotsOf offers) c unit.val t cap.val aim.val)
        (takenOf start.val, fun _ => false) (takenOf s.val, marked b.val) ⦄ := by
  let step := CapStep (lotsOf offers) c unit.val t cap.val aim.val
  unfold sell_cap
  extract_lets l
  apply WP.spec_bind (alloc.vec.from_elem_global_spec core.clone.CloneBool false _ rfl)
  rintro nothing ⟨h0, -⟩
  have h0 : nothing.val = List.replicate c.benchmark.val.length false := by simpa [l] using h0
  have m0 : marked nothing.val = fun _ => false := by
    funext k
    simp [marked, h0, List.getElem?_replicate]
    split <;> rfl
  unfold sell_cap_loop
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec U64 × alloc.vec.Vec Bool =>
      room offers.val.length x.1.val + x.2.val.count false)
    (inv := fun x : alloc.vec.Vec U64 × alloc.vec.Vec Bool =>
      x.1.val.length = offers.val.length ∧ x.2.val.length = c.benchmark.val.length ∧
      ∀ e, Until step (takenOf x.1.val, marked x.2.val) e →
        Until step (takenOf start.val, fun _ => false) e)
  · rintro ⟨s, b⟩ ⟨len, len', on⟩
    simp only at len len' on
    simp only [sell_cap_loop.body]
    apply WP.spec_bind (cap_step_spec c t offers unit cap aim _ _ (by rw [deref_val]; exact len'))
    rw [deref_val, deref_val]
    rintro (_ | _ | more | k) ⟨stop, sale, flag⟩
    · simp
    · simp only [WP.spec_ok]
      rintro s' b' e
      cases e
      exact ⟨len, on _ (.stop (stop rfl))⟩
    · obtain ⟨size', less, one⟩ := sale more rfl
      simp only [WP.spec_ok]
      exact ⟨⟨size', len', fun e h => on e (.next one h)⟩, by omega⟩
    · have one := flag k rfl
      show WP.spec (if k ≥ b.len then _ else _) _
      split
      · simp
      rename_i hk
      have hk : k.val < b.val.length := not_le.mp hk
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec b k hk)
      intro was hwas
      split
      · simp
      rename_i no
      have no : b.val[k.val] = false := by rw [← hwas]; simpa using no
      rw [alloc.vec.Vec.index_mut_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec b k hk)
      rintro ⟨was', back⟩ ⟨-, rfl⟩
      show WP.spec (ok (ControlFlow.cont (s, b.set k true))) _
      simp only [WP.spec_ok]
      have set_ : marked (b.set k true).val = Function.update (marked b.val) k.val true := by
        funext j
        simp only [marked, alloc.vec.Vec.set_val_eq, List.getElem?_set, Function.update_apply]
        by_cases h : k.val = j
        · subst h; simp [hk]
        · simp [h, Ne.symm h]
      refine ⟨⟨len, by simp [len'], fun e h => on e (.next one (set_ ▸ h))⟩, ?_⟩
      have := List.count_pos_iff.mpr (no ▸ List.getElem_mem hk)
      have fewer : (b.set k true).val.count false = b.val.count false - 1 := by
        rw [alloc.vec.Vec.set_val_eq, List.count_set hk]
        simp [no]
      show _ + (b.set k true).val.count false < _ + b.val.count false
      rw [fewer]
      exact Nat.add_lt_add_left (Nat.sub_lt this Nat.one_pos) _
  · exact ⟨size, by simp [h0], fun e h => m0 ▸ h⟩

private theorem with_nothing (offers : Slice Offer) (sold : Slice U64) (nothing : alloc.vec.Vec U64)
    (h0 : nothing.val = List.replicate offers.val.length 0#u64) :
    books.companies.with sold (alloc.vec.Vec.deref nothing) ⦃ r => ∀ s : alloc.vec.Vec U64,
      r = some s → s.val.length = offers.val.length ∧
        (takenOf s.val : Fin offers.val.length → ℕ) = takenOf sold.val ⦄ := by
  refine WP.spec_mono (with_spec sold _) ?_
  rintro r h s e
  obtain ⟨l1, l2, each⟩ := h s e
  rw [deref_val, h0] at l1 each
  refine ⟨by simp at l1; omega, funext fun a => ?_⟩
  have := each a.val
  simpa [takenOf] using this

private theorem sell_band_left {n : ℕ} {left : Slice Offer} {L : Fin n → Offer} (c : Companies)
    (t : Terms) (unit : U64) (need : U128) (start : alloc.vec.Vec U64) (hl : Reads left L)
    (size : start.val.length = n) :
    sell_band c t left unit need start ⦃ r => ∀ s, r = some s → s.val.length = n ∧
      BandSells L c unit.val t need.val (takenOf start.val) (takenOf s.val) ⦄ := by
  obtain ⟨rfl, -⟩ := id hl
  rw [reads_eq hl]
  exact sell_band_spec c t left unit need start size

private theorem sell_enough_spec (c : Companies) (t : Terms) (offers : Slice Offer) (unit : U64)
    (need : U128) (excess : Slice U64) :
    sell_enough c t offers unit need excess ⦃ r => ∀ s, r = some s →
      s.val.length = offers.val.length ∧
      SellsEnough (lotsOf offers) c unit.val t need.val (takenOf excess.val) (takenOf s.val) ⦄ := by
  unfold sell_enough
  apply WP.spec_bind (worths_spec offers excess _)
  rintro (_ | worths_) hw
  · simp
  obtain ⟨-, hw⟩ := hw worths_ rfl
  simp only
  apply WP.spec_bind (only_spec offers _
    (fun s => 0 < worthOf (lotsOf offers) (takenOf excess.val) s)
    (fun s x hx => by rw [deref_val] at hx; rw [hw s x hx]))
  rintro (_ | basket) hb
  · simp
  obtain ⟨hb, known⟩ := hb basket rfl
  simp only
  apply WP.spec_bind (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 _ rfl)
  rintro nothing ⟨h0, -⟩
  apply WP.spec_bind (with_nothing offers _ nothing (by simpa using h0))
  rintro (_ | start) h
  · simp
  obtain ⟨size, same⟩ := h start rfl
  simp only
  apply WP.spec_bind (sell_band_left c t unit need start hb size)
  rintro (_ | more) hm
  · simp
  obtain ⟨len, hm⟩ := hm more rfl
  rw [same] at hm
  simp only
  refine WP.spec_mono (sell_other_spec offers unit need _ more (takenOf excess.val) len known
    (by rwa [deref_val])) fun r h s e => ?_
  exact ⟨(h s e).1, _, hm, (h s e).2⟩

/-- **The rule's company steps sell what the conditions say, and nothing else would
do** (S9, S12, S13). The function never fails, and gives nothing only when a figure does
not fit, or the lots are not in the order of the walk. -/
theorem trim_spec (c : Companies) (t : Terms) (offers : Slice Offer) (unit need : U64) :
    trim c t offers unit need ⦃ r => ∀ x, r = some x →
      x.sold.val.length = offers.val.length ∧
      Trims (lotsOf offers) c unit.val t need.val (takenOf x.band.val) (takenOf x.chosen.val)
        (takenOf x.excess.val) (takenOf x.enough.val) (takenOf x.sold.val)
        (marked x.beyond.val) ⦄ := by
  unfold trim
  simp only [lift, bind_ok]
  cases ew : U128.checked_mul (UScalar.cast .U128 need) CENT with
  | none => simp
  | some wanted =>
  have hwant := times128 ew
  rw [U64.cast_U128_val_eq, cent_val] at hwant
  simp only
  apply WP.spec_bind (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 _ rfl)
  rintro nothing ⟨h0, -⟩
  have h0 : nothing.val = List.replicate offers.val.length 0#u64 := by simpa using h0
  apply WP.spec_bind (sell_band_spec c t offers unit wanted nothing (by simp [h0]))
  rintro (_ | band) hb
  · simp
  obtain ⟨len, hb⟩ := hb band rfl
  rw [hwant, h0, zeros] at hb
  simp only
  have over : sell_over c t offers unit (alloc.vec.Vec.deref band) ⦃ r => ∀ s, r = some s →
      if t.buys = true then
        Until (ExcessStep (lotsOf offers) c unit.val t U128.max (some t.price.val))
          (takenOf band.val) (takenOf s.val)
      else (takenOf s.val : Fin offers.val.length → ℕ) = takenOf band.val ⦄ := by
    unfold sell_over
    extract_lets l
    apply WP.spec_bind (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 _ rfl)
    rintro nothing ⟨h0, -⟩
    apply WP.spec_bind (with_nothing offers _ nothing (by simpa [l] using h0))
    rintro (_ | start) h
    · simp
    obtain ⟨size, same⟩ := h start rfl
    rw [deref_val] at same
    simp only
    split
    · rename_i buys
      refine WP.spec_mono (sell_excess_spec c t offers unit _ (some t.price) start size) ?_
      rintro r h s e
      have := (h s e).2
      rw [same, most_val] at this
      exact this
    · simp only [WP.spec_ok]
      rintro s e
      cases e
      exact same
  apply WP.spec_bind over
  rintro (_ | chosen) hx
  · simp
  have hx := hx chosen rfl
  simp only
  apply WP.spec_bind (without_small_spec offers _ t.order _)
  rintro (_ | excess) he
  · simp
  obtain ⟨-, he⟩ := he excess rfl
  rw [deref_val] at he
  simp only
  apply WP.spec_bind (sell_enough_spec c t offers unit wanted _)
  rintro (_ | enough) hf
  · simp
  obtain ⟨-, hf⟩ := hf enough rfl
  rw [deref_val, hwant] at hf
  simp only
  apply WP.spec_bind (worth_all_spec offers _)
  rintro (_ | worth_) hw
  · simp
  have hw := hw worth_ rfl
  rw [deref_val] at hw
  simp only
  have least : (if worth_ < wanted then ok worth_ else ok wanted : Result U128) ⦃ w =>
      w.val = min worth_.val wanted.val ⦄ := by
    split <;> rename_i l
    · have l : worth_.val < wanted.val := l
      simp only [WP.spec_ok]; omega
    · have l : ¬ worth_.val < wanted.val := l
      simp only [WP.spec_ok]; omega
  apply WP.spec_bind least
  intro bonds hbonds
  rw [hw, hwant] at hbonds
  have limit : sell_limit c t offers unit bonds (alloc.vec.Vec.deref enough) ⦃ r =>
      ∀ s b, r = some (s, b) → s.val.length = offers.val.length ∧ match t.cap with
        | none => (takenOf s.val : Fin offers.val.length → ℕ) = takenOf enough.val ∧
            marked b.val = fun _ => false
        | some cap => Until (CapStep (lotsOf offers) c unit.val t cap.val
            (c.policy.val + bonds.val / cent))
            (takenOf enough.val, fun _ => false) (takenOf s.val, marked b.val) ⦄ := by
    unfold sell_limit
    extract_lets l
    apply WP.spec_bind (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 _ rfl)
    rintro nothing ⟨h0, -⟩
    apply WP.spec_bind (with_nothing offers _ nothing (by simpa [l] using h0))
    rintro (_ | start) h
    · simp
    obtain ⟨size, same⟩ := h start rfl
    rw [deref_val] at same
    simp only
    cases t.cap with
    | none =>
      simp only [WP.spec_ok]
      rintro s b e
      cases e
      exact ⟨size, same, by funext k; simp [marked]⟩
    | some cap =>
      simp only
      apply WP.spec_bind (U128.div_spec bonds (y := CENT) (by rw [cent_val]; simp [cent]))
      intro d hd
      apply WP.spec_bind (narrow_spec d)
      rintro (_ | cents) hc
      · simp
      simp only [lift, bind_ok]
      cases e : c.policy.checked_add cents with
      | none => simp
      | some aim =>
      simp only
      refine WP.spec_mono (sell_cap_spec c t offers unit cap aim start size) ?_
      rintro r h s b e'
      have := h s b e'
      rwa [same, checked_add_ e, hc cents rfl, hd, cent_val] at this
  apply WP.spec_bind limit
  rintro (_ | ⟨sold, beyond⟩) hl
  · simp
  obtain ⟨size, hl⟩ := hl sold beyond rfl
  show WP.spec (ok (some _)) _
  simp only [WP.spec_ok]
  rintro x e
  cases e
  rw [hbonds] at hl
  exact ⟨size, hb, hx, he, hf, hl⟩

end Merrillfront.OneBasket
