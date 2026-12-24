module

public import Merrillfront.Simulator.Funding.HouseholdRuleDecides
public import Merrillfront.Household.OneBasketHoldBack

/-!
# The household's answer

`HouseholdRule.lean` says which basket is right for a request. Which lots the request offers
is settled here, by the lots that could only be sold at a loss the wash-sale rules bar
(`books::answer::answer`).

1. Hold back each lot of which some sale could be at a loss that is barred beside what the run
   may buy, taking the order's minimum commission to fall on other lots. Nothing is left to sell
   of such a lot, and its security is not sold entire (`Offered`, `Held`).
2. Choose the basket of the rest. If no sale of it could be at a loss that is barred beside what
   it buys, each lot now bearing the part of the minimum its order leaves it (`Accepted`), that is
   the answer.
3. Otherwise hold back each lot that could be at one with the whole minimum on its smallest sale,
   and choose again. That is the answer: `second_accepted` proves that no sale of it is at a barred
   loss, so there is no third asking.

`one_answer` proves that the translated Rust does this, and that each basket it gives is the one
right basket of its asking. Whether a sale could be at a loss is what the translated `loses`
says of the lot's smallest sale; `could_lose_spec` and `order_clears` (`OneBasketHoldBack.lean`)
prove what that means for the order as a whole. As in `one_basket`, that a figure was too large
is only reported.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice books.answer
open books.basket (HeldLot)
open books.broker_cash (Charges Quote)
open books.decide (Request Decision)
open Merrillfront.BrokerCash.Native (Cleared Near near_spec bars_spec)

namespace Merrillfront.OneBasket

/-! ## What the answer means -/

/-- Some sale of the lot could be at a loss as `lost` says, in US dollars or in Canadian, and
beside `buys` the wash-sale rules bar it. -/
def Barred (g : Gate) (buys : List books.basket.Bought) (lot : HeldLot) (lost : Bool × Bool) :
    Prop :=
  (lost.1 = true ∨ lost.2 = true) ∧
    ¬ Cleared g.near.val buys g.related.val g.today.val g.window.val lot (lost.2 = true)

open Classical in
/-- What a run buys: what the sheltered accounts do, and the funds of the taxable account that
it buys. -/
noncomputable def buying (g : Gate) (stock bonds : Prop) : List books.basket.Bought :=
  g.sheltered.val ++ (if stock then [g.stock_fund] else []) ++ if bonds then [g.bond_fund] else []

/-- What this run may buy. -/
noncomputable def mayBuy (r : Request) (g : Gate) : List books.basket.Bought :=
  buying g (r.stock_fund.isSome = true) (r.bond_fund.isSome = true)

/-- **A lot held back**: some sale of it could be at a loss that is barred beside all the run may
buy. Its smallest sale bears the whole minimum commission when `alone`, else none of it. -/
def Held (r : Request) (g : Gate) (alone : Bool) (o : Offer) (w : Watched) : Prop :=
  ∃ lost, loses r.settings.charges o.price o.left w.needs (if alone then some 1#u64 else none) =
    ok lost ∧ Barred g (mayBuy r g) w.lot lost

open Classical in
/-- The lots `had`, with nothing left of those held back. -/
def HoldsBack (r : Request) (g : Gate) (alone : Bool) (had : List Offer) (w : List Watched)
    (now : List Offer) : Prop :=
  w.length = had.length ∧ now.length = had.length ∧ ∀ (i : ℕ) (o : Offer) (v : Watched),
    had[i]? = some o → w[i]? = some v →
      now[i]? = some (if Held r g alone o v then { o with left := 0#u64, entire := false } else o)

/-- **What is asked**: the request `r`, with nothing left of the lots held back. -/
def Offered (r : Request) (g : Gate) (alone : Bool) (q : Request) : Prop :=
  ∃ bonds stocks, q = { r with bonds, stocks } ∧
    HoldsBack r g alone r.bonds.val g.bonds.val bonds.val ∧
    HoldsBack r g alone r.stocks.val g.stocks.val stocks.val

section Accepts

variable (q : Request)

/-- The share units the basket's order of security `s` sells. -/
def orderOf (x : Basket q) (s : ℕ) : ℕ :=
  if s < q.companies.of.val.length then
    ofSecurity (bond q) s (fun _ => 1) x.soldBonds + ofSecurity (stock q) s (fun _ => 1) x.soldStocks
  else 0

/-- No sale of lots `o` could be at a loss barred beside `buys`: the lot's smallest sale bears
the whole minimum commission when `alone`, else one part of as many as its `order` has room for. -/
def NoneBarred (g : Gate) (alone : Bool) (order : ℕ → ℕ) (buys : List books.basket.Bought)
    {n : ℕ} (o : Fin n → Offer) (w : List Watched) (sold : Fin n → ℕ) : Prop :=
  ∀ (a : Fin n) (v : Watched) (k : U64) (lost : Bool × Bool), w[a.val]? = some v → 0 < sold a →
    k.val = (if alone then 1 else
      order (o a).security.val / min (o a).left.val q.settings.charges.unit.val) →
    loses q.settings.charges (o a).price (o a).left v.needs (some k) = ok lost →
    ¬ Barred g buys v.lot lost

/-- **No sale of the basket could be at a loss barred beside what it buys.** -/
def Accepted (g : Gate) (alone : Bool) (x : Basket q) : Prop :=
  let buys := buying g (q.stock_fund.isSome = true ∧ 0 < x.boughtStock)
    (q.bond_fund.isSome = true ∧ 0 < x.boughtBonds)
  NoneBarred q g alone (orderOf q x) buys (bond q) g.bonds.val x.soldBonds ∧
    NoneBarred q g alone (orderOf q x) buys (stock q) g.stocks.val x.soldStocks

/-- `x` is the right basket, and nothing else is. -/
def Only (x : Basket q) : Prop := Fit q ∧ Right q x ∧ ∀ y, Right q y → y = x

end Accepts

/-! ## Nothing is sold of a lot with nothing left -/

section Idle

variable {n : ℕ} {o : Fin n → Offer} {c : books.companies.Companies} {unit : ℕ}

/-- Nothing is sold of a lot with nothing left. -/
def Idle (o : Fin n → Offer) (s : Fin n → ℕ) : Prop := ∀ a, (o a).left.val = 0 → s a = 0

private theorem idle_sells {enough : (Fin n → ℕ) → Prop} {s : Fin n → ℕ} (pos : 0 < unit)
    (up : ∀ a b : Fin n, a < b → Before (o a).rank (o b).rank) (h : Sells o unit enough s) :
    Idle o s := fun a z => by have := (sells_means pos up h).1 a; omega

private theorem left_none {s : Fin n → ℕ} {a : Fin n} (z : (o a).left.val = 0) :
    (leftOf o s a).left.val = 0 := by
  show (BitVec.ofNat _ ((o a).left.val - s a)).toNat = 0
  rw [z, Nat.zero_sub]
  rfl

private theorem idle_left {s t : Fin n → ℕ} (h : Idle (leftOf o s) t) : Idle o t :=
  fun a z => h a (left_none z)

private theorem idle_add {s t : Fin n → ℕ} (h : Idle o s) (k : Idle o t) :
    Idle o fun a => s a + t a := fun a z => by simp [h a z, k a z]

private theorem idle_until {α : Type} {step : α → α → Prop} {P : α → Prop}
    (keep : ∀ a b, P a → step a b → P b) {a b : α} (h : Until step a b) (start : P a) : P b := by
  induction h with
  | stop _ => exact start
  | next s _ ih => exact ih (keep _ _ start s)

/-- `p` are lots of which nothing is left where nothing is of `o`. -/
private def Under (o p : Fin n → Offer) : Prop := ∀ a, (o a).left.val = 0 → (p a).left.val = 0

variable {p : Fin n → Offer}

private theorem idle_one {s : Fin n → ℕ} {move : ℕ → ℕ} {floor trading : ℕ} {a : Fin n}
    {worth : ℕ} (under : Under o p) (h : Idle o s)
    (can : Cheapest (leftOf p s) unit move floor trading a) (pos : 0 < unit) :
    Idle o (sellOne p unit s a worth) := by
  intro b z
  have no : b ≠ a := by
    rintro rfl
    have := can.can.1
    rw [left_none (under b z)] at this
    omega
  simp only [sellOne, h b z, unitsOf, Nat.zero_add]
  split
  · exact left_none (under b z)
  · simp only [Nat.zero_mul]

private theorem idle_excess {t : books.companies.Terms} {need : ℕ} {price : Option ℕ}
    (under : Under o p) (pos : 0 < unit) (s s' : Fin n → ℕ) (h : Idle o s)
    (step : ExcessStep p c unit t need price s s') : Idle o s' := by
  obtain ⟨-, a, can, -, rfl⟩ := step
  exact idle_one under h can pos

private theorem idle_band {t : books.companies.Terms} {need : ℕ} {start sold : Fin n → ℕ}
    (under : Under o p) (pos : 0 < unit)
    (up : ∀ a b : Fin n, a < b → Before (p a).rank (p b).rank)
    (h : BandSells p c unit t need start sold) (s : Idle o start) : Idle o sold := by
  obtain ⟨first, steps, ⟨-, rfl⟩ | ⟨-, more, sells, rfl⟩⟩ := h
  · exact idle_until (idle_excess under pos) steps s
  · exact idle_add (idle_until (idle_excess under pos) steps s)
      fun a z => idle_left (idle_sells pos up sells) a (under a z)

private theorem under_only {meant : ℕ → Prop} [DecidablePred meant] :
    Under o (onlyOf o meant) := fun a z => by
  simp only [onlyOf]; split
  · exact z
  · rfl

private theorem under_self : Under o o := fun _ z => z

private theorem idle_trims {t : books.companies.Terms} {need : ℕ}
    {band chosen excess enough sold : Fin n → ℕ} {beyond : ℕ → Bool} (pos : 0 < unit)
    (up : ∀ a b : Fin n, a < b → Before (o a).rank (o b).rank)
    (h : Trims o c unit t need band chosen excess enough sold beyond) : Idle o sold := by
  obtain ⟨h1, h2, h3, ⟨more, h4, h5⟩, h6⟩ := h
  have b1 := idle_band under_self pos up h1 fun _ _ => rfl
  have b2 : Idle o chosen := by
    split at h2
    · exact idle_until (idle_excess under_self pos) h2 b1
    · exact h2 ▸ b1
  have b3 : Idle o excess := by
    rintro a z
    rw [h3, withoutSmall, b2 a z, ite_self]
  have b4 : Idle o more := idle_band under_only pos up h4 b3
  have b5 : Idle o enough := by
    rcases h5 with ⟨-, rfl⟩ | ⟨a, x, -, sells, rfl⟩
    · exact b4
    · exact idle_add b4 fun d z =>
        idle_sells pos (o := onlyOf o _) up sells d (under_only d z)
  split at h6
  · exact h6.1 ▸ b5
  · refine idle_until (P := fun x => Idle o x.1) ?_ h6 b5
    rintro x y hx ⟨k, -, ⟨-, -, a, can, e⟩ | ⟨-, e, -⟩⟩
    · exact e ▸ idle_one under_self hx can pos
    · exact e ▸ hx

end Idle

/-- **Nothing is sold of a lot with nothing left.** -/
theorem nothing_of_none {q : Request} (fit : Fit q) {x : Basket q} (h : Right q x) :
    Idle (bond q) x.soldBonds ∧ Idle (stock q) x.soldStocks := by
  obtain ⟨s, o, v, c, after, b, -, -, h3, h4, -, -, rfl⟩ := h
  have v1 : Idle (bond q) v.bonds := idle_sells fit.unit fit.bonds h3.bonds
  have v2 : Idle (stock q) v.stocks := by
    have k := h3.stocks
    split at k
    · obtain ⟨_, -, -, -, -, -, -, -, k⟩ := k
      exact idle_trims fit.unit fit.stocks k
    · rw [k.2.2.2.2.1]; exact fun _ _ => rfl
  obtain ⟨⟨_, -, -, c1⟩, ⟨_, -, c2⟩⟩ := h4
  constructor
  · refine idle_add v1 ?_
    split at c1
    · exact idle_left (idle_sells fit.unit fit.bonds c1)
    · rw [c1]; exact fun _ _ => rfl
  · refine idle_add v2 ?_
    split at c2
    · exact idle_left (idle_sells fit.unit fit.stocks c2)
    · rw [c2]; exact fun _ _ => rfl

/-! ## The second asking is never refused -/

private theorem cleared_less {g : Gate} {buys more : List books.basket.Bought} {lot : HeldLot}
    {ca : Prop} (less : ∀ b ∈ buys, b ∈ more)
    (h : Cleared g.near.val more g.related.val g.today.val g.window.val lot ca) :
    Cleared g.near.val buys g.related.val g.today.val g.window.val lot ca :=
  ⟨fun b hb => h.1 b (less b hb), fun b hb => h.2.1 b (less b hb),
    fun k b hb => h.2.2.1 k b (less b hb), h.2.2.2⟩

private theorem buying_less {g : Gate} {a b a' b' : Prop} (ha : a → a') (hb : b → b') :
    ∀ x ∈ buying g a b, x ∈ buying g a' b' := by
  intro x hx
  simp only [buying, List.mem_append] at hx ⊢
  rcases hx with (h | h) | h
  · exact Or.inl (Or.inl h)
  · split at h
    · rename_i y; rw [ite_eq_left (ha y)]; exact Or.inl (Or.inr h)
    · simp at h
  · split at h
    · rename_i y; rw [ite_eq_left (hb y)]; exact Or.inr h
    · simp at h

private theorem none_barred {r q : Request} {g : Gate} {had now : List Offer} {w : List Watched}
    {n : ℕ} {o : Fin n → Offer} {sold : Fin n → ℕ} {order : ℕ → ℕ}
    {buys : List books.basket.Bought} (same : q.settings.charges = r.settings.charges)
    (h : HoldsBack r g true had w now) (lots : ∀ a : Fin n, now[a.val]? = some (o a))
    (idle : Idle o sold) (less : ∀ b ∈ buys, b ∈ mayBuy r g) :
    NoneBarred q g true order buys o w sold := by
  intro a v k lost hv some_ one is barred
  obtain ⟨-, size, each⟩ := h
  have lt : a.val < had.length := by
    rw [← size]; exact (List.getElem?_eq_some_iff.mp (lots a)).1
  have e := each a.val _ v (List.getElem?_eq_getElem lt) hv
  rw [lots a, Option.some.injEq] at e
  obtain rfl : k = 1#u64 := UScalar.eq_of_val_eq (by simpa using one)
  split at e <;> rename_i held
  · have := idle a (by rw [e]; rfl)
    omega
  · refine held ⟨lost, ?_, barred.1, fun ok => barred.2 (cleared_less less ok)⟩
    rw [← e, ← same]
    exact is

/-- **No sale of the second basket is at a barred loss**: what could be at one is held back. -/
theorem second_accepted {r q : Request} {g : Gate} (h : Offered r g true q) (fit : Fit q)
    {x : Basket q} (right_ : Right q x) : Accepted q g true x := by
  obtain ⟨i1, i2⟩ := nothing_of_none fit right_
  obtain ⟨bonds, stocks, rfl, h1, h2⟩ := h
  have less := buying_less (g := g) (a := r.stock_fund.isSome = true ∧ 0 < x.boughtStock)
    (b := r.bond_fund.isSome = true ∧ 0 < x.boughtBonds) And.left And.left
  have at_ : ∀ (l : alloc.vec.Vec Offer) (a : Fin (alloc.vec.Vec.deref l).val.length),
      l.val[a.val]? = some (lotsOf (alloc.vec.Vec.deref l) a) := fun l a => by
    rw [← deref_val l]; exact List.getElem?_eq_getElem a.isLt
  exact ⟨none_barred rfl h1 (at_ bonds) i1 less, none_barred rfl h2 (at_ stocks) i2 less⟩

/-! ## The translated Rust -/

private theorem runs {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) : ∃ v, m = ok v := by
  cases m <;> simp_all

theorem loses_total (c : Charges) (price : U128) (left : U64) (needs : U64 × U64)
    (pieces : Option U64) : ∃ lost, loses c price left needs pieces = ok lost := by
  apply runs (P := fun _ => True)
  unfold loses smallest
  apply WP.spec_bind (Pₘ := fun _ => True)
  · split <;> simp
  intro units _
  simp only [lift, bind_ok]
  split
  · simp
  · exact WP.spec_mono (could_lose_spec _ _ _ _) fun _ _ => trivial

/-- The purchases can be listed: there is room for the two funds beside the sheltered ones. -/
abbrev Room (g : Gate) : Prop := g.sheltered.val.length + 2 ≤ Usize.max

theorem buys_spec' (g : Gate) (room : Room g) (stock bonds : Bool) :
    buys g stock bonds ⦃ x => x.val = buying g (stock = true) (bonds = true) ⦄ := by
  unfold buys buys_loop
  apply WP.spec_bind (Pₘ := fun x => x = (g.stock_fund, g.bond_fund, x.2.2) ∧
    x.2.2.val = g.sheltered.val)
  · apply loop.spec_decr_nat (measure := fun x => g.sheltered.val.length - x.2.val)
      (inv := fun x => x.2.val ≤ g.sheltered.val.length ∧ x.1.val = g.sheltered.val.take x.2.val)
    · rintro ⟨all, i⟩ ⟨le, hall⟩
      simp only at le hall
      simp only [buys_loop.body]
      split
      · have lt : i.val < g.sheltered.val.length := by scalar_tac
        rw [alloc.vec.Vec.index_slice_index]
        apply WP.spec_bind (alloc.vec.Vec.index_usize_spec g.sheltered i lt)
        intro b hb
        apply WP.spec_bind (alloc.vec.Vec.push_spec all b (by rw [hall, List.length_take]; scalar_tac))
        intro all1 h1
        step as ⟨i2, h2⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [h1, hall, h2, List.take_add_one, List.getElem?_eq_getElem lt, hb]
        simp
      · have e : i.val = g.sheltered.val.length := by scalar_tac
        simp [hall, e]
    · simp
  rintro ⟨b, b1, all⟩ ⟨e, h⟩
  simp only [Prod.mk.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  simp only at h ⊢
  apply WP.spec_bind (Pₘ := fun x : alloc.vec.Vec books.basket.Bought =>
    x.val = g.sheltered.val ++ if stock = true then [g.stock_fund] else [])
  · cases stock
    · simp [h]
    · exact WP.spec_mono (alloc.vec.Vec.push_spec all _ (by rw [h]; omega)) fun x e => by
        rw [e, h]; simp
  intro x hx
  have size : x.val.length ≤ g.sheltered.val.length + 1 := by
    rw [hx]; cases stock <;> simp
  cases bonds
  · simp [buying, hx]
  · exact WP.spec_mono (alloc.vec.Vec.push_spec x _ (by omega)) fun y e => by
      rw [e, hx]; simp [buying]

private theorem barred_spec (g : Gate) (b : Slice books.basket.Bought) (lot : HeldLot)
    (lost : Bool × Bool) : barred g b lot lost ⦃ x => x = true ↔ Barred g b.val lot lost ⦄ := by
  obtain ⟨us, ca⟩ := lost
  unfold barred
  have run := WP.spec_mono (bars_spec lot ca (alloc.vec.Vec.deref g.near) b
    (alloc.vec.Vec.deref g.related) g.today g.window) fun x h =>
      show x = true ↔ ¬ Cleared g.near.val b.val g.related.val g.today.val g.window.val lot
        (ca = true) by rw [h, deref_val, deref_val]
  cases us <;> cases ca
  · simp [Barred]
  all_goals exact WP.spec_mono run fun x h => by rw [h]; simp [Barred]

/-- The translated question of one lot is `Held`. -/
theorem held_back_spec (r : Request) (g : Gate) (may : Slice books.basket.Bought)
    (hm : may.val = mayBuy r g) (o : Offer) (v : Watched) (alone : Bool) :
    held_back r.settings.charges g may o.price o.left v alone ⦃ x =>
      x = true ↔ Held r g alone o v ⦄ := by
  unfold held_back
  apply WP.spec_bind (Pₘ := fun k => k = if alone then some 1#u64 else none)
  · cases alone <;> simp
  rintro k rfl
  obtain ⟨lost, e⟩ := loses_total r.settings.charges o.price o.left v.needs
    (if alone then some 1#u64 else none)
  rw [e, bind_ok]
  refine WP.spec_mono (barred_spec g may v.lot lost) fun x h => ?_
  rw [h, hm]
  refine ⟨fun b => ⟨lost, e, b⟩, ?_⟩
  rintro ⟨lost', e', b⟩
  obtain rfl : lost = lost' := by rw [e] at e'; simpa using e'
  exact b

/-- A loop that notes one thing for each of `n`. -/
private theorem gathered {α : Type} {n : ℕ} (P : ℕ → α → Prop)
    (body : alloc.vec.Vec α × Usize →
      Result (ControlFlow (alloc.vec.Vec α × Usize) (alloc.vec.Vec α)))
    (each : ∀ (v : alloc.vec.Vec α) (i : Usize), i.val ≤ n → v.val.length = i.val →
      body (v, i) ⦃ r => match r with
        | .cont x => i.val < n ∧ x.2.val = i.val + 1 ∧ ∃ y, x.1.val = v.val ++ [y] ∧ P i.val y
        | .done w => n ≤ i.val ∧ w = v ⦄) :
    loop body (alloc.vec.Vec.new α, 0#usize) ⦃ w =>
      w.val.length = n ∧ ∀ j x, w.val[j]? = some x → P j x ⦄ := by
  apply down (n := n) (fun i v => v.val.length = i ∧ ∀ j x, v.val[j]? = some x → P j x)
  · simp
  rintro v i le ⟨size, so_far⟩
  refine WP.spec_mono (each v i le size) ?_
  rintro (⟨v', i'⟩ | w) h
  · obtain ⟨lt, hi, y, hy, py⟩ := h
    simp only at lt hi hy ⊢
    refine ⟨lt, hi, by simp [hy, size], fun j x hj => ?_⟩
    rw [hy] at hj
    rcases pushed_at size hj with h | ⟨rfl, rfl⟩
    · exact so_far j x h
    · exact py
  · obtain ⟨ge, rfl⟩ := h
    exact ⟨by omega, so_far⟩

private theorem reaching_total (n i : Usize) : reaching n i ⦃ _ => True ⦄ := by
  unfold reaching
  split
  · simp
  split
  · simp
  rename_i most
  have : i.val ≠ Usize.max := fun e => most (UScalar.eq_of_val_eq (by simpa using e))
  exact WP.spec_mono (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) fun _ _ => trivial

private theorem sizes_total (w : Slice Watched) : sizes w ⦃ _ => True ⦄ := by
  unfold sizes sizes_loop
  apply loop.spec_decr_nat (measure := fun x => w.val.length - x.2.2.val) (inv := fun _ => True)
  · rintro ⟨n, m, i⟩ -
    simp only [sizes_loop.body]
    split
    · have lt : i.val < w.val.length := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec w i lt)
      intro v _
      apply WP.spec_bind (reaching_total n v.lot.security)
      intro n' _
      apply WP.spec_bind (reaching_total m v.lot.pool)
      intro m' _
      apply WP.spec_bind (next_ lt (by scalar_tac))
      intro i' hi
      simp only [WP.spec_ok]
      exact ⟨trivial, by omega⟩
    · simp
  · trivial

/-- Nothing bars a loss by the pool `pool` alone. -/
private def PoolFree (g : Gate) (buys : List books.basket.Bought) (pool : ℕ) : Prop :=
  (∀ b ∈ buys, b.pool.val ≠ pool) ∧
    ∀ l ∈ g.near.val, Near l.day.val g.today.val g.window.val → l.pool.val ≠ pool

private theorem mem_next {α : Type} {l : List α} {i : ℕ} (lt : i < l.length) {x : α}
    (h : x ∈ l.take (i + 1)) : x ∈ l.take i ∨ x = l[i] := by
  rwa [← List.take_concat_get' _ _ lt, List.mem_append, List.mem_singleton] at h

private theorem pool_barred_spec (g : Gate) (buys : Slice books.basket.Bought) (pool : Usize) :
    pool_barred g buys pool ⦃ x => x = false → PoolFree g buys.val pool.val ⦄ := by
  unfold pool_barred
  apply WP.spec_bind (Pₘ := fun x : Bool => x = false → ∀ b ∈ buys.val, b.pool.val ≠ pool.val)
  · unfold pool_barred_loop0
    apply down (n := buys.val.length) (fun i (x : Bool) => x = false →
      ∀ b ∈ buys.val.take i, b.pool.val ≠ pool.val)
    · simp
    rintro x i le so_far
    simp only [pool_barred_loop0.body]
    split
    swap
    · simp only [WP.spec_ok]
      rwa [List.take_of_length_le (by scalar_tac)] at so_far
    have lt : i.val < buys.val.length := by scalar_tac
    apply WP.spec_bind (Slice.index_usize_spec buys i lt)
    intro b' hb'
    apply WP.spec_bind (Pₘ := fun y : Bool => y = false → x = false ∧ buys.val[i.val].pool.val ≠ pool.val)
    · rw [← hb']
      split
      · simp
      · rename_i no
        simpa using fun e => ⟨e, fun h => no (UScalar.eq_of_val_eq h)⟩
    intro y hy
    apply WP.spec_bind (next_ lt (by scalar_tac))
    intro i' hi
    simp only [WP.spec_ok]
    refine ⟨lt, hi, fun e b hb => ?_⟩
    rcases mem_next lt hb with h | rfl
    · exact so_far (hy e).1 b h
    · exact (hy e).2
  intro found first_
  unfold pool_barred_loop1
  apply down (n := g.near.val.length) (fun i (x : Bool) => x = false → found = false ∧
    ∀ l ∈ g.near.val.take i, Near l.day.val g.today.val g.window.val → l.pool.val ≠ pool.val)
  · simp
  rintro x i le so_far
  simp only [pool_barred_loop1.body]
  split
  swap
  · simp only [WP.spec_ok]
    rw [List.take_of_length_le (by scalar_tac)] at so_far
    exact fun e => ⟨first_ (so_far e).1, (so_far e).2⟩
  have lt : i.val < g.near.val.length := by scalar_tac
  step as ⟨l, hl⟩
  apply WP.spec_bind (Pₘ := fun y : Bool => y = false → x = false ∧
    (Near l.day.val g.today.val g.window.val → l.pool.val ≠ pool.val))
  · split
    · apply WP.spec_bind (near_spec _ _ _)
      intro b hb
      cases b
      · simpa using fun e => ⟨e, fun n => absurd (hb.mpr n) (by simp)⟩
      · simp
    · rename_i no
      simpa using fun e => ⟨e, fun _ h => no (UScalar.eq_of_val_eq h)⟩
  intro y hy
  apply WP.spec_bind (next_ lt (by scalar_tac))
  intro i' hi
  simp only [WP.spec_ok]
  refine ⟨lt, hi, fun e => ⟨(so_far (hy e).1).1, fun b hb => ?_⟩⟩
  rcases mem_next lt hb with h | rfl
  · exact (so_far (hy e).1).2 b h
  · exact hl ▸ (hy e).2

private theorem securities_barred_spec (g : Gate) (buys : Slice books.basket.Bought) (count : Usize) :
    securities_barred g buys count ⦃ w => w.val.length = count.val ∧ ∀ (j : ℕ) (x : Bool), w.val[j]? = some x →
      x = false → ∃ lot : HeldLot, lot.security.val = j ∧
        Cleared g.near.val buys.val g.related.val g.today.val g.window.val lot False ⦄ := by
  unfold securities_barred securities_barred_loop
  apply gathered (n := count.val) (fun j (x : Bool) => x = false → ∃ lot : HeldLot, lot.security.val = j ∧
    Cleared g.near.val buys.val g.related.val g.today.val g.window.val lot False)
  rintro v i le size
  simp only [securities_barred_loop.body]
  split
  swap
  · simp only [WP.spec_ok]
    exact ⟨by scalar_tac, trivial⟩
  have lt : i.val < count.val := by scalar_tac
  apply WP.spec_bind (bars_spec _ _ _ _ _ _ _)
  intro b hb
  apply WP.spec_bind (push_ size lt (by scalar_tac) _)
  intro v' hv
  apply WP.spec_bind (next_ lt (by scalar_tac))
  intro i' hi
  simp only [WP.spec_ok]
  refine ⟨lt, hi, b, hv, fun e => ⟨⟨i, 0#usize, g.today⟩, rfl, ?_⟩⟩
  by_contra no
  have := hb.mpr (by simpa [deref_val] using no)
  rw [e] at this
  cases this

private theorem pools_barred_spec (g : Gate) (buys : Slice books.basket.Bought) (count : Usize) :
    pools_barred g buys count ⦃ w => w.val.length = count.val ∧ ∀ (j : ℕ) (x : Bool), w.val[j]? = some x →
      x = false → PoolFree g buys.val j ⦄ := by
  unfold pools_barred pools_barred_loop
  apply gathered (n := count.val) (fun j (x : Bool) => x = false → PoolFree g buys.val j)
  rintro v i le size
  simp only [pools_barred_loop.body]
  split
  swap
  · simp only [WP.spec_ok]
    exact ⟨by scalar_tac, trivial⟩
  have lt : i.val < count.val := by scalar_tac
  apply WP.spec_bind (pool_barred_spec g buys i)
  intro b hb
  apply WP.spec_bind (push_ size lt (by scalar_tac) _)
  intro v' hv
  apply WP.spec_bind (next_ lt (by scalar_tac))
  intro i' hi
  simp only [WP.spec_ok]
  exact ⟨lt, hi, b, hv, hb⟩

private theorem clear_spec (l : Slice Bool) (i : Usize) :
    clear l i ⦃ x => x = true → l.val[i.val]? = some false ⦄ := by
  unfold clear
  simp only
  split
  · rename_i h
    have lt : i.val < l.val.length := by scalar_tac
    apply WP.spec_bind (Slice.index_usize_spec l i lt)
    intro b hb
    simp only [WP.spec_ok, List.getElem?_eq_getElem lt, ← hb]
    cases b <;> simp
  · simp

/-- **A lot whose security and whose pool each bar nothing is not held back.** -/
private theorem not_held {r : Request} {g : Gate} {alone : Bool} {o : Offer} {v : Watched} {lot : HeldLot}
    (of : lot.security.val = v.lot.security.val)
    (security : Cleared g.near.val (mayBuy r g) g.related.val g.today.val g.window.val lot False)
    (pool : PoolFree g (mayBuy r g) v.lot.pool.val) : ¬ Held r g alone o v := by
  rintro ⟨lost, -, -, barred⟩
  obtain ⟨h1, h2, -, h4⟩ := security
  rw [of] at h1 h2 h4
  exact barred ⟨h1, h2, fun _ => pool.1, fun l hl near =>
    ⟨(h4 l hl near).1, (h4 l hl near).2.1, fun _ => pool.2 l hl near⟩⟩

private theorem held_spec (r : Request) (g : Gate) (may : Slice books.basket.Bought)
    (hm : may.val = mayBuy r g) (offers : Slice Offer) (w : Slice Watched) (alone : Bool) :
    held r.settings.charges g may offers w alone ⦃ x => ∀ now, x = some now →
      HoldsBack r g alone offers.val w.val now.val ⦄ := by
  classical
  unfold held
  simp only
  split
  · simp
  rename_i same
  have same : w.val.length = offers.val.length := by
    simp only [bne_iff_ne, ne_eq, not_not] at same
    simpa using congrArg UScalar.val same
  apply WP.spec_bind (sizes_total w)
  rintro ⟨count, count'⟩ -
  apply WP.spec_bind (securities_barred_spec g may count)
  rintro securities ⟨-, hs⟩
  apply WP.spec_bind (pools_barred_spec g may count')
  rintro pools ⟨-, hp⟩
  rw [hm] at hs hp
  unfold held_loop
  apply WP.spec_bind (gathered (n := offers.val.length) (fun i (x : Offer) => ∀ o v,
    offers.val[i]? = some o → w.val[i]? = some v →
      x = if Held r g alone o v then { o with left := 0#u64, entire := false } else o) _ ?_)
  · rintro all ⟨size, each⟩
    simp only [WP.spec_ok]
    rintro now e
    cases e
    refine ⟨same, size, fun i o v ho hv => ?_⟩
    have lt : i < all.val.length := by
      rw [size]; exact (List.getElem?_eq_some_iff.mp ho).1
    rw [List.getElem?_eq_getElem lt, each i _ (List.getElem?_eq_getElem lt) o v ho hv]
  rintro v i le size
  simp only [held_loop.body]
  split
  swap
  · simp only [WP.spec_ok]
    exact ⟨by scalar_tac, trivial⟩
  have lt : i.val < offers.val.length := by scalar_tac
  apply WP.spec_bind (Slice.index_usize_spec offers i lt)
  intro o ho
  apply WP.spec_bind (Slice.index_usize_spec w i (show i.val < w.val.length by omega))
  intro u hu
  apply WP.spec_bind (clear_spec _ _)
  intro b h1
  apply WP.spec_bind (Pₘ := fun free : Bool => free = true → ¬ Held r g alone o u)
  · cases b
    · simp
    refine WP.spec_mono (clear_spec _ _) fun x h2 e => ?_
    rw [deref_val] at h1 h2
    obtain ⟨lot, of, security⟩ := hs _ _ (h1 rfl) rfl
    exact not_held of security (hp _ _ (h2 e) rfl)
  intro free hfree
  apply WP.spec_bind (Pₘ := fun x : Offer =>
    x = if Held r g alone o u then { o with left := 0#u64, entire := false } else o)
  · cases free
    · apply WP.spec_bind (held_back_spec r g may hm o u alone)
      intro b hb
      by_cases k : Held r g alone o u
      · simp [k, hb.mpr k]
      · have : b = false := by simpa using fun e => k (hb.mp e)
        simp [k, this]
    · simp [hfree rfl]
  intro x hx
  apply WP.spec_bind (push_ size lt (by scalar_tac) _)
  intro all' hall
  apply WP.spec_bind (next_ lt (by scalar_tac))
  intro i' hi
  simp only [WP.spec_ok]
  refine ⟨lt, hi, _, hall, fun o' v' ho' hv' => ?_⟩
  rw [List.getElem?_eq_getElem lt, ← ho, Option.some.injEq] at ho'
  rw [List.getElem?_eq_getElem (by omega), ← hu, Option.some.injEq] at hv'
  subst ho' hv'
  exact hx

/-- The units of the order of security `s`, none when there is no such order. -/
private def unitsIn (orders : List Sold) (s : ℕ) : ℕ := (orders[s]?.map (·.units.val)).getD 0

private theorem pieces_spec (unit : U64) (o : Offer) (orders : Slice Sold) (alone : Bool) :
    books.answer.pieces unit o orders alone ⦃ x => ∃ k, x = some k ∧ k.val = if alone then 1 else
      unitsIn orders.val o.security.val / min o.left.val unit.val ⦄ := by
  unfold books.answer.pieces
  cases alone
  swap
  · simp
  simp only [Bool.false_eq_true, ite_false]
  apply WP.spec_bind (Pₘ := fun x : U64 => x.val = min o.left.val unit.val)
  · unfold smallest
    split <;> rename_i h <;> simp only [WP.spec_ok] <;> scalar_tac
  intro piece hp
  rw [← hp]
  split
  · rename_i z
    simp [z]
  rename_i nz
  split
  · rename_i ge
    have : orders.val.length ≤ o.security.val := by scalar_tac
    simp [unitsIn, List.getElem?_eq_none this]
  rename_i lt
  have lt : o.security.val < orders.val.length := by scalar_tac
  apply WP.spec_bind (Slice.index_usize_spec orders o.security lt)
  intro x hx
  apply WP.spec_bind (U64.div_spec x.units (y := piece) (by scalar_tac))
  intro k hk
  simp only [WP.spec_ok]
  refine ⟨k, rfl, ?_⟩
  rw [hk, unitsIn, List.getElem?_eq_getElem lt, hx]
  rfl

/-- What `risk` answers of `sold` units of a lot. -/
private def Risks (c : Charges) (alone : Bool) (order : ℕ → ℕ) (o : Offer) (v : Watched)
    (sold : ℕ) (lost : Bool × Bool) : Prop :=
  if sold = 0 then lost = (false, false) else ∃ k : U64,
    k.val = (if alone then 1 else order o.security.val / min o.left.val c.unit.val) ∧
      loses c o.price o.left v.needs (some k) = ok lost

private theorem risk_spec (c : Charges) (o : Offer) (v : Watched) (sold : U64)
    (orders : Slice Sold) (alone : Bool) :
    risk c o v.needs sold orders alone ⦃ x =>
      Risks c alone (unitsIn orders.val) o v sold.val x ⦄ := by
  unfold risk
  split
  · rename_i z
    simp [Risks, z]
  rename_i nz
  have nz : sold.val ≠ 0 := by scalar_tac
  apply WP.spec_bind (pieces_spec c.unit o orders alone)
  rintro _ ⟨k, rfl, hk⟩
  obtain ⟨lost, e⟩ := loses_total c o.price o.left v.needs (some k)
  rw [e, WP.spec_ok, Risks, ite_eq_right nz]
  exact ⟨k, hk, e⟩

private theorem risks_spec (c : Charges) (offers : Slice Offer) (w : Slice Watched)
    (sold : Slice U64) (orders : Slice Sold) (alone : Bool) :
    risks c offers w sold orders alone ⦃ x => ∀ all, x = some all →
      w.val.length = offers.val.length ∧ all.val.length = offers.val.length ∧
      ∀ (i : ℕ) (h : i < offers.val.length) (v : Watched) (l : Bool × Bool), w.val[i]? = some v →
        all.val[i]? = some l → Risks c alone (unitsIn orders.val) offers.val[i] v
          (takenOf sold.val (⟨i, h⟩ : Fin offers.val.length)) l ⦄ := by
  unfold risks
  simp only
  split
  · simp
  rename_i same
  split
  · simp
  rename_i same'
  have same : w.val.length = offers.val.length := by
    simp only [bne_iff_ne, ne_eq, not_not] at same
    simpa using congrArg UScalar.val same
  have same' : sold.val.length = offers.val.length := by
    simp only [bne_iff_ne, ne_eq, not_not] at same'
    simpa using congrArg UScalar.val same'
  unfold risks_loop
  apply WP.spec_bind (gathered (n := offers.val.length) (fun i (x : Bool × Bool) =>
    ∀ (h : i < offers.val.length) (v : Watched), w.val[i]? = some v →
      Risks c alone (unitsIn orders.val) offers.val[i] v
        (takenOf sold.val (⟨i, h⟩ : Fin offers.val.length)) x) _ ?_)
  · rintro all ⟨size, each⟩
    simp only [WP.spec_ok]
    rintro _ e
    cases e
    exact ⟨same, size, fun i h v l hv hl => each i l hl h v hv⟩
  rintro v i le size
  simp only [risks_loop.body]
  split
  swap
  · simp only [WP.spec_ok]
    exact ⟨by scalar_tac, trivial⟩
  have lt : i.val < offers.val.length := by scalar_tac
  apply WP.spec_bind (Slice.index_usize_spec offers i lt)
  intro o ho
  apply WP.spec_bind (Slice.index_usize_spec w i (show i.val < w.val.length by omega))
  intro u hu
  apply WP.spec_bind (taken_at lt same')
  intro n hn
  apply WP.spec_bind (risk_spec c o u n orders alone)
  intro l hl
  apply WP.spec_bind (push_ size lt (by scalar_tac) _)
  intro all' hall
  apply WP.spec_bind (next_ lt (by scalar_tac))
  intro i' hi
  simp only [WP.spec_ok]
  refine ⟨lt, hi, _, hall, fun h' v' hv' => ?_⟩
  rw [List.getElem?_eq_getElem (by omega), ← hu, Option.some.injEq] at hv'
  subst hv'
  rw [← hn]
  exact ho ▸ hl

private theorem refused_spec (g : Gate) (buys : Slice books.basket.Bought) (w : Slice Watched)
    (lost : Slice (Bool × Bool)) (same : lost.val.length = w.val.length) :
    refused g buys w lost ⦃ x => x = true ↔ ∃ (i : ℕ) (v : Watched) (l : Bool × Bool),
      w.val[i]? = some v ∧ lost.val[i]? = some l ∧ Barred g buys.val v.lot l ⦄ := by
  unfold refused refused_loop
  apply down (n := w.val.length) (fun j (x : Bool) => x = true ↔
    ∃ (i : ℕ) (v : Watched) (l : Bool × Bool), i < j ∧
      w.val[i]? = some v ∧ lost.val[i]? = some l ∧ Barred g buys.val v.lot l)
  · simp
  rintro found i le so_far
  simp only [refused_loop.body]
  split
  swap
  · have all : i.val = w.val.length := by scalar_tac
    simp only [WP.spec_ok]
    rw [so_far]
    constructor
    · rintro ⟨i, v, l, -, h⟩; exact ⟨i, v, l, h⟩
    · rintro ⟨i, v, l, h⟩
      exact ⟨i, v, l, by rw [all]; exact (List.getElem?_eq_some_iff.mp h.1).1, h⟩
  have lt : i.val < w.val.length := by scalar_tac
  split
  swap
  · exfalso
    scalar_tac
  apply WP.spec_bind (Slice.index_usize_spec w i lt)
  intro v hv
  apply WP.spec_bind (Slice.index_usize_spec lost i (show i.val < lost.val.length by omega))
  intro l hl
  apply WP.spec_bind (barred_spec g buys v.lot l)
  intro b hb
  apply WP.spec_bind (Pₘ := fun x : Bool => x = (b || found))
  · cases b <;> simp
  rintro _ rfl
  apply WP.spec_bind (next_ lt (by scalar_tac))
  intro i' hi
  simp only [WP.spec_ok]
  refine ⟨lt, hi, ?_⟩
  have ev : w.val[i.val]? = some v := by rw [List.getElem?_eq_getElem lt, hv]
  have el : lost.val[i.val]? = some l := by rw [List.getElem?_eq_getElem (by omega), hl]
  rw [Bool.or_eq_true, hb, so_far]
  constructor
  · rintro (h | ⟨j, v', l', h, k⟩)
    · exact ⟨i.val, v, l, by omega, ev, el, h⟩
    · exact ⟨j, v', l', by omega, k⟩
  · rintro ⟨j, v', l', h, k1, k2, k3⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact Or.inr ⟨j, v', l', h, k1, k2, k3⟩
    · rw [ev, Option.some.injEq] at k1
      rw [el, Option.some.injEq] at k2
      subst k1 k2
      exact Or.inl k3

/-- The two readings of a sleeve agree. -/
private theorem none_barred_iff {q : Request} {g : Gate} {alone : Bool} {order : ℕ → ℕ}
    {buys : List books.basket.Bought} {offers : Slice Offer} {w : List Watched}
    {sold : Fin offers.val.length → ℕ} {lost : List (Bool × Bool)}
    (size : w.length = offers.val.length) (size' : lost.length = offers.val.length)
    (h : ∀ (i : ℕ) (h : i < offers.val.length) (v : Watched) (l : Bool × Bool), w[i]? = some v →
      lost[i]? = some l →
        Risks q.settings.charges alone order offers.val[i] v (sold ⟨i, h⟩) l) :
    (∃ (i : ℕ) (v : Watched) (l : Bool × Bool),
      w[i]? = some v ∧ lost[i]? = some l ∧ Barred g buys v.lot l) ↔
      ¬ NoneBarred q g alone order buys (lotsOf offers) w sold := by
  constructor
  · rintro ⟨i, v, l, hv, hl, barred⟩ none_
    have lt : i < offers.val.length := size ▸ (List.getElem?_eq_some_iff.mp hv).1
    have k := h i lt v l hv hl
    unfold Risks at k
    split at k
    · rw [k] at barred
      simp [Barred] at barred
    · rename_i nz
      obtain ⟨k, hk, e⟩ := k
      exact none_ ⟨i, lt⟩ v k l hv (Nat.pos_of_ne_zero nz) hk e barred
  · intro no
    by_contra none_
    refine no fun a v k l hv pos hk e barred => none_ ?_
    have lt : a.val < lost.length := by have := a.isLt; omega
    have hl := List.getElem?_eq_getElem lt
    have x := h a.val a.isLt v _ hv hl
    unfold Risks at x
    rw [ite_eq_right (Nat.ne_of_gt pos)] at x
    obtain ⟨k', hk', e'⟩ := x
    obtain rfl : k = k' := UScalar.eq_of_val_eq (hk.trans hk'.symm)
    have same : l = lost[a.val] := by
      have := e.symm.trans e'
      simpa using this
    exact ⟨a.val, v, _, hv, hl, same ▸ barred⟩

private theorem units_in {r : Request} {b : Bond r → ℕ} {t : Stock r → ℕ} {l : List Sold}
    {all : Fin r.companies.of.val.length → Sold} (is : Lists l all) (h : Orders r b t all)
    {x : Basket r} (hb : x.soldBonds = b) (ht : x.soldStocks = t) :
    unitsIn l = orderOf r x := by
  obtain ⟨size, each⟩ := is
  funext s
  unfold unitsIn orderOf
  split <;> rename_i lt
  · rw [List.getElem?_eq_getElem (size ▸ lt), each ⟨s, lt⟩, hb, ht]
    exact (h ⟨s, lt⟩).1
  · rw [List.getElem?_eq_none (by omega)]
    rfl

theorem buys_some_spec (quote : Option Quote) (b : Option books.broker_cash.Bought) :
    buys_some quote b ⦃ x => x = true ↔ quote.isSome = true ∧ 0 < sharesOf b ⦄ := by
  unfold buys_some
  cases b with
  | none => simp [sharesOf]
  | some b => cases quote <;> simp [sharesOf]

private theorem checked_spec (r : Request) (g : Gate) (room : Room g) (d : Decision)
    (alone : Bool) :
    checked r g d alone ⦃ x => ∀ ch bad, x = some (ch, bad) → ch.decision = d ∧
      (bad = true ↔ ¬ Accepted r g alone (basketOf r d)) ⦄ := by
  unfold checked
  simp only
  apply WP.spec_bind (orders_spec r _ _)
  rintro (_ | orders) h
  · simp
  obtain ⟨all, is, sums⟩ := h orders rfl
  rw [deref_val d.cash.sold_bonds, deref_val d.cash.sold_stocks] at sums
  have units : unitsIn orders.val = orderOf r (basketOf r d) := units_in is sums rfl rfl
  simp only
  apply WP.spec_bind (risks_spec _ _ _ _ _ alone)
  rintro (_ | bonds) h
  · simp
  obtain ⟨sb, sb', b⟩ := h bonds rfl
  simp only
  apply WP.spec_bind (risks_spec _ _ _ _ _ alone)
  rintro (_ | stocks) h
  · simp
  obtain ⟨ss, ss', t⟩ := h stocks rfl
  simp only
  apply WP.spec_bind (buys_some_spec _ _)
  intro x hx
  apply WP.spec_bind (buys_some_spec _ _)
  intro y hy
  apply WP.spec_bind (buys_spec' g room x y)
  intro bought hbought
  rw [show (x = true) = _ from propext hx, show (y = true) = _ from propext hy] at hbought
  rw [deref_val orders, units, deref_val d.cash.sold_bonds] at b
  rw [deref_val orders, units, deref_val d.cash.sold_stocks] at t
  have b := none_barred_iff (g := g) (buys := bought.val) sb sb' b
  have t := none_barred_iff (g := g) (buys := bought.val) ss ss' t
  apply WP.spec_bind (refused_spec g _ _ _ (by rw [deref_val bonds, sb', sb]))
  intro b1 h1
  rw [deref_val bonds, deref_val bought, b, deref_val g.bonds] at h1
  split
  · rename_i yes
    simp only [WP.spec_ok]
    rintro ch bad e
    cases e
    refine ⟨rfl, ?_⟩
    simp only [true_iff]
    exact fun ok => h1.mp yes (hbought ▸ ok.1)
  rename_i no
  apply WP.spec_bind (refused_spec g _ _ _ (by rw [deref_val stocks, ss', ss]))
  intro b2 h2
  rw [deref_val stocks, deref_val bought, t, deref_val g.stocks] at h2
  simp only [WP.spec_ok]
  rintro ch bad e
  cases e
  refine ⟨rfl, ?_⟩
  rw [h2]
  have k1 := not_not.mp fun h => no (h1.mpr h)
  rw [hbought] at k1 ⊢
  exact not_congr ⟨fun k => ⟨k1, k⟩, And.right⟩

/-- **One asking.** -/
private theorem ask_spec (r : Request) (g : Gate) (room : Room g) (alone : Bool) :
    ask r g alone ⦃ x => match x with
      | .Basket q c bad => q = r ∧ ∃ o, Offered r g alone o ∧ Only o (basketOf o c.decision) ∧
          (bad = true ↔ ¬ Accepted o g alone (basketOf o c.decision))
      | .Unfit => ∃ o, Offered r g alone o ∧ ¬ Fit o
      | .Charges => ∃ o, Offered r g alone o ∧ Fit o ∧ ∀ y, ¬ Right o y
      | .TooLarge => True ⦄ := by
  unfold ask
  simp only
  apply WP.spec_bind (buys_spec' g room _ _)
  intro may hm
  have hm : (alloc.vec.Vec.deref may).val = mayBuy r g := by rw [deref_val]; exact hm
  apply WP.spec_bind (held_spec r g _ hm _ _ alone)
  rintro (_ | bonds) h
  · simp
  have hb := h bonds rfl
  rw [deref_val, deref_val] at hb
  simp only
  apply WP.spec_bind (held_spec r g _ hm _ _ alone)
  rintro (_ | stocks) h
  · simp
  have hs := h stocks rfl
  rw [deref_val, deref_val] at hs
  have asked : Offered r g alone { r with bonds, stocks } := ⟨bonds, stocks, rfl, hb, hs⟩
  simp only [exchanged, bind_ok]
  apply WP.spec_bind (one_basket { r with bonds, stocks })
  rintro (⟨q, d⟩ | _ | _ | _) h
  · obtain ⟨rfl, sole⟩ := h
    simp only
    apply WP.spec_bind (checked_spec _ g room d alone)
    rintro (_ | ⟨c, bad⟩) h
    · simp
    obtain ⟨rfl, h⟩ := h c bad rfl
    exact (WP.spec_ok (Asking.Basket r c bad)).mpr ⟨rfl, _, asked, sole, h⟩
  · exact (WP.spec_ok _).mpr ⟨_, asked, h⟩
  · exact (WP.spec_ok _).mpr ⟨_, asked, h⟩
  · simp

/-- **The household has one answer to one request.** Its basket is the one right basket of what
is first asked, when no sale of that could be at a barred loss; otherwise that of the second
asking, and no sale of that one could be. With it comes the basket refused before it, if any.
When the answer is that the request is not `Fit`, or that the charges cannot be paid, that is so
of the asking it comes from. -/
theorem one_answer (r : Request) (g : Gate) (room : Room g) :
    answer r g ⦃ x => match x with
      | .Basket c none => ∃ o, Offered r g false o ∧ Only o (basketOf o c.decision) ∧
          Accepted o g false (basketOf o c.decision)
      | .Basket c (some first) =>
          (∃ o, Offered r g false o ∧ Only o (basketOf o first.decision) ∧
            ¬ Accepted o g false (basketOf o first.decision)) ∧
          ∃ o, Offered r g true o ∧ Only o (basketOf o c.decision) ∧
            Accepted o g true (basketOf o c.decision)
      | .Unfit => ∃ alone o, Offered r g alone o ∧ ¬ Fit o
      | .Charges => ∃ alone o, Offered r g alone o ∧ Fit o ∧ ∀ y, ¬ Right o y
      | .TooLarge => True ⦄ := by
  unfold answer
  apply WP.spec_bind (ask_spec r g room false)
  rintro (⟨q, c, bad⟩ | _ | _ | _) h
  · obtain ⟨rfl, o, asked, sole, h⟩ := h
    simp only
    split
    swap
    · rename_i no
      exact (WP.spec_ok _).mpr ⟨o, asked, sole, not_not.mp fun k => no (h.mpr k)⟩
    rename_i yes
    unfold again
    apply WP.spec_bind (ask_spec q g room true)
    rintro (⟨q', c', bad'⟩ | _ | _ | _) k
    · obtain ⟨-, o', asked', sole', -⟩ := k
      exact (WP.spec_ok _).mpr ⟨⟨o, asked, sole, h.mp yes⟩, o', asked', sole',
        second_accepted asked' sole'.1 sole'.2.1⟩
    · exact (WP.spec_ok _).mpr ⟨true, k⟩
    · exact (WP.spec_ok _).mpr ⟨true, k⟩
    · simp
  · exact (WP.spec_ok _).mpr ⟨false, h⟩
  · exact (WP.spec_ok _).mpr ⟨false, h⟩
  · simp

end Merrillfront.OneBasket
