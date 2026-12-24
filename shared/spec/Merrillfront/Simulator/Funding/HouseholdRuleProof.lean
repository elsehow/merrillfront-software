module

public import Merrillfront.Simulator.Funding.HouseholdRule
import all Aeneas.Std.Scalar.SaturatingOps

/-!
# The translated Rust gives the right basket

`books::decide::decide` carries out the household's rule stage by stage. Each stage is shown
to meet its conditions of `HouseholdRule.lean`: here up to the review, and in
`HouseholdRuleDecides.lean` the rest, with the theorem of the whole (`one_basket`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice books.companies
open books.decide (Request Shelter Opening Review Cash Purchases Decision Answer)
open books.broker_cash (Charges Quote)
open Merrillfront.BrokerCash.Native (narrow_spec clipped)

namespace Merrillfront.OneBasket

/-! ## What the Rust says, in the terms of the conditions -/

def sheltering (s : Shelter) : Sheltering :=
  ⟨s.bought.val, s.stock.val, s.sell.val, s.buy.val, s.exchanged.val, s.left.val, s.after.val⟩

def opened (o : Opening) : Opened := ⟨o.first.val, o.keep.val, o.spare.val⟩

def reviewed (r : Request) (v : Review) : Reviewed r :=
  ⟨v.asked.stock.val, v.asked.cash.val, v.asked.bonds.val, takenOf v.bonds.val,
    takenOf v.stocks.band.val, takenOf v.stocks.chosen.val, takenOf v.stocks.excess.val,
    takenOf v.stocks.enough.val,
    takenOf v.stocks.sold.val, marked v.stocks.beyond.val⟩

def raising (r : Request) (c : Cash) : Raising r :=
  ⟨c.aside.val, takenOf c.bonds.sold.val, takenOf c.stocks.sold.val⟩

/-- The basket the Rust gives. -/
def basketOf (r : Request) (d : Decision) : Basket r :=
  ⟨takenOf d.cash.sold_bonds.val, takenOf d.cash.sold_stocks.val, sharesOf d.purchases.bills.bonds,
    sharesOf d.purchases.bills.stock, d.shelter.bought.val, d.shelter.exchanged.val,
    d.opening.first.val, d.purchases.last.val, marked d.review.stocks.beyond.val,
    d.purchases.short.val⟩

/-! ## Whether a request can be decided -/

/-- Each before the next is all in order. -/
private theorem in_order_of {n : ℕ} {o : Fin n → Offer}
    (h : ∀ (j : ℕ) (hj : j + 1 < n), Before (o ⟨j, by omega⟩).rank (o ⟨j + 1, hj⟩).rank) :
    ∀ a b : Fin n, a < b → Before (o a).rank (o b).rank := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ lt
  replace lt : a < b := lt
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - (a + 1), by omega⟩
  induction d with
  | zero => exact h a hb
  | succ d ih =>
    exact lt_trans (ih (by omega) (by omega)) (h (a + 1 + d) hb)

private theorem in_order_spec (offers : Slice Offer) :
    books.decide.in_order offers ⦃ b => b = true ↔
      ∀ a b, a < b → Before (lotsOf offers a).rank (lotsOf offers b).rank ⦄ := by
  unfold books.decide.in_order books.decide.in_order_loop
  apply loop.spec_decr_nat (measure := fun (x : Bool × Usize) => offers.val.length - x.2.val)
    (inv := fun (x : Bool × Usize) => 1 ≤ x.2.val ∧ (x.1 = true ↔ ∀ (j : ℕ)
      (hj : j + 1 < offers.val.length), j + 1 < x.2.val →
        Before (lotsOf offers ⟨j, by omega⟩).rank (lotsOf offers ⟨j + 1, hj⟩).rank))
  · rintro ⟨fine, i⟩ ⟨one, sofar⟩
    simp only at one sofar
    simp only [books.decide.in_order_loop.body]
    split
    · rename_i lt
      have hi : i.val < offers.val.length := by simpa using lt
      apply WP.spec_bind (Pₘ := fun b : Bool => b = true ↔ fine = true ∧
        Before (lotsOf offers ⟨i.val - 1, by omega⟩).rank (lotsOf offers ⟨i.val, hi⟩).rank)
      · split
        · rename_i f
          apply WP.spec_bind (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
          rintro i2 ⟨h2, -⟩
          have h2 : i2.val = i.val - 1 := by simpa using h2
          apply WP.spec_bind (lot_at (show i2.val < offers.val.length by omega))
          rintro a ha
          apply WP.spec_bind (lot_at hi)
          rintro b rfl
          refine WP.spec_mono (reached_before_spec _ _) fun x hx => ?_
          rw [hx, ha]
          simp only [f, true_and, h2]
        · rename_i f
          simp [f]
      · intro next hn
        apply WP.spec_bind (next_ hi offers.property)
        intro i2 h2
        simp only [WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hn, sofar]
        constructor
        · rintro ⟨h, last⟩ j hj lt'
          rcases Nat.lt_or_ge (j + 1) i.val with l | g
          · exact h j hj l
          · obtain rfl : j = i.val - 1 := by omega
            have e : i.val - 1 + 1 = i.val := by omega
            simpa only [e] using last
        · intro h
          refine ⟨fun j hj l => h j hj (by omega), ?_⟩
          have := h (i.val - 1) (by omega) (by omega)
          have e : i.val - 1 + 1 = i.val := by omega
          simpa only [e] using this
    · rename_i ge
      have ge : offers.val.length ≤ i.val := by simpa using ge
      simp only [WP.spec_ok]
      rw [sofar]
      exact ⟨fun h => in_order_of fun j hj => h j hj (by omega),
        fun h j hj _ => h _ _ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))⟩
  · exact ⟨by simp, by simp⟩

theorem fit_spec (r : Request) : books.decide.fit r ⦃ b => b = true ↔ Fit r ⦄ := by
  have at_ : ∀ (k : Usize) (h : k.val < 4), Array.index_usize r.settings.band k ⦃ x =>
      x.val = bound r.settings.band ⟨k.val, h⟩ ⦄ := fun k h =>
    WP.spec_mono (Array.index_usize_spec _ k (by simpa using h)) fun x hx => by rw [hx]
  unfold books.decide.fit
  split
  swap
  · rename_i h
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun f => h (by simpa using f.unit)
  rename_i h0
  apply WP.spec_bind (at_ 0#usize (by simp))
  intro b0 e0
  apply WP.spec_bind (at_ 1#usize (by simp))
  intro b1 e1
  split
  swap
  · rename_i h
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun f => h (show b0.val ≤ b1.val by rw [e0, e1]; exact f.band.1)
  rename_i h1
  apply WP.spec_bind (at_ 2#usize (by simp))
  intro b2 e2
  split
  swap
  · rename_i h
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun f => h (show b1.val ≤ b2.val by rw [e1, e2]; exact f.band.2.1)
  rename_i h2
  apply WP.spec_bind (at_ 3#usize (by simp))
  intro b3 e3
  split
  swap
  · rename_i h
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun f => h (show b2.val ≤ b3.val by rw [e2, e3]; exact f.band.2.2.1)
  rename_i h3
  split
  swap
  · rename_i h
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun f => h (show b3.val ≤ 1000000 by rw [e3]; exact f.band.2.2.2)
  rename_i h4
  split
  swap
  · rename_i h
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun f => h (show r.settings.target.val ≤ 1000000 from f.target)
  rename_i h5
  simp only
  split
  swap
  · rename_i h
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun f => h f.buys
  rename_i h6
  have band : InOrder r.settings.band := by
    replace h1 : b0.val ≤ b1.val := h1
    replace h2 : b1.val ≤ b2.val := h2
    replace h3 : b2.val ≤ b3.val := h3
    replace h4 : b3.val ≤ 1000000 := h4
    rw [e0, e1] at h1
    rw [e1, e2] at h2
    rw [e2, e3] at h3
    rw [e3] at h4
    exact ⟨h1, h2, h3, h4⟩
  apply WP.spec_bind (in_order_spec _)
  intro x hx
  split
  swap
  · rename_i h
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun f => h (hx.mpr f.bonds)
  rename_i h7
  refine WP.spec_mono (in_order_spec _) fun y hy => ?_
  rw [hy]
  exact ⟨fun h => ⟨by simpa using h0, band, h5, h6, hx.mp h7, h⟩, fun f => f.stocks⟩

/-! ## The sheltered accounts -/

private theorem idle_spec (accounts : Slice Sheltered) :
    books.decide.idle accounts ⦃ v => v.val = accounts.val.map fun _ => (0#u64, 0#u64) ⦄ := by
  unfold books.decide.idle books.decide.idle_loop
  apply down (n := accounts.val.length) (fun i (v : alloc.vec.Vec (U64 × U64)) =>
    v.val = (accounts.val.take i).map fun _ => (0#u64, 0#u64))
  · simp
  intro v i le sofar
  simp only [books.decide.idle_loop.body]
  split
  · rename_i lt
    have hi : i.val < accounts.val.length := by simpa using lt
    apply WP.spec_bind (push_ (by rw [sofar]; simp; omega) hi accounts.property _)
    intro v' hv
    apply WP.spec_bind (next_ hi accounts.property)
    intro i' h'
    simp only [WP.spec_ok]
    refine ⟨hi, h', ?_⟩
    rw [hv, sofar, List.take_add_one, List.getElem?_eq_getElem hi, List.map_append]
    rfl
  · rename_i ge
    simp only [WP.spec_ok]
    rw [sofar, List.take_of_length_le (by simpa using ge)]

private theorem given_by_spec (places : Slice Usize) (cents : Slice U64) (account : Usize) :
    books.decide.given_by places cents account ⦃ r => ∀ v, r = some v →
      v.val = givenBy places.val (cents.val.map (·.val)) account.val ⦄ := by
  let l := places.val.zip (cents.val.map (·.val))
  let f : Usize × ℕ → ℕ := fun e => if e.1.val = account.val then e.2 else 0
  have size : l.length = min places.val.length cents.val.length := by simp [l]
  unfold books.decide.given_by books.decide.given_by_loop
  apply down (n := l.length) (fun i (sum : U64) => sum.val = ((l.take i).map f).sum)
  · simp
  intro sum i le sofar
  have stop : l.length ≤ i.val → ∀ v, some sum = some v →
      v.val = givenBy places.val (cents.val.map (·.val)) account.val := by
    rintro ge v e
    cases e
    rw [sofar, List.take_of_length_le ge]
    rfl
  simp only [books.decide.given_by_loop.body]
  split
  swap
  · rename_i ge
    simp only [WP.spec_ok]
    exact stop (by have : places.val.length ≤ i.val := by simpa using ge
                   omega)
  rename_i lt
  split
  swap
  · rename_i ge
    simp only [WP.spec_ok]
    exact stop (by have : cents.val.length ≤ i.val := by simpa using ge
                   omega)
  rename_i lt'
  have h1 : i.val < places.val.length := by simpa using lt
  have h2 : i.val < cents.val.length := by simpa using lt'
  have hi : i.val < l.length := by omega
  have here : l[i.val]? = some (places.val[i.val], (cents.val[i.val]).val) := by
    rw [List.getElem?_eq_getElem hi]
    simp [l]
  apply WP.spec_bind (Slice.index_usize_spec places i h1)
  rintro p hp
  split
  · rename_i same
    apply WP.spec_bind (Slice.index_usize_spec cents i h2)
    intro c hc
    simp only [lift, bind_ok]
    cases e : sum.checked_add c with
    | none => simp
    | some more =>
    simp only
    apply WP.spec_bind (next_ h1 places.property)
    intro i' h'
    simp only [WP.spec_ok]
    refine ⟨hi, h', ?_⟩
    rw [checked_add_ e, List.take_add_one, here, sofar, List.map_append, List.sum_append, hc]
    simp [f, ← hp, same]
  · rename_i other
    apply WP.spec_bind (next_ h1 places.property)
    intro i' h'
    simp only [WP.spec_ok]
    refine ⟨hi, h', ?_⟩
    rw [List.take_add_one, here, sofar, List.map_append, List.sum_append]
    have : ¬ (places.val[i.val]).val = account.val := fun e =>
      other (hp.trans (UScalar.eq_of_val_eq e))
    simp [f, this]

private theorem trades_spec (a : Sheltered) (b : U64 × U64) (sells : Bool) (cents : U64) :
    books.decide.trades a b sells cents ⦃ r => ∀ c, r = some c →
      Trades a b (sells = true) cents.val c ⦄ := by
  obtain ⟨b1, b2⟩ := b
  unfold books.decide.trades
  simp only [lift, bind_ok]
  show (match a.cash.checked_sub b1 with
    | none => _
    | some cash => _) ⦃ _ ⦄
  cases e1 : a.cash.checked_sub b1 with
  | none => simp
  | some x1 =>
  simp only
  cases e2 : x1.checked_sub b2 with
  | none => simp
  | some x2 =>
  simp only
  cases e3 : a.stock.checked_add b1 with
  | none => simp
  | some x3 =>
  simp only
  cases e4 : a.bond.checked_add b2 with
  | none => simp
  | some x4 =>
  simp only
  have := checked_sub_ e1
  have := checked_sub_ e2
  have := checked_add_ e3
  have := checked_add_ e4
  cases sells
  · simp only [Bool.false_eq_true, ite_false, bind_ok]
    show (match x4.checked_sub cents with
      | none => _
      | some from1 => _) ⦃ _ ⦄
    cases e5 : x4.checked_sub cents with
    | none => simp
    | some x5 =>
    simp only
    cases e6 : x3.checked_add cents with
    | none => simp
    | some x6 =>
    have := checked_sub_ e5
    have := checked_add_ e6
    simp only [WP.spec_ok]
    rintro c e
    cases e
    constructor <;> simp <;> omega
  · simp only [ite_true, bind_ok]
    show (match x3.checked_sub cents with
      | none => _
      | some from1 => _) ⦃ _ ⦄
    cases e5 : x3.checked_sub cents with
    | none => simp
    | some x5 =>
    simp only
    cases e6 : x4.checked_add cents with
    | none => simp
    | some x6 =>
    have := checked_sub_ e5
    have := checked_add_ e6
    simp only [WP.spec_ok]
    rintro c e
    cases e
    constructor <;> simp <;> omega

private theorem traded_spec (accounts : Slice Sheltered) (bought : Slice (U64 × U64))
    (sells : Bool) (order : Slice Usize) (exchanged : Slice U64) :
    books.decide.traded accounts bought sells order exchanged ⦃ r => ∀ l, r = some l →
      l.val.length = accounts.val.length ∧
      ∀ (i : ℕ) (a : Sheltered) (b : U64 × U64) (c : Sheltered), accounts.val[i]? = some a →
        bought.val[i]? = some b → l.val[i]? = some c →
        Trades a b (sells = true) (givenBy order.val (exchanged.val.map (·.val)) i) c ⦄ := by
  unfold books.decide.traded
  simp only
  split
  · simp
  rename_i eq
  have len : bought.val.length = accounts.val.length := by simpa [bne_iff_ne] using eq
  unfold books.decide.traded_loop
  refine WP.spec_mono (listed (n := accounts.val.length) (fun i c => ∀ a b,
    accounts.val[i]? = some a → bought.val[i]? = some b →
      Trades a b (sells = true) (givenBy order.val (exchanged.val.map (·.val)) i) c) _ ?_)
    fun r h l e => ⟨(h l e).1, fun i a b c ha hb hc => (h l e).2 i c hc a b ha hb⟩
  intro v i le size
  simp only [books.decide.traded_loop.body]
  split
  · rename_i lt
    have hi : i.val < accounts.val.length := by simpa using lt
    apply WP.spec_bind (given_by_spec order exchanged i)
    rintro (_ | cents) hc
    · simp
    simp only
    apply WP.spec_bind (Slice.index_usize_spec accounts i hi)
    intro a ha
    apply WP.spec_bind (Slice.index_usize_spec bought i (show i.val < bought.val.length by omega))
    intro b hb
    apply WP.spec_bind (trades_spec a b sells cents)
    rintro (_ | c) ht
    · simp
    simp only
    apply WP.spec_bind (push_ size hi accounts.property _)
    intro v' hv
    apply WP.spec_bind (next_ hi accounts.property)
    intro i' h'
    simp only [WP.spec_ok]
    refine ⟨hi, h', c, hv, fun a' b' ha' hb' => ?_⟩
    rw [List.getElem?_eq_getElem hi, ← ha] at ha'
    rw [List.getElem?_eq_getElem (by omega), ← hb] at hb'
    cases ha'
    cases hb'
    exact hc cents rfl ▸ ht c rfl
  · rename_i ge
    simp only [WP.spec_ok]
    exact ⟨by simpa using ge, by trivial⟩

private theorem moves_spec (accounts : Slice Sheltered) (bought : Slice (U64 × U64))
    (order : Slice Usize) (sells : Bool) (whole : U64) :
    books.decide.moves accounts bought order sells whole ⦃ r => ∀ g rest l,
      r = some (g, rest, l) →
      Exchanges accounts.val bought.val sells order.val whole.val g.val rest.val ∧
      l.val.length = accounts.val.length ∧
      ∀ (i : ℕ) (a : Sheltered) (b : U64 × U64) (c : Sheltered), accounts.val[i]? = some a →
        bought.val[i]? = some b → l.val[i]? = some c →
        Trades a b (sells = true) (givenBy order.val (g.val.map (·.val)) i) c ⦄ := by
  unfold books.decide.moves
  apply WP.spec_bind (exchange_spec accounts bought order sells whole)
  rintro (_ | ⟨g, rest⟩) hg
  · simp
  simp only
  apply WP.spec_bind (traded_spec accounts bought sells order _)
  rintro (_ | l) hl
  · simp
  simp only [WP.spec_ok]
  rintro g' rest' l' e
  cases e
  have := hl l rfl
  rw [deref_val] at this
  exact ⟨hg g rest rfl, this⟩

/-- **The sheltered accounts trade so** (steps 1 to 3). -/
theorem shelter_spec (settings : Settings) (accounts : Slice Sheltered) (household before : U64)
    (review : Bool) (band : InOrder settings.band) (target : settings.target.val ≤ 1000000) :
    books.decide.shelter settings accounts household before review ⦃ r => ∀ s, r = some s →
      Shelters settings accounts.val household.val before.val review (sheltering s) ⦄ := by
  unfold books.decide.shelter
  apply WP.spec_bind (Pₘ := fun x : Settings × Bool => x.1 = settings ∧
    (x.2 = true ↔ review = true ∨ settings.invest_cash = true))
  · split <;> rename_i c <;> simp [c]
  rintro ⟨s', spent⟩ ⟨same, hs⟩
  obtain rfl : settings = s' := same.symm
  simp only at hs ⊢
  apply WP.spec_bind (Pₘ := fun x : Option (alloc.vec.Vec (U64 × U64) × U64) =>
    ∀ b n, x = some (b, n) → if spent = true
      then Invests household.val settings.target.val accounts.val before.val b.val n.val
      else b.val = accounts.val.map (fun _ => (0#u64, 0#u64)) ∧ n.val = before.val)
  · unfold books.decide.invested
    split <;> rename_i c
    · simpa only [c, ite_true] using invest_spec accounts household before settings.target target
    · apply WP.spec_bind (idle_spec accounts)
      intro v hv
      simp only [WP.spec_ok]
      rintro b n e
      cases e
      simp [hv]
  rintro (_ | ⟨bought, stock⟩) hb
  · simp
  have hb := hb bought stock rfl
  simp only
  apply WP.spec_bind (Pₘ := fun x : U64 × U64 => if review = true
    then Shift settings.band household.val stock.val x.1.val x.2.val
    else x.1.val = 0 ∧ x.2.val = 0)
  · unfold books.decide.shifts
    split <;> rename_i c
    · simpa only [c, ite_true] using shift_spec settings.band household stock band
    · simp
  rintro ⟨sell, buy⟩ hsh
  simp only at hsh ⊢
  have done : ∀ (sells : Bool) (order : alloc.vec.Vec Usize) (whole : U64),
      (sells = true ↔ 0 < sell.val) →
      (∀ s : Shelter, s.sell = sell → s.buy = buy → (sheltering s).whole = whole.val ∧
        (sheltering s).order settings = order.val) →
      (do
        let moved ← books.decide.moves accounts (alloc.vec.Vec.deref bought)
          (alloc.vec.Vec.deref order) sells whole
        match moved with
        | none => ok none
        | some t =>
          let (exchanged, left, after) := t
          ok (some { bought, stock, sell, buy, exchanged, left, after } : Option Shelter)) ⦃ r =>
        ∀ s, r = some s →
          Shelters settings accounts.val household.val before.val review (sheltering s) ⦄ := by
    intro sells order whole hsells hwhole
    apply WP.spec_bind (moves_spec _ _ _ _ _)
    rintro (_ | ⟨g, rest, l⟩) hm
    · simp
    obtain ⟨h1, h2, h3⟩ := hm g rest l rfl
    rw [deref_val, deref_val] at h1
    rw [deref_val, deref_val] at h3
    show (ok (some (⟨bought, stock, sell, buy, g, rest, l⟩ : Shelter)) :
      Result (Option Shelter)) ⦃ _ ⦄
    rw [WP.spec_ok]
    rintro s e
    cases e
    obtain ⟨w1, w2⟩ := hwhole ⟨bought, stock, sell, buy, g, rest, l⟩ rfl rfl
    have same : decide (0 < sell.val) = sells := by
      cases sells <;> simp_all
    refine ⟨?_, hsh, ?_, h2, ?_⟩
    · simp only [← hs]; exact hb
    · rw [w1, w2]
      show Exchanges _ _ (decide (0 < sell.val)) _ _ _ _
      rw [same]; exact h1
    · intro i a b c ha hb' hc
      rw [w2]
      have := h3 i a b c ha hb' hc
      simp only [hsells] at this
      exact this
  show (books.decide.exchanges settings accounts (alloc.vec.Vec.deref bought) sell buy >>= _) ⦃ _ ⦄
  unfold books.decide.exchanges
  by_cases c : sell > 0#u64
  · rw [ite_eq_left c]
    have c : 0 < sell.val := by simpa using c
    exact done true settings.sell_stock_order sell (by simp [c]) fun s h1 h2 => by
      simp [sheltering, Sheltering.whole, Sheltering.order, h1, c]
  · rw [ite_eq_right c]
    have c : ¬ 0 < sell.val := by simpa using c
    exact done false settings.buy_stock_order buy (by simp; omega) fun s h1 h2 => by
      simp [sheltering, Sheltering.whole, Sheltering.order, h1, h2, c]

private theorem named_spec (accounts : Slice Sheltered) (places : Slice Usize) :
    books.decide.named accounts places ⦃ r => ∀ xs, r = some xs →
      Named accounts.val places.val xs.val ⦄ := by
  unfold books.decide.named books.decide.named_loop
  refine WP.spec_mono (listed (n := places.val.length) (fun i x => ∀ k,
    places.val[i]? = some k → accounts.val[k.val]? = some x) _ ?_) ?_
  · intro v i le size
    simp only [books.decide.named_loop.body]
    split
    · rename_i lt
      have hi : i.val < places.val.length := by simpa using lt
      apply WP.spec_bind (Slice.index_usize_spec places i hi)
      intro k hk
      split
      · simp
      rename_i known
      have known : k.val < accounts.val.length := by simpa using known
      apply WP.spec_bind (Slice.index_usize_spec accounts k known)
      intro x hx
      apply WP.spec_bind (push_ size hi places.property _)
      intro v' hv
      apply WP.spec_bind (next_ hi places.property)
      intro i' h'
      simp only [WP.spec_ok]
      refine ⟨hi, h', x, hv, fun k' hk' => ?_⟩
      rw [List.getElem?_eq_getElem hi, ← hk] at hk'
      cases hk'
      rw [List.getElem?_eq_getElem known, hx]
    · rename_i ge
      simp only [WP.spec_ok]
      exact ⟨by simpa using ge, by trivial⟩
  · rintro r h xs e
    obtain ⟨size, all⟩ := h xs e
    refine List.ext_getElem (by simp [size]) fun i h1 h2 => ?_
    simp only [List.length_map] at h1 h2
    simp only [List.getElem_map]
    exact all i _ (List.getElem?_eq_getElem h2) _ (List.getElem?_eq_getElem h1)

private theorem net_spec (turns : Slice Turn) :
    books.decide.net turns ⦃ r => ∀ v, r = some v →
      v.val = (turns.val.map (·.net.val)).sum ⦄ := by
  unfold books.decide.net books.decide.net_loop
  apply down (n := turns.val.length) (fun i (sum : U64) =>
    sum.val = ((turns.val.take i).map (·.net.val)).sum)
  · simp
  intro sum i le sofar
  simp only [books.decide.net_loop.body]
  split
  · rename_i lt
    have hi : i.val < turns.val.length := by simpa using lt
    apply WP.spec_bind (Slice.index_usize_spec turns i hi)
    intro t ht
    simp only [lift, bind_ok]
    cases e : sum.checked_add t.net with
    | none => simp
    | some more =>
    simp only
    apply WP.spec_bind (next_ hi turns.property)
    intro i' h'
    simp only [WP.spec_ok]
    refine ⟨hi, h', ?_⟩
    rw [checked_add_ e, sofar, List.take_add_one, List.getElem?_eq_getElem hi, ht,
      List.map_append, List.sum_append]
    simp
  · rename_i ge
    simp only [WP.spec_ok]
    rintro v e
    cases e
    rw [sofar, List.take_of_length_le (by simpa using ge)]

theorem give_spec (after : Slice Sheltered) (places : Slice Usize) (need : U64) :
    books.decide.give after places need ⦃ r => ∀ ts short, r = some (ts, short) →
      ∃ xs, Named after.val places.val xs ∧ Gives xs need.val ts.val short.val ⦄ := by
  unfold books.decide.give
  apply WP.spec_bind (named_spec after places)
  rintro (_ | xs) hx
  · simp
  simp only
  refine WP.spec_mono (turns_spec _ need) fun r h ts short e => ?_
  have := (h ts short e).1
  rw [deref_val] at this
  exact ⟨xs.val, hx xs rfl, this⟩

/-- **The accounts named first give so** (step 4). -/
theorem opens_spec (settings : Settings) (after : Slice Sheltered) (cash : U64) :
    books.decide.opens settings after cash ⦃ r => ∀ o, r = some o →
      Opens settings after.val cash.val (opened o) ⦄ := by
  unfold books.decide.opens
  simp only [lift, bind_ok]
  apply WP.spec_bind (give_spec after _ _)
  rintro (_ | ⟨first, short⟩) hg
  · simp
  obtain ⟨xs, named, gives⟩ := hg first short rfl
  rw [deref_val] at named
  rw [clipped] at gives
  simp only
  apply WP.spec_bind (net_spec _)
  rintro (_ | arrives) hn
  · simp
  have hn := hn arrives rfl
  rw [deref_val] at hn
  simp only
  split <;> rename_i c <;> simp only [WP.spec_ok] <;> rintro o e <;> cases e <;>
    exact ⟨⟨xs, _, named, gives⟩, by simp [opened, clipped, hn], by simp [opened, clipped, c]⟩

/-! ## What the household has of each company -/

private theorem stock_given_spec (turns : Slice Turn) :
    books.decide.stock_given turns ⦃ v => v.val = turns.val.map (·.stock) ⦄ := by
  unfold books.decide.stock_given books.decide.stock_given_loop
  apply down (n := turns.val.length) (fun i (v : alloc.vec.Vec U64) =>
    v.val = (turns.val.take i).map (·.stock))
  · simp
  intro v i le sofar
  simp only [books.decide.stock_given_loop.body]
  split
  · rename_i lt
    have hi : i.val < turns.val.length := by simpa using lt
    apply WP.spec_bind (Slice.index_usize_spec turns i hi)
    intro t ht
    apply WP.spec_bind (push_ (by rw [sofar]; simp; omega) hi turns.property _)
    intro v' hv
    apply WP.spec_bind (next_ hi turns.property)
    intro i' h'
    simp only [WP.spec_ok]
    refine ⟨hi, h', ?_⟩
    rw [hv, sofar, List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, ht]
    rfl
  · rename_i ge
    simp only [WP.spec_ok]
    rw [sofar, List.take_of_length_le (by simpa using ge)]

/-- The part of a list for company `k`; one for stock. -/
private def share (l : List U64) : Option ℕ → ℕ
  | none => 1
  | some k => (l[k]?.getD 0#u64).val

private theorem part_spec (parts : Slice U64) (k : Option Usize) :
    books.decide.part parts k ⦃ r => ∀ w, r = some w →
      w.val = share parts.val (k.map (·.val)) ⦄ := by
  unfold books.decide.part
  cases k with
  | none =>
    simp only [WP.spec_ok]
    rintro w e
    cases e
    rfl
  | some k =>
    simp only
    split
    · rename_i lt
      have hk : k.val < parts.val.length := by simpa using lt
      apply WP.spec_bind (Slice.index_usize_spec parts k hk)
      intro x hx
      simp only [WP.spec_ok]
      rintro w e
      cases e
      simp [share, List.getElem?_eq_getElem hk, hx]
    · simp

/-- What the review reads: the accounts after their trades, and the stock they gave. -/
private theorem stands_spec (r : Request) (after : Slice Sheltered) (gave : Slice U64)
    (s : Sheltering) (o : Opened) (hs : s.after = after.val)
    (ho : o.first.map (·.stock) = gave.val) (bought : U64) (before : U128) (k : Option Usize) :
    books.decide.stands r after gave bought before k ⦃ x => ∀ v, x = some v →
      v.val = stands r s o bought.val before.val (k.map (·.val)) ⦄ := by
  let K := k.map (·.val)
  let up : ℕ → ℕ := fun i => partOf r i K * ((s.after[i]?.map (·.stock.val)).getD 0)
  let off : ℕ → ℕ := fun i => partOf r i K *
    (((r.accounts.val[i]?.map (·.stock.val)).getD 0) +
      givenBy r.settings.cash_first.val (o.first.map (·.stock.val)) i)
  unfold books.decide.stands
  apply WP.spec_bind (part_spec _ k)
  rintro (_ | w) hw
  · simp
  have hw := hw w rfl
  rw [deref_val] at hw
  have hw : w.val = benchmarkOf r K := by rw [hw]; cases k <;> rfl
  simp only
  apply WP.spec_bind (add_part_spec before bought w)
  rintro (_ | start) hstart
  · simp
  have hstart := hstart start rfl
  simp only
  unfold books.decide.moved_stock books.decide.moved_stock_loop
  apply down (n := r.accounts.val.length) (fun i (x : U128 × U128) =>
    x.1.val = start.val + ∑ j ∈ Finset.range i, up j ∧ x.2.val = ∑ j ∈ Finset.range i, off j)
  · simp
  rintro ⟨a, b⟩ i le ⟨ha, hb⟩
  simp only at ha hb
  simp only [books.decide.moved_stock_loop.body]
  split
  · rename_i lt
    have hi : i.val < r.accounts.val.length := by simpa using lt
    apply WP.spec_bind (Pₘ := fun x : Option (U128 × U128) => ∀ c d, x = some (c, d) →
      c.val = a.val + up i.val ∧ d.val = b.val + off i.val)
    · unfold books.decide.stands_with
      simp only
      split
      · simp
      rename_i g1
      have g1 : i.val < after.val.length := by simpa using g1
      split
      · simp
      split
      · simp
      rename_i g3
      have g3 : i.val < r.account_funds.val.length := by simpa using g3
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec r.account_funds i g3)
      intro row hrow
      apply WP.spec_bind (part_spec _ k)
      rintro (_ | w) hw
      · simp
      have hw : w.val = partOf r i.val K := by
        rw [hw w rfl, deref_val]
        cases k
        · rfl
        · simp [share, partOf, K, List.getElem?_eq_getElem g3, hrow]
      simp only
      apply WP.spec_bind (given_by_spec _ gave i)
      rintro (_ | gives) hg
      · simp
      have hg := hg gives rfl
      rw [deref_val, ← ho, List.map_map] at hg
      simp only
      apply WP.spec_bind (Slice.index_usize_spec after i g1)
      intro x hx
      apply WP.spec_bind (add_part_spec a x.stock w)
      rintro (_ | has) h1
      · simp
      simp only
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec r.accounts i hi)
      intro y hy
      apply WP.spec_bind (add_part_spec b y.stock w)
      rintro (_ | had) h2
      · simp
      simp only
      apply WP.spec_bind (add_part_spec had gives w)
      rintro (_ | all) h3
      · simp
      simp only [WP.spec_ok]
      rintro c d e
      cases e
      constructor
      · rw [h1 has rfl, hw, Nat.mul_comm]
        simp [up, hs, List.getElem?_eq_getElem g1, hx]
      · rw [h3 all rfl, h2 had rfl, hw, hg]
        simp only [off, List.getElem?_eq_getElem hi, hy, Option.map_some, Option.getD_some]
        rw [Nat.mul_add, Nat.mul_comm (partOf r i.val K), Nat.mul_comm (partOf r i.val K),
          Nat.add_assoc]
        rfl
    · rintro (_ | ⟨c, d⟩) h
      · simp
      obtain ⟨h1, h2⟩ := h c d rfl
      simp only
      apply WP.spec_bind (next_ hi r.accounts.property)
      intro i' h'
      simp only [WP.spec_ok]
      refine ⟨hi, h', ?_, ?_⟩
      · rw [h1, ha, Finset.sum_range_succ, Nat.add_assoc]
      · rw [h2, hb, Finset.sum_range_succ]
  · rename_i ge
    have ge : i.val = r.accounts.val.length := le_antisymm le (by simpa using ge)
    simp only [lift, bind_ok]
    show (ok (ControlFlow.done (some (core.num.U128.saturating_sub a b))) :
      Result (ControlFlow ((U128 × U128) × Usize) (Option U128))) ⦃ _ ⦄
    rw [WP.spec_ok]
    rintro v e
    cases e
    rw [clipped128, ha, hb, ge, hstart, hw]
    show _ = before.val + benchmarkOf r K * bought.val + _ - _
    rw [Nat.mul_comm bought.val]

private theorem each_stands_spec (r : Request) (after : Slice Sheltered) (gave : Slice U64)
    (s : Sheltering) (o : Opened) (hs : s.after = after.val)
    (ho : o.first.map (·.stock) = gave.val) (bought : U64) :
    books.decide.each_stands r after gave bought ⦃ x => ∀ v, x = some v →
      v.val.length = r.companies.has.val.length ∧ ∀ (k : ℕ) (h h' : U128),
        r.companies.has.val[k]? = some h → v.val[k]? = some h' →
          h'.val = stands r s o bought.val h.val (some k) ⦄ := by
  unfold books.decide.each_stands books.decide.each_stands_loop
  refine WP.spec_mono (listed (n := r.companies.has.val.length) (fun k h' => ∀ h : U128,
    r.companies.has.val[k]? = some h → h'.val = stands r s o bought.val h.val (some k)) _ ?_)
    fun x h v e => ⟨(h v e).1, fun k a b ha hb => (h v e).2 k b hb a ha⟩
  intro v i le size
  simp only [books.decide.each_stands_loop.body]
  split
  · rename_i lt
    have hi : i.val < r.companies.has.val.length := by simpa using lt
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec r.companies.has i hi)
    intro x hx
    apply WP.spec_bind (stands_spec r after gave s o hs ho bought x (some i))
    rintro (_ | y) hy
    · simp
    simp only
    apply WP.spec_bind (push_ size hi r.companies.has.property _)
    intro v' hv
    apply WP.spec_bind (next_ hi r.companies.has.property)
    intro i' h'
    simp only [WP.spec_ok]
    refine ⟨hi, h', y, hv, fun h e => ?_⟩
    rw [List.getElem?_eq_getElem hi, ← hx] at e
    cases e
    exact hy y rfl
  · rename_i ge
    simp only [WP.spec_ok]
    exact ⟨by simpa using ge, by trivial⟩

/-! ## The review -/

/-- `r` with the companies' figures as the review finds them. -/
abbrev found (r : Request) (has : alloc.vec.Vec U128) (stock : U64) : Request :=
  { r with companies := { r.companies with has, stock } }

/-- `found`, with the figures that were there before, for handing `r` back. -/
abbrev foundOf (r : Request) (has : alloc.vec.Vec U128) (stock : U64) : books.decide.Found :=
  ⟨found r has stock, r.companies.has, r.companies.stock⟩

/-- **The request is handed back as it was.** -/
theorem unread_spec (r : Request) (has : alloc.vec.Vec U128) (stock : U64) :
    books.decide.unread (foundOf r has stock) = ok r := rfl

private theorem reads_spec (r : Request) (after : Slice Sheltered) (first : Slice Turn)
    (s : Sheltering) (o : Opened) (hs : s.after = after.val) (ho : o.first = first.val)
    (bought : U64) :
    books.decide.reads r after first bought ⦃ x => ∀ r', x = some r' → ∃ has stock,
      r' = foundOf r has stock ∧ has.val.length = r.companies.has.val.length ∧
      (∀ (k : ℕ) (h h' : U128), r.companies.has.val[k]? = some h → has.val[k]? = some h' →
        h'.val = stands r s o bought.val h.val (some k)) ∧
      stock.val = stands r s o bought.val r.companies.stock.val none ⦄ := by
  unfold books.decide.reads
  apply WP.spec_bind (stock_given_spec first)
  intro gave hg
  have ho : o.first.map (·.stock) = (alloc.vec.Vec.deref gave).val := by rw [deref_val, hg, ho]
  apply WP.spec_bind (each_stands_spec r after _ s o hs ho bought)
  rintro (_ | has) hh
  · simp
  obtain ⟨size, each⟩ := hh has rfl
  simp only
  apply WP.spec_bind (Pₘ := fun x : Option U64 => ∀ v, x = some v →
    v.val = stands r s o bought.val r.companies.stock.val none)
  · unfold books.decide.stock_stands
    simp only [lift, bind_ok]
    apply WP.spec_bind (stands_spec r after _ s o hs ho bought _ none)
    rintro (_ | v) hv
    · simp
    simp only
    refine WP.spec_mono (narrow_spec v) fun x h w e => ?_
    rw [h w e, hv v rfl, U64.cast_U128_val_eq]
    rfl
  rintro (_ | stock) hst
  · simp
  simp only [WP.spec_ok]
  rintro r' e
  cases e
  exact ⟨has, stock, rfl, size, each, hst stock rfl⟩

theorem nothing_spec (offers : Slice Offer) :
    books.decide.nothing offers ⦃ x => x.sold.val = List.replicate offers.val.length 0#u64 ⦄ := by
  unfold books.decide.nothing
  simp only
  apply WP.spec_bind (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 _ rfl)
  rintro v ⟨h, -⟩
  simp only [WP.spec_ok]
  simpa using h

theorem moved_spec (s : Shelter) :
    books.decide.moved s ⦃ r => ∀ m, r = some m →
      m.val = (sheltering s).moved ∧ s.left.val ≤ (sheltering s).whole ⦄ := by
  unfold books.decide.moved
  split <;> rename_i c <;> simp only [WP.spec_ok] <;> rintro m e <;>
    have := checked_sub_ e
  · have c : 0 < s.sell.val := by simpa using c
    simp [sheltering, Sheltering.moved, Sheltering.whole, c, this]
  · have c : ¬ 0 < s.sell.val := by simpa using c
    simp [sheltering, Sheltering.moved, Sheltering.whole, c, this]

/-- **The review sells so** (steps 5 to 10), and what it hands on is the request but for the
companies' figures. -/
theorem reviews_spec (r : Request) (s : Shelter) (o : Opening) :
    books.decide.reviews r s o ⦃ x => ∀ r' v, x = some (r', v) →
      (∃ has stock, r' = foundOf r has stock) ∧
      Reviews r (sheltering s) (opened o) (reviewed r v) ⦄ := by
  unfold books.decide.reviews
  apply WP.spec_bind (Pₘ := fun x : Option Asked => ∀ a, x = some a →
    Asks s.sell.val s.buy.val (sheltering s).moved o.spare.val (r.stock_fund.isSome = true)
      a.stock.val a.cash.val a.bonds.val)
  · unfold books.decide.asks
    apply WP.spec_bind (moved_spec s)
    rintro (_ | m) hm
    · simp
    simp only
    refine WP.spec_mono (asked_spec s.sell s.buy m o.spare _) fun x h a e => ?_
    rw [← (hm m rfl).1]
    exact h.1 a e
  rintro (_ | asked) ha
  · simp
  have ha := ha asked rfl
  simp only
  apply WP.spec_bind (Pₘ := fun x : Option (alloc.vec.Vec U64) => ∀ b, x = some b →
    SellsDown (bond r) r.unit.val (asked.bonds.val * cent) (takenOf b.val))
  · unfold books.decide.band_bonds
    simp only [lift, bind_ok]
    cases e : U128.checked_mul (UScalar.cast .U128 asked.bonds) CENT with
    | none => simp
    | some need =>
    have hn := times128 e
    rw [U64.cast_U128_val_eq, cent_val] at hn
    simp only
    refine WP.spec_mono (sell_down_spec _ r.unit need) fun x h b e => ?_
    rw [← hn]
    exact (h.2 b e).2.1
  rintro (_ | bonds) hb
  · simp
  have hb := hb bonds rfl
  simp only
  apply WP.spec_bind (Pₘ := fun x : Option U64 => ∀ n, x = some n →
    n.val = asked.cash.val + dollars (bond r) (takenOf bonds.val) / cent)
  · unfold books.decide.into_stock
    apply WP.spec_bind (worth_all_spec _ _)
    rintro (_ | worth_) hw
    · simp
    have hw := hw worth_ rfl
    rw [deref_val bonds] at hw
    simp only
    apply WP.spec_bind (U128.div_spec worth_ (by rw [cent_val]; simp [cent]))
    intro q hq
    apply WP.spec_bind (narrow_spec q)
    rintro (_ | cents) hc
    · simp
    simp only [WP.spec_ok]
    intro n e
    rw [checked_add_ e, hc cents rfl, hq, hw, cent_val]
  rintro (_ | bought) hin
  · simp
  have hin := hin bought rfl
  simp only
  apply WP.spec_bind (reads_spec r _ _ (sheltering s) (opened o) (deref_val _).symm
    (deref_val _).symm bought)
  rintro (_ | r') hr
  · simp
  obtain ⟨has, stock_, rfl, size, each, whole⟩ := hr r' rfl
  rw [hin] at each whole
  simp only
  apply WP.spec_bind (Pₘ := fun x : Option Trimmed => ∀ t, x = some t → if r.review = true
    then Trims (stock r) (found r has stock_).companies r.unit.val r.terms asked.stock.val
      (takenOf t.band.val) (takenOf t.chosen.val) (takenOf t.excess.val) (takenOf t.enough.val)
      (takenOf t.sold.val) (marked t.beyond.val)
    else (takenOf t.band.val : Stock r → ℕ) = (fun _ => 0) ∧
      (takenOf t.chosen.val : Stock r → ℕ) = (fun _ => 0) ∧
      (takenOf t.excess.val : Stock r → ℕ) = (fun _ => 0) ∧
      (takenOf t.enough.val : Stock r → ℕ) = (fun _ => 0) ∧
      (takenOf t.sold.val : Stock r → ℕ) = (fun _ => 0) ∧ marked t.beyond.val = fun _ => false)
  · unfold books.decide.trims
    split <;> rename_i c
    · exact WP.spec_mono (trim_spec _ _ _ _ _) fun x h t e => (h t e).2
    · apply WP.spec_bind (nothing_spec _)
      intro x1 h1
      apply WP.spec_bind (nothing_spec _)
      intro x2 h2
      apply WP.spec_bind (nothing_spec _)
      intro x3 h3
      apply WP.spec_bind (nothing_spec _)
      intro x4 h4
      apply WP.spec_bind (nothing_spec _)
      intro x5 h5
      simp only [WP.spec_ok]
      rintro t e
      cases e
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h1]; exact zeros _
      · rw [h2]; exact zeros _
      · rw [h3]; exact zeros _
      · rw [h4]; exact zeros _
      · rw [h5]; exact zeros _
      · funext k; simp [marked]
  rintro (_ | t) ht
  · simp
  have ht := ht t rfl
  simp only [WP.spec_ok]
  rintro r' v e
  cases e
  refine ⟨⟨has, stock_, rfl⟩, ha, hb, ?_⟩
  split <;> rename_i c
  · rw [ite_eq_left c] at ht
    exact ⟨(found r has stock_).companies, rfl, rfl, rfl, rfl, size, each, whole, ht⟩
  · rw [ite_eq_right c] at ht
    exact ht

end Merrillfront.OneBasket
