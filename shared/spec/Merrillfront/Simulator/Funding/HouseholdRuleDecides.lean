module

public import Merrillfront.Simulator.Funding.HouseholdRuleProof
import all Aeneas.Std.Scalar.SaturatingOps

/-!
# The translated Rust gives the one right basket

`HouseholdRuleProof.lean` shows that what `books::decide::decide` does up to the review meets
its conditions. Here is the rest: what is sold for the cash to keep, whether the charges can be
paid, and what is bought. So the basket is right, and it is the one right basket (`one_basket`).
When there is none for its charges, no basket is right.

An answer `TooLarge` says only that a figure did not fit its integers, or that an order names no
account. It is not proved that one of these was so; a Rust test of the invented households finds
none.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice books.companies
open books.decide (Request Shelter Opening Review Cash Purchases Decision Answer Paid)
open books.broker_cash (Charges Quote)
open Merrillfront.BrokerCash.Native (narrow_spec clipped)

namespace Merrillfront.OneBasket

/-! ## What is sold for the cash to keep -/

/-- `l` lists the orders `all`. -/
def Lists {k : ℕ} (l : List Sold) (all : Fin k → Sold) : Prop :=
  ∃ h : l.length = k, ∀ s : Fin k, l[s.val]'(h ▸ s.isLt) = all s

private theorem lists_eq {l : Slice Sold} {all : Fin l.val.length → Sold} (h : Lists l.val all) :
    all = ordersOf l := funext fun s => (h.2 s).symm

private theorem orders_spec (r : Request) (bonds stocks : Slice U64) :
    books.decide.orders r bonds stocks ⦃ x => ∀ l, x = some l →
      ∃ all, Lists l.val all ∧ Orders r (takenOf bonds.val) (takenOf stocks.val) all ⦄ := by
  unfold books.decide.orders books.decide.orders_loop
  extract_lets i1 i2 i3 i4
  split
  · simp
  rename_i h1
  split
  · simp
  rename_i h2
  have h1 : bonds.val.length = (alloc.vec.Vec.deref r.bonds).val.length := by
    simp only [i1, i2, bne_iff_ne, ne_eq, not_not] at h1
    rw [deref_val r.bonds]
    simpa using congrArg UScalar.val h1
  have h2 : stocks.val.length = (alloc.vec.Vec.deref r.stocks).val.length := by
    simp only [i3, i4, bne_iff_ne, ne_eq, not_not] at h2
    rw [deref_val r.stocks]
    simpa using congrArg UScalar.val h2
  refine WP.spec_mono (listed (n := r.companies.of.val.length) (fun s (x : Sold) =>
    x.units.val = ofSecurity (bond r) s (fun _ => 1) (takenOf bonds.val) +
      ofSecurity (stock r) s (fun _ => 1) (takenOf stocks.val) ∧
    x.worth.val = ofSecurity (bond r) s (fun a => (bond r a).price.val) (takenOf bonds.val) +
      ofSecurity (stock r) s (fun a => (stock r a).price.val) (takenOf stocks.val)) _ ?_) ?_
  · intro v s le size
    simp only [books.decide.orders_loop.body]
    split
    · rename_i lt
      have hs : s.val < r.companies.of.val.length := by simpa using lt
      apply WP.spec_bind (joined_spec _ bonds s _ h1)
      rintro (_ | x) hx
      · simp
      obtain ⟨u, w⟩ := hx x rfl
      simp only
      apply WP.spec_bind (joined_spec _ stocks s x h2)
      rintro (_ | y) hy
      · simp
      obtain ⟨u', w'⟩ := hy y rfl
      simp only
      apply WP.spec_bind (push_ size hs r.companies.of.property _)
      intro v' hv
      apply WP.spec_bind (next_ hs r.companies.of.property)
      intro s' hs'
      simp only [WP.spec_ok]
      refine ⟨hs, hs', y, hv, ?_, ?_⟩
      · rw [u', u]; simp
      · rw [w', w]; simp
    · rename_i ge
      simp only [WP.spec_ok]
      exact ⟨by simpa using ge, by trivial⟩
  · intro x h l e
    obtain ⟨size, each⟩ := h l e
    have lt : ∀ s : Fin r.companies.of.val.length, s.val < l.val.length := fun s => by
      rw [size]; exact s.isLt
    exact ⟨fun s => l.val[s.val]'(lt s), ⟨size, fun _ => rfl⟩,
      fun s => each s.val _ (List.getElem?_eq_getElem (lt s))⟩

private theorem raise_left {n k : ℕ} {left : Slice Offer} {L : Fin n → Offer} {orders : Slice Sold}
    {all : Fin k → Sold} (hl : Reads left L) (ho : Lists orders.val all) (unit cash keep : U64)
    (c : Charges) :
    raise left unit orders cash keep c ⦃ r => ∀ x, r = some x →
      Raises L all c unit.val cash.val keep.val (takenOf x.sold.val) ⦄ := by
  obtain ⟨rfl, -⟩ := id hl
  obtain ⟨rfl, -⟩ := id ho
  rw [reads_eq hl, lists_eq ho]
  exact WP.spec_mono (raise_spec left unit orders cash keep c) fun r h x e => (h x e).2.1

private theorem raises_spec (r : Request) (offers : Slice Offer) (sold : Slice U64)
    (orders : Slice Sold) (keep : U64) (wanted : Bool) {k : ℕ} {all : Fin k → Sold}
    (ho : Lists orders.val all) :
    books.decide.raises r offers sold orders keep wanted ⦃ x => ∀ y, x = some y →
      if wanted = true then Raises (leftOf (lotsOf offers) (takenOf sold.val)) all
        r.settings.charges r.unit.val r.cash.val keep.val (takenOf y.sold.val)
      else (takenOf y.sold.val : Fin offers.val.length → ℕ) = fun _ => 0 ⦄ := by
  unfold books.decide.raises
  split <;> rename_i c
  · apply WP.spec_bind (remaining_spec offers sold)
    rintro (_ | left) hl
    · simp
    obtain ⟨-, hl⟩ := hl left rfl
    exact raise_left hl ho _ _ _ _
  · apply WP.spec_bind (nothing_spec offers)
    intro x hx
    simp only [WP.spec_ok]
    rintro y e
    cases e
    rw [hx]
    exact zeros _

private theorem for_bonds_spec (r : Request) (v : Review) :
    books.decide.for_bonds r v ⦃ x => ∀ a b, x = some (a, b) →
      a.val = (reviewed r v).worth ∧ b.val = (reviewed r v).forBonds ⦄ := by
  unfold books.decide.for_bonds
  apply WP.spec_bind (worth_all_spec _ _)
  rintro (_ | sold) hs
  · simp
  have hs : sold.val = (reviewed r v).worth := by
    have := hs sold rfl
    rwa [deref_val v.stocks.sold] at this
  simp only [lift, bind_ok]
  cases e : U128.checked_mul (UScalar.cast .U128 v.asked.stock) CENT with
  | none => simp
  | some need =>
  have hn := times128 e
  rw [U64.cast_U128_val_eq, cent_val] at hn
  have want : (reviewed r v).forBonds = min sold.val need.val := by rw [hs, hn]; rfl
  simp only
  split <;> rename_i l <;> simp only [WP.spec_ok] <;> rintro a b e <;> cases e
  · have l : sold.val < need.val := l
    exact ⟨hs, by omega⟩
  · have l : ¬ sold.val < need.val := l
    exact ⟨hs, by omega⟩

private theorem aside_all (orders : Slice Sold) (b : U128) (c : Charges) {k : ℕ}
    {all : Fin k → Sold} (ho : Lists orders.val all) :
    set_aside orders b c ⦃ r => ∀ v, r = some v → v.val = aside all c b.val ⦄ := by
  obtain ⟨rfl, -⟩ := id ho
  rw [lists_eq ho]
  exact set_aside_spec orders b c

private theorem asides_spec (r : Request) (v : Review) (orders : Slice Sold) (wanted : Bool)
    {k : ℕ} {all : Fin k → Sold} (ho : Lists orders.val all) :
    books.decide.asides r v orders wanted ⦃ x => ∀ a, x = some a → a.val =
      if wanted = true then aside all r.settings.charges (reviewed r v).forBonds else 0 ⦄ := by
  unfold books.decide.asides
  split
  · apply WP.spec_bind (for_bonds_spec r v)
    rintro (_ | ⟨a, b⟩) h
    · simp
    rw [← (h a b rfl).2]
    exact aside_all orders b _ ho
  · simp only [WP.spec_ok]
    rintro a e
    cases e
    rfl

private theorem cash_bonds_spec (r : Request) (keep : U64) (v : Review) :
    books.decide.cash_bonds r keep v ⦃ x => ∀ a y, x = some (a, y) →
      ∃ all, Orders r (reviewed r v).bonds (reviewed r v).stocks all ∧
        a.val = (if r.cash.val < keep.val ∧ r.stock_fund.isSome = true
          then aside all r.settings.charges (reviewed r v).forBonds else 0) ∧
        if r.cash.val < keep.val then Raises (leftOf (bond r) (reviewed r v).bonds) all
          r.settings.charges r.unit.val r.cash.val (keep.val + a.val) (takenOf y.sold.val)
        else (takenOf y.sold.val : Bond r → ℕ) = fun _ => 0 ⦄ := by
  unfold books.decide.cash_bonds
  apply WP.spec_bind (orders_spec r _ _)
  rintro (_ | l) hl
  · simp
  obtain ⟨all, ho, is⟩ := hl l rfl
  rw [deref_val v.bonds, deref_val v.stocks.sold] at is
  rw [← deref_val l] at ho
  simp only
  apply WP.spec_bind (Pₘ := fun b : Bool => b = true ↔
    r.cash.val < keep.val ∧ r.stock_fund.isSome = true)
  · split <;> rename_i c <;> simp only [WP.spec_ok]
    · have c : r.cash.val < keep.val := c
      exact ⟨fun h => ⟨c, h⟩, fun h => h.2⟩
    · have c : ¬ r.cash.val < keep.val := c
      exact ⟨fun h => by simp at h, fun h => absurd h.1 c⟩
  intro wanted hw
  apply WP.spec_bind (asides_spec r v _ wanted ho)
  rintro (_ | a) ha
  · simp
  have ha := ha a rfl
  simp only [hw] at ha
  simp only [lift, bind_ok]
  cases e : keep.checked_add a with
  | none => simp
  | some goal =>
  have hg := checked_add_ e
  simp only
  apply WP.spec_bind (raises_spec r _ _ _ goal _ ho)
  rintro (_ | y) hy
  · simp
  have hy := hy y rfl
  rw [deref_val v.bonds, hg] at hy
  simp only [WP.spec_ok]
  rintro a' y' e
  cases e
  refine ⟨all, is, ha, ?_⟩
  simp only [decide_eq_true_eq, UScalar.lt_equiv] at hy
  exact hy

private theorem booked_spec (r : Request) (orders : Slice Sold) {k : ℕ} {all : Fin k → Sold}
    (ho : Lists orders.val all) :
    books.decide.booked r orders ⦃ x => ∀ h m, x = some (h, m) →
      h.val = r.cash.val + bring all ∧ m.val = cost r.settings.charges all ⦄ := by
  obtain ⟨rfl, -⟩ := id ho
  rw [lists_eq ho]
  unfold books.decide.booked
  simp only [lift, bind_ok]
  generalize h1 : Array.to_slice (Std.Array.empty Offer) = none1
  generalize h2 : Array.to_slice (Std.Array.empty U64) = none2
  have z1 : none1.val.length = 0 := by rw [← h1]; simp
  have z2 : none2.val.length = 0 := by rw [← h2]; simp
  have bare : ∀ s v t, ofSecurity (lotsOf none1) s v t = 0 := fun s v t =>
    Finset.sum_eq_zero fun a _ => absurd a.isLt (by omega)
  apply WP.spec_bind (book_spec none1 none2 orders _ (z2.trans z1.symm))
  rintro (_ | ⟨g, m⟩) hb
  · simp
  obtain ⟨hg, hm⟩ := hb g m rfl
  simp only [brought, charged, orderWorth, orderUnits, bare, Nat.add_zero] at hg hm
  simp only
  show (match r.cash.checked_add g with | none => _ | some x => _) ⦃ _ ⦄
  cases e : r.cash.checked_add g with
  | none => simp
  | some have_ =>
  simp only [WP.spec_ok]
  rintro h m' e'
  cases e'
  exact ⟨by rw [checked_add_ e, hg]; rfl, hm⟩

private theorem cash_stocks_spec (r : Request) (keep : U64) (bonds sold : Slice U64) :
    books.decide.cash_stocks r keep bonds sold ⦃ x => ∀ y, x = some y →
      ∃ all, Orders r (takenOf bonds.val) (takenOf sold.val) all ∧
        if r.cash.val < keep.val ∧
            r.cash.val + bring all < keep.val + cost r.settings.charges all then
          Raises (leftOf (stock r) (takenOf sold.val)) all r.settings.charges r.unit.val
            r.cash.val keep.val (takenOf y.sold.val)
        else (takenOf y.sold.val : Stock r → ℕ) = fun _ => 0 ⦄ := by
  unfold books.decide.cash_stocks
  apply WP.spec_bind (orders_spec r _ _)
  rintro (_ | l) hl
  · simp
  obtain ⟨all, ho, is⟩ := hl l rfl
  rw [← deref_val l] at ho
  simp only
  apply WP.spec_bind (booked_spec r _ ho)
  rintro (_ | ⟨have_, m⟩) hb
  · simp
  obtain ⟨hh, hm⟩ := hb have_ m rfl
  simp only [lift, bind_ok]
  show (match keep.checked_add m with | none => _ | some x => _) ⦃ _ ⦄
  cases e : keep.checked_add m with
  | none => simp
  | some want =>
  have hw := checked_add_ e
  simp only
  apply WP.spec_bind (Pₘ := fun b : Bool => b = true ↔ r.cash.val < keep.val ∧
    r.cash.val + bring all < keep.val + cost r.settings.charges all)
  · rw [← hh, ← hm, ← hw]
    split <;> rename_i c <;> simp only [WP.spec_ok]
    · have c : r.cash.val < keep.val := c
      rw [decide_eq_true_eq]
      exact ⟨fun h => ⟨c, h⟩, fun h => h.2⟩
    · have c : ¬ r.cash.val < keep.val := c
      exact ⟨fun h => by simp at h, fun h => absurd h.1 c⟩
  intro wanted h
  refine WP.spec_mono (raises_spec r _ sold _ keep wanted ho) fun x hx y e => ?_
  have hx := hx y e
  simp only [h] at hx
  exact ⟨all, is, hx⟩

private theorem with_taken (a b : Slice U64) :
    books.companies.with a b ⦃ r => ∀ l : alloc.vec.Vec U64, r = some l →
      ∀ {n : ℕ}, (takenOf l.val : Fin n → ℕ) = fun i => takenOf a.val i + takenOf b.val i ⦄ :=
  WP.spec_mono (with_spec a b) fun _ h l e _ => funext fun i => (h l e).2.2 i.val

theorem keeps_spec (r : Request) (keep : U64) (v : Review) :
    books.decide.keeps r keep v ⦃ x => ∀ c, x = some c →
      Keeps r keep.val (reviewed r v) (raising r c) ∧
      takenOf c.sold_bonds.val = (raising r c).soldBonds (reviewed r v) ∧
      takenOf c.sold_stocks.val = (raising r c).soldStocks (reviewed r v) ⦄ := by
  unfold books.decide.keeps
  apply WP.spec_bind (cash_bonds_spec r keep v)
  rintro (_ | ⟨a, y⟩) h
  · simp
  have hb := h a y rfl
  simp only
  apply WP.spec_bind (with_taken _ _)
  rintro (_ | sb) hsb
  · simp
  have hsb := hsb sb rfl (n := (alloc.vec.Vec.deref r.bonds).val.length)
  rw [deref_val v.bonds, deref_val y.sold] at hsb
  simp only
  apply WP.spec_bind (cash_stocks_spec r keep _ _)
  rintro (_ | z) h
  · simp
  have hs := h z rfl
  rw [deref_val sb, deref_val v.stocks.sold, hsb] at hs
  simp only
  apply WP.spec_bind (with_taken _ _)
  rintro (_ | ss) hss
  · simp
  have hss := hss ss rfl (n := (alloc.vec.Vec.deref r.stocks).val.length)
  rw [deref_val v.stocks.sold, deref_val z.sold] at hss
  simp only [WP.spec_ok]
  rintro c e
  cases e
  exact ⟨⟨hb, hs⟩, hsb, hss⟩

/-! ## The charges -/

theorem pays_spec (r : Request) (keep : U64) (c : Cash) :
    let sold := Orders r (takenOf c.sold_bonds.val) (takenOf c.sold_stocks.val)
    books.decide.pays r keep c ⦃ x => match x with
      | .After after => (∃ all, sold all ∧
          after.val + cost r.settings.charges all = r.cash.val + bring all) ∧
        min r.cash.val keep.val ≤ after.val
      | .Charges => ∀ all, sold all →
        r.cash.val + bring all < min r.cash.val keep.val + cost r.settings.charges all
      | .TooLarge => True ⦄ := by
  intro sold
  unfold books.decide.pays
  apply WP.spec_bind (orders_spec r _ _)
  rintro (_ | l) hl
  · simp
  obtain ⟨all, ho, is⟩ := hl l rfl
  rw [deref_val c.sold_bonds, deref_val c.sold_stocks] at is
  rw [← deref_val l] at ho
  simp only
  apply WP.spec_bind (booked_spec r _ ho)
  rintro (_ | ⟨have_, m⟩) hb
  · simp
  obtain ⟨hh, hm⟩ := hb have_ m rfl
  simp only
  have least_ : (if r.cash < keep then ok r.cash else ok keep : Result U64) ⦃ x =>
      x.val = min r.cash.val keep.val ⦄ := by
    split <;> rename_i c <;> simp only [WP.spec_ok]
    · have c : r.cash.val < keep.val := c
      omega
    · have c : ¬ r.cash.val < keep.val := c
      omega
  apply WP.spec_bind least_
  intro least hleast
  split
  · rename_i lt
    have lt : have_.val < m.val := lt
    simp only [WP.spec_ok]
    intro all' is'
    obtain rfl := orders_unique is is'
    omega
  rename_i ge
  have ge : ¬ have_.val < m.val := ge
  apply WP.spec_bind (U64.sub_spec (x := have_) (y := m) (by scalar_tac))
  rintro after ⟨ha, -⟩
  split
  · rename_i lt
    have lt : after.val < least.val := lt
    simp only [WP.spec_ok]
    intro all' is'
    obtain rfl := orders_unique is is'
    omega
  · rename_i ge'
    have ge' : ¬ after.val < least.val := ge'
    simp only [WP.spec_ok]
    exact ⟨⟨all, is, by omega⟩, by omega⟩

/-! ## What is bought -/

private theorem stock_now_spec (r : Request) (s : Shelter) (v : Review) (b : U128)
    (hb : b.val = (reviewed r v).forBonds) :
    books.decide.stock_now s v.asked.cash b ⦃ x => ∀ n, x = some n →
      n.val = stockNow r (sheltering s) (reviewed r v) ⦄ := by
  unfold books.decide.stock_now
  apply WP.spec_bind (moved_spec s)
  rintro (_ | m) hm
  · simp
  have hm := (hm m rfl).1
  simp only
  have after_ : (if s.sell > 0#u64 then ok (U64.checked_sub s.stock m)
      else ok (U64.checked_add s.stock m) : Result (Option U64)) ⦃ x => ∀ n, x = some n →
        n.val = if 0 < s.sell.val then s.stock.val - m.val else s.stock.val + m.val ⦄ := by
    split <;> rename_i c <;> simp only [WP.spec_ok] <;> intro n e
    · rw [ite_eq_left (show 0 < s.sell.val from c)]
      exact (checked_sub_ e).2
    · rw [ite_eq_right (show ¬ 0 < s.sell.val from c)]
      exact checked_add_ e
  apply WP.spec_bind after_
  rintro (_ | n) hn
  · simp
  have hn := hn n rfl
  simp only [lift, bind_ok]
  cases e : n.checked_add v.asked.cash with
  | none => simp
  | some n2 =>
  have h2 := checked_add_ e
  simp only
  apply WP.spec_bind (Rounding.nearest_spec b CENT (by rw [cent_val]; simp [cent]))
  rintro _ ⟨g, rfl, hg⟩
  simp only
  apply WP.spec_bind (narrow_spec g)
  rintro (_ | g') hg'
  · simp
  simp only [WP.spec_ok]
  rintro n' e'
  cases e'
  rw [clipped, h2, hn, hg' g' rfl, hg, hb, cent_val, hm]
  rfl

private theorem spares_spec (r : Request) (s : Shelter) (spare : U64) (v : Review) (b : U128)
    (hb : b.val = (reviewed r v).forBonds) (target : r.settings.target.val ≤ 1000000) :
    books.decide.spares r s spare v b ⦃ x => ∀ p q, x = some (p, q) →
      if v.asked.cash.val < spare.val then
        Splits r.household.val (stockNow r (sheltering s) (reviewed r v)) r.settings.target.val
          (spare.val - v.asked.cash.val) (r.stock_fund.isSome = true) (r.bond_fund.isSome = true)
          p.val q.val
      else p.val = 0 ∧ q.val = 0 ⦄ := by
  unfold books.decide.spares
  split <;> rename_i c
  · have c : spare.val ≤ v.asked.cash.val := c
    simp only [WP.spec_ok]
    rintro p q e
    cases e
    rw [ite_eq_right (not_lt.mpr c)]
    simp
  have c : ¬ spare.val ≤ v.asked.cash.val := c
  apply WP.spec_bind (stock_now_spec r s v b hb)
  rintro (_ | n) hn
  · simp
  simp only
  apply WP.spec_bind (U64.sub_spec (x := spare) (y := v.asked.cash) (by scalar_tac))
  rintro i ⟨hi, -⟩
  apply WP.spec_bind (split_spare_spec r.household n r.settings.target i _ _ target)
  rintro ⟨p, q⟩ h
  simp only [WP.spec_ok]
  rintro p' q' e
  cases e
  rw [ite_eq_left (not_le.mp c), ← hn n rfl, ← hi]
  exact h

theorem buys_spec (r : Request) (s : Shelter) (o : Opening) (v : Review) (aside after : U64)
    (target : r.settings.target.val ≤ 1000000) :
    books.decide.buys r s o v aside after ⦃ x => ∀ p, x = some p →
      ∃ b, Buys r (sheltering s) (opened o) (reviewed r v) aside.val after.val b ∧
        b.bonds = sharesOf p.bills.bonds ∧ b.stock = sharesOf p.bills.stock ∧
        b.last = p.last.val ∧ b.short = p.short.val ⦄ := by
  unfold books.decide.buys
  apply WP.spec_bind (for_bonds_spec r v)
  rintro (_ | ⟨sold, b⟩) h
  · simp
  obtain ⟨hs, hb⟩ := h sold b rfl
  simp only
  apply WP.spec_bind (worth_all_spec _ _)
  rintro (_ | bonds) hw
  · simp
  have hw := hw bonds rfl
  rw [deref_val v.bonds] at hw
  simp only
  apply WP.spec_bind (spares_spec r s o.spare v b hb target)
  rintro (_ | ⟨p, q⟩) h
  · simp
  have hp := h p q rfl
  simp only [lift, bind_ok]
  show (match v.asked.cash.checked_add p with | none => _ | some x => _) ⦃ _ ⦄
  cases e : v.asked.cash.checked_add p with
  | none => simp
  | some into =>
  have hin := checked_add_ e
  simp only
  apply WP.spec_bind (purchases_spec _ r.bond_fund r.stock_fund r.settings.charges)
  rintro (_ | bills) h
  · simp
  have hbills := (h bills rfl).1
  simp only
  apply WP.spec_bind (give_spec _ _ _)
  rintro (_ | ⟨last, short⟩) h
  · simp
  have hl := h last short rfl
  simp only [clipped, deref_val s.after, deref_val r.settings.cash_last] at hl
  refine (WP.spec_ok _).mpr ?_
  rintro x e
  cases e
  exact ⟨⟨_, p.val, q.val, _, _, bills.left.val, last.val, short.val⟩,
    ⟨hp, ⟨hs, hw, rfl, hin, rfl, clipped _ _, rfl⟩, hbills, by simp only [clipped]; exact hl⟩,
    rfl, rfl, rfl, rfl⟩

/-! ## One basket -/

/-- **The household's rule gives one basket for one request.** When it gives a basket, that is
right and nothing else is. It refuses a request that is not `Fit`; and one whose sales cannot
pay their charges, for which no basket is right. -/
theorem one_basket (r : Request) :
    books.decide.decide r ⦃ x => match x with
      | .Basket d => Fit r ∧ Right r (basketOf r d) ∧ ∀ y, Right r y → y = basketOf r d
      | .Unfit => ¬ Fit r
      | .Charges => Fit r ∧ ∀ y, ¬ Right r y
      | .TooLarge => Fit r ⦄ := by
  unfold books.decide.decide
  apply WP.spec_bind (fit_spec r)
  intro fine hf
  split
  swap
  · rename_i no
    simp only [WP.spec_ok]
    exact fun f => no (hf.mpr f)
  rename_i yes
  have fit := hf.mp yes
  apply WP.spec_bind (shelter_spec r.settings _ r.household r.stock r.review fit.band fit.target)
  rintro (_ | s) h
  · simpa using fit
  have h1 := h s rfl
  rw [deref_val r.accounts] at h1
  simp only
  apply WP.spec_bind (opens_spec r.settings _ r.cash)
  rintro (_ | o) h
  · simpa using fit
  have h2 := h o rfl
  rw [deref_val s.after] at h2
  simp only
  apply WP.spec_bind (reviews_spec r s o)
  rintro (_ | ⟨r', v⟩) h
  · simpa using fit
  obtain ⟨⟨has, stock_, rfl⟩, h3⟩ := h r' v rfl
  simp only
  apply WP.spec_bind (keeps_spec _ o.keep v)
  rintro (_ | c) h
  · simpa using fit
  obtain ⟨k, sb, ss⟩ := h c rfl
  have h4 : Keeps r (opened o).keep (reviewed r v) (raising r c) := ⟨k.aside, k.stocks⟩
  simp only
  apply WP.spec_bind (pays_spec _ o.keep c)
  rw [sb, ss]
  rintro (after | _ | _) h
  · obtain ⟨paid, enough⟩ := h
    have h5 : Pays r (opened o).keep (reviewed r v) (raising r c) after.val := ⟨paid, enough⟩
    simp only
    apply WP.spec_bind (buys_spec _ s o v c.aside after fit.target)
    rintro (_ | p) h
    · simpa using fit
    obtain ⟨b, i, b1, b2, b3, b4⟩ := h p rfl
    have h6 : Buys r (sheltering s) (opened o) (reviewed r v) (raising r c).aside after.val b :=
      ⟨i.spare, i.spend, i.buys, i.last⟩
    have right_ : Right r (basketOf r ⟨s, o, v, c, p⟩) := by
      refine ⟨_, _, _, _, _, b, h1, h2, h3, h4, h5, h6, ?_⟩
      simp only [basketOf, basket, b1, b2, b3, b4]
      rw [show takenOf c.sold_bonds.val = _ from sb, show takenOf c.sold_stocks.val = _ from ss]
      rfl
    simp only [WP.spec_ok]
    exact ⟨fit, right_, fun y hy => one_right fit hy right_⟩
  · simp only [WP.spec_ok]
    refine ⟨fit, ?_⟩
    rintro y ⟨s', o', v', c', a', b', g1, g2, g3, g4, g5, -, -⟩
    obtain rfl := shelters_unique h1 g1
    obtain rfl := opens_unique h2 g2
    obtain rfl := reviews_unique fit h3 g3
    obtain rfl := keeps_unique fit h4 g4
    obtain ⟨all, is, paid⟩ := g5.booked
    have less := h all is
    have enough := g5.enough
    replace less : r.cash.val + bring all < min r.cash.val o.keep.val +
      cost r.settings.charges all := less
    replace enough : min r.cash.val o.keep.val ≤ a' := enough
    omega
  · simpa using fit

end Merrillfront.OneBasket
