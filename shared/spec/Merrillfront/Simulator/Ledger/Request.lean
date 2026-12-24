module

public import Merrillfront.Household.BrokerLossCheck
public import Merrillfront.Simulator.Funding.HouseholdRuleDecides
public import Merrillfront.Simulator.Ledger.BeginMonth
public import Merrillfront.Simulator.Ledger.LotsHeld

/-!
# What a month asks of the household's rule

`books::request::request` builds the rule's request from the ledger. `Own` says what such a request states of
the household: every lot of each sleeve, once, in the order a walk reaches them; every account; the cash; the
sums of them; and the settings of the policy, its dollars at the month's price level and its band about the month's
target. `request_own` proves that the request is that one, and `request_fit` that the rule never finds it unfit.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice books.request
open Merrillfront.OneBasket (key walkKey)
open Merrillfront.BrokerCash.Native (Cents limit_price_spec Near near_spec is_related_spec)

namespace Merrillfront.Simulator.Ledger.Request

open Merrillfront Merrillfront.RustBooks Merrillfront.Simulator.Ledger.Lots
open Merrillfront.Simulator.Ledger.RealEngine (dayOf)
open Merrillfront.Simulator.Ledger.BeginMonth (monthOf monthOf_val month_of_eq)

/-! ## 1. The order of a walk -/

/-- The walk reaches `x` before `y`. -/
abbrev Before (x y : Offer) : Prop := OneBasket.Before x.rank y.rank

/-- The walk reaches one of the two before the other. -/
def Apart (x y : Offer) : Prop := Before x y ∨ Before y x

/-- The walk reaches the lot of `o` at place `p` before the one at `q`. -/
def Nearer (o : List Offer) (p q : Usize) : Prop :=
  ∃ x y, o[p.val]? = some x ∧ o[q.val]? = some y ∧ Before x y

theorem Nearer.trans {o : List Offer} {p q r : Usize} (h : Nearer o p q) (k : Nearer o q r) : Nearer o p r := by
  obtain ⟨x, y, hx, hy, l⟩ := h
  obtain ⟨y', z, hy', hz, m⟩ := k
  obtain rfl : y = y' := by rw [hy] at hy'; exact Option.some.inj hy'
  exact ⟨x, z, hx, hz, lt_trans l m⟩

theorem first_spec (o : alloc.vec.Vec Offer) (a : alloc.vec.Vec Usize) (i : Usize) (b : alloc.vec.Vec Usize)
    (j : Usize) (ha : ∀ p ∈ a.val, p.val < o.val.length) (hb : ∀ p ∈ b.val, p.val < o.val.length) :
    first o a i b j ⦃ r => if h : i.val < a.val.length then
      if h' : j.val < b.val.length then (r = true ↔ Nearer o.val a.val[i.val] b.val[j.val]) else r = true
      else r = false ⦄ := by
  unfold first
  simp only
  split
  · have no : ¬ i.val < a.val.length := by scalar_tac
    simp [no]
  have hi : i.val < a.val.length := by scalar_tac
  split
  · have no : ¬ j.val < b.val.length := by scalar_tac
    simp [no]
  have hj : j.val < b.val.length := by scalar_tac
  simp only [hj, ↓reduceDIte]
  have pa := ha _ (List.getElem_mem hi)
  have pb := hb _ (List.getElem_mem hj)
  step as ⟨p, hp⟩
  subst hp
  step as ⟨x, hx⟩
  step as ⟨q, hq⟩
  subst hq
  step as ⟨y, hy⟩
  subst hx hy
  refine WP.spec_mono (OneBasket.reached_before_spec _ _) fun r h => h.trans ⟨fun l => ?_, ?_⟩
  · exact ⟨_, _, List.getElem?_eq_getElem pa, List.getElem?_eq_getElem pb, l⟩
  · rintro ⟨x, y, hx, hy, l⟩
    rw [List.getElem?_eq_getElem pa] at hx
    rw [List.getElem?_eq_getElem pb] at hy
    cases hx; cases hy
    exact l

/-- **Two lists in the order of a walk are put in one**, when the walk tells their lots apart. -/
theorem merged_spec (o : alloc.vec.Vec Offer) (a b : alloc.vec.Vec Usize)
    (fits : a.val.length + b.val.length ≤ Usize.max)
    (wa : ∀ p ∈ a.val, p.val < o.val.length) (wb : ∀ p ∈ b.val, p.val < o.val.length)
    (ha : a.val.Pairwise (Nearer o.val)) (hb : b.val.Pairwise (Nearer o.val))
    (across : ∀ x ∈ a.val, ∀ y ∈ b.val, Nearer o.val x y ∨ Nearer o.val y x) :
    merged o a b ⦃ r => r.val.Perm (a.val ++ b.val) ∧ r.val.Pairwise (Nearer o.val) ⦄ := by
  unfold merged alloc.vec.Vec.with_capacity
  step as ⟨count, hc⟩
  unfold merged_loop
  apply loop.spec_decr_nat (measure := fun x => count.val - (x.2.1.val + x.2.2.val))
    (inv := fun x => x.2.1.val ≤ a.val.length ∧ x.2.2.val ≤ b.val.length ∧
      (x.1.val ++ (a.val.drop x.2.1.val ++ b.val.drop x.2.2.val)).Perm (a.val ++ b.val) ∧
      (x.1.val.Pairwise (Nearer o.val)) ∧
      ∀ u ∈ x.1.val, ∀ v ∈ a.val.drop x.2.1.val ++ b.val.drop x.2.2.val, Nearer o.val u v)
  · rintro ⟨all, i, j⟩ ⟨hi, hj, perm, sorted_, low⟩
    simp only at hi hj perm sorted_ low
    unfold merged_loop.body
    simp only
    have len := perm.length_eq
    simp only [List.length_append, List.length_drop] at len
    step as ⟨n, hn⟩
    split
    · rename_i more
      have more' : i.val + j.val < count.val := by scalar_tac
      step with first_spec o a i b j wa wb as ⟨r, hr⟩
      have da : ∀ h : i.val < a.val.length, a.val.drop i.val = a.val[i.val] :: a.val.drop (i.val + 1) :=
        fun h => List.drop_eq_getElem_cons h
      have db : ∀ h : j.val < b.val.length, b.val.drop j.val = b.val[j.val] :: b.val.drop (j.val + 1) :=
        fun h => List.drop_eq_getElem_cons h
      have room : all.val.length < Usize.max := by scalar_tac
      split
      · rename_i yes
        have lt : i.val < a.val.length := by
          by_contra no; rw [dite_eq_right no] at hr; simp [hr] at yes
        rw [dite_eq_left lt] at hr
        have least : ∀ v ∈ a.val.drop (i.val + 1) ++ b.val.drop j.val, Nearer o.val a.val[i.val] v := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · have p := ha.drop (i := i.val)
            rw [da lt] at p
            exact (List.pairwise_cons.mp p).1 v hv
          · have lt' : j.val < b.val.length := by
              by_contra no; rw [List.drop_eq_nil_of_le (by omega)] at hv; simp at hv
            rw [dite_eq_left lt'] at hr
            have first := hr.mp yes
            rw [db lt'] at hv
            rcases List.mem_cons.mp hv with rfl | hv
            · exact first
            · have p := hb.drop (i := j.val)
              rw [db lt'] at p
              exact first.trans ((List.pairwise_cons.mp p).1 v hv)
        step as ⟨x, hx⟩
        step as ⟨all', h'⟩
        step as ⟨i', hi'⟩
        rw [da lt] at perm low
        refine ⟨by omega, hj, ?_, ?_, ?_, by omega⟩
        · rw [h', hi', hx]; simpa [-List.getElem_cons_drop] using perm
        · rw [h', hx]
          refine List.pairwise_append.mpr ⟨sorted_, by simp, fun u hu v hv => ?_⟩
          rw [List.mem_singleton.mp hv]
          exact low u hu _ (List.mem_append_left _ List.mem_cons_self)
        · rw [h', hi', hx]
          intro u hu v hv
          rcases List.mem_append.mp hu with hu | hu
          · exact low u hu v (by simp only [List.cons_append, List.mem_cons]; exact Or.inr hv)
          · rw [List.mem_singleton.mp hu]; exact least v hv
      · rename_i no
        have lt' : j.val < b.val.length := by
          by_contra no'
          have lt : i.val < a.val.length := by scalar_tac
          rw [dite_eq_left lt, dite_eq_right no'] at hr
          exact no hr
        have least : ∀ v ∈ a.val.drop i.val ++ b.val.drop (j.val + 1), Nearer o.val b.val[j.val] v := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · have lt : i.val < a.val.length := by
              by_contra no; rw [List.drop_eq_nil_of_le (by omega)] at hv; simp at hv
            rw [dite_eq_left lt, dite_eq_left lt'] at hr
            have first : Nearer o.val b.val[j.val] a.val[i.val] :=
              (across _ (List.getElem_mem lt) _ (List.getElem_mem lt')).resolve_left fun h => no (hr.mpr h)
            rw [da lt] at hv
            rcases List.mem_cons.mp hv with rfl | hv
            · exact first
            · have p := ha.drop (i := i.val)
              rw [da lt] at p
              exact first.trans ((List.pairwise_cons.mp p).1 v hv)
          · have p := hb.drop (i := j.val)
            rw [db lt'] at p
            exact (List.pairwise_cons.mp p).1 v hv
        step as ⟨x, hx⟩
        step as ⟨all', h'⟩
        step as ⟨j', hj'⟩
        rw [db lt'] at perm low
        refine ⟨hi, by omega, ?_, ?_, ?_, by omega⟩
        · rw [h', hj', hx]
          refine List.Perm.trans ?_ perm
          simp only [List.append_assoc, List.singleton_append]
          exact List.Perm.append_left _ List.perm_middle.symm
        · rw [h', hx]
          refine List.pairwise_append.mpr ⟨sorted_, by simp, fun u hu v hv => ?_⟩
          rw [List.mem_singleton.mp hv]
          exact low u hu _ (List.mem_append_right _ List.mem_cons_self)
        · rw [h', hj', hx]
          intro u hu v hv
          rcases List.mem_append.mp hu with hu | hu
          · refine low u hu v ?_
            rcases List.mem_append.mp hv with hv | hv <;> simp [-List.getElem_cons_drop, hv]
          · rw [List.mem_singleton.mp hu]; exact least v hv
    · rename_i done_
      simp only [WP.spec_ok]
      rw [List.drop_eq_nil_of_le (by scalar_tac), List.drop_eq_nil_of_le (by scalar_tac)] at perm
      exact ⟨by simpa using perm, sorted_⟩
  · exact ⟨by simp, by simp, by simp, by simp, by simp⟩

theorem pair_spec (offers : alloc.vec.Vec Offer) (apart : offers.val.Pairwise Apart) («from» : Usize)
    (fits : «from».val + 2 ≤ offers.val.length) :
    pair offers «from» ⦃ r => (r.val.map (·.val)).Perm (List.range' «from».val 2) ∧
      r.val.Pairwise (Nearer offers.val) ⦄ := by
  unfold pair alloc.vec.Vec.with_capacity
  step as ⟨next, hn⟩
  have l0 : «from».val < offers.val.length := by omega
  have l1 : next.val < offers.val.length := by omega
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have ex : offers.val[«from».val]? = some x := by rw [List.getElem?_eq_getElem l0, hx]
  have ey : offers.val[next.val]? = some y := by rw [List.getElem?_eq_getElem l1, hy]
  apply WP.spec_bind (OneBasket.reached_before_spec _ _)
  intro b hb
  split
  · rename_i yes
    step as ⟨one, h1⟩
    step as ⟨two, h2⟩
    simp only [h2, h1]
    exact ⟨by simp [List.range'_succ, hn], by simpa using ⟨x, y, ex, ey, hb.mp yes⟩⟩
  · rename_i no
    step as ⟨one, h1⟩
    step as ⟨two, h2⟩
    simp only [h2, h1]
    have far := (List.pairwise_iff_getElem.mp apart «from».val next.val l0 l1 (by omega)).resolve_left
      fun l => no (hb.mpr (by rw [hx, hy]; exact l))
    rw [← hx, ← hy] at far
    exact ⟨by simpa [List.range'_succ, hn] using List.Perm.swap _ _ _, by simpa using ⟨y, x, ey, ex, far⟩⟩

/-- **The places of the `count` lots from `from` on are put in the order of a walk.** -/
theorem sorted_spec (offers : alloc.vec.Vec Offer) (apart : offers.val.Pairwise Apart) :
    ∀ (n : ℕ) («from» count : Usize), count.val = n → «from».val + count.val ≤ offers.val.length →
      sorted offers «from» count ⦃ r => (r.val.map (·.val)).Perm (List.range' «from».val count.val) ∧
        r.val.Pairwise (Nearer offers.val) ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro «from» count hn fits
    rw [sorted]
    split
    · rename_i z
      simp [z]
    split
    · rename_i _ o
      subst o
      unfold alloc.vec.Vec.with_capacity
      step as ⟨r, hr⟩
      simp [hr]
    split
    · rename_i _ _ t
      subst t
      exact pair_spec offers apart «from» (by simpa using fits)
    rename_i nz no _
    have two : 2 ≤ count.val := by
      have : count.val ≠ 0 := fun e => nz (UScalar.eq_of_val_eq (by simpa using e))
      have : count.val ≠ 1 := fun e => no (UScalar.eq_of_val_eq (by simpa using e))
      omega
    step as ⟨half, hh⟩
    step with ih half.val (by omega) «from» half rfl (by omega) as ⟨a, pa, sa⟩
    step as ⟨mid, hm⟩
    step as ⟨rest, hr⟩
    step with ih rest.val (by omega) mid rest rfl (by omega) as ⟨b, pb, sb⟩
    have la : a.val.length = half.val := by simpa using pa.length_eq
    have lb : b.val.length = rest.val := by simpa using pb.length_eq
    have ia : ∀ p ∈ a.val, «from».val ≤ p.val ∧ p.val < mid.val := fun p h => by
      have := pa.mem_iff.mp (List.mem_map_of_mem h)
      simp only [List.mem_range'_1] at this
      omega
    have ib : ∀ p ∈ b.val, mid.val ≤ p.val ∧ p.val < offers.val.length := fun p h => by
      have := pb.mem_iff.mp (List.mem_map_of_mem h)
      simp only [List.mem_range'_1] at this
      omega
    apply WP.spec_mono (merged_spec offers a b (by scalar_tac) (fun p h => by have := ia p h; omega)
      (fun p h => (ib p h).2) sa sb fun x hx y hy => ?_)
    · rintro r ⟨p, s⟩
      refine ⟨(p.map _).trans ?_, s⟩
      rw [List.map_append, show count.val = half.val + rest.val by omega, ← List.range'_append_1, ← hm]
      exact pa.append pb
    · have hx := ia x hx
      have hy := ib y hy
      have lx : x.val < offers.val.length := by omega
      have ex := List.getElem?_eq_getElem lx
      have ey := List.getElem?_eq_getElem hy.2
      exact (List.pairwise_iff_getElem.mp apart x.val y.val lx hy.2 (by omega)).imp
        (fun l => ⟨_, _, ex, ey, l⟩) fun l => ⟨_, _, ey, ex, l⟩

/-- The lots at `places` that are every place of `offers` once are those lots, in the places' order. -/
theorem placed_spec (offers : alloc.vec.Vec Offer) (places : alloc.vec.Vec Usize)
    (all : (places.val.map (·.val)).Perm (List.range' 0 offers.val.length)) (order : places.val.Pairwise (Nearer offers.val)) :
    placed offers places ⦃ r => r.val.Perm offers.val ∧ r.val.Pairwise Before ⦄ := by
  have within : ∀ p ∈ places.val, p.val < offers.val.length := fun p h => by
    have := all.mem_iff.mp (List.mem_map_of_mem h)
    simpa using this
  unfold placed placed_loop alloc.vec.Vec.with_capacity
  apply WP.spec_mono (OneBasket.down (n := places.val.length) (fun i (v : alloc.vec.Vec Offer) =>
    v.val.map some = (places.val.take i).map (fun p => offers.val[p.val]?))
    (fun r => r.val.map some = places.val.map (fun p => offers.val[p.val]?)) _ _ (by simp) ?_)
  · intro r e
    have whole : (places.val.map fun p => offers.val[p.val]?).Perm (offers.val.map some) := by
      have h := all.map (fun n => offers.val[n]?)
      rw [List.map_map] at h
      refine h.trans (List.Perm.of_eq (List.ext_getElem (by simp) fun n h1 h2 => ?_))
      have : n < offers.val.length := by simpa using h2
      simp [this]
    refine ⟨by have h := (e ▸ whole).filterMap id; simpa [List.filterMap_map] using h, ?_⟩
    have p : (r.val.map some).Pairwise fun a b => ∃ x y, a = some x ∧ b = some y ∧ Before x y := by
      rw [e]; exact List.pairwise_map.mpr order
    refine (List.pairwise_map.mp p).imp fun {a b} h => ?_
    obtain ⟨x, y, hx, hy, l⟩ := h
    cases hx; cases hy
    exact l
  · intro v i le so_far
    unfold placed_loop.body
    simp only
    split
    · rename_i lt
      have lt : i.val < places.val.length := by scalar_tac
      have size : v.val.length = i.val := by simpa [le] using congrArg List.length so_far
      step as ⟨p, hp⟩
      have pin : p.val < offers.val.length := hp ▸ within _ (List.getElem_mem lt)
      step as ⟨x, hx⟩
      step with OneBasket.push_ size lt (by scalar_tac) x as ⟨v', hv⟩
      step with OneBasket.next_ lt (by scalar_tac) as ⟨i', hi⟩
      refine ⟨lt, hi, ?_⟩
      rw [hv, List.map_append, so_far, ← List.take_concat_get' _ _ lt, List.map_append]
      simp [← hp, hx, pin]
    · simp only [WP.spec_ok]
      rw [so_far, List.take_of_length_le (by scalar_tac)]

/-! ## 2. The lots -/

theorem plus64 {x y z : U64} (h : x.checked_add y = some z) : z.val = x.val + y.val := by
  have spec := U64.checked_add_bv_spec x y
  rw [h] at spec; exact spec.2.1

private theorem plus128 {x y z : U128} (h : x.checked_add y = some z) : z.val = x.val + y.val := by
  have spec := U128.checked_add_bv_spec x y
  rw [h] at spec; exact spec.2.1

private theorem times64 {x y z : U64} (h : x.checked_mul y = some z) : z.val = x.val * y.val := by
  have spec := U64.checked_mul_bv_spec x y
  rw [h] at spec; exact spec.2.1

private theorem times128 {x y z : U128} (h : x.checked_mul y = some z) : z.val = x.val * y.val := by
  have spec := U128.checked_mul_bv_spec x y
  rw [h] at spec; exact spec.2.1

private theorem wide {x y : U64} : (UScalar.cast .U128 x).val * (UScalar.cast .U128 y).val ≤ U128.max := by
  have := Nat.mul_le_mul (show x.val ≤ U64.max by scalar_tac) (show y.val ≤ U64.max by scalar_tac)
  simp only [UScalar.cast_val_eq, UScalarTy.U128_numBits_eq] at *
  have hx : x.val % 2 ^ 128 = x.val := Nat.mod_eq_of_lt (by scalar_tac)
  have hy : y.val % 2 ^ 128 = y.val := Nat.mod_eq_of_lt (by scalar_tac)
  rw [hx, hy]
  exact this.trans (by simp [U64.max, U128.max, U64.numBits, U128.numBits])

abbrev Ticket := books.lots.Ticket books.lots.Scheduling

variable {W : Type}

/-- What owner `o`'s US record holds of the lot a ticket names, in the books `bs` of its sleeve's shards. -/
def entry (bs : ℕ → RustSpecBooks 2 W) (t : Ticket) (o : ℕ) : Option Merrillfront.Lot :=
  ((bs (t.pool.val / 8)).records 0 o).get (.lot (Acct.of t.holding) t.slot.val)

/-- The units both owners hold of it, and their US cost of it. -/
def unitsOf (bs : ℕ → RustSpecBooks 2 W) (t : Ticket) : ℕ := sharesIn (entry bs t 0) + sharesIn (entry bs t 1)
def costOf (bs : ℕ → RustSpecBooks 2 W) (t : Ticket) : ℕ := basisIn (entry bs t 0) + basisIn (entry bs t 1)

/-- **The lot `x` as the rule reads it is the ledger's `i`th, `t`**, which holds `units` that cost `cost` cents, when a
share has `k` ticks: its units in thousand-millionths of a share, a share's price at `quote`, and its place in the walk
by its worth, its cost, whether a sale `today` is short-term, the day it was acquired and its place in the ledger. -/
structure IsLot (units cost : ℕ) (k quote today : U64) (i : ℕ) (t : Ticket) (x : Offer) : Prop where
  security : x.security = t.pool
  entire : x.entire = true
  units : x.left.val * k.val = units * 100000
  price : x.price.val = quote.val * k.val
  rank : ∃ (lot : books.choice.Lot) (long : Bool), SaleTerms.saleTerms.long today t.metadata.day = ok long ∧
    lot.units = x.left ∧ lot.price = x.price ∧ lot.cost.val = cost * OneBasket.cent ∧ lot.short = !long ∧
    lot.acquired = t.metadata.day ∧ key x.rank = walkKey 1000000000 lot i
  reference : x.rank.reference.val = i

theorem offer_spec (t : Ticket) (units cost k quote today : U64) (i : Usize) :
    offer t (units, cost) k quote today i ⦃ r => ∀ x, r = some x →
      IsLot units.val cost.val k quote today i.val t x ⦄ := by
  unfold offer
  split
  · simp
  rename_i nz
  have pos : k.val ≠ 0 := fun e => nz (UScalar.eq_of_val_eq (by simpa using e))
  step as ⟨rest, hr⟩
  split
  · simp
  rename_i none_
  have none_ : units.val % k.val = 0 := by
    rw [← hr]; simpa [bne_iff_ne] using congrArg UScalar.val (not_not.mp (by simpa using none_) : rest = 0#u64)
  step as ⟨shares, hs⟩
  simp only [lift, bind_ok]
  cases hu : shares.checked_mul LEAST with
  | none => simp
  | some left =>
  simp only
  cases hc : U128.checked_mul (UScalar.cast .U128 cost) CENT with
  | none => simp
  | some paid =>
  simp only
  step with U128.mul_spec wide as ⟨price, hp⟩
  obtain ⟨long, hl⟩ := SaleTerms.saleDay_long today t.metadata.day
  rw [show books.lots.SaleDay.Insts.BooksLotsTerms.long today t.metadata.day = ok long from hl]
  simp only [bind_ok]
  apply WP.spec_bind (OneBasket.rank_spec _ SHARE i)
  rintro (_ | rank) ⟨h, -⟩
  · simp
  obtain ⟨h, ref⟩ := h rank rfl
  simp only [WP.spec_ok]
  rintro x ⟨⟩
  refine ⟨rfl, rfl, ?_, by simpa using hp, ⟨⟨t.pool, false, left, price, paid, !long, t.metadata.day⟩, long, hl, rfl,
    rfl, ?_, rfl, rfl, ?_⟩, by simp [ref]⟩
  · simp only
    rw [times64 hu, hs]
    simp only [LEAST]
    have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero none_)
    calc _ = units.val / k.val * k.val * 100000 := by simp; ring
      _ = _ := by rw [this]
  · simp only
    rw [times128 hc]; simp [CENT, OneBasket.cent]
  · simpa [SHARE] using h

theorem holds_spec {shards : alloc.vec.Vec books.Books} {bs : ℕ → RustSpecBooks 2 W} (t : Ticket)
    (ok_ : ∀ i raw, shards.val[i]? = some raw → ShardOk raw (bs i)) (routed : t.pool.val / 8 < shards.val.length) :
    holds inheritBook shards t ⦃ r => ∀ e, r = some e → e.1.val = unitsOf bs t ∧ e.2.val = costOf bs t ⦄ := by
  unfold holds books.lots.shard
  simp only [inheritBook]
  step with Usize.div_spec t.pool (y := books.lots.GROUP) (by simp [books.lots.GROUP]) as ⟨i, hi⟩
  replace hi : i.val = t.pool.val / 8 := by simpa [books.lots.GROUP] using hi
  step as ⟨raw, hraw⟩
  have rep := (ok_ i.val raw (by rw [hraw, List.getElem?_eq_getElem])).represents
  rw [hi] at rep
  step with lot_entry_spec rep 0#usize t.holding t.slot as ⟨u0, c0, h0, k0⟩
  step with lot_entry_spec rep 1#usize t.holding t.slot as ⟨u1, c1, h1, k1⟩
  simp only [lift, bind_ok]
  cases hu : u0.checked_add u1 with
  | none => simp
  | some u =>
  cases hc : c0.checked_add c1 with
  | none => simp
  | some c =>
  simp only [WP.spec_ok]
  rintro _ ⟨⟩
  exact ⟨by rw [plus64 hu, h0, h1]; rfl, by rw [plus64 hc, k0, k1]; rfl⟩

/-- The ledger's tickets `l` as the rule reads them, in their own order. -/
def AreRead (bs : ℕ → RustSpecBooks 2 W) (ticks : List U64) (quote today : U64) (l : List Ticket) (ys : List Offer) :
    Prop :=
  ys.length = l.length ∧ ∀ (i : ℕ) (x : Offer), ys[i]? = some x →
    ∃ t k, l[i]? = some t ∧ ticks[t.pool.val]? = some k ∧ IsLot (unitsOf bs t) (costOf bs t) k quote today i t x

/-- **The lots `xs` are a sleeve's**, whose books are `bs` and tickets `l`: each once, in the order of a walk. -/
def AreLots (bs : ℕ → RustSpecBooks 2 W) (ticks : List U64) (quote today : U64) (l : List Ticket) (xs : List Offer) :
    Prop :=
  xs.Pairwise Before ∧ ∃ ys : List Offer, ys.Perm xs ∧ AreRead bs ticks quote today l ys

theorem offers_spec {sleeve : books.lots.Sleeve books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv sleeve.index sleeve.shards.slice bs) (ticks : alloc.vec.Vec U64) (quote today : U64) :
    offers inheritBook sleeve ticks quote today ⦃ r => ∀ w, r = some w →
      AreRead bs ticks.val quote today sleeve.index.lots.val w.val ⦄ := by
  unfold offers offers_loop
  apply OneBasket.listed (n := sleeve.index.lots.val.length)
  intro v i le size
  unfold offers_loop.body
  simp only
  split
  · rename_i lt
    have lt : i.val < sleeve.index.lots.val.length := by scalar_tac
    step as ⟨t, ht⟩
    split
    · simp
    rename_i pool
    have pool : t.pool.val < ticks.val.length := by scalar_tac
    have mem : t ∈ sleeve.index.lots.val := ht ▸ List.getElem_mem lt
    step with holds_spec t inv.shard (inv.ticketShard t mem).1 as ⟨e, he⟩
    cases e with
    | none => simp
    | some e =>
    obtain ⟨e1, e2⟩ := he e rfl
    simp only
    step as ⟨k, hk⟩
    step with offer_spec t e.1 e.2 k quote today i as ⟨r, hr⟩
    cases r with
    | none => simp
    | some x =>
    simp only
    step with OneBasket.push_ size lt (by scalar_tac) x as ⟨v', hv⟩
    step as ⟨i', hi⟩
    refine ⟨lt, hi, x, hv, t, k, by rw [ht, List.getElem?_eq_getElem lt], by rw [hk, List.getElem?_eq_getElem pool], ?_⟩
    rw [← e1, ← e2]
    exact hr x rfl
  · rename_i ge
    simp only [WP.spec_ok]
    exact ⟨by scalar_tac, trivial⟩

theorem sorted_lots {bs : ℕ → RustSpecBooks 2 W} {ticks : List U64} {quote today : U64} {l : List Ticket}
    {all : alloc.vec.Vec Offer} (read : AreRead bs ticks quote today l all.val) :
    sorted all 0#usize all.len ⦃ places =>
      placed all places ⦃ r => AreLots bs ticks quote today l r.val ⦄ ⦄ := by
  obtain ⟨len, each⟩ := read
  have apart : all.val.Pairwise Apart := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_
    obtain ⟨_, _, _, _, a⟩ := each i _ (List.getElem?_eq_getElem hi)
    obtain ⟨_, _, _, _, b⟩ := each j _ (List.getElem?_eq_getElem hj)
    refine lt_or_gt_of_ne fun e => ?_
    have := congrArg UScalar.val (OneBasket.reference_of_key e)
    rw [a.reference, b.reference] at this
    omega
  apply WP.spec_mono (sorted_spec all apart all.len.val 0#usize all.len rfl (by simp))
  rintro places ⟨perm, order⟩
  apply WP.spec_mono (placed_spec all places (by simpa using perm) order)
  rintro r ⟨perm, order⟩
  exact ⟨order, all.val, perm.symm, len, each⟩

/-! ## 3. The accounts and the sums -/

/-- **A recent loss bars a purchase of the security `s`**: within the days of a replacement of `today` the pool `p`
of these `losses` last lost, and `s` is `p` or replaces it. -/
def Lost (losses : List (Option U64)) (related : List books.basket.Related) (today : U64) (s : ℕ) : Prop :=
  ∃ (p : ℕ) (day : U64), losses[p]? = some (some day) ∧ Near day.val today.val books.basket.REPLACEMENT_DAYS.val ∧
    (p = s ∨ ∃ r ∈ related, r.a.val = p ∧ r.b.val = s)

/-- The sleeve `k` of the lots as the ledger holds it, stock (0) or bond (1). -/
def sleeveOf (held : Inheriting) (k : Fin 2) : books.lots.Sleeve books.Books :=
  held.pair.val[k.val]'(by simp; omega)

/-- **The security `s` is open to purchase**: no loss of either sleeve bars it. -/
def Open (held : Inheriting) (rule : Rule) (today : U64) (s : ℕ) : Prop :=
  ∀ k, ¬ Lost (sleeveOf held k).losses.val rule.related.val today s

theorem lost_spec (losses : alloc.vec.Vec (Option U64)) (related : alloc.vec.Vec books.basket.Related) (today : U64)
    (s : Usize) : lost losses related today s ⦃ r => r = true ↔ Lost losses.val related.val today s.val ⦄ := by
  unfold lost lost_loop
  apply OneBasket.down (n := losses.val.length) (fun i found => found = true ↔ ∃ p < i, ∃ day : U64,
    losses.val[p]? = some (some day) ∧ Near day.val today.val books.basket.REPLACEMENT_DAYS.val ∧
      (p = s.val ∨ ∃ r ∈ related.val, r.a.val = p ∧ r.b.val = s.val))
  · simp
  intro found p le so_far
  unfold lost_loop.body
  simp only
  split
  · rename_i lt
    have lt : p.val < losses.val.length := by scalar_tac
    step as ⟨o, ho⟩
    have at_ : losses.val[p.val]? = some o := by rw [ho, List.getElem?_eq_getElem lt]
    have one : ∀ b : Bool, (b = true ↔ found = true ∨ ∃ day : U64, o = some day ∧
        Near day.val today.val books.basket.REPLACEMENT_DAYS.val ∧
        (p.val = s.val ∨ ∃ r ∈ related.val, r.a.val = p.val ∧ r.b.val = s.val)) →
        (b = true ↔ ∃ q < p.val + 1, ∃ day : U64, losses.val[q]? = some (some day) ∧
          Near day.val today.val books.basket.REPLACEMENT_DAYS.val ∧
            (q = s.val ∨ ∃ r ∈ related.val, r.a.val = q ∧ r.b.val = s.val)) := by
      intro b hb
      refine hb.trans ?_
      rw [so_far]
      constructor
      · rintro (⟨q, h, e⟩ | ⟨day, rfl, e⟩)
        · exact ⟨q, by omega, e⟩
        · exact ⟨p.val, by omega, day, at_, e⟩
      · rintro ⟨q, h, day, e, f⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
        · exact Or.inl ⟨q, h, day, e, f⟩
        · exact Or.inr ⟨day, Option.some.inj (at_.symm.trans e), f⟩
    cases o with
    | none =>
      simp only [bind_ok]
      step as ⟨p1, h1⟩
      exact ⟨lt, h1, one found (by simp)⟩
    | some day =>
    simp only
    step with near_spec day today books.basket.REPLACEMENT_DAYS as ⟨b, hb⟩
    split
    · rename_i yes
      have hb := hb.mp yes
      split
      · rename_i e
        simp only [bind_ok]
        step as ⟨p1, h1⟩
        exact ⟨lt, h1, by simpa only [true_iff] using one true (by simp only [true_iff]; exact Or.inr ⟨day, rfl, hb, Or.inl (congrArg _ e)⟩)⟩
      rename_i ne
      have ne : p.val ≠ s.val := fun e => ne (UScalar.eq_of_val_eq e)
      step with is_related_spec related.deref p s as ⟨b1, h1⟩
      rw [OneBasket.deref_val] at h1
      split
      · rename_i yes
        simp only [bind_ok]
        step as ⟨p1, k1⟩
        exact ⟨lt, k1, by simpa only [true_iff] using one true (by simp only [true_iff]; exact Or.inr ⟨day, rfl, hb, Or.inr (h1.mp yes)⟩)⟩
      · rename_i no
        simp only [bind_ok]
        step as ⟨p1, k1⟩
        refine ⟨lt, k1, one found ⟨Or.inl, ?_⟩⟩
        rintro (h | ⟨_, ⟨⟩, -, e | e⟩)
        · exact h
        · exact absurd e ne
        · exact absurd (h1.mpr e) no
    · rename_i no
      simp only [bind_ok]
      step as ⟨p1, k1⟩
      refine ⟨lt, k1, one found ⟨Or.inl, ?_⟩⟩
      rintro (h | ⟨_, ⟨⟩, e, -⟩)
      · exact h
      · exact absurd (hb.mpr e) no
  · rename_i ge
    simp only [WP.spec_ok]
    refine so_far.trans ⟨fun ⟨q, _, e⟩ => ⟨q, e⟩, fun ⟨q, day, e, f⟩ => ⟨q, ?_, day, e, f⟩⟩
    have := (List.getElem?_eq_some_iff.mp e).1
    scalar_tac

theorem open_spec (held : Inheriting) (rule : Rule) (today : U64) (s : Usize) :
    «open» held.pair rule today s ⦃ r => r = true ↔ Open held rule today s.val ⦄ := by
  unfold «open»
  simp only [books.postings.STOCK, books.postings.BOND]
  step as ⟨s0, h0⟩
  have h0 : s0 = sleeveOf held 0 := h0
  step with lost_spec s0.losses rule.related today s as ⟨b0, l0⟩
  split
  · rename_i yes
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun all => all 0 (h0 ▸ l0.mp yes)
  rename_i no
  step as ⟨s1, h1⟩
  have h1 : s1 = sleeveOf held 1 := h1
  step with lost_spec s1.losses rule.related today s as ⟨b1, l1⟩
  simp only [decide_eq_true_eq, l1]
  constructor
  · intro h k
    fin_cases k
    · exact fun l => no (l0.mpr (h0 ▸ l))
    · exact fun l => h (h1 ▸ l)
  · exact fun all l => all 1 (h1 ▸ l)

/-- What an account holds is worth at the quotes, in cents. -/
def worthOf (quote : Array U64 2#usize) (units : Array U64 2#usize) (k : ℕ) : Option ℕ :=
  worthV units.val[k]!.val quote.val[k]!.val

/-- **The account `x` as the rule reads it is `a`**: its cash, its funds at the quotes and its withholding; the
taxable account, whose lots are read apart, holds nothing here and buys nothing. It buys the funds that are `opens`. -/
def IsAccount (quote : Array U64 2#usize) (opens : ℕ → Prop) (taxable : Prop) (a : books.postings.Account) (withheld : U64) (x : Sheltered) :
    Prop :=
  (taxable → x = ⟨0#u64, 0#u64, 0#u64, 0#u64, false, false⟩) ∧ (¬ taxable → x.cash = a.cash ∧
    worthOf quote a.units 0 = some x.stock.val ∧ worthOf quote a.units 1 = some x.bond.val ∧ x.withheld = withheld ∧
    (x.buys_stock = true ↔ opens 0) ∧ (x.buys_bonds = true ↔ opens 1))

theorem account_spec (a : books.postings.Account) (withheld : U64) (taxable : Bool) (quote : Array U64 2#usize)
    {opens : ℕ → Prop} (b : Bool × Bool) (h0 : b.1 = true ↔ opens 0) (h1 : b.2 = true ↔ opens 1) :
    account a withheld taxable quote b ⦃ r => ∀ x, r = some x →
      IsAccount quote opens (taxable = true) a withheld x ⦄ := by
  obtain ⟨b0, b1⟩ := b
  have opens0 := h0
  have opens1 := h1
  clear h0 h1
  unfold account
  split
  · rename_i yes
    simp only [WP.spec_ok]
    rintro x ⟨⟩
    exact ⟨fun _ => rfl, fun no => absurd yes no⟩
  rename_i no
  simp only [books.postings.STOCK, books.postings.BOND]
  step as ⟨u0, h0⟩
  step as ⟨q0, k0⟩
  step with worth_spec u0 q0 as ⟨o0, w0⟩
  step as ⟨u1, h1⟩
  step as ⟨q1, k1⟩
  step with worth_spec u1 q1 as ⟨o1, w1⟩
  cases o0 with
  | none => simp
  | some stock =>
  cases o1 with
  | none => simp
  | some bond =>
  simp only [WP.spec_ok]
  rintro x ⟨⟩
  refine ⟨fun yes => absurd yes no, fun _ => ⟨rfl, ?_, ?_, rfl, opens0, opens1⟩⟩
  · simpa [worthOf, h0, k0] using w0.symm
  · simpa [worthOf, h1, k1] using w1.symm

/-- The accounts `xs` are the ledger's, each in its place, and buy those of the policy's funds that are open. -/
def AreAccounts (run : books.ledger.Ledger books.Books) (terms : books.ledger.Terms) (rule : Rule) (today : U64)
    (xs : List Sheltered) : Prop :=
  xs.length = run.state.cash.accounts.val.length ∧ ∀ (i : ℕ) (x : Sheltered), xs[i]? = some x →
    ∃ a w f, run.state.cash.accounts.val[i]? = some a ∧ terms.withheld.val[i]? = some w ∧ rule.funds.val[i]? = some f ∧
      IsAccount run.quote (fun k => Open run.held rule today f.val[k]!.val) (i = terms.taxable.val) a w.1 x

theorem accounts_spec (run : books.ledger.Ledger books.Books) (terms : books.ledger.Terms) (rule : Rule) (today : U64) :
    accounts run terms rule today ⦃ r => ∀ xs, r = some xs → AreAccounts run terms rule today xs.val ⦄ := by
  unfold accounts accounts_loop
  apply OneBasket.listed (n := run.state.cash.accounts.val.length)
  intro v i le size
  unfold accounts_loop.body
  simp only
  split
  · rename_i lt
    have lt : i.val < run.state.cash.accounts.val.length := by scalar_tac
    split
    · simp
    rename_i lt'
    have lt' : i.val < terms.withheld.val.length := by scalar_tac
    split
    · simp
    rename_i lt2
    have lt2 : i.val < rule.funds.val.length := by scalar_tac
    step as ⟨f, hf⟩
    step as ⟨f0, h0⟩
    step as ⟨f1, h1⟩
    step with open_spec run.held rule today f0 as ⟨b0, o0⟩
    step with open_spec run.held rule today f1 as ⟨b1, o1⟩
    step as ⟨w, u, hw⟩
    step as ⟨a, ha⟩
    step with account_spec a w (decide (i = terms.taxable)) run.quote (b0, b1)
      (opens := fun k => Open run.held rule today f.val[k]!.val) (by simpa [h0] using o0) (by simpa [h1] using o1)
      as ⟨r, hr⟩
    cases r with
    | none => simp
    | some x =>
    simp only
    step with OneBasket.push_ size lt (by scalar_tac) x as ⟨v', hv⟩
    step as ⟨i', hi⟩
    refine ⟨lt, hi, x, hv, a, (w, u), f, by rw [ha, List.getElem?_eq_getElem lt], by rw [hw, List.getElem?_eq_getElem lt'],
      by rw [hf, List.getElem?_eq_getElem lt2], ?_⟩
    have same : (decide (i = terms.taxable) = true) = (i.val = terms.taxable.val) := by simp [UScalar.eq_equiv]
    exact same ▸ hr x rfl
  · simp only [WP.spec_ok]
    exact ⟨by scalar_tac, trivial⟩

theorem totals_spec (xs : alloc.vec.Vec Sheltered) (stock all : U64) :
    totals xs stock all ⦃ r => ∀ p, r = some p → p.1.val = stock.val + (xs.val.map (·.stock.val)).sum ∧
      p.2.val = all.val + (xs.val.map fun x => x.cash.val + x.stock.val + x.bond.val).sum ⦄ := by
  unfold totals totals_loop
  simp only [lift, bind_ok]
  apply loop.spec_decr_nat (measure := fun x => xs.val.length - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ xs.val.length ∧
      x.1.val + ((xs.val.drop x.2.2.val).map (·.stock.val)).sum = stock.val + (xs.val.map (·.stock.val)).sum ∧
      x.2.1.val + ((xs.val.drop x.2.2.val).map fun x => x.cash.val + x.stock.val + x.bond.val).sum =
        all.val + (xs.val.map fun x => x.cash.val + x.stock.val + x.bond.val).sum)
  · rintro ⟨s, t, a⟩ ⟨le, hs, ht⟩
    simp only at le hs ht
    unfold totals_loop.body
    simp only
    split
    · rename_i lt
      have lt : a.val < xs.val.length := by scalar_tac
      step as ⟨one, h1⟩
      rw [List.drop_eq_getElem_cons lt, ← h1] at hs ht
      simp only [List.map_cons, List.sum_cons] at hs ht
      simp only [lift, bind_ok]
      cases e : U128.checked_add s (UScalar.cast .U128 one.stock) with
      | none => simp
      | some s' =>
      simp only
      step as ⟨i, hi⟩
      step as ⟨h, hh⟩
      cases f : U128.checked_add t h with
      | none => simp
      | some t' =>
      simp only
      step as ⟨a', ha⟩
      have e := plus128 e
      have f := plus128 f
      simp at e hi hh
      rw [ha]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · rename_i ge
      rw [List.drop_eq_nil_of_le (by scalar_tac)] at hs ht
      simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hs ht
      step with BrokerCash.Native.narrow_spec s as ⟨o, h1⟩
      step with BrokerCash.Native.narrow_spec t as ⟨o', h2⟩
      cases o with
      | none => simp
      | some x =>
      cases o' with
      | none => simp
      | some y =>
      simp only [WP.spec_ok]
      rintro p ⟨⟩
      exact ⟨(h1 x rfl).trans hs, (h2 y rfl).trans ht⟩
  · simp

/-! ## 4. The settings, the funds and the companies -/

private theorem clone_vec (v : alloc.vec.Vec Usize) : alloc.vec.CloneVec.clone core.clone.CloneUsize v = ok v := by
  obtain ⟨s, hs, e⟩ := spec_ok_val (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := v.slice)
    fun _ _ => rfl)
  unfold alloc.vec.CloneVec.clone
  simp [hs, ← e]

private theorem clone_settings (s : Settings) : books.choice.Settings.Insts.CoreCloneClone.clone s = ok s := by
  obtain ⟨a, ha, e⟩ := spec_ok_val (core.array.CloneArray.clone_spec core.clone.CloneU32 s.band fun _ _ => rfl)
  subst e
  simp only [books.choice.Settings.Insts.CoreCloneClone.clone, ha, clone_vec,
    books.broker_cash.Charges.Insts.CoreCloneClone.clone, bind_ok, lift]

theorem moved_spec (bound «from» «to» : U32) :
    moved bound «from» «to» ⦃ r => r.val = min (bound.val + «to».val - «from».val) 1000000 ⦄ := by
  unfold moved
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨u, hu⟩
  step as ⟨c, hc⟩
  have ea : a.val = bound.val := by simp [ha]
  have eb : b.val = «to».val := by simp [hb]
  have ec : c.val = «from».val := by simp [hc]
  split
  · simp only [WP.spec_ok]
    scalar_tac
  simp only [lift, bind_ok]
  step as ⟨d, hd⟩
  simp at hd
  have m : (UScalar.cast .U64 books.basket.MILLION).val = 1000000 := by simp [books.basket.MILLION]
  split
  · have small : d.val < 1000000 := by scalar_tac
    simp only [WP.spec_ok]
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega)]
    omega
  · have big : 1000000 ≤ d.val := by scalar_tac
    simp only [WP.spec_ok, books.basket.MILLION]
    have : (1000000#u32).val = 1000000 := rfl
    omega

private theorem up_val (figure per : U128) (pos : 0 < per.val) :
    up figure per ⦃ r => r.val = figure.val ⌈/⌉ per.val ⦄ := by
  unfold up
  have split_ := Nat.div_add_mod figure.val per.val
  have rest_ := Nat.mod_lt figure.val pos
  have most := Nat.div_le_self figure.val per.val
  step as ⟨q, hq⟩
  step as ⟨r, hr⟩
  rw [Nat.ceilDiv_eq_add_pred_div]
  split
  · rename_i z
    have z : r.val = 0 := by simp [z]
    simp only [WP.spec_ok]
    rw [hq]
    refine (Nat.div_eq_of_lt_le ?_ ?_).symm <;> rw [Nat.mul_comm] <;> try rw [Nat.mul_add]
    all_goals omega
  · rename_i nz
    have nz : r.val ≠ 0 := fun e => nz (UScalar.eq_of_val_eq (by simpa using e))
    have room : q.val < U128.max := by
      have : figure.val ≤ U128.max := by scalar_tac
      by_contra full
      have : figure.val / per.val = figure.val := by omega
      rw [this] at split_
      have : figure.val * 1 ≤ per.val * figure.val := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ pos
      omega
    step as ⟨s, hs⟩
    rw [hs, hq]
    refine (Nat.div_eq_of_lt_le ?_ ?_).symm <;> rw [Nat.mul_comm, Nat.mul_add] <;> try rw [Nat.mul_add]
    all_goals omega

/-- **The settings `s` are the policy's** in a month at the price level `level` (over `RATE`) that aims at `target` and
needs `needed` cents: the band as far from the target as the policy's is from its own, within none and all; the
reserve in that month's cents, rounded up, with what is needed; and the broker's fees at that level, exactly. -/
structure AreSettings (rule : Rule) (level : U64) (target : U32) (needed : U64) (s : Settings) : Prop where
  band : ∀ i < 4, s.band.val[i]!.val =
    min (rule.settings.band.val[i]!.val + target.val - rule.settings.target.val) 1000000
  target : s.target = target
  invest : s.invest_cash = rule.settings.invest_cash
  keep : s.keep.val = rule.reserve.val * level.val ⌈/⌉ 10 ^ 16 + needed.val
  minimum : s.charges.minimum.val = rule.settings.charges.minimum.val * level.val
  per_share : s.charges.per_share.val = rule.settings.charges.per_share.val * level.val
  fee_scale : s.charges.fee_scale.val = rule.settings.charges.fee_scale.val + 12
  spread : s.charges.spread = rule.settings.charges.spread ∧ s.charges.spread_scale = rule.settings.charges.spread_scale
  unit : s.charges.unit = 1000000000#u64
  orders : s.buy_stock_order = rule.settings.buy_stock_order ∧ s.sell_stock_order = rule.settings.sell_stock_order ∧
    s.cash_first = rule.settings.cash_first ∧ s.cash_last = rule.settings.cash_last

theorem settings_spec (rule : Rule) (level : U64) (target : U32) (needed : U64) :
    settings rule level target needed ⦃ r => ∀ s, r = some s → AreSettings rule level target needed s ⦄ := by
  unfold settings
  rw [clone_settings]
  simp only [bind_ok]
  step as ⟨b0, h0⟩
  step with moved_spec b0 rule.settings.target target as ⟨m0, k0⟩
  step as ⟨b1, h1⟩
  step with moved_spec b1 rule.settings.target target as ⟨m1, k1⟩
  step as ⟨b2, h2⟩
  step with moved_spec b2 rule.settings.target target as ⟨m2, k2⟩
  step as ⟨b3, h3⟩
  step with moved_spec b3 rule.settings.target target as ⟨m3, k3⟩
  simp only [lift, bind_ok]
  step with U128.mul_spec wide as ⟨r, hr⟩
  obtain ⟨per, hper, ep⟩ : ∃ per, LEVEL_CENT = ok per ∧ per.val = 10 ^ 16 := by
    obtain ⟨per, h, e⟩ := spec_ok_val (U128.mul_spec (x := 10000#u128) (y := books.postings.RATE)
      (by simp [books.postings.RATE]; scalar_tac))
    exact ⟨per, by unfold LEVEL_CENT; exact h, by rw [e]; simp [books.postings.RATE]⟩
  rw [hper]
  simp only [bind_ok]
  step with up_val r per (by rw [ep]; positivity) as ⟨c, hc⟩
  step with BrokerCash.Native.narrow_spec c as ⟨o, ho⟩
  cases o with
  | none => simp
  | some reserve =>
  simp only
  cases e : reserve.checked_add needed with
  | none => simp
  | some keep =>
  simp only
  cases e1 : U128.checked_mul rule.settings.charges.minimum (UScalar.cast .U128 level) with
  | none => simp
  | some minimum =>
  simp only
  cases e2 : U128.checked_mul rule.settings.charges.per_share (UScalar.cast .U128 level) with
  | none => simp
  | some per_share =>
  simp only
  cases e3 : U32.checked_add rule.settings.charges.fee_scale LEVEL_PLACES with
  | none => simp
  | some fee_scale =>
  simp only [WP.spec_ok]
  rintro s ⟨⟩
  have e3 := U32.checked_add_bv_spec rule.settings.charges.fee_scale LEVEL_PLACES |> (e3 ▸ ·)
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ⟨rfl, rfl⟩, by simp [SHARE], rfl, rfl, rfl, rfl⟩
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · simpa [Array.make, h0] using k0
    · simpa [Array.make, h1] using k1
    · simpa [Array.make, h2] using k2
    · simpa [Array.make, h3] using k3
  · rw [plus64 e, ho reserve rfl, hc, hr, ep]; simp
  · rw [times128 e1]; simp
  · rw [times128 e2]; simp
  · simpa [LEVEL_PLACES] using e3.2.1

/-- **The fund `q` is one a pool's purchases join**: a share at the quote, and the policy's limit on it, to the cent. -/
def IsFund (rule : Rule) (quote : U64) (pool : Usize) (q : books.broker_cash.Quote) : Prop :=
  (∃ k, rule.ticks.val[pool.val]? = some k ∧ q.mark.val = quote.val * k.val) ∧ q.mark_scale.val = 14 ∧
    Cents (q.mark.val * rule.limit.val) (14 + rule.limit_scale.val) q.limit.val ∧ 0 < q.limit.val

theorem fund_spec (rule : Rule) (quote : U64) (pool : Usize) :
    fund rule quote pool ⦃ r => ∀ q, r = some q → IsFund rule quote pool q ⦄ := by
  unfold fund
  simp only
  split
  · simp
  have lt : pool.val < rule.ticks.val.length := by scalar_tac
  step as ⟨i1, h1⟩
  step as ⟨k, hk⟩
  simp only [lift, bind_ok, h1]
  step with U128.mul_spec wide as ⟨mark, hm⟩
  apply WP.spec_bind (limit_price_spec mark PRICE_PLACES rule.limit rule.limit_scale)
  rintro (_ | l) h
  · simp
  simp only [WP.spec_ok]
  rintro q ⟨⟩
  obtain ⟨h, pos⟩ := h l rfl
  have p : PRICE_PLACES.val = 14 := by simp [PRICE_PLACES]
  rw [p] at h
  exact ⟨⟨k, by rw [hk, List.getElem?_eq_getElem lt], by simpa using hm⟩, p, h, pos⟩

/-- The one company, wholly. -/
def Whole (v : alloc.vec.Vec U64) : Prop := v.val = [books.companies.WHOLE]

theorem whole_spec : whole ⦃ Whole ⦄ := by
  unfold whole
  step as ⟨v, hv⟩
  simpa [Whole] using hv

theorem alike_spec (count : Usize) :
    alike count ⦃ r => (r.1.val.length = count.val ∧ ∀ v ∈ r.1.val, Whole v) ∧
      r.2.val = List.replicate count.val none ⦄ := by
  unfold alike alike_loop
  apply loop.spec_decr_nat (measure := fun x => count.val - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ count.val ∧ (x.1.val.length = x.2.2.val ∧ ∀ v ∈ x.1.val, Whole v) ∧
      x.2.1.val = List.replicate x.2.2.val none)
  · rintro ⟨of, direct, i⟩ ⟨le, ⟨len, all⟩, none_⟩
    simp only at le len all none_
    unfold alike_loop.body
    simp only
    split
    · rename_i lt
      have lt : i.val < count.val := by scalar_tac
      have := congrArg List.length none_
      simp only [List.length_replicate] at this
      step with whole_spec as ⟨v, hv⟩
      step as ⟨of', h1⟩
      step as ⟨direct', h2⟩
      step as ⟨i', h3⟩
      refine ⟨by omega, by simp [h1, h3, len], ?_, by rw [h2, h3, none_, List.replicate_succ'], by omega⟩
      rw [h1]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact all x hx
      · exact List.mem_singleton.mp hx ▸ hv
    · rename_i ge
      have e : i.val = count.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [← e]
      exact ⟨⟨len, all⟩, none_⟩
  · simp

/-- **The household's stock, of `stock` cents, is of one company**, and the policy aims at `target` of the `all` it
holds, to the cent; none of its `pools` securities is the company's own shares. -/
structure OneCompany (pools : ℕ) (stock all : U64) (target : U32) (c : books.companies.Companies) : Prop where
  of : c.of.val.length = pools ∧ ∀ v ∈ c.of.val, Whole v
  direct : c.direct.val = List.replicate pools none
  benchmark : Whole c.benchmark
  has : c.has.val.map (·.val) = [stock.val * books.companies.WHOLE.val]
  stock : c.stock = stock
  policy : c.policy.val = nearest (all.val * target.val) 1000000

theorem one_company_spec (pools : Usize) (stock all : U64) (target : U32) :
    one_company pools stock all target ⦃ r => ∀ c, r = some c → OneCompany pools.val stock all target c ⦄ := by
  unfold one_company
  simp only [lift, bind_ok]
  have ha : (UScalar.cast .U128 all : U128).val = all.val := by simp
  have ht : (UScalar.cast .U128 target : U128).val = target.val := by simp
  have hm : (UScalar.cast .U128 books.basket.MILLION : U128).val = 1000000 := by simp [books.basket.MILLION]
  step as ⟨n, hn⟩
  apply WP.spec_bind (Rounding.nearest_spec n _ (by rw [hm]; omega))
  rintro _ ⟨p, rfl, hp⟩
  simp only
  apply WP.spec_bind (BrokerCash.Native.narrow_spec p)
  rintro (_ | policy) h
  · simp
  have h := h policy rfl
  simp only
  step with alike_spec pools as ⟨of, direct, h1, h1', h2⟩
  step with U128.mul_spec wide as ⟨w, hw⟩
  step as ⟨has, hh⟩
  step with whole_spec as ⟨b, hb⟩
  rintro c ⟨⟩
  refine ⟨⟨h1, h1'⟩, h2, hb, by simp [hh, hw], rfl, ?_⟩
  rw [h, hp, hn, ha, ht, hm]

/-! ## 5. The request -/

/-- A month that `reviews`, or is short of the cash to keep, sells of its lots. -/
def Sells (r : books.decide.Request) : Prop := r.review = true ∨ r.cash.val < r.settings.keep.val

/-- A month that `reviews`, or invests cash beyond what it keeps, buys in the taxable account. -/
def Buys (r : books.decide.Request) : Prop :=
  r.review = true ∨ (r.settings.invest_cash = true ∧ r.settings.keep.val < r.cash.val)

/-- **The quote `q` a request states of a sleeve's fund**: the fund its pool's purchases join, when the month buys and
no recent loss bars it, and otherwise none. -/
def Quoted (run : books.ledger.Ledger books.Books) (rule : Rule) (today : U64) (buys : Prop) (k : Fin 2)
    (q : Option books.broker_cash.Quote) : Prop :=
  let pool := (sleeveOf run.held k).index.purchase_pool
  (q.isSome = true ↔ buys ∧ Open run.held rule today pool.val) ∧ ∀ f, q = some f → IsFund rule run.quote.val[k.val]! pool f

/-- **The request `r` is the household's own**, on the first day `today` of the ledger's month `month`, when it aims
at `target` and needs `needed` cents beyond its reserve: it states what the ledger `run` holds, whose lots stand for
the books `bs`, at the last close's quotes and price level, and the policy's settings `rule`. A month that sells
nothing states no lots. -/
structure Own (run : books.ledger.Ledger books.Books) (bs : Fin 2 → ℕ → RustSpecBooks 2 W) (terms : books.ledger.Terms)
    (rule : Rule) (month : Usize) (today : U64) (target : U32) (needed : U64) (r : books.decide.Request) : Prop where
  unit : r.unit = 1000000000#u64
  settings : AreSettings rule run.level target needed r.settings
  accounts : AreAccounts run terms rule today r.accounts.val
  cash : ∃ a, run.state.cash.accounts.val[terms.taxable.val]? = some a ∧ r.cash = a.cash
  /-- The household is all of it: the taxable account's cash and lots, and every other account. -/
  sums : ∃ lots : Fin 2 → ℕ, (∀ k, worthV (sleeveTotal (bs k) (Inheriting.sleeves run.held k).shards.length)
      run.quote.val[k.val]!.val = some (lots k)) ∧
    r.stock.val = lots 0 + (r.accounts.val.map (·.stock.val)).sum ∧
    r.household.val = r.cash.val + lots 0 + lots 1 +
      (r.accounts.val.map fun x => x.cash.val + x.stock.val + x.bond.val).sum
  lots : (Sells r →
    AreLots (bs 0) rule.ticks.val run.quote.val[0]! today (Inheriting.sleeves run.held 0).index.lots.val r.stocks.val ∧
    AreLots (bs 1) rule.ticks.val run.quote.val[1]! today (Inheriting.sleeves run.held 1).index.lots.val r.bonds.val) ∧
    (¬ Sells r → r.stocks.val = [] ∧ r.bonds.val = [])
  funds : Quoted run rule today (Buys r) 0 r.stock_fund ∧ Quoted run rule today (Buys r) 1 r.bond_fund
  review : r.review = rule.review.val[(monthOf terms.calendar month).val - 1]!
  terms : r.terms.price = rule.price ∧ r.terms.floor = rule.floor ∧ r.terms.trading = rule.trading ∧
    r.terms.order.val = rule.order.val * run.level.val * 100000 ∧ r.terms.cap = none ∧
    r.terms.buys = r.stock_fund.isSome
  companies : OneCompany rule.ticks.val.length r.stock r.household target r.companies
  account_funds : r.account_funds.val.length = r.accounts.val.length ∧ ∀ v ∈ r.account_funds.val, Whole v

theorem turns_spec (review invests : Bool) (cash keep : U64) :
    books.request.turns review invests cash keep ⦃ r => (r.1 = true ↔ review = true ∨ cash.val < keep.val) ∧
      (r.2 = true ↔ review = true ∨ (invests = true ∧ keep.val < cash.val)) ⦄ := by
  unfold books.request.turns
  split
  · simp_all
  split <;> simp_all

theorem offered_spec {sleeve : books.lots.Sleeve books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv sleeve.index sleeve.shards.slice bs) (ticks : alloc.vec.Vec U64) (quote today : U64) (sells : Bool) :
    offered inheritBook sleeve ticks quote today sells ⦃ r => ∀ w, r = some w →
      (sells = true → AreLots bs ticks.val quote today sleeve.index.lots.val w.val) ∧ (sells = false → w.val = []) ⦄ := by
  unfold offered
  split
  · rename_i yes
    step with offers_spec inv ticks quote today as ⟨o, read⟩
    rcases o with _ | all
    · simp
    simp only
    step with sorted_lots (read all rfl) as ⟨places, h⟩
    step with h as ⟨v, hv⟩
    simp [yes, hv]
  · simp_all

theorem bought_spec (run : books.ledger.Ledger books.Books) (rule : Rule) (today : U64) (k : Usize) (lt : k.val < 2)
    (buys : Bool) : bought run rule today k buys ⦃ r => ∀ q, r = some q →
      Quoted run rule today (buys = true) ⟨k.val, lt⟩ q ⦄ := by
  unfold bought
  step as ⟨s, hs⟩
  have hs : sleeveOf run.held ⟨k.val, lt⟩ = s := hs.symm
  split
  · rename_i yes
    step with open_spec run.held rule today s.index.purchase_pool as ⟨b, hb⟩
    split
    · rename_i o
      step as ⟨i, hi⟩
      step with fund_spec rule i s.index.purchase_pool as ⟨f, hf⟩
      have hi : run.quote.val[k.val]! = i := by rw [getElem!_pos _ _ (by simpa using lt)]; exact hi.symm
      cases f with
      | none => simp
      | some f =>
      simp only [WP.spec_ok]
      rintro q ⟨⟩
      refine ⟨by simpa [yes, hs] using hb.mp o, ?_⟩
      rintro _ ⟨⟩
      rw [hs, hi]
      exact hf f rfl
    · rename_i no
      simp only [WP.spec_ok]
      rintro q ⟨⟩
      exact ⟨by simp only [hs, Option.isSome_none, Bool.false_eq_true, false_iff]; exact fun h => no (hb.mpr h.2), by simp⟩
  · rename_i no
    simp only [WP.spec_ok]
    rintro q ⟨⟩
    exact ⟨by simp [no], by simp⟩

theorem total_units_spec {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) :
    books.lots.total_units index ⦃ n => n.val = sleeveTotal bs shards.length ⦄ := by
  have h0 := totals_units inv 0 (by omega)
  have h1 := totals_units inv 1 (by omega)
  have fits := inv.fits.1
  have total := sleeveTotal_eq inv
  rw [get2 index.totals 0 (by omega)] at h0 fits
  rw [get2 index.totals 1 (by omega)] at h1 fits
  unfold books.lots.total_units
  step with Array.index_usize_spec index.totals 0#usize (by simp) as ⟨e0, he0, q0⟩
  step with Array.index_usize_spec index.totals 1#usize (by simp) as ⟨e1, he1, q1⟩
  rw [show index.totals.val[0] = (e0, he0) from q0.symm] at h0 fits
  rw [show index.totals.val[1] = (e1, he1) from q1.symm] at h1 fits
  rw [total, ← h0, ← h1]
  step as ⟨n, hn⟩
  exact hn

/-- The month's first day. -/
theorem today_spec (run : books.ledger.Ledger books.Books) (terms : books.ledger.Terms) {month : Usize}
    (at_ : books.ledger.month_at run.state.who = ok month) :
    today run terms ⦃ x => ∀ t, x = .Ok t → t.val = (dayOf terms.calendar month).days ⦄ := by
  unfold today
  rw [at_]
  simp only [bind_ok]
  step with RealEngine.day_of_spec terms.calendar month as ⟨day, reads⟩
  obtain ⟨hy, hm, -⟩ := reads
  refine WP.spec_mono (Held.first_of_spec day.year day.month (dayOf terms.calendar month) hy.symm hm.symm rfl) ?_
  rintro f hf t rfl
  split at hf
  · cases hf
  · obtain ⟨_, ⟨⟩, h⟩ := hf
    exact h

/-- **What a month asks of the rule is the household's own request**, unless a figure does not fit. -/
theorem request_own (run : books.ledger.Ledger books.Books) {bs : Fin 2 → ℕ → RustSpecBooks 2 W}
    (stand : Inheriting.Stand run.held bs) (terms : books.ledger.Terms)
    (listed : terms.taxable.val < run.state.cash.accounts.val.length) (rule : Rule) {month : Usize}
    (at_ : books.ledger.month_at run.state.who = ok month) (today : U64) (target : U32) (needed : U64) :
    request inheritBook run terms rule today target needed ⦃ x => ∀ r, x = .Ok r →
      Own run bs terms rule month today target needed r ⦄ := by
  have inv0 : LotsInv run.held.pair.val[0].index run.held.pair.val[0].shards.slice (bs 0) := stand 0
  have inv1 : LotsInv run.held.pair.val[1].index run.held.pair.val[1].shards.slice (bs 1) := stand 1
  unfold request
  suffices all : ask inheritBook run terms rule today target needed ⦃ x => ∀ r, x = some r →
      Own run bs terms rule month today target needed r ⦄ by
    apply WP.spec_bind all
    rintro (_ | r) h
    · simp
    · simp only [WP.spec_ok]
      rintro _ ⟨⟩
      exact h r rfl
  unfold ask
  simp only [books.postings.STOCK, books.postings.BOND]
  step as ⟨stock, hstock⟩
  step as ⟨bond, hbond⟩
  replace hstock : stock = run.held.pair.val[0] := hstock
  replace hbond : bond = run.held.pair.val[1] := hbond
  subst hstock hbond
  step with settings_spec rule run.level target needed as ⟨o, set⟩
  rcases o with _ | set_
  · simp
  simp only
  step with accounts_spec run terms rule today as ⟨o, accts⟩
  rcases o with _ | xs
  · simp
  simp only
  step as ⟨a, ha⟩
  step with total_units_spec inv0 as ⟨n0, hn0⟩
  step as ⟨q0, hq0⟩
  step with worth_spec n0 q0 as ⟨o, w0⟩
  rcases o with _ | stocks
  · simp
  simp only
  step with total_units_spec inv1 as ⟨n1, hn1⟩
  step as ⟨q1, hq1⟩
  step with worth_spec n1 q1 as ⟨o, w1⟩
  rcases o with _ | bonds
  · simp
  simp only [lift, bind_ok]
  step as ⟨i6, h6⟩
  step as ⟨i8, h8⟩
  step with BrokerCash.Native.narrow_spec i8 as ⟨o, hw⟩
  rcases o with _ | taxable
  · simp
  have hw := hw taxable rfl
  simp only
  step with totals_spec xs stocks taxable as ⟨o, sums⟩
  rcases o with _ | ⟨held, household⟩
  · simp
  obtain ⟨sum1, sum2⟩ := sums _ rfl
  simp only
  rw [at_]
  simp only [bind_ok, month_of_eq]
  have m := monthOf_val terms.calendar month
  step as ⟨i, hi⟩
  step as ⟨review, hreview⟩
  step with turns_spec review set_.invest_cash a.cash set_.keep as ⟨sells, buys, hsells, hbuys⟩
  step with offered_spec inv0 rule.ticks q0 today sells as ⟨o, r0⟩
  rcases o with _ | v0
  · simp
  simp only
  step with offered_spec inv1 rule.ticks q1 today sells as ⟨o, r1⟩
  rcases o with _ | v1
  · simp
  simp only
  step with bought_spec run rule today 0#usize (by simp) buys as ⟨o, f0⟩
  rcases o with _ | fund0
  · simp
  simp only
  step with bought_spec run rule today 1#usize (by simp) buys as ⟨o, f1⟩
  rcases o with _ | fund1
  · simp
  simp only
  step with alike_spec xs.len as ⟨funds, _, len, whole_, _⟩
  step with one_company_spec rule.ticks.len held household target as ⟨o, one⟩
  rcases o with _ | companies
  · simp
  simp only
  step with U128.mul_spec wide as ⟨p, hp⟩
  cases e : U128.checked_mul p LEVEL_MONEY with
  | none => simp
  | some order =>
  simp only
  simp only [WP.spec_ok]
  rintro r ⟨⟩
  have k0 : run.quote.val[0]! = q0 := by simp [hq0]
  have k1 : run.quote.val[1]! = q1 := by simp [hq1]
  have c0 : (UScalar.cast .U128 a.cash : U128).val = a.cash.val := by simp
  have c1 : (UScalar.cast .U128 stocks : U128).val = stocks.val := by simp
  have c2 : (UScalar.cast .U128 bonds : U128).val = bonds.val := by simp
  refine ⟨by simp [SHARE], set set_ rfl, accts xs rfl, ⟨a, ?_, rfl⟩, ⟨![stocks.val, bonds.val], ?_, sum1, ?_⟩,
    ⟨fun y => ⟨?_, ?_⟩, fun n => ?_⟩, ⟨?_, ?_⟩, ?_, ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩, one companies rfl,
    len, whole_⟩
  · rw [ha, List.getElem?_eq_getElem listed]
  · intro k
    fin_cases k
    · change worthV (sleeveTotal (bs 0) _) run.quote.val[0]!.val = some stocks.val
      rw [k0]; exact (hn0 ▸ w0).symm
    · change worthV (sleeveTotal (bs 1) _) run.quote.val[1]!.val = some bonds.val
      rw [k1]; exact (hn1 ▸ w1).symm
  · change household.val = a.cash.val + stocks.val + bonds.val + _
    rw [sum2, hw, h8, h6, c0, c1, c2]
  · rw [k0]; exact (r0 v0 rfl).1 (hsells.mpr y)
  · rw [k1]; exact (r1 v1 rfl).1 (hsells.mpr y)
  · have n : sells = false := by simpa using fun y => n (hsells.mp y)
    exact ⟨(r0 v0 rfl).2 n, (r1 v1 rfl).2 n⟩
  · have f := f0 fund0 rfl
    exact ⟨f.1.trans (and_congr_left' hbuys), f.2⟩
  · have f := f1 fund1 rfl
    exact ⟨f.1.trans (and_congr_left' hbuys), f.2⟩
  · simp_all
    rw [List.getElem?_eq_getElem]; rfl
  · rw [times128 e, hp]; simp [LEVEL_MONEY]

/-- **The household's own request is fit to be decided** when the policy's band is in order and the target is no more
than all of it, so the rule never refuses it. -/
theorem request_fit {run : books.ledger.Ledger books.Books} {bs : Fin 2 → ℕ → RustSpecBooks 2 W}
    {terms : books.ledger.Terms} {rule : Rule} {month : Usize} {today : U64} {target : U32} {needed : U64} {r : books.decide.Request}
    (own : Own run bs terms rule month today target needed r) (band : OneBasket.InOrder rule.settings.band)
    (most : target.val ≤ 1000000) : OneBasket.Fit r := by
  have ordered : r.stocks.val.Pairwise Before ∧ r.bonds.val.Pairwise Before := by
    by_cases y : Sells r
    · exact ⟨(own.lots.1 y).1.1, (own.lots.1 y).2.1⟩
    · simp [(own.lots.2 y).1, (own.lots.2 y).2]
  refine ⟨by simp [own.unit], ?_, by rw [own.settings.target]; exact most, own.terms.2.2.2.2.2, ?_, ?_⟩
  · have at_ (i : Fin 4) : OneBasket.bound r.settings.band i =
        min (OneBasket.bound rule.settings.band i + target.val - rule.settings.target.val) 1000000 := by
      have := own.settings.band i.val i.isLt
      rwa [getElem!_pos _ _ (by simp), getElem!_pos _ _ (by simp)] at this
    obtain ⟨o1, o2, o3, o4⟩ := band
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [at_] <;> omega
  · exact fun x y lt => List.pairwise_iff_getElem.mp ((OneBasket.deref_val r.bonds).symm ▸ ordered.2) x y x.isLt y.isLt lt
  · exact fun x y lt => List.pairwise_iff_getElem.mp ((OneBasket.deref_val r.stocks).symm ▸ ordered.1) x y x.isLt y.isLt lt

end Merrillfront.Simulator.Ledger.Request
