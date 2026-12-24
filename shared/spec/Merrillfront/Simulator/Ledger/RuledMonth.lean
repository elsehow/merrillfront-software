module

public import Merrillfront.Household.BrokerWindow
public import Merrillfront.Simulator.Funding.HouseholdAnswer
public import Merrillfront.Simulator.Ledger.BeginMonth
public import Merrillfront.Simulator.Ledger.FinishMonth
public import Merrillfront.Simulator.Ledger.Request

/-!
# The household's month, by its rule

`books::month::month` is the month the simulator runs. `month_ruled` says what it did when it returned: it began
the month (`ledger::begin_month`), asked the household's rule the household's own request (`Request.Own`), told the
ledger that rule's one right basket as an order and withdrawals (`Ordered`), and finished the month with them
(`ledger::finish_month`, tied to the specification in `FinishMonth`). No sale that the books recorded at a loss that
day is of a pool whose loss the wash-sale rules bar (`Cleared`), whatever the rule foresaw: a month whose books
recorded one is refused.

What a lot's smallest sale needs in order not to be at a loss (`watched`) is not specified here: it decides which
lots the rule holds back, and the last check reads the books instead.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.month books.answer books.postings
open books.basket (HeldLot Related)
open Merrillfront.BrokerCash.Native (Near near_spec Cleared bars_spec clipped)

namespace Merrillfront.Simulator.Ledger.RuledMonth

open Merrillfront Merrillfront.Monthly Merrillfront.RustBooks Merrillfront.Simulator.Ledger.Lots Merrillfront.Simulator.Ledger.Request
open Merrillfront.Simulator.Ledger.RealEngine (dayOf)

/-! ## 1. Loops that returned -/

/-- What holds of a loop that returned, whether or not each step could have failed. -/
theorem returns {α β : Type} {body : α → Result (ControlFlow α β)} (measure : α → ℕ) (inv : α → Prop) (post : β → Prop)
    (each : ∀ x r, inv x → body x = ok r → match r with
      | .cont y => inv y ∧ measure y < measure x
      | .done z => post z) {x : α} (start : inv x) {z : β} (h : loop body x = ok z) : post z := by
  induction n : measure x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst n
    rw [loop] at h
    obtain ⟨r, hr, h⟩ := bind_returned h
    have one := each x r start hr
    cases r with
    | cont y => exact ih _ one.2 one.1 h rfl
    | done y => exact Result.ok_injective h ▸ one

/-- What each step of a program that returned gave, and that it did. -/
syntax "reads " ident " as" (" (" ident ident ")")* : tactic
macro_rules
  | `(tactic| reads $_ as) => `(tactic| skip)
  | `(tactic| reads $e as ($x $h) $[($xs $hs)]*) =>
    `(tactic| (obtain ⟨$x, $h, $e⟩ := bind_returned $e; reads $e as $[($xs $hs)]*))

/-- What a loop keeps that counts up to `n`: `P` of what it `keeps` after each step, and at the end of what comes `out`. -/
theorem counted {α β γ : Type} {body : α → Result (ControlFlow α β)} (at_ : α → Usize) (keeps : α → γ)
    (out : β → Option γ) (n : ℕ) (P : ℕ → γ → Prop)
    (each : ∀ x r, (at_ x).val ≤ n → P (at_ x).val (keeps x) → body x = ok r → match r with
      | .cont y => (at_ x).val < n ∧ (at_ y).val = (at_ x).val + 1 ∧ P ((at_ x).val + 1) (keeps y)
      | .done z => ∀ g, out z = some g → n ≤ (at_ x).val ∧ g = keeps x)
    {x : α} (first : (at_ x).val = 0) (start : P 0 (keeps x)) {z : β} (h : loop body x = ok z) :
    ∀ g, out z = some g → P n g := by
  refine returns (fun x => n - (at_ x).val) (fun x => (at_ x).val ≤ n ∧ P (at_ x).val (keeps x))
    (fun z => ∀ g, out z = some g → P n g) ?_ ⟨by omega, first ▸ start⟩ h
  intro x r inv e
  have one := each x r inv.1 inv.2 e
  cases r with
  | cont y => exact ⟨⟨by omega, one.2.1 ▸ one.2.2⟩, by omega⟩
  | done z =>
    intro g hg
    obtain ⟨ge, rfl⟩ := one g hg
    exact le_antisymm inv.1 ge ▸ inv.2

/-- The end of such a loop: it gives nothing, or it has counted to the end. -/
macro "ended " e:ident : tactic => `(tactic| (
  have done_ := (Result.ok_injective $e).symm
  subst done_
  rintro _ ⟨⟩ <;> exact ⟨by simp only [List.length_zip]; scalar_tac, rfl⟩))

theorem push_val {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : v.push x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  split at h
  · rw [← Result.ok_injective h]; simp
  · simp at h

theorem times64 {x y z : U64} (h : x.checked_mul y = some z) : z.val = x.val * y.val := by
  have spec := U64.checked_mul_bv_spec x y
  rw [h] at spec
  exact spec.2.1

theorem index_val {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) : v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at h
  split at h
  · simp at h
  · rename_i y e
    exact Result.ok_injective h ▸ e

theorem array_val {α : Type} [Inhabited α] {a : Array α 2#usize} {i : Usize} {x : α} (h : Array.index_usize a i = ok x) :
    a.val[i.val]! = x := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i y e
    rw [← Result.ok_injective h]
    simpa using congrArg (·.getD default) e

theorem next_val {i j : Usize} (h : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have e := UScalar.add_equiv i 1#usize
  rw [h] at e
  simpa using e.2.1

theorem two (P : ℕ → Prop) : (∃ k < 2, P k) ↔ P 0 ∨ P 1 := by
  constructor
  · rintro ⟨k, lt, h⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩

theorem set_val {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α} {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut_usize v i = ok (x, back)) : back = v.set i := by
  obtain ⟨y, -, h⟩ := bind_returned h
  exact (Prod.mk.inj (Result.ok_injective h)).2.symm

theorem zeros {n : Usize} {v : alloc.vec.Vec U64} (h : alloc.vec.from_elem_global core.clone.CloneU64 0#u64 n = ok v) :
    v.val = List.replicate n.val 0#u64 := by
  obtain ⟨w, e, hw⟩ := spec_ok_val (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 n rfl)
  exact Result.ok_injective (h.symm.trans e) ▸ hw.1

theorem zip_at {α β : Type} {a : List α} {b : List β} {i : ℕ} {x : α} {y : β} (ha : a[i]? = some x)
    (hb : b[i]? = some y) : (a.zip b)[i]? = some (x, y) := by
  rw [List.getElem?_zip_eq_some]; exact ⟨ha, hb⟩

theorem take_next {α : Type} {l : List α} {i : ℕ} {x : α} (h : l[i]? = some x) : l.take (i + 1) = l.take i ++ [x] := by
  rw [List.take_add_one, h]; rfl

/-! ## 2. What bars a loss -/

/-- The days within which an acquisition bars a loss: one more than a replacement's. -/
def window : ℕ := 31

theorem screening {w : U64} (h : books.basket.SCREENING_DAYS = ok w) : w.val = window := by
  have this := BrokerCash.Native.screening_days_spec
  rw [h, WP.spec_ok] at this
  exact this.1

/-- What the wash-sale rules read of a lot. -/
def heldOf (t : books.lots.Ticket books.lots.Scheduling) : HeldLot := ⟨t.pool, t.pool, t.metadata.day⟩

theorem near_push {found v : alloc.vec.Vec HeldLot} {day today w : U64} {b : Bool} {x : HeldLot}
    (hw : books.basket.SCREENING_DAYS = ok w) (hb : books.basket.near day today w = ok b)
    (h : (if b then found.push x else ok found) = ok v) (l : HeldLot) :
    l ∈ v.val ↔ l ∈ found.val ∨ Near day.val today.val window ∧ l = x := by
  obtain ⟨b', eb, close⟩ := spec_ok_val (near_spec day today w)
  obtain rfl := Result.ok_injective (hb.symm.trans eb)
  rw [screening hw] at close
  rw [← close]
  cases b with
  | true => simp [push_val h]
  | false => simp [← Result.ok_injective h]

theorem near_lots_val {index : books.lots.Index} {today : U64} {found v : alloc.vec.Vec HeldLot}
    (h : near_lots index today found = ok v) (l : HeldLot) :
    l ∈ v.val ↔ l ∈ found.val ∨ ∃ t ∈ index.lots.val, Near t.metadata.day.val today.val window ∧ l = heldOf t := by
  have all := counted (·.2) (·.1) some index.lots.val.length (fun n v => l ∈ v.val ↔ l ∈ found.val ∨
    ∃ t ∈ index.lots.val.take n, Near t.metadata.day.val today.val window ∧ l = heldOf t) ?_ rfl (by simp) h v rfl
  · rwa [List.take_length] at all
  rintro ⟨all, i⟩ r le so_far e
  simp only at le so_far
  unfold near_lots_loop.body at e
  simp only at e
  split at e
  swap
  · ended e
  reads e as (t ht) (w hw) (b hb) (all' ha) (i' hi)
  obtain rfl := (Result.ok_injective e).symm
  refine ⟨by scalar_tac, next_val hi, ?_⟩
  simp only [List.take_add_one, index_val ht, Option.toList_some, List.mem_append, List.mem_singleton,
    near_push hw hb ha, so_far, or_and_right, exists_or, exists_eq_left, or_assoc]
  rfl

/-- A fund that an account last bought near today, if it did. -/
def nearFund (today : U64) (security : Usize) (bought : Option U64) (l : HeldLot) : Prop :=
  ∃ day, bought = some day ∧ Near day.val today.val window ∧ l = ⟨security, NO_POOL, day⟩

theorem near_fund_val {found v : alloc.vec.Vec HeldLot} {security : Usize} {bought : Option U64} {today : U64}
    (h : near_fund found security bought today = ok v) (l : HeldLot) :
    l ∈ v.val ↔ l ∈ found.val ∨ nearFund today security bought l := by
  unfold near_fund at h
  cases bought with
  | none => obtain rfl := Result.ok_injective h; simp [nearFund]
  | some day =>
  reads h as (w hw) (b hb)
  simp [near_push hw hb h, nearFund]

theorem near_funds_val {bought : alloc.vec.Vec (Array (Option U64) 2#usize)} {funds : alloc.vec.Vec (Array Usize 2#usize)}
    {today : U64} {found v : alloc.vec.Vec HeldLot} (h : near_funds bought funds today found = ok v) (l : HeldLot) :
    l ∈ v.val ↔ l ∈ found.val ∨ ∃ x ∈ bought.val.zip funds.val, ∃ k < 2, nearFund today x.2.val[k]! x.1.val[k]! l := by
  have all := counted (·.2) (·.1) some (bought.val.zip funds.val).length (fun n v => l ∈ v.val ↔ l ∈ found.val ∨
    ∃ y ∈ (bought.val.zip funds.val).take n, ∃ k < 2, nearFund today y.2.val[k]! y.1.val[k]! l) ?_ rfl (by simp) h v rfl
  · rwa [List.take_length] at all
  rintro ⟨all, a⟩ r le so_far e
  simp only at le so_far
  unfold near_funds_loop.body at e
  simp only [STOCK, BOND] at e
  iterate 2
    split at e
    swap
    · ended e
  reads e as (f hf) (f0 hf0) (b hb) (b0 hb0) (all1 h1) (f1 hf1) (b1 hb1) (all2 h2) (a' ha)
  obtain rfl := (Result.ok_injective e).symm
  have z : (bought.val.zip funds.val)[a.val]? = some (b, f) := by
    exact zip_at (index_val hb) (index_val hf)
  refine ⟨(List.getElem?_eq_some_iff.mp z).1, next_val ha, ?_⟩
  simp only [List.take_add_one, z, Option.toList_some, List.mem_append, List.mem_singleton, or_and_right,
    exists_or, exists_eq_left]
  rw [near_fund_val h2, near_fund_val h1, so_far, or_assoc, or_assoc, two, ← array_val hf0, ← array_val hf1,
    ← array_val hb0, ← array_val hb1]
  rfl

/-- A fund that an account comes to hold more of. -/
def moreOf (security : Usize) (before after : U64) (b : books.basket.Bought) : Prop :=
  before.val < after.val ∧ b = ⟨security, NO_POOL⟩

theorem more_of_val {found v : alloc.vec.Vec books.basket.Bought} {security : Usize} {before after : U64}
    (h : more_of found security before after = ok v) (b : books.basket.Bought) :
    b ∈ v.val ↔ b ∈ found.val ∨ moreOf security before after b := by
  unfold more_of at h
  split at h
  · rename_i lt
    have lt : before.val < after.val := by scalar_tac
    simp [push_val h, moreOf, lt]
  · rename_i ge
    have ge : ¬ before.val < after.val := by scalar_tac
    obtain rfl := Result.ok_injective h
    simp [moreOf, ge]

theorem sheltered_val {funds : alloc.vec.Vec (Array Usize 2#usize)} {before after : alloc.vec.Vec books.choice.Sheltered}
    {v : alloc.vec.Vec books.basket.Bought} (h : sheltered funds before after = ok v) (b : books.basket.Bought) :
    b ∈ v.val ↔ ∃ x ∈ funds.val.zip (before.val.zip after.val),
      moreOf x.1.val[0]! x.2.1.stock x.2.2.stock b ∨ moreOf x.1.val[1]! x.2.1.bond x.2.2.bond b := by
  have all := counted (·.2) (·.1) some (funds.val.zip (before.val.zip after.val)).length (fun n v => b ∈ v.val ↔
    ∃ y ∈ (funds.val.zip (before.val.zip after.val)).take n,
      moreOf y.1.val[0]! y.2.1.stock y.2.2.stock b ∨ moreOf y.1.val[1]! y.2.1.bond y.2.2.bond b) ?_ rfl (by simp) h v rfl
  · rwa [List.take_length] at all
  rintro ⟨all, a⟩ r le so_far e
  simp only at le so_far
  unfold sheltered_loop.body at e
  simp only [STOCK, BOND] at e
  iterate 3
    split at e
    swap
    · ended e
  reads e as (was hw) (is_ hs) (f hf) (f0 hf0) (all1 h1) (f1 hf1) (all2 h2) (a' ha)
  obtain rfl := (Result.ok_injective e).symm
  have z : (funds.val.zip (before.val.zip after.val))[a.val]? = some (f, was, is_) := by
    exact zip_at (index_val hf) (zip_at (index_val hw) (index_val hs))
  refine ⟨(List.getElem?_eq_some_iff.mp z).1, next_val ha, ?_⟩
  simp only [List.take_add_one, z, Option.toList_some, List.mem_append, List.mem_singleton, or_and_right,
    exists_or, exists_eq_left]
  rw [more_of_val h2, more_of_val h1, so_far, or_assoc, ← array_val hf0, ← array_val hf1]
  rfl

/-- **What the rule is told bars a loss** in the request `r` of the first day `today`: every lot of either sleeve and
every fund of an account acquired near it; the policy's related securities; and what the month buys, `moved` being
the accounts after their own trades. -/
structure Reads (run : books.ledger.Ledger books.Books) (rule : books.request.Rule) (today : U64)
    (r : books.decide.Request) (g : Gate) : Prop where
  near : ∀ l, l ∈ g.near.val ↔
    (∃ k, ∃ t ∈ (sleeveOf run.held k).index.lots.val, Near t.metadata.day.val today.val window ∧ l = heldOf t) ∨
      ∃ x ∈ run.bought.val.zip rule.funds.val, ∃ k < 2, nearFund today x.2.val[k]! x.1.val[k]! l
  related : g.related = rule.related
  today : g.today = today
  window : g.window.val = RuledMonth.window
  stock_fund : g.stock_fund = ⟨(sleeveOf run.held 0).index.purchase_pool, (sleeveOf run.held 0).index.purchase_pool⟩
  bond_fund : g.bond_fund = ⟨(sleeveOf run.held 1).index.purchase_pool, (sleeveOf run.held 1).index.purchase_pool⟩
  sheltered : ∃ moved, books.decide.shelter r.settings r.accounts.deref r.household r.stock r.review = ok (some moved) ∧
    ∀ b, b ∈ g.sheltered.val ↔ ∃ x ∈ rule.funds.val.zip (r.accounts.val.zip moved.after.val),
      moreOf x.1.val[0]! x.2.1.stock x.2.2.stock b ∨ moreOf x.1.val[1]! x.2.1.bond x.2.2.bond b
  room : OneBasket.Room g

theorem watch_places {sleeve : books.lots.Sleeve books.Books} {ticks : alloc.vec.Vec U64} {fx : U64}
    {offers : alloc.vec.Vec books.choice.Offer} {v : alloc.vec.Vec Watched} {places : alloc.vec.Vec Usize}
    (h : watch inheritBook sleeve ticks fx offers = ok (some (v, places))) :
    places.val = offers.val.map (·.rank.reference) := by
  obtain ⟨count, -, h⟩ := bind_returned h
  have all := counted (·.2.2) (·.2.1) (Option.map (·.2)) offers.val.length
    (fun n places => places.val = (offers.val.take n).map (·.rank.reference)) ?_ rfl (by simp [alloc.vec.Vec.with_capacity]) h places rfl
  · rwa [List.take_length] at all
  rintro ⟨all, places, i⟩ r le so_far e
  simp only at le so_far
  unfold watch_loop.body at e
  simp only at e
  split at e
  swap
  · ended e
  reads e as (o ho) (w hw)
  cases w with
  | none => ended e
  | some one =>
  reads e as (all' ha) (places' hp) (i' hi)
  obtain rfl := (Result.ok_injective e).symm
  exact ⟨by scalar_tac, next_val hi, by simp [push_val hp, so_far, List.take_add_one, index_val ho]⟩

theorem gate_reads {run : books.ledger.Ledger books.Books} {rule : books.request.Rule} {today : U64}
    {r : books.decide.Request} {g : Gate} {places : Array (alloc.vec.Vec Usize) 2#usize}
    (h : gate inheritBook run rule today r = ok (some (g, places))) : Reads run rule today r g ∧
      places.val[0]!.val = r.stocks.val.map (·.rank.reference) ∧ places.val[1]!.val = r.bonds.val.map (·.rank.reference) := by
  unfold gate at h
  simp only [STOCK, BOND] at h
  reads h as (stock h0) (bond h1)
  obtain rfl : stock = sleeveOf run.held 0 := by
    obtain ⟨y, e, hy⟩ := spec_ok_val (Array.index_usize_spec run.held.pair 0#usize (by simp))
    exact Result.ok_injective (h0.symm.trans e) ▸ hy
  obtain rfl : bond = sleeveOf run.held 1 := by
    obtain ⟨y, e, hy⟩ := spec_ok_val (Array.index_usize_spec run.held.pair 1#usize (by simp))
    exact Result.ok_injective (h1.symm.trans e) ▸ hy
  obtain ⟨o, w0, h⟩ := bind_returned h
  rcases o with _ | ⟨stocks, p0⟩
  · simp at h
  obtain ⟨o, w1, h⟩ := bind_returned h
  rcases o with _ | ⟨bonds, p1⟩
  · simp at h
  obtain ⟨o, hm, h⟩ := bind_returned h
  rcases o with _ | moved
  · simp at h
  reads h as (s hs) (most hl)
  split at h
  · simp at h
  rename_i few
  reads h as (n0 e0) (n1 e1) (n2 e2) (rel e3) (b0 e4) (b1 e5) (w e6)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
  refine ⟨⟨fun l => ?_, ?_, rfl, screening e6, (Result.ok_injective e4).symm, (Result.ok_injective e5).symm,
    ⟨moved, hm, sheltered_val hs⟩, ?_⟩, ?_, ?_⟩
  · rw [near_funds_val e2, near_lots_val e1, near_lots_val e0]
    refine or_congr_left ?_
    simp [Fin.exists_fin_two]
  · obtain ⟨v, e, hv⟩ := spec_ok_val (Slice.clone_spec (clone := books.basket.Related.Insts.CoreCloneClone.clone)
      (s := rule.related.slice) fun _ _ => rfl)
    unfold alloc.vec.CloneVec.clone at e3
    simpa [e, ← hv] using (Result.ok_injective (e3.symm.trans (by simp [e, ← hv]))
      : rel = rule.related)
  · have most_ : most.val = Usize.max - 2 := by
      have := UScalar.sub_equiv core.num.Usize.MAX 2#usize
      rw [hl] at this
      have m : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
      have := this.2.1
      rw [m] at this
      simp at this
      omega
    have : s.val.length ≤ most.val := by scalar_tac
    show s.val.length + 2 ≤ Usize.max
    scalar_tac
  · simpa [Array.make] using watch_places w0
  · simpa [Array.make] using watch_places w1

/-! ## 3. The sales -/

/-- The figure at a place, or none. -/
def at_ (v : alloc.vec.Vec U64) (i : ℕ) : ℕ := (v.val[i]?.map (·.val)).getD 0

/-- What the lots of pool `p` come to, of `u` each. -/
def ofPool (l : List (books.lots.Ticket books.lots.Scheduling)) (u : ℕ → ℕ) (p : ℕ) : ℕ :=
  ∑ i ∈ Finset.range l.length, if l[i]?.map (·.pool.val) = some p then u i else 0

theorem at_set (v : alloc.vec.Vec U64) (i : Usize) (x : U64) (lt : i.val < v.val.length) (j : ℕ) :
    at_ (v.set i x) j = if j = i.val then x.val else at_ v j := by
  unfold at_
  rw [show (v.set i x).val = v.val.set i.val x by simp, List.getElem?_set]
  by_cases e : i.val = j
  · simp [e, e ▸ lt]
  · simp [e, Ne.symm e]

theorem ofPool_set {l : List (books.lots.Ticket books.lots.Scheduling)} {u : ℕ → ℕ} {i : ℕ}
    {t : books.lots.Ticket books.lots.Scheduling} (ht : l[i]? = some t) (none_ : u i = 0) (x p : ℕ) :
    ofPool l (fun j => if j = i then x else u j) p = ofPool l u p + if t.pool.val = p then x else 0 := by
  have lt : i ∈ Finset.range l.length := Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp ht).1
  unfold ofPool
  rw [← Finset.add_sum_erase _ _ lt, ← Finset.add_sum_erase (Finset.range l.length) (fun j => _) lt]
  have same : ∀ j ∈ (Finset.range l.length).erase i, (if l[j]?.map (·.pool.val) = some p then if j = i then x else u j
      else 0) = if l[j]?.map (·.pool.val) = some p then u j else 0 := fun j hj => by
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [Finset.sum_congr rfl same]
  simp only [ht, Option.map_some, Option.some.injEq, ↓reduceIte, none_, ite_self, zero_add]
  exact Nat.add_comm _ _

/-- **The units `u` of each lot, by place, are what the rule sells** of the lots at the places in `sales`: a hundred-thousandth of
a billionth of a share there is a ledger's unit at `k` ticks a share. No other lot sells. -/
structure Units (l : List (books.lots.Ticket books.lots.Scheduling)) (ticks : List U64)
    (sales : List (Usize × U64)) (u : ℕ → ℕ) : Prop where
  sells : ∀ x ∈ sales, ∃ t k, l[x.1.val]? = some t ∧ ticks[t.pool.val]? = some k ∧
    u x.1.val * 100000 = x.2.val * k.val
  others : ∀ i, (∀ x ∈ sales, x.1.val ≠ i) → u i = 0

theorem units_of_val {sold ticks u : U64} (h : units_of sold ticks = ok (some u)) :
    u.val * 100000 = sold.val * ticks.val := by
  unfold units_of at h
  have least : books.request.LEAST.val = 100000 := by simp [books.request.LEAST]
  obtain ⟨m, hm, h⟩ := bind_returned h
  split at h
  · simp at h
  rename_i whole
  obtain ⟨q, hq, h⟩ := bind_returned h
  obtain ⟨m', em, vm⟩ := spec_ok_val (UScalar.rem_spec sold (y := books.request.LEAST) (by rw [least]; omega))
  obtain rfl := Result.ok_injective (hm.symm.trans em)
  obtain ⟨q', eq_, vq⟩ := UScalar.div_spec sold (y := books.request.LEAST) (by rw [least]; omega)
  obtain rfl := Result.ok_injective (hq.symm.trans eq_)
  have z : sold.val % 100000 = 0 := by rw [← least, ← vm]; simpa using whole
  have e := times64 (Result.ok_injective h)
  rw [least] at vq
  rw [e, vq, Nat.mul_right_comm, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero z)]

theorem placed_val {index : books.lots.Index} {ticks : alloc.vec.Vec U64} {places : alloc.vec.Vec Usize}
    {sold units pools : alloc.vec.Vec U64} (apart : places.val.Nodup)
    (h : placed index ticks places sold = ok (some (units, pools))) :
    units.val.length = index.lots.val.length ∧ Units index.lots.val ticks.val (places.val.zip sold.val) (at_ units) ∧
      pools.val.length = ticks.val.length ∧ ∀ p < ticks.val.length, at_ pools p = ofPool index.lots.val (at_ units) p := by
  reads h as (u0 h0) (p0 k0)
  have v0 := zeros h0
  have w0 := zeros k0
  have all := counted (·.2.2) (fun x => (x.1, x.2.1)) id (places.val.zip sold.val).length (fun n x =>
      x.1.val.length = index.lots.val.length ∧
      Units index.lots.val ticks.val ((places.val.zip sold.val).take n) (at_ x.1) ∧
      x.2.val.length = ticks.val.length ∧ ∀ p < ticks.val.length, at_ x.2 p = ofPool index.lots.val (at_ x.1) p)
    ?_ rfl ?_ h (units, pools) rfl
  · rwa [List.take_length] at all
  swap
  · have z : ∀ i, at_ u0 i = 0 := fun i => by simp only [at_, v0, List.getElem?_replicate]; split <;> simp
    exact ⟨by simp [v0], ⟨by simp, fun i _ => z i⟩, by simp [w0], fun p _ => by
      rw [show at_ p0 p = 0 by simp only [at_, w0, List.getElem?_replicate]; split <;> simp]
      simp [ofPool, z]⟩
  rintro ⟨u, q, j⟩ r le ⟨len, so_far, size, sums⟩ e
  simp only at le len so_far size sums
  unfold placed_loop.body at e
  simp only at e
  iterate 2
    split at e
    swap
    · ended e
  obtain ⟨place, hp, e⟩ := bind_returned e
  split at e
  · ended e
  rename_i in_
  obtain ⟨t, ht, e⟩ := bind_returned e
  split at e
  · ended e
  rename_i pool_
  have in_ : place.val < u.val.length := by scalar_tac
  have pool_ : t.pool.val < q.val.length := by scalar_tac
  reads e as (s hs) (k hk) (o ho)
  cases o with
  | none => ended e
  | some n =>
  obtain ⟨old, hold, e⟩ := bind_returned e
  simp only [lift, bind_ok] at e
  cases add : U64.checked_add old n with
  | none => rw [add] at e; ended e
  | some sum =>
  rw [add] at e
  simp only [alloc.vec.Vec.index_mut_slice_index] at e
  obtain ⟨⟨_, back⟩, m1, e⟩ := bind_returned e
  obtain ⟨⟨_, back'⟩, m2, e⟩ := bind_returned e
  obtain ⟨j', hj, e⟩ := bind_returned e
  obtain rfl := (Result.ok_injective e).symm
  obtain rfl := set_val m1
  obtain rfl := set_val m2
  have z := zip_at (index_val hp) (index_val hs)
  have one := take_next z
  have fresh : ∀ x ∈ (places.val.zip sold.val).take j.val, x.1.val ≠ place.val := by
    intro x hx e
    obtain ⟨m, ex⟩ := List.mem_iff_getElem?.mp hx
    have less : m < j.val := by by_contra ge; simp [ge] at ex
    rw [List.getElem?_take, ite_eq_left less, List.getElem?_zip_eq_some] at ex
    obtain ⟨lt, em⟩ := List.getElem?_eq_some_iff.mp ex.1
    obtain ⟨lt', ej⟩ := List.getElem?_eq_some_iff.mp (index_val hp)
    have := (List.Nodup.getElem_inj_iff apart).mp (em.trans ((UScalar.eq_of_val_eq e).trans ej.symm))
    omega
  have none_ := so_far.others place.val fresh
  have f : at_ (u.set place n) = fun i => if i = place.val then n.val else at_ u i := funext (at_set u place n in_)
  refine ⟨(List.getElem?_eq_some_iff.mp z).1, next_val hj, by simpa using len, ⟨?_, ?_⟩, by simpa using size, fun p hp => ?_⟩
  · rw [one, f]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simpa [fresh x hx] using so_far.sells x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨t, k, index_val ht, index_val hk, by simpa using units_of_val ho⟩
  · rw [one, f]
    intro i no
    simp only [Ne.symm (no _ (List.mem_append_right _ (List.mem_singleton_self _))), ↓reduceIte]
    exact so_far.others i fun x hx => no x (List.mem_append_left _ hx)
  · rw [f, ofPool_set (index_val ht) none_, at_set q t.pool sum pool_, ← sums p hp]
    have o : at_ q t.pool.val = old.val := by simp [at_, index_val hold]
    by_cases e : p = t.pool.val
    · subst e; simp [o, plus64 add]
    · simp [e, Ne.symm e]

/-- What is charged on the order of `u` ledger units of a pool of `t` a share, at the quote `q`. -/
def costOf (c : books.broker_cash.Charges) (q t u : ℕ) : ℕ :=
  OneBasket.charge c (u / t * 100000) (q * t * (u / t * 100000))

/-- What of it the order is not worth. -/
def overOf (c : books.broker_cash.Charges) (q t u : ℕ) : ℕ := costOf c q t u - (worthV u q).getD 0

theorem add_val {ty : UScalarTy} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  exact e.2.1

theorem charge_val {u t q x y : U64} {c : books.broker_cash.Charges} (h : books.month.charge u t q c = ok (some (x, y))) :
    x.val = costOf c q.val t.val u.val ∧ y.val = overOf c q.val t.val u.val := by
  have least : books.request.LEAST.val = 100000 := by simp [books.request.LEAST]
  unfold books.month.charge at h
  split at h
  · rename_i z
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
    simp [overOf, costOf, OneBasket.charge, z]
  split at h
  · rename_i z
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
    simp [overOf, costOf, OneBasket.charge, z]
  rename_i nz
  obtain ⟨i, hi, h⟩ := bind_returned h
  have pos : t.val ≠ 0 := fun e => nz (UScalar.eq_of_val_eq e)
  obtain ⟨i', ei, vi⟩ := UScalar.div_spec u (y := t) pos
  obtain rfl := Result.ok_injective (hi.symm.trans ei)
  simp only [lift, bind_ok] at h
  cases hs : U64.checked_mul i books.request.LEAST with
  | none => rw [hs] at h; simp at h
  | some shares =>
  rw [hs] at h
  obtain ⟨i3, h3, h⟩ := bind_returned h
  have v3 : i3.val = q.val * t.val := by
    have := UScalar.mul_equiv (UScalar.cast .U128 q) (UScalar.cast .U128 t)
    rw [show UScalar.mul (UScalar.cast .U128 q) (UScalar.cast .U128 t) = ok i3 from h3] at this
    simpa using this.2.1
  cases hv : U128.checked_mul i3 (UScalar.cast .U128 shares) with
  | none => rw [hv] at h; simp at h
  | some value =>
  rw [hv] at h
  have vv : value.val = q.val * t.val * shares.val := by
    have spec := U128.checked_mul_bv_spec i3 (UScalar.cast .U128 shares)
    rw [hv] at spec
    simpa [v3] using spec.2.1
  obtain ⟨o2, h2, h⟩ := bind_returned h
  rcases o2 with _ | ⟨g, m, s⟩
  · simp at h
  obtain ⟨o2, e2, paid⟩ := spec_ok_val (OneBasket.order_spec ⟨shares, value⟩ c)
  have paid := (paid g m s (Result.ok_injective (e2.symm.trans h2))).2
  obtain ⟨o4, h4, h⟩ := bind_returned h
  obtain ⟨o4', e4, worth_⟩ := spec_ok_val (worth_spec u q)
  obtain rfl := Result.ok_injective (h4.symm.trans e4)
  cases ha : U64.checked_add m s with
  | none => rw [ha] at h; simp at h
  | some ch =>
  rw [ha] at h
  rcases o4 with _ | w
  · simp at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
  have vx : ch.val = costOf c q.val t.val u.val := by
    rw [plus64 ha, paid, vv, times64 hs, least, vi]; rfl
  refine ⟨vx, ?_⟩
  rw [overOf, ← vx, ← worth_]
  simp [clipped]

theorem charged_val {pools ticks each : alloc.vec.Vec U64} {q all over : U64} {c : books.broker_cash.Charges}
    (h : charged pools ticks q c = ok (some (each, all, over))) (len : pools.val.length = ticks.val.length) :
    (∀ p < ticks.val.length, at_ each p = costOf c q.val (at_ ticks p) (at_ pools p)) ∧
      all.val = ∑ p ∈ Finset.range ticks.val.length, costOf c q.val (at_ ticks p) (at_ pools p) ∧
      over.val = ∑ p ∈ Finset.range ticks.val.length, overOf c q.val (at_ ticks p) (at_ pools p) := by
  refine (counted (·.2.2.2) (fun x => (x.1, x.2.1, x.2.2.1)) id ticks.val.length (fun n x => x.1.val.length = n ∧
      (∀ p < n, at_ x.1 p = costOf c q.val (at_ ticks p) (at_ pools p)) ∧
      x.2.1.val = ∑ p ∈ Finset.range n, costOf c q.val (at_ ticks p) (at_ pools p) ∧
      x.2.2.val = ∑ p ∈ Finset.range n, overOf c q.val (at_ ticks p) (at_ pools p)) ?_ rfl (by simp) h
    (each, all, over) rfl).2
  rintro ⟨each, all, over, p⟩ r le ⟨size, cost, sum, left⟩ e
  simp only at le size cost sum left
  unfold charged_loop.body at e
  simp only at e
  iterate 2
    split at e
    swap
    · ended e
  reads e as (u hu) (t ht) (o ho)
  rcases o with _ | ⟨x, y⟩
  · ended e
  change (do let o1 ← lift (U64.checked_add all x); let o2 ← lift (U64.checked_add over y); _) = ok r at e
  simp only [lift, bind_ok] at e
  cases ha : U64.checked_add all x with
  | none => simp only [ha] at e; ended e
  | some all' =>
  cases hb : U64.checked_add over y with
  | none => simp only [ha, hb] at e; ended e
  | some over' =>
  simp only [ha, hb] at e
  reads e as (each' hp) (p' hi)
  obtain rfl := (Result.ok_injective e).symm
  have one := charge_val ho
  rw [show u.val = at_ pools p by simp [at_, index_val hu], show t.val = at_ ticks p by simp [at_, index_val ht]] at one
  refine ⟨(List.getElem?_eq_some_iff.mp (index_val ht)).1, next_val hi, by simp [push_val hp, size], fun j hj => ?_, ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
    · rw [← cost j lt]; simp [at_, push_val hp, List.getElem?_append_left (size ▸ lt)]
    · rw [← one.1]; simp [at_, push_val hp, ← size]
  · simp only [Finset.sum_range_succ, plus64 ha, sum, one.1]
  · simp only [Finset.sum_range_succ, plus64 hb, left, one.2]

/-- The pool of the lot at a place. -/
def poolAt (l : List (books.lots.Ticket books.lots.Scheduling)) (i : ℕ) : ℕ := (l[i]?.map (·.pool.val)).getD 0

/-- **A sleeve's sales as the ledger is told them**: every lot that sells, in the order of their places, with its
units `u`, the charge on its pool's whole order and that order's units; and the charges of all the orders. -/
structure Told (l : List (books.lots.Ticket books.lots.Scheduling)) (ticks : alloc.vec.Vec U64) (q : ℕ)
    (c : books.broker_cash.Charges) (places : List Usize) (sold : List U64) (s : Sales) : Prop where
  sales : ∃ u, Units l ticks.val (places.zip sold) u ∧
    s.picks.val.map (fun x => (x.place.val, x.units.val, x.charge.val, x.order.val)) =
      (List.range l.length).filterMap (fun i => if 0 < u i then
        some (i, u i, costOf c q (at_ ticks (poolAt l i)) (ofPool l u (poolAt l i)), ofPool l u (poolAt l i)) else none) ∧
    s.charges.val = ∑ p ∈ Finset.range ticks.val.length, costOf c q (at_ ticks p) (ofPool l u p) ∧
    s.over.val = ∑ p ∈ Finset.range ticks.val.length, overOf c q (at_ ticks p) (ofPool l u p)
  pools : s.pools.val.map (·.val) = s.picks.val.map fun x => poolAt l x.place.val

theorem picks_val {index : books.lots.Index} {parts pools charges : alloc.vec.Vec U64} {v : alloc.vec.Vec books.lots.Pick}
    {pool : alloc.vec.Vec Usize} (h : picks index parts pools charges = ok (some (v, pool)))
    (len : parts.val.length = index.lots.val.length) :
    v.val.map (fun x => (x.place.val, x.units.val, x.charge.val, x.order.val)) =
      (List.range index.lots.val.length).filterMap (fun i => if 0 < at_ parts i then
        some (i, at_ parts i, at_ charges (poolAt index.lots.val i), at_ pools (poolAt index.lots.val i)) else none) ∧
    pool.val.map (·.val) = v.val.map fun x => poolAt index.lots.val x.place.val := by
  refine counted (·.2.2) (fun x => (x.1, x.2.1)) id index.lots.val.length (fun n x =>
      x.1.val.map (fun x => (x.place.val, x.units.val, x.charge.val, x.order.val)) =
      (List.range n).filterMap (fun i => if 0 < at_ parts i then
        some (i, at_ parts i, at_ charges (poolAt index.lots.val i), at_ pools (poolAt index.lots.val i)) else none) ∧
      x.2.val.map (·.val) = x.1.val.map fun x => poolAt index.lots.val x.place.val) ?_ rfl (by simp) h (v, pool) rfl
  rintro ⟨all, of_, i⟩ r le ⟨so_far, same⟩ e
  simp only at le so_far same
  unfold picks_loop.body at e
  simp only at e
  iterate 2
    split at e
    swap
    · ended e
  have lt : i.val < index.lots.val.length := by scalar_tac
  obtain ⟨n, hn, e⟩ := bind_returned e
  have vn : at_ parts i = n.val := by simp [at_, index_val hn]
  split at e
  · rename_i pos
    have pos : 0 < n.val := by scalar_tac
    obtain ⟨t, ht, e⟩ := bind_returned e
    split at e
    · ended e
    split at e
    · ended e
    reads e as (x hx) (y hy) (all' h1) (of' h2) (i' hi)
    obtain rfl := (Result.ok_injective e).symm
    have vp : poolAt index.lots.val i.val = t.pool.val := by simp [poolAt, index_val ht]
    refine ⟨lt, next_val hi, ?_, ?_⟩
    · have vx : at_ charges t.pool.val = x.val := by simp [at_, index_val hx]
      have vy : at_ pools t.pool.val = y.val := by simp [at_, index_val hy]
      simp [push_val h1, List.range_succ, List.filterMap_append, so_far, vn, pos, vp, vx, vy]
    · simp [push_val h1, push_val h2, same, vp]
  · rename_i none_
    have none_ : n.val = 0 := by scalar_tac
    obtain ⟨i', hi, e⟩ := bind_returned e
    obtain rfl := (Result.ok_injective e).symm
    exact ⟨lt, next_val hi, by simp [List.range_succ, List.filterMap_append, so_far, vn, none_], same⟩

theorem sales_told {index : books.lots.Index} {ticks : alloc.vec.Vec U64} {q : U64} {c : books.broker_cash.Charges}
    {places : alloc.vec.Vec Usize} {sold : alloc.vec.Vec U64} {s : Sales} (apart : places.val.Nodup)
    (h : books.month.sales index ticks q c places sold = ok (some s)) :
    Told index.lots.val ticks q.val c places.val sold.val s := by
  obtain ⟨o, h1, h⟩ := bind_returned h
  rcases o with _ | ⟨parts, pools⟩
  · simp at h
  obtain ⟨o, h2, h⟩ := bind_returned h
  rcases o with _ | ⟨each, all, over⟩
  · simp at h
  obtain ⟨o, h3, h⟩ := bind_returned h
  rcases o with _ | ⟨v, of_⟩
  · simp at h
  obtain rfl := Option.some.inj (Result.ok_injective h)
  obtain ⟨len, units, size, sums⟩ := placed_val apart h1
  obtain ⟨cost, hall, hover⟩ := charged_val h2 size
  obtain ⟨list, same⟩ := picks_val h3 len
  refine ⟨⟨at_ parts, units, list.trans (List.filterMap_congr fun i hi => ?_), hall.trans ?_, hover.trans ?_⟩, same⟩
  · by_cases pos : 0 < at_ parts i
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ places.val.zip sold.val, x.1.val = i := by
        by_contra no
        exact absurd (units.others i fun x hx e => no ⟨x, hx, e⟩) (by omega)
      obtain ⟨t, k, ht, hk, -⟩ := units.sells x hx
      have p : poolAt index.lots.val x.1.val < ticks.val.length := by
        simpa [poolAt, ht] using (List.getElem?_eq_some_iff.mp hk).1
      simp only [cost _ p, sums _ p]
    · simp only [pos, ↓reduceIte]
  · exact Finset.sum_congr rfl fun p hp => by rw [sums p (Finset.mem_range.mp hp)]
  · exact Finset.sum_congr rfl fun p hp => by rw [sums p (Finset.mem_range.mp hp)]

/-! ## 4. The accounts' trades and withdrawals, and the purchases -/

/-- What the row of account `a` says of fund `k`; nothing where there is no row. -/
def rowOf (plan : List (Array I64 2#usize)) (a k : ℕ) : ℤ := (plan[a]?.map (·.val[k]!.val)).getD 0

/-- Fund `k` of an account, of the two in cents. -/
def fundOf (k : ℕ) (stock bond : U64) : ℕ := if k = 0 then stock.val else bond.val

theorem signed_val {c : I128} {v : I64} (h : books.ledger.signed c = ok (.Ok v)) : v.val = c.val := by
  obtain ⟨r, e, got⟩ := spec_ok_val (AccountReturn.signed_spec c)
  obtain rfl := Result.ok_injective (h.symm.trans e)
  unfold AccountReturn.signedV at got
  split at got
  · exact got
  · exact got.elim

theorem sub_val {x y z : I128} (h : x - y = ok z) : z.val = x.val - y.val := by
  have e := IScalar.sub_equiv x y
  rw [h] at e
  exact e.2.1

theorem moves_val {u q after : U64} {v : I64} (h : moves u q after = ok (some v)) :
    ∃ w, worthV u.val q.val = some w ∧ v.val = after.val - w := by
  obtain ⟨o, h1, h⟩ := bind_returned h
  obtain ⟨o', e, hw⟩ := spec_ok_val (worth_spec u q)
  obtain rfl := Result.ok_injective (h1.symm.trans e)
  cases o with
  | none => simp at h
  | some w =>
  simp only [lift, bind_ok] at h
  reads h as (d hd) (r hr)
  cases r with
  | Err f => simp at h
  | Ok c =>
  obtain rfl := Option.some.inj (Result.ok_injective h)
  exact ⟨w.val, hw.symm, by rw [signed_val hr, sub_val hd, Year.i128_of_u64, Year.i128_of_u64]⟩

theorem push_get {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : v.push x = ok w) (j : ℕ) :
    w.val[j]? = if j = v.val.length then some x else v.val[j]? := by
  rw [push_val h, List.getElem?_append]
  split_ifs with a b b
  · omega
  · rfl
  · simp [b]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- What account `x` trades of each fund to come to `s`, less what its worth is now. -/
def Moved (quote : Array U64 2#usize) (x : Account) (s : books.choice.Sheltered) (row : ℕ → ℤ) : Prop :=
  ∀ k < 2, ∃ w, worthV x.units.val[k]!.val quote.val[k]!.val = some w ∧ row k = fundOf k s.stock s.bond - w

theorem trades_val {held : alloc.vec.Vec Account} {quote : Array U64 2#usize}
    {after : alloc.vec.Vec books.choice.Sheltered} {plan : alloc.vec.Vec (Array I64 2#usize)}
    (h : trades held quote after = ok (some plan)) :
    ∀ a x s, held.val[a]? = some x → after.val[a]? = some s → Moved quote x s (rowOf plan.val a) := by
  have all := counted (·.2) (·.1) id (held.val.zip after.val).length (fun n plan => plan.val.length = n ∧
      ∀ a x s, a < n → held.val[a]? = some x → after.val[a]? = some s → Moved quote x s (rowOf plan.val a))
    ?_ rfl (by simp) h plan rfl
  · exact fun a x s hx hs => all.2 a x s (List.getElem?_eq_some_iff.mp (zip_at hx hs)).1 hx hs
  rintro ⟨plan, i⟩ r le ⟨size, so_far⟩ e
  simp only at le size so_far
  unfold trades_loop.body at e
  simp only [STOCK, BOND] at e
  iterate 2
    split at e
    swap
    · ended e
  reads e as (x hx) (u0 a0) (q0 b0) (s hs) (m0 h0) (u1 a1) (q1 b1) (m1 h1)
  cases m0 with
  | none => ended e
  | some m0 =>
  cases m1 with
  | none => ended e
  | some m1 =>
  reads e as (plan' hp) (i' hi)
  obtain rfl := (Result.ok_injective e).symm
  refine ⟨(List.getElem?_eq_some_iff.mp (zip_at (index_val hx) (index_val hs))).1, next_val hi,
    by simp [push_val hp, size], fun a x' s' lt hx' hs' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with (lt : a < i.val) | rfl
  · have same : rowOf plan'.val a = rowOf plan.val a := by
      funext k; rw [rowOf, push_get hp, ite_eq_right (by omega)]; rfl
    exact same ▸ so_far a x' s' lt hx' hs'
  · obtain rfl := Option.some.inj ((index_val hx).symm.trans hx')
    obtain rfl := Option.some.inj ((index_val hs).symm.trans hs')
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · obtain ⟨w, hw, v⟩ := moves_val h0
      exact ⟨w, by rw [← array_val a0, ← array_val b0] at hw; exact hw,
        by simp [rowOf, push_get hp, size, Array.make, v, fundOf]⟩
    · obtain ⟨w, hw, v⟩ := moves_val h1
      exact ⟨w, by rw [← array_val a1, ← array_val b1] at hw; exact hw,
        by simp [rowOf, push_get hp, size, Array.make, v, fundOf]⟩

/-- What the turns taken say account `a` sells of fund `k`. -/
def given (l : List (Usize × books.choice.Turn)) (a k : ℕ) : ℤ :=
  (l.map fun x => if x.1.val = a then (fundOf k x.2.stock x.2.bond : ℤ) else 0).sum

/-- What the turns taken say is withdrawn, in their order: each account's whole gross, where it gives any. -/
def drawn (l : List (Usize × books.choice.Turn)) : List (ℕ × ℕ) :=
  (l.map fun x => (x.1.val, x.2.cash.val + x.2.bond.val + x.2.stock.val)).filter fun x => 0 < x.2

theorem give_val {plan plan' : alloc.vec.Vec (Array I64 2#usize)} {gross gross' : alloc.vec.Vec (Usize × U64)}
    {places : alloc.vec.Vec Usize} {turns : alloc.vec.Vec books.choice.Turn}
    (h : give plan gross places turns = ok (some (), plan', gross')) :
    (∀ a, ∀ k < 2, rowOf plan'.val a k = rowOf plan.val a k - given (places.val.zip turns.val) a k) ∧
      gross'.val.map (fun x => (x.1.val, x.2.val)) =
        gross.val.map (fun x => (x.1.val, x.2.val)) ++ drawn (places.val.zip turns.val) := by
  have all := counted (·.2.2) (fun x => (x.1, x.2.1)) (fun r => r.1.map fun _ => r.2) (places.val.zip turns.val).length
    (fun n y => (∀ a, ∀ k < 2, rowOf y.1.val a k = rowOf plan.val a k - given ((places.val.zip turns.val).take n) a k) ∧
      y.2.val.map (fun x => (x.1.val, x.2.val)) =
        gross.val.map (fun x => (x.1.val, x.2.val)) ++ drawn ((places.val.zip turns.val).take n))
    ?_ rfl (by simp [given, drawn]) h (plan', gross') rfl
  · rwa [List.take_length] at all
  rintro ⟨p, g, i⟩ r le ⟨rows, draws⟩ e
  simp only at le rows draws
  unfold give_loop.body at e
  simp only at e
  iterate 2
    split at e
    swap
    · ended e
  reads e as (place hp) (turn ht)
  split at e
  · ended e
  rename_i in_
  have in_ : place.val < p.val.length := by scalar_tac
  reads e as (old hold) (o ho)
  cases o with
  | none => ended e
  | some row =>
  simp only [lift, bind_ok] at e
  reads e as (s1 h1) (s2 h2) (o hn)
  cases o with
  | none => ended e
  | some all =>
  have total : all.val = turn.cash.val + turn.bond.val + turn.stock.val := by
    obtain ⟨o', en, v⟩ := spec_ok_val (BrokerCash.Native.narrow_spec s2)
    rw [v all (Result.ok_injective (en.symm.trans hn)), add_val h2, add_val h1]
    simp
  simp only [alloc.vec.Vec.index_mut_slice_index] at e
  obtain ⟨⟨_, back⟩, m1, e⟩ := bind_returned e
  obtain rfl := set_val m1
  obtain ⟨⟨p', g'⟩, hg, e⟩ := bind_returned e
  obtain ⟨i', hi, e⟩ := bind_returned e
  obtain rfl := (Result.ok_injective e).symm
  have z := zip_at (index_val hp) (index_val ht)
  have one := take_next z
  have both : p' = p.set place row ∧ g'.val.map (fun x => (x.1.val, x.2.val)) =
      g.val.map (fun x => (x.1.val, x.2.val)) ++ drawn [(place, turn)] := by
    split at hg
    · rename_i pos
      have pos : 0 < all.val := by scalar_tac
      obtain ⟨g'', h3, hg⟩ := bind_returned hg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
      exact ⟨rfl, by simp [push_val h3, drawn, ← total, pos]⟩
    · rename_i none_
      have none_ : all.val = 0 := by scalar_tac
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
      exact ⟨rfl, by simp [drawn, ← total, none_]⟩
  refine ⟨(List.getElem?_eq_some_iff.mp z).1, next_val hi, fun a k hk => ?_, ?_⟩
  · have new : ∀ k < 2, row.val[k]!.val = old.val[k]!.val - (fundOf k turn.stock turn.bond : ℤ) := by
      unfold sells at ho
      simp only [STOCK, BOND, lift, bind_ok] at ho
      reads ho as (r0 a0) (d0 b0) (c0 s0) (r1 a1) (d1 b1) (c1 s1)
      cases c0 with
      | Err f => simp at ho
      | Ok v0 =>
      cases c1 with
      | Err f => simp at ho
      | Ok v1 =>
      obtain rfl := Option.some.inj (Result.ok_injective ho)
      intro k hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · have r0_ := congrArg IScalar.val (array_val a0)
        change old.val[0]!.val = _ at r0_
        rw [r0_]; simp [Array.make, signed_val s0, sub_val b0, Year.i128_of_u64, fundOf]
      · have r1_ := congrArg IScalar.val (array_val a1)
        change old.val[1]!.val = _ at r1_
        rw [r1_]; simp [Array.make, signed_val s1, sub_val b1, Year.i128_of_u64, fundOf]
    have was := rows a k hk
    rw [both.1, one]
    simp only [given, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_singleton] at was ⊢
    by_cases same : place.val = a
    · subst same
      rw [ite_eq_left rfl, ← sub_sub, ← was]
      have in' : place.val < p.val.length := in_
      simp only [rowOf, index_val hold, alloc.vec.Vec.set_val_eq, List.getElem?_set_self in', Option.map_some,
        Option.getD_some, new k hk]
    · rw [ite_eq_right same, add_zero, ← was]
      simp [rowOf, List.getElem?_set_ne same]
  · rw [one, both.2, draws, List.append_assoc]
    simp [drawn]

/-- What is charged on a purchase of any shares. -/
def paidOn (b : Option books.broker_cash.Bought) : ℕ :=
  match b with
  | none => 0
  | some b => if b.shares.val = 0 then 0 else b.row.commission.val + b.spread.val

theorem purchase_val {b : Option books.broker_cash.Bought} {t u c : U64} (h : purchase b t = ok (some (u, c))) :
    u.val = OneBasket.sharesOf b * (t.val * 10000) ∧ c.val = paidOn b := by
  unfold purchase at h
  cases b with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
    simp [OneBasket.sharesOf, paidOn]
  | some b =>
  simp only [lift, bind_ok] at h
  split at h
  · rename_i z
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
    simp [OneBasket.sharesOf, paidOn, z]
  rename_i nz
  have nz : b.shares.val ≠ 0 := fun e => nz (UScalar.eq_of_val_eq e)
  cases h1 : U64.checked_mul t TICK with
  | none => simp [h1] at h
  | some share =>
  cases h2 : U64.checked_mul b.shares share with
  | none => simp [h1, h2] at h
  | some units =>
  cases h3 : U64.checked_add b.row.commission b.spread with
  | none => simp [h1, h2, h3] at h
  | some charge =>
  simp only [h1, h2, h3] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
  exact ⟨by rw [times64 h2, times64 h1]; simp [OneBasket.sharesOf, TICK], by simp [paidOn, nz, plus64 h3]⟩

/-- **The rule's decision `d` as the ledger is told it**, in the household's whole books: each account trades what
brings it to where the decision leaves it, less what its turns take, and withdraws those turns' gross; each sleeve's
sales are the decision's; and the purchases join each fund's pool of purchases. `fees` is all that is charged. -/
structure Ordered (run : books.ledger.Ledger books.Books) (rule : books.request.Rule) (c : books.broker_cash.Charges)
    (r : books.decide.Request) (d : books.decide.Decision) (o : books.ledger.Order)
    (out : alloc.vec.Vec (Usize × U64)) (pools : Array (alloc.vec.Vec Usize) 2#usize) (fees : U64) : Prop where
  plan : ∀ a x s, run.state.cash.accounts.val[a]? = some x → d.shelter.after.val[a]? = some s →
    Moved run.quote x s (fun k => rowOf o.plan.val a k + given (rule.settings.cash_first.val.zip d.opening.first.val) a k +
      given (rule.settings.cash_last.val.zip d.purchases.last.val) a k)
  withdrawals : out.val.map (fun x => (x.1.val, x.2.val)) = drawn (rule.settings.cash_first.val.zip d.opening.first.val) ++
    drawn (rule.settings.cash_last.val.zip d.purchases.last.val)
  sales : ∃ stock bond : Sales,
    Told (sleeveOf run.held 0).index.lots.val rule.ticks run.quote.val[0]!.val c (r.stocks.val.map (·.rank.reference))
      d.cash.sold_stocks.val stock ∧
    Told (sleeveOf run.held 1).index.lots.val rule.ticks run.quote.val[1]!.val c (r.bonds.val.map (·.rank.reference))
      d.cash.sold_bonds.val bond ∧
    o.sales.val = [stock.picks, bond.picks] ∧ pools.val = [stock.pools, bond.pools] ∧
    o.fee.val = stock.over.val + bond.over.val ∧
    fees.val = stock.charges.val + bond.charges.val + o.charges.val[0]!.val + o.charges.val[1]!.val
  buys : (o.buys.val[0]!.val = OneBasket.sharesOf d.purchases.bills.stock *
      (at_ rule.ticks (sleeveOf run.held 0).index.purchase_pool.val * 10000) ∧
      o.charges.val[0]!.val = paidOn d.purchases.bills.stock) ∧
    o.buys.val[1]!.val = OneBasket.sharesOf d.purchases.bills.bonds *
      (at_ rule.ticks (sleeveOf run.held 1).index.purchase_pool.val * 10000) ∧
      o.charges.val[1]!.val = paidOn d.purchases.bills.bonds

theorem sleeve_at {held : books.lots.Held books.Books} {k : Fin 2} {i : Usize} {s : books.lots.Sleeve books.Books}
    (h : Array.index_usize held.pair i = ok s) (e : i.val = k.val) : s = sleeveOf held k := by
  obtain ⟨y, e', hy⟩ := spec_ok_val (Array.index_usize_spec held.pair i (by have := k.isLt; simp; omega))
  rw [Result.ok_injective (h.symm.trans e'), hy]
  simp [sleeveOf, e]

theorem order_told {run : books.ledger.Ledger books.Books} {rule : books.request.Rule} {c : books.broker_cash.Charges}
    {r : books.decide.Request} {places : Array (alloc.vec.Vec Usize) 2#usize} {d : books.decide.Decision}
    {o : books.ledger.Order} {out : alloc.vec.Vec (Usize × U64)} {pools : Array (alloc.vec.Vec Usize) 2#usize} {fees : U64}
    (p0 : places.val[0]!.val = r.stocks.val.map (·.rank.reference))
    (p1 : places.val[1]!.val = r.bonds.val.map (·.rank.reference))
    (n0 : (r.stocks.val.map (·.rank.reference)).Nodup) (n1 : (r.bonds.val.map (·.rank.reference)).Nodup)
    (h : order_of run rule c places d = ok (some (o, out, pools, fees))) : Ordered run rule c r d o out pools fees := by
  unfold order_of at h
  simp only [STOCK, BOND] at h
  reads h as (s0 a0) (s1 a1) (q0 b0) (v0 c0) (x0 d0)
  obtain rfl := sleeve_at (k := 0) a0 rfl
  obtain rfl := sleeve_at (k := 1) a1 rfl
  have b0 := array_val b0; have c0 := array_val c0
  cases x0 with
  | none => simp at h
  | some x0 =>
  reads h as (q1 b1) (v1 c1) (x1 d1)
  have b1 := array_val b1; have c1 := array_val c1
  change run.quote.val[0]! = _ at b0; change run.quote.val[1]! = _ at b1
  change places.val[0]! = _ at c0; change places.val[1]! = _ at c1
  cases x1 with
  | none => simp at h
  | some x1 =>
  dsimp only at h
  iterate 2
    split at h
    · simp at h
  reads h as (t0 e0) (y0 f0)
  rcases y0 with _ | ⟨u0, w0⟩
  · simp at h
  reads h as (t1 e1) (y1 f1)
  rcases y1 with _ | ⟨u1, w1⟩
  · simp at h
  reads h as (y2 g2)
  rcases y2 with _ | plan
  · simp at h
  obtain ⟨⟨z, plan1, gross⟩, g3, h⟩ := bind_returned h
  rcases z with _ | ⟨⟨⟩⟩
  · simp at h
  simp only [core.option.Option.is_none] at h
  obtain ⟨⟨z, plan2, gross1⟩, g4, h⟩ := bind_returned h
  rcases z with _ | ⟨⟨⟩⟩
  · simp at h
  simp only [lift, bind_ok] at h
  reads h as (i8 j8) (i10 j10) (all j11) (y3 k3)
  rcases y3 with _ | fees'
  · simp at h
  cases k4 : U64.checked_add x0.over x1.over with
  | none => simp [k4] at h
  | some fee =>
  simp only [k4] at h
  simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨y3, k3', v3⟩ := spec_ok_val (BrokerCash.Native.narrow_spec all)
  have v3 := v3 _ (Result.ok_injective (k3'.symm.trans k3))
  have r1 := give_val g3
  have r2 := give_val g4
  refine ⟨fun a x s hx hs k hk => ?_, ?_, ⟨x0, x1, ?_, ?_, rfl, rfl, plus64 k4, ?_⟩, ?_, ?_⟩
  · obtain ⟨w, hw, e⟩ := trades_val g2 a x s hx hs k hk
    exact ⟨w, hw, by rw [← e]; simp only [r2.1 a k hk, r1.1 a k hk]; ring⟩
  · rw [r2.2, r1.2]; simp
  · rw [b0, ← p0, c0]; exact sales_told (by rwa [← c0, p0]) d0
  · rw [b1, ← p1, c1]; exact sales_told (by rwa [← c1, p1]) d1
  · rw [v3, add_val j11, add_val j10, add_val j8]; simp [Array.make]
  · rw [show at_ rule.ticks (sleeveOf run.held 0).index.purchase_pool.val = t0.val by simp [at_, index_val e0]]
    exact purchase_val f0
  · rw [show at_ rule.ticks (sleeveOf run.held 1).index.purchase_pool.val = t1.val by simp [at_, index_val e1]]
    exact purchase_val f1

/-! ## 5. The check of what the books recorded, and the month -/

/-- No loss the books recorded on day `today` on a pool of `pools` is barred beside what was `bought`. -/
def NoneBarred (losses : alloc.vec.Vec (Option U64)) (g : Gate) (bought : List books.basket.Bought)
    (pools : List Usize) : Prop :=
  ∀ p ∈ pools, losses.val[p.val]? = some (some g.today) →
    Cleared g.near.val bought g.related.val g.today.val g.window.val ⟨p, p, g.today⟩ True

theorem check_val {run : books.ledger.Ledger books.Books} {g : Gate} {bought : alloc.vec.Vec books.basket.Bought}
    {i : Usize} {k : Fin 2} {pools : alloc.vec.Vec Usize} {picks : alloc.vec.Vec books.lots.Pick}
    (e : i.val = k.val) (len : pools.val.length = picks.val.length)
    (h : check run g bought i pools picks = ok (.Ok ())) :
    NoneBarred (sleeveOf run.held k).losses g bought.val pools.val := by
  obtain ⟨s, hs, h⟩ := bind_returned h
  obtain rfl := sleeve_at hs e
  obtain ⟨n, hn, h⟩ := bind_returned h
  have all : pools.val.length ≤ n.val := by
    by_contra lt
    simp only at h
    split at h
    · split at h
      · reads h as (a b) (c d); simp at h
      · scalar_tac
    · scalar_tac
  refine returns (fun j => pools.val.length - j.val)
    (fun j => NoneBarred (sleeveOf run.held k).losses g bought.val (pools.val.take j.val))
    (fun n => pools.val.length ≤ n.val → NoneBarred (sleeveOf run.held k).losses g bought.val pools.val) ?_
    (by simp [NoneBarred]) hn all
  intro j r so_far e
  unfold barred_loss_loop.body at e
  simp only at e
  split at e
  swap
  · obtain rfl := (Result.ok_injective e).symm
    intro ge
    rwa [List.take_of_length_le ge] at so_far
  reads e as (p hp) (b hb)
  have less := (List.getElem?_eq_some_iff.mp (index_val hp)).1
  have go : ∀ j', j + 1#usize = ok j' → ((sleeveOf run.held k).losses.val[p.val]? = some (some g.today) →
      Cleared g.near.val bought.val g.related.val g.today.val g.window.val ⟨p, p, g.today⟩ True) →
      NoneBarred (sleeveOf run.held k).losses g bought.val (pools.val.take j'.val) ∧
        pools.val.length - j'.val < pools.val.length - j.val := by
    intro j' hj ok_
    have hj := next_val hj
    refine ⟨?_, by omega⟩
    rw [hj, List.take_add_one, index_val hp]
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact so_far q hq
    · obtain rfl : q = p := by simpa using hq
      exact ok_
  split at e
  · reads e as (b' hb')
    split at e
    · obtain rfl := (Result.ok_injective e).symm
      intro ge; omega
    · rename_i no
      reads e as (j' hj)
      obtain rfl := (Result.ok_injective e).symm
      obtain ⟨b'', eb, barred⟩ := spec_ok_val (bars_spec ⟨p, p, g.today⟩ true g.near.deref bought.deref g.related.deref
        g.today g.window)
      obtain rfl := Result.ok_injective (hb'.symm.trans eb)
      have clear := not_not.mp fun n => no (barred.mpr n)
      simp only [OneBasket.deref_val, eq_self] at clear
      exact go j' hj fun _ => clear
  · rename_i no
    reads e as (j' hj)
    obtain rfl := (Result.ok_injective e).symm
    refine go j' hj fun hl => absurd ?_ no
    have lt := (List.getElem?_eq_some_iff.mp hl).1
    unfold lost at hb
    simp only at hb
    split at hb
    · scalar_tac
    obtain ⟨o, ho, hb⟩ := bind_returned hb
    obtain rfl := Option.some.inj ((index_val ho).symm.trans hl)
    simpa using (Result.ok_injective hb).symm

theorem lots_apart {bs : ℕ → RustSpecBooks 2 W} {ticks : List U64} {quote today : U64} {l : List Ticket}
    {xs : List books.choice.Offer} (h : AreLots bs ticks quote today l xs ∨ xs = []) :
    (xs.map (·.rank.reference)).Nodup := by
  rcases h with ⟨-, ys, perm, -, reads_⟩ | rfl
  · refine (perm.map _).nodup_iff.mp (List.nodup_iff_getElem?_ne_getElem?.mpr fun i j lt hj e => ?_)
    rw [List.length_map] at hj
    obtain ⟨_, _, _, _, a⟩ := reads_ i _ (List.getElem?_eq_getElem (lt.trans hj))
    obtain ⟨_, _, _, _, b⟩ := reads_ j _ (List.getElem?_eq_getElem hj)
    simp only [List.getElem?_map, List.getElem?_eq_getElem (lt.trans hj), List.getElem?_eq_getElem hj, Option.map_some,
      Option.some.injEq] at e
    have := a.reference.symm.trans ((congrArg UScalar.val e).trans b.reference)
    omega
  · simp

/-- **The decision `d` is the rule's one right basket** for the request `r`, with the lots held back that could be sold
at a barred loss: each sale bears only its share of its order's charges, or, where that basket has a barred loss, the
whole minimum. -/
def Answers (r : books.decide.Request) (g : Gate) (d : books.decide.Decision) : Prop :=
  ∃ alone o, OneBasket.Offered r g alone o ∧ OneBasket.Only o (OneBasket.basketOf o d) ∧
    OneBasket.Accepted o g alone (OneBasket.basketOf o d) ∧
    (alone = true → ∃ first o, OneBasket.Offered r g false o ∧ OneBasket.Only o (OneBasket.basketOf o first) ∧
      ¬ OneBasket.Accepted o g false (OneBasket.basketOf o first))

/-- **What the ledger is told of the rule's answer** to the household's request `r`: that basket, or no order where no
basket is right because the charges cannot be paid. -/
def Heard (run : books.ledger.Ledger books.Books) (rule : books.request.Rule) (r : books.decide.Request) (g : Gate)
    (a : Asked) : Prop :=
  match a.order with
  | none => a.withdrawals.val = [] ∧ ∃ alone o, OneBasket.Offered r g alone o ∧ OneBasket.Fit o ∧ ∀ y, ¬ OneBasket.Right o y
  | some order => ∃ d, Answers r g d ∧ Ordered run rule r.settings.charges r d order a.withdrawals a.pools a.fees ∧
      a.short = d.purchases.short ∧ a.bought.val = OneBasket.buying g
        (r.stock_fund.isSome = true ∧ 0 < OneBasket.sharesOf d.purchases.bills.stock)
        (r.bond_fund.isSome = true ∧ 0 < OneBasket.sharesOf d.purchases.bills.bonds)

theorem asked_heard {run : books.ledger.Ledger books.Books} {bs : Fin 2 → ℕ → RustSpecBooks 2 W}
    (stand : Inheriting.Stand run.held bs) {terms : books.ledger.Terms}
    (listed : terms.taxable.val < run.state.cash.accounts.val.length) {rule : books.request.Rule} {month : Usize}
    (at_ : books.ledger.month_at run.state.who = ok month) {target : U32} {needed : U64} {a : Asked}
    (h : ask inheritBook run terms rule target needed = ok (.Ok a)) :
    ∃ today r, today.val = (dayOf terms.calendar month).days ∧ Own run bs terms rule month today target needed r ∧
      Reads run rule today r a.gate ∧ Heard run rule r a.gate a := by
  obtain ⟨t, h1, h⟩ := bind_returned h
  obtain ⟨t', e1, first⟩ := spec_ok_val (today_spec run terms at_)
  obtain rfl := Result.ok_injective (h1.symm.trans e1)
  rcases t with today | f
  swap
  · simp at h
  obtain ⟨q, h2, h⟩ := bind_returned h
  obtain ⟨q', e2, own⟩ := spec_ok_val (request_own run stand terms listed rule at_ today target needed)
  obtain rfl := Result.ok_injective (h2.symm.trans e2)
  rcases q with r | f
  swap
  · simp at h
  have own := own r rfl
  obtain ⟨o, h3, h⟩ := bind_returned h
  rcases o with _ | ⟨g, places⟩
  · simp at h
  obtain ⟨told, p0, p1⟩ := gate_reads h3
  obtain ⟨x, h4, h⟩ := bind_returned h
  obtain ⟨x', e4, one⟩ := spec_ok_val (OneBasket.one_answer r g told.room)
  obtain rfl := Result.ok_injective (h4.symm.trans e4)
  cases x with
  | Unfit => simp at h
  | TooLarge => simp at h
  | Charges =>
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective h)
    exact ⟨today, r, first today rfl, own, told, rfl, one⟩
  | Basket c before =>
  obtain ⟨o, h5, h⟩ := bind_returned h
  rcases o with _ | ⟨order, out, pools, fees⟩
  · simp at h
  reads h as (b0 h6) (b1 h7) (bought h8)
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective h)
  obtain ⟨_, e6, v0⟩ := spec_ok_val (OneBasket.buys_some_spec r.stock_fund c.decision.purchases.bills.stock)
  obtain rfl := Result.ok_injective (h6.symm.trans e6)
  obtain ⟨_, e7, v1⟩ := spec_ok_val (OneBasket.buys_some_spec r.bond_fund c.decision.purchases.bills.bonds)
  obtain rfl := Result.ok_injective (h7.symm.trans e7)
  obtain ⟨_, e8, v⟩ := spec_ok_val (OneBasket.buys_spec' g told.room b0 b1)
  obtain rfl := Result.ok_injective (h8.symm.trans e8)
  have lots : ∀ sells : Decidable (Sells r), (AreLots (bs 0) rule.ticks.val run.quote.val[0]! today
      (Inheriting.sleeves run.held 0).index.lots.val r.stocks.val ∨ r.stocks.val = []) ∧
      (AreLots (bs 1) rule.ticks.val run.quote.val[1]! today
      (Inheriting.sleeves run.held 1).index.lots.val r.bonds.val ∨ r.bonds.val = []) := fun _ => by
    by_cases sells : Sells r
    · exact ⟨Or.inl (own.lots.1 sells).1, Or.inl (own.lots.1 sells).2⟩
    · exact ⟨Or.inr (own.lots.2 sells).1, Or.inr (own.lots.2 sells).2⟩
  have lots := lots (Classical.dec _)
  refine ⟨today, r, first today rfl, own, told, c.decision, ?_,
    order_told p0 p1 (lots_apart lots.1) (lots_apart lots.2) h5, rfl, by simpa only [v0, v1] using v⟩
  cases before with
  | none => obtain ⟨o, h⟩ := one; exact ⟨false, o, h.1, h.2.1, h.2.2, by simp⟩
  | some first => obtain ⟨⟨o', h'⟩, o, h⟩ := one; exact ⟨true, o, h.1, h.2.1, h.2.2, fun _ => ⟨_, o', h'⟩⟩

/-- Beginning a month changes nothing of the ledger but the estimate. -/
theorem begun {A : Type} {AI : books.ledger.Engine A} {run run₁ : books.ledger.Ledger books.Books}
    {terms : books.ledger.Terms} {engine : A} {asked : Array U64 3#usize} {expected : I64}
    {x : core.result.Result U64 Fault}
    (h : books.ledger.begin_month AI run terms engine asked expected = ok (x, run₁)) :
    ∃ e, run₁ = { run with state := { run.state with estimate := e } } := by
  obtain ⟨month, -, h⟩ := bind_returned h
  obtain ⟨⟨r, s⟩, h1, h⟩ := bind_returned h
  have same : ∃ e, s = { run.state with estimate := e } := by
    rw [BeginMonth.begin_month_estimate] at h1
    split at h1
    · obtain ⟨t, -, h1⟩ := bind_returned h1
      cases t with
      | Err f =>
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
        exact ⟨_, rfl⟩
      | Ok t =>
      obtain ⟨u, -, h2⟩ := bind_returned h1
      rcases u with ⟨_, e⟩ | f <;> (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h2); exact ⟨_, rfl⟩)
    · exact ⟨_, (Prod.mk.inj (Result.ok_injective h1)).2.symm⟩
  obtain ⟨e, rfl⟩ := same
  refine ⟨e, ?_⟩
  obtain ⟨c, hc, h⟩ := bind_returned h
  cases r <;> obtain rfl := (Result.ok_injective hc).symm
  · reads h as (i hi) (r1 h1)
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  · obtain ⟨r1, -, h⟩ := bind_returned h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm

/-- **The household's month is its rule's** (`books::month::month`). A month that ran began with
`ledger::begin_month`, which says what the household needs; the rule was asked the household's `Own` request, knowing
what bars a loss (`Reads`); and `ledger::finish_month` was told the rule's answer (`Heard`) with all else that `told`
says. No loss the books then recorded that day on a pool the month sold is barred beside what the month bought. -/
theorem month_ruled {A : Type} (AI : books.ledger.Engine A) {run run' : books.ledger.Ledger books.Books}
    {bs : Fin 2 → ℕ → RustSpecBooks 2 W} (stand : Inheriting.Stand run.held bs) {terms : books.ledger.Terms}
    (listed : terms.taxable.val < run.state.cash.accounts.val.length) {rule : books.request.Rule} {month : Usize}
    (at_ : books.ledger.month_at run.state.who = ok month) {engine : A} {told : books.ledger.Told} {target : U32}
    {expected : I64} {ran : Ran} (h : books.month.month saleBook poolBook intake inheritBook AI run terms rule engine told
      target expected = ok (.Ok ran, run')) :
    ∃ needed run₁ today r a,
      books.ledger.begin_month AI run terms engine told.asked expected = ok (.Ok needed, run₁) ∧
      today.val = (dayOf terms.calendar month).days ∧ Own run₁ bs terms rule month today target needed r ∧
      Reads run₁ rule today r a.gate ∧ Heard run₁ rule r a.gate a ∧
      books.ledger.finish_month saleBook poolBook intake inheritBook AI run₁ terms engine
        { told with order := a.order, withdrawals := a.withdrawals } = ok (.Ok ran.done, run') ∧
      ran.refused = a.order.isNone ∧ ran.short = a.short ∧ ran.fees = a.fees ∧
      (a.order.isSome = true → NoneBarred (sleeveOf run'.held 0).losses a.gate a.bought.val a.pools.val[0]!.val ∧
        NoneBarred (sleeveOf run'.held 1).losses a.gate a.bought.val a.pools.val[1]!.val) := by
  obtain ⟨⟨x, run₁⟩, h1, h⟩ := bind_returned h
  rcases x with needed | f
  swap
  · simp at h
  obtain ⟨e, rfl⟩ := begun h1
  obtain ⟨x, h2, h⟩ := bind_returned h
  rcases x with a | f
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  obtain ⟨today, r, first, own, reads_, heard⟩ := asked_heard (month := month)
    (run := { run with state := { run.state with estimate := e } }) stand listed at_ h2
  obtain ⟨⟨x, run₂⟩, h3, h⟩ := bind_returned h
  rcases x with done_ | f
  swap
  · simp at h
  cases ho : a.order with
  | none =>
    simp only [ho] at h
    obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain rfl := core.result.Result.Ok.inj hr
    exact ⟨needed, _, today, r, a, h1, first, own, reads_, heard, h3, by simp [ho], rfl, rfl, by simp [ho]⟩
  | some order =>
  simp only [ho, STOCK, BOND] at h
  reads h as (v0 a0) (s0 b0) (x h4)
  rcases x with ⟨⟨⟩⟩ | f
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h
  simp only [bind_ok] at h
  reads h as (v1 a1) (s1 b1) (x h5)
  rcases x with ⟨⟨⟩⟩ | f
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h
  simp only [bind_ok] at h
  obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain rfl := core.result.Result.Ok.inj hr
  have a0 : a.pools.val[0]! = v0 := array_val a0
  have a1 : a.pools.val[1]! = v1 := array_val a1
  have b0 : order.sales.val[0]! = s0 := array_val b0
  have b1 : order.sales.val[1]! = s1 := array_val b1
  have lens : v0.val.length = s0.val.length ∧ v1.val.length = s1.val.length := by
    have heard := heard
    simp only [Heard, ho] at heard
    obtain ⟨d, -, ordered, -⟩ := heard
    obtain ⟨x0, x1, t0, t1, hs, hp, -⟩ := ordered.sales
    rw [← a0, ← a1, ← b0, ← b1, hs, hp]
    exact ⟨by simpa using congrArg List.length t0.pools, by simpa using congrArg List.length t1.pools⟩
  exact ⟨needed, _, today, r, a, h1, first, own, reads_, heard, h3, by simp [ho], rfl, rfl,
    fun _ => ⟨a0 ▸ check_val (k := 0) rfl lens.1 h4, a1 ▸ check_val (k := 1) rfl lens.2 h5⟩⟩

end Merrillfront.Simulator.Ledger.RuledMonth
