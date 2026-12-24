module

public import Merrillfront.Simulator.Ledger.LotsHeld
public import Merrillfront.Simulator.Ledger.LotsOpen

/-!
# The ledger's opening

`ledger::open` takes the household as a run opens, in whole cents, sleeve units and ticks, and returns
the ledger's state and its taxable lots, or refuses. Here what it returns is read off:

* `receive_lot_reads`: a lot it accepts is the receipt `Inheriting.receiveLot` of the lot the opening
  states (`StatedLot`): as many units as its ten-thousandths of a share times its pool's price in ticks,
  dated by the day count of its date.
* `open_returns`: the state holds the accounts and the year's figures as stated, nothing billed or overdue
  and the tax owing `ledger::opening_owing` makes; its lots are two sleeves `lots::open` opened, each with
  the purchase pool stated, and the stated lots received into them in order.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Lots

open Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

/-- **The lot `l` the opening states is the opening lot `x`**: the same pool, holding, costs and date, in
the sleeve its pool is of, as many units as its ten-thousandths of a share times its pool's ticks. The
day count and the cost of a share `x` carries are the ledger's to make. -/
structure StatedLot (pools : List books.ledger.Pool) (l : books.ledger.Lot) (x : OpenLot) : Prop where
  pool : x.pool = l.pool
  holding : x.holding = l.holding
  priced : ∃ p, pools[l.pool.val]? = some p ∧ p.sleeve.val = x.sleeve.val ∧ x.q.val = l.parts.val * p.ticks.val
  basis : x.basis = l.basis
  year : x.acquired.year = l.acquired.year.val
  month : x.acquired.month = l.acquired.month.val
  day : x.acquired.day = l.acquired.day.val

/-- `y` is `x` with the day count of its date and some cost of a share, in one of the three holdings and
one of `n` pools. -/
def Taken (n : ℕ) (x y : OpenLot) : Prop :=
  ∃ day cost, y = { x with day := day, cost := cost } ∧ day.val = x.acquired.days ∧ x.holding.val < 3 ∧ x.pool.val < n

/-- **An accepted lot of the opening**: `ledger::receive_lot` is the receipt of the lot stated. -/
theorem receive_lot_reads {held held' : Inheriting} {pools : alloc.vec.Vec books.ledger.Pool}
    {l : books.ledger.Lot} {x : OpenLot} (rd : StatedLot pools.val l x)
    (h : books.ledger.receive_lot poolBook intake held pools l = .ok (.Ok (), held')) :
    ∃ y, Taken pools.val.length x y ∧ held.receiveLot y = .ok (.Ok (), held') := by
  obtain ⟨p, hp, hs, hq⟩ := rd.priced
  unfold books.ledger.receive_lot at h
  simp only [alloc.vec.Vec.index_slice_index] at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i inside named
  have lt : l.pool.val < pools.val.length := by scalar_tac
  have hold : l.holding.val < 3 := by rw [purchase_eq] at named; scalar_tac
  obtain ⟨p', e, h⟩ := bind_eq_ok' h
  obtain ⟨p'', e', hp''⟩ := spec_ok_val (alloc.vec.Vec.index_usize_spec pools l.pool lt)
  rw [e] at e'
  obtain rfl := Result.ok_injective e'
  obtain rfl : p' = p := by
    rw [List.getElem?_eq_getElem lt] at hp
    exact hp''.trans (Option.some.inj hp)
  simp only [lift, bind_ok] at h
  have mul := U64.checked_mul_bv_spec l.parts p'.ticks
  cases hu : U64.checked_mul l.parts p'.ticks with
  | none => rw [hu] at h; simp at h
  | some units =>
  rw [hu] at h mul
  obtain rfl : x.q = units := UScalar.eq_of_val_eq (by rw [hq]; exact mul.2.1.symm)
  simp only at h
  obtain ⟨c, -, h⟩ := bind_eq_ok' h
  obtain ⟨o, -, h⟩ := bind_eq_ok' h
  cases o with
  | none => simp at h
  | some cost =>
  simp only at h
  have dv := x.acquired.day_valid
  have d31 : x.acquired.day ≤ 31 := dv.2.trans (by unfold daysIn; split <;> split <;> omega)
  obtain ⟨r, hr, post⟩ := spec_ok_val (Held.first_of_spec l.acquired.year l.acquired.month
    ⟨x.acquired.year, x.acquired.month, 1, x.acquired.month_valid, le_rfl, dv.1.trans dv.2⟩ rd.year rd.month rfl)
  rw [hr, bind_ok] at h
  split at post
  · subst post
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  obtain ⟨n, rfl, hn⟩ := post
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  have cast : (UScalar.cast .U64 l.acquired.day : U64).val = x.acquired.day := by
    rw [UScalar.cast_val_eq, rd.day]
    exact Nat.mod_eq_of_lt (by rw [← rd.day]; exact lt_of_le_of_lt d31 (by decide))
  obtain ⟨i3, h3, h⟩ := bind_eq_ok' h
  obtain ⟨i3', h3', p3⟩ := spec_ok_val (U64.sub_spec (x := UScalar.cast .U64 l.acquired.day) (y := 1#u64)
    (by rw [cast]; exact dv.1))
  rw [h3] at h3'
  obtain rfl := Result.ok_injective h3'
  obtain ⟨day, h4, h⟩ := bind_eq_ok' h
  have p4 : day.val = n.val + i3.val := UScalar.add_equiv n i3 |> fun e => by rw [h4] at e; exact e.2.1
  have hs2 : p'.sleeve.val < 2 := by rw [hs]; exact x.sleeve.isLt
  rw [pair_index held p'.sleeve hs2] at h
  simp only [bind_ok, alloc.vec.Vec.deref_mut] at h
  obtain ⟨⟨r1, index', shards'⟩, hrec, h⟩ := bind_eq_ok' h
  cases r1 with
  | Err why => simp at h
  | Ok u =>
  cases u
  refine ⟨{ x with day := day, cost := cost }, ⟨day, cost, rfl, ?_, by rw [rd.holding]; exact hold, by rw [rd.pool]; exact lt⟩, ?_⟩
  · obtain ⟨q1, q2⟩ := p3
    simp only [cast] at q1 q2
    simp only [Date.days] at hn ⊢
    have : (1#u64 : U64).val = 1 := rfl
    omega
  · have es : x.sleeve = ⟨p'.sleeve.val, hs2⟩ := Fin.ext hs.symm
    have := Inheriting.receiveLot_eq held { x with day := day, cost := cost } (r := .Ok ()) (index' := index') (shards' := shards')
      (by simp only [rd.pool, rd.holding, rd.basis, es]; exact hrec)
    have left : held.withSleeve ⟨p'.sleeve.val, hs2⟩ index' shards' = held' := (Prod.mk.inj (Result.ok_injective h)).2
    rw [this, ← left, ← es]

/-- **The opening's accepted lots**, from the `i`th on: each received in order, as stated. -/
theorem receive_loop_reads (pools : alloc.vec.Vec books.ledger.Pool) (stated : alloc.vec.Vec books.ledger.Lot) :
    ∀ (os : List OpenLot) (held : Inheriting) (i : Usize) (held' : Inheriting),
      List.Forall₂ (StatedLot pools.val) (stated.val.drop i.val) os →
      books.ledger.receive_lots_loop poolBook intake held pools stated i = .ok (held', none) →
      ∃ ys, List.Forall₂ (Taken pools.val.length) os ys ∧ held.openLots ys = .ok (.Ok (), held') := by
  intro os
  induction os with
  | nil =>
    intro held i held' rd h
    have done : ¬ i.val < stated.val.length := fun lt => by
      have := List.forall₂_nil_right_iff.mp rd
      rw [List.drop_eq_nil_iff] at this
      omega
    unfold books.ledger.receive_lots_loop at h
    rw [loop] at h
    simp only [books.ledger.receive_lots_loop.body] at h
    rw [ite_eq_right (by scalar_tac)] at h
    simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq, and_true] at h
    subst h
    exact ⟨[], .nil, rfl⟩
  | cons x rest ih =>
    intro held i held' rd h
    have lt : i.val < stated.val.length := by
      by_contra ge
      rw [List.drop_eq_nil_iff.mpr (by omega)] at rd
      cases rd
    rw [List.drop_eq_getElem_cons lt] at rd
    cases rd with
    | cons one more =>
    unfold books.ledger.receive_lots_loop at h
    rw [loop] at h
    simp only [books.ledger.receive_lots_loop.body, alloc.vec.Vec.index_slice_index] at h
    rw [ite_eq_left (by scalar_tac)] at h
    obtain ⟨c, hc, h⟩ := bind_eq_ok' h
    obtain ⟨l, hl, hc⟩ := bind_eq_ok' hc
    obtain ⟨l', hl', e⟩ := spec_ok_val (alloc.vec.Vec.index_usize_spec stated i lt)
    rw [hl] at hl'
    obtain rfl := Result.ok_injective hl'
    obtain ⟨⟨r, held1⟩, hr, hc⟩ := bind_eq_ok' hc
    cases r with
    | Err f =>
      obtain rfl := Result.ok_injective hc
      simp at h
    | Ok u =>
      cases u
      obtain ⟨i2, h2, hc⟩ := bind_eq_ok' hc
      simp only [Result.ok.injEq] at hc
      subst hc
      have v2 : i2.val = i.val + 1 := UScalar.add_equiv i 1#usize |> fun e => by rw [h2] at e; exact e.2.1
      rw [← e] at one
      obtain ⟨y, hy, hone⟩ := receive_lot_reads one hr
      obtain ⟨ys, hys, hmore⟩ := ih held1 i2 held' (by rw [v2]; exact more) (by
        unfold books.ledger.receive_lots_loop; exact h)
      refine ⟨y :: ys, .cons hy hys, ?_⟩
      unfold Inheriting.openLots
      rw [hone, bind_ok]
      exact hmore

/-- The specification's operations read no day count and no cost of a share. -/
theorem openOps_received {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} (R : Reading J P Sec N) (base : Fin N → Holding P)
    (title : ℕ → Ownership P) {n : ℕ} {os ys : List OpenLot} (h : List.Forall₂ (Taken n) os ys) :
    openOps R base title ys = openOps R base title os := by
  induction h with
  | nil => rfl
  | cons one _ ih =>
    obtain ⟨day, cost, rfl, -⟩ := one
    simp only [openOps, List.flatMap_cons] at ih ⊢
    rw [ih]
    rfl

/-- The units of a sleeve's three holdings, as the opening's titles state them. -/
def openUnits (o : books.ledger.Opening) : Array (Array U64 2#usize) 3#usize :=
  Array.make 3#usize [(o.titles.val[0]'(by simp)).units, (o.titles.val[1]'(by simp)).units,
    (o.titles.val[2]'(by simp)).units]

theorem index_ok {α : Type} {n : Usize} (x : Array α n) (i : Usize) (h : i.val < n.val) :
    x.index_usize i = .ok (x.val[i.val]'(by simpa using h)) := by
  simp [Array.index_usize, h]

/-- **The ledger's opening, read off.** If `ledger::open` returns the state `st` and the lots `held`, the
state holds what the opening states, nothing billed or overdue, owing what `ledger::opening_owing` makes;
and the lots are two sleeves opened by `lots::open`, buying the pools stated, after the receipt of the
lots `ys`, those the opening states dated by their dates. -/
theorem open_returns {o : books.ledger.Opening} {st : books.ledger.State} {held : Inheriting} {bought q lv sc}
    (h : books.ledger.open ofBooks poolBook intake o = .ok (.Ok ⟨st, held, bought, q, lv, sc⟩)) {os : List OpenLot}
    (rd : List.Forall₂ (StatedLot o.pools.val) o.lots.val os) :
    st.cash = ⟨o.accounts, 0#i64, 0#u64⟩ ∧ st.pay = o.pay ∧ st.annual = o.annual ∧ st.tallies = o.tallies ∧
    books.ledger.opening_owing o.month o.position = .ok (.Ok st.owing) ∧
    ∃ (lots0 : Inheriting) (ys : List OpenLot), (∀ k, ShellOpening lots0 k (openUnits o)) ∧
      (∀ k : Fin 2, (lots0.sleeves k).index.purchase_pool = o.purchase.val[k.val]'(by simp; omega)) ∧
      (∀ k, (lots0.sleeves k).index.pools.val.length = o.pools.val.length) ∧
      List.Forall₂ (Taken o.pools.val.length) os ys ∧ lots0.openLots ys = .ok (.Ok (), held) := by
  unfold books.ledger.open at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok' h
  cases r with
  | Err f =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok owing =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, index_ok o.titles 0#usize (by decide),
    index_ok o.titles 1#usize (by decide), index_ok o.titles 2#usize (by decide), books.postings.STOCK,
    books.postings.BOND, index_ok o.purchase 0#usize (by decide), index_ok o.purchase 1#usize (by decide), alloc.vec.Vec.index_slice_index] at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok' h
  cases a with
  | none => simp at h
  | some stock =>
  simp only at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok' h
  cases b with
  | none => simp at h
  | some bond =>
  simp only at h
  obtain ⟨p, -, h⟩ := bind_eq_ok' h
  split at h
  · simp at h
  obtain ⟨p1, -, h⟩ := bind_eq_ok' h
  split at h
  · simp at h
  obtain ⟨v, -, h⟩ := bind_eq_ok' h
  obtain ⟨rows, -, h⟩ := bind_eq_ok' h
  obtain ⟨⟨r1, held1⟩, hl, h⟩ := bind_eq_ok' h
  cases r1 with
  | Err f =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok u =>
  cases u
  obtain ⟨c, hc, h⟩ := bind_eq_ok' h
  obtain rfl := Result.ok_injective hc
  simp only [lift, bind_ok] at h
  obtain ⟨rfl, rfl, rfl, -⟩ := books.ledger.Ledger.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))
  unfold books.ledger.receive_lots at hl
  obtain ⟨⟨held2, fault⟩, hloop, hl⟩ := bind_eq_ok' hl
  cases fault with
  | some f => simp at hl
  | none =>
  obtain rfl := (Prod.mk.inj (Result.ok_injective hl)).2
  obtain ⟨ys, hys, opened⟩ := receive_loop_reads o.pools o.lots os _ 0#usize held2 rd hloop
  have facts : ∀ (q : Usize) (sl : books.lots.Sleeve books.Books),
      books.lots.open ofBooks (alloc.vec.Vec.len o.pools) q (openUnits o) = .ok (some sl) →
        sl.index.purchase_pool = q ∧ sl.index.pools.val.length = o.pools.val.length := by
    intro q sl e
    obtain ⟨out, hout, post⟩ := spec_ok_val (open_spec _ q (openUnits o))
    rw [e] at hout
    obtain rfl := Result.ok_injective hout
    obtain ⟨-, -, -, -, -, len, buys, -⟩ := post sl rfl
    exact ⟨buys, by simpa using len⟩
  have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  refine ⟨rfl, rfl, rfl, rfl, hr, _, ys, fun k => ?_, fun k => ?_, fun k => ?_, hys, opened⟩
  · rcases two k with rfl | rfl
    · exact ⟨_, _, stock, ha, rfl⟩
    · exact ⟨_, _, bond, hb, rfl⟩
  · rcases two k with rfl | rfl
    · exact (facts _ stock ha).1
    · exact (facts _ bond hb).1
  · rcases two k with rfl | rfl
    · exact (facts _ stock ha).2
    · exact (facts _ bond hb).2

/-- What the household's books read of the lots is their sleeves. -/
theorem rep_sleeves {J P Sec W Z : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} {R : Reading J P Sec N}
    {pool : Fin 2 → ℕ} {lots lots' : Inheriting} (same : lots.sleeves = lots'.sleeves) {b : Books J P (Fin N) Sec W}
    (rep : (inheritingSpec (W := W) (Z := Z) R pool).Rep lots' b) :
    (inheritingSpec (W := W) (Z := Z) R pool).Rep lots b := by
  obtain ⟨bs, sl, st, ag, own, dt⟩ := rep
  simp only [Inheriting.Stand, Dated, ← same] at st ag dt
  exact ⟨bs, sl, st, ag, own, dt⟩

end Merrillfront.Simulator.Ledger.Lots
