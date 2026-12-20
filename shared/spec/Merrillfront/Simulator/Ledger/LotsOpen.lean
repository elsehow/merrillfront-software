module

public import Merrillfront.Simulator.Ledger.LotsBuy
public import Merrillfront.Simulator.Ledger.LotsOpening

/-!
# The opening: the real lots and the household's books agree at the start

The shell builds each sleeve's shards by `Holdings::new` (`Books::new(2)` and three `open_account`
calls, copied once per eight pools) and then receives the opening lots one by one. Here the
opened shard is shown to hold no record at all, the household's empty books are shown to read
shards of that kind, and each opening lot's receipt is shown to keep the invariant and the reading.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger

variable {W Z : Type}

/-- `Opened`, every record empty, and the holding of the `i`th account opened held by the `i`th weights
`ls` gave. -/
structure Opened' (r : books.Books) (b : RustSpecBooks 2 Acct) (n : ℕ) (ls : List (alloc.vec.Vec books.Part)) :
    Prop extends Opened r b n where
  empty : b.records = fun _ _ => Record.empty
  count : ls.length = n
  titled : ∀ a : Acct, a.val < n → (b.holdings.holding a).ownership.owners = (ls.map parts)[a.val]!

theorem open_next' {r : books.Books} {b : RustSpecBooks 2 Acct} {n : ℕ} {ls : List (alloc.vec.Vec books.Part)}
    (st : Opened' r b n ls)
    (pooled : alloc.vec.Vec Bool) (hp : pooled.val = [false, true]) (v : alloc.vec.Vec books.Part)
    (g : OwnersOk v) (hn : n < 3) :
    books.Books.open_account r pooled v ⦃ _ out => ∃ b', Opened' out b' (n + 1) (ls ++ [v]) ⦄ := by
  have room : r.accounts.length < Usize.max := by
    have := st.length
    have : 3 < Usize.max := by scalar_tac
    simp only [alloc.vec.Vec.length] at *
    omega
  have small : g.ownership.Small := by
    refine ⟨by simpa [OwnersOk.ownership, amounts] using g.2.2.1, fun x hx => ?_⟩
    have := g.2.2.2 x hx
    have : 3 < Usize.max := by scalar_tac
    omega
  have := openAccount_spec (J := 2) (W := Acct) st.represents room pooled v (Acct.of 0#usize)
    (Holding.inCommon g.ownership) (pooled_flags pooled hp b st.pools _) rfl small
  refine WP.spec_mono this fun ⟨a, out⟩ ⟨ha, hlen, empty, rep⟩ => ?_
  refine ⟨_, ⟨rep, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [st.length] using hlen
  · simp [Books.open, st.lots]
  · simp [Books.open, st.cash]
  · intro j w; simp [Books.open, st.pools]
  · intro a' lt x hx
    by_cases same : a' = Acct.of a
    · subst same
      simp only [Books.open, Function.update_self, Holding.ownership] at hx
      exact g.2.2.2 x hx
    · have lt' : a'.val < n := by
        have : a'.val ≠ a.val := fun e => same (Fin.ext e)
        have := st.length
        simp only [alloc.vec.Vec.length] at *
        omega
      simp only [Books.open, Function.update_of_ne same] at hx
      exact st.owned a' lt' x hx
  · simp [Books.open, st.empty]
  · simp [st.count]
  · intro a' lt
    have hn : a.val = n := by
      have := st.length
      simp only [alloc.vec.Vec.length] at *
      omega
    by_cases same : a' = Acct.of a
    · subst same
      have h1 : (Acct.of a).val = n := by simpa [Acct.of] using hn
      simp only [Books.open, Function.update_self, Holding.ownership, List.map_append, h1]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp [st.count])]
      simp [st.count]
      rfl
    · have lt' : a'.val < n := by
        have : a'.val ≠ a.val := fun e => same (Fin.ext e)
        omega
      simp only [Books.open, Function.update_of_ne same]
      rw [st.titled a' lt', List.map_append]
      simp only [List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [st.count]; omega)]

/-- **The opened shard has no record.** As `opening_shard`, and every record of the books empty. -/
theorem opening_shard' (pooled : alloc.vec.Vec Bool) (hp : pooled.val = [false, true])
    (v0 v1 v2 : alloc.vec.Vec books.Part) (g0 : OwnersOk v0) (g1 : OwnersOk v1) (g2 : OwnersOk v2) :
    (do
      let r ← books.Books.new 2#usize
      let (_, r1) ← books.Books.open_account r pooled v0
      let (_, r2) ← books.Books.open_account r1 pooled v1
      let (_, r3) ← books.Books.open_account r2 pooled v2
      Result.ok r3) ⦃ raw => ∃ b : RustSpecBooks 2 Acct, ShardOk raw b ∧ (∀ a, b.holdings.lots a = []) ∧
        b.records = (fun _ _ => Record.empty) ∧
        ∀ a : Acct, a.val < 3 → (b.holdings.holding a).ownership.owners = [parts v0, parts v1, parts v2][a.val]! ⦄ := by
  let dummy : Holding ℕ := Holding.inCommon g0.ownership
  have start := new_spec (J := 2) (W := Acct) 2#usize rfl id (fun _ => dummy)
    (fun j _ => decide (j.val = 1))
  refine WP.spec_bind start fun r ⟨len, rep⟩ => ?_
  have st0 : Opened' r (Books.opening id (fun _ => dummy) (fun _ => 0) (fun j _ => decide (j.val = 1))) 0 [] :=
    ⟨⟨rep, len, rfl, rfl, fun _ _ => rfl, fun a lt => absurd lt (Nat.not_lt_zero _)⟩, rfl, rfl,
      fun a lt => absurd lt (Nat.not_lt_zero _)⟩
  refine WP.spec_bind (open_next' st0 pooled hp v0 g0 (by omega)) fun ⟨_, r1⟩ ⟨b1, st1⟩ => ?_
  refine WP.spec_bind (open_next' st1 pooled hp v1 g1 (by omega)) fun ⟨_, r2⟩ ⟨b2, st2⟩ => ?_
  refine WP.spec_bind (open_next' st2 pooled hp v2 g2 (by omega)) fun ⟨_, r3⟩ ⟨b3, st3⟩ => ?_
  refine (WP.spec_ok _).mpr ⟨b3, ⟨st3.represents, fun a => by simp [st3.cash], by simpa using st3.length, ?_, ?_,
    fun a small x hx => st3.owned a (by omega) x hx, fun a small slot blk found => ?_⟩,
    fun a => by simp [st3.lots], st3.empty, fun a lt => by simpa using st3.titled a lt⟩
  · intro a small; simp [st3.pools]
  · intro a small; simp [st3.pools]
  · simp [st3.lots] at found

section Start

variable {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}

omit [DecidableEq J] in
/-- **Empty books read empty shards.** The household's books with no block and no record, whose taxable
account keys the US by lot and Canada by pool, read any shards that hold no block and no record. -/
theorem agree_empty (R : Reading J P Sec N) (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (cnt : Fin 2 → ℕ)
    (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (b : Books J P (Fin N) Sec W)
    (hl : ∀ s i a, (bs s i).holdings.lots a = []) (hr : ∀ s i, (bs s i).records = fun _ _ => Record.empty)
    (hus : b.pools R.us (b.holdings.wrapper R.taxable) = false)
    (hca : b.pools R.canada (b.holdings.wrapper R.taxable) = true)
    (hbr : b.records = fun _ _ => Record.empty) : R.Agree slotOf cnt bs b where
  us_lot := hus
  ca_pool := hca
  slot_inj := by intro s i a n s' i' a' n' _ _ l1; simp [hl] at l1
  shape := by intro s i a n blk _ h; simp [hl] at h
  sec8 := by intro s i a n blk _ h; simp [hl] at h
  owned := by intro s i a n blk _ h; simp [hl] at h
  slot_lt := by intro s i a n _ h; simp [hl] at h
  blocks := by intro s i a n _ h; simp [hl] at h
  recs := by
    intro j s i m _ k _
    rw [hr, hbr]
    simp [Record.get, Record.empty, Record.find]

end Start

/-- One lot of the opening: a receipt into holding `holding` of the pool `pool` of sleeve `sleeve`. -/
structure OpenLot where
  sleeve : Fin 2
  holding : Usize
  pool : Usize
  acquired : Date
  day : U64
  q : U64
  basis : Array U64 2#usize
  cost : U64

/-- The shell's receipt of one opening lot. -/
def Inheriting.receiveLot (lots : Inheriting) (o : OpenLot) : Result (core.result.Result Unit Str × Inheriting) := do
  let (r, index', shards') ← books.lots.receive intake poolBook (lots.sleeves o.sleeve).index
    (lots.sleeves o.sleeve).shards o.holding o.pool o.day o.q o.basis o.cost
  Result.ok (r, lots.withSleeve o.sleeve index' shards')

/-- What the shell must give of one opening lot: its holding is one of the three, its pool is one of the
index's, and its day is its date. -/
structure OpenLot.Ok (lots : Inheriting) (o : OpenLot) : Prop where
  hold : o.holding.val < 3
  inside : o.pool.val < (lots.sleeves o.sleeve).index.pools.val.length
  dayEq : o.day.val = o.acquired.days

section Step

variable {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}

/-- The household's ownership that names a shard holding's owners by the household's persons. -/
def namedOwners (R : Reading J P Sec N) (o : Ownership ℕ) (small : ∀ e ∈ o.owners, e.1 < 2) : Ownership P where
  owners := o.owners.map fun e => (R.who e.1, e.2)
  once := by
    have := o.once
    rw [List.map_map]
    have h : ((fun e : ℕ × ℕ => R.who e.1) = (R.who ∘ (·.1))) := rfl
    have e : (List.map ((fun x : P × ℕ => x.1) ∘ fun e : ℕ × ℕ => (R.who e.1, e.2)) o.owners) =
        (o.owners.map (·.1)).map R.who := by simp [List.map_map, Function.comp_def]
    rw [e]
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) this
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 hy
    exact R.who_inj (small e1 he1) (small e2 he2) hxy
  someWeight := by
    have := o.someWeight
    simpa [List.map_map, Function.comp_def] using this

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
theorem namedOwners_maps (R : Reading J P Sec N) (o : Ownership ℕ) (small : ∀ e ∈ o.owners, e.1 < 2) :
    Ownership.MapsTo R.who (namedOwners R o small) o := rfl

/-- **One opening lot, received.** If the receipt of the opening lot `o` is accepted, the real lots still
stand for books, and the household's books, retitled to the owners of the holding the lot goes into and
then acquiring the lot's units of the pool's security for nothing, read them. -/
theorem open_step (R : Reading J P Sec N) (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z)
    (st : lots.Stand bs) (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (b : Books J P (Fin N) Sec W)
    (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b) (o : OpenLot) (ok : o.Ok lots)
    (lots' : Inheriting) (hr : lots.receiveLot o = Result.ok (core.result.Result.Ok (), lots')) :
    ∃ (bs' : Fin 2 → ℕ → RustSpecBooks 2 Z) (slotOf' : Fin 2 → ℕ → Acct → ℕ → ℕ)
      (ops : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k : J → P → Change),
      lots'.Stand bs' ∧ R.Agree slotOf' (fun s => (lots'.sleeves s).shards.length) bs' b' ∧
      b.run ops = some (b', k) ∧ b'.holdings.cash = b.holdings.cash ∧
      (∀ s i, (bs' s i).holdings.holding = (bs s i).holdings.holding) ∧
      ∀ t, (lots'.sleeves t).index.purchase_pool = (lots.sleeves t).index.purchase_pool := by
  have st0 := st o.sleeve
  obtain ⟨out, hout, post⟩ := spec_ok_val (receive_spec st0 o.holding o.pool o.acquired o.day o.q o.cost o.basis
    ok.hold ok.inside ok.dayEq)
  obtain ⟨r, index', shards'⟩ := out
  unfold Inheriting.receiveLot at hr
  rw [hout] at hr
  simp only [bind_ok] at hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr)
  have hlen := receive_len _ _ _ _ _ _ _ _ _ _ _ _ _ hout
  rcases post with ⟨-, why, h, -⟩ | ⟨notRef, -, closing, changes, blk, acq, -, lotAt, hsec, htot, hw01, linv, hrec, htot1, htot2⟩
  · cases h
  · have hlt := st0.routed _ ok.inside
    obtain ⟨raw, hraw⟩ : ∃ raw, (lots.sleeves o.sleeve).shards.val[o.pool.val / 8]? = some raw :=
      ⟨_, List.getElem?_eq_getElem hlt⟩
    have okb := st0.shard _ raw hraw
    have small : (Acct.of o.holding).val < 3 := by simpa [Acct.of] using ok.hold
    set H := namedOwners R ((bs o.sleeve (o.pool.val / 8)).holdings.holding (Acct.of o.holding)).ownership
      (okb.owned _ small) with hH
    let b1 := b.retitle (Function.update b.holdings.holding R.taxable (Holding.inCommon H))
    have ag1 : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b1 :=
      ag.congr (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl rfl rfl rfl
    obtain ⟨b', k', ⟨hstep, ag', hcc, hbc, hq⟩, hbhold, hchold⟩ := ag1.acquire (s := o.sleeve) (i := o.pool.val / 8) hlt
      (a := Acct.of o.holding) (sec := o.pool.val) (date := o.acquired) (shares := o.q.val) (paid := 0)
      (paidH := 0) (cost := fun j => (o.basis.val[j.val]!).val) (c := closing) (ch := changes) acq rfl
      ⟨okb.lotKeyed _ small, okb.pooled _ small⟩ (okb.owned _ small)
      (by
        show Ownership.MapsTo R.who (Function.update b.holdings.holding R.taxable (Holding.inCommon H) R.taxable).ownership _
        rw [Function.update_self]
        exact namedOwners_maps R _ (okb.owned _ small))
      (Nat.zero_le _)
    have hw : (lots.withSleeve o.sleeve index' shards').sleeves o.sleeve = ⟨index', shards'⟩ := by
      simp [Inheriting.withSleeve]
    have hn : ∀ t : Fin 2, t ≠ o.sleeve → (lots.withSleeve o.sleeve index' shards').sleeves t = lots.sleeves t := by
      intro t ht; simp [Inheriting.withSleeve, Function.update_of_ne ht]
    have hcnt : (fun s' => ((lots.withSleeve o.sleeve index' shards').sleeves s').shards.length) =
        fun s' => (lots.sleeves s').shards.length := by
      funext t
      by_cases ht : t = o.sleeve
      · subst ht; rw [hw]; simpa using hlen
      · rw [hn t ht]
    refine ⟨Function.update bs o.sleeve (Function.update (bs o.sleeve) (o.pool.val / 8) closing),
      Reading.extendSlot slotOf o.sleeve (o.pool.val / 8) (Acct.of o.holding)
        ((bs o.sleeve (o.pool.val / 8)).holdings.lots (Acct.of o.holding)).length
        (b.holdings.lots R.taxable).length,
      [Books.Op.retitle (Function.update b.holdings.holding R.taxable (Holding.inCommon H)),
      Books.Op.acquire R.taxable (R.secOf o.sleeve o.pool.val) o.acquired o.q.val 0
        (R.proceeds fun j => (o.basis.val[j.val]!).val)], b', 0 + (k' + 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      by_cases ht : t = o.sleeve
      · subst ht
        rw [hw]
        simpa using linv
      · rw [Function.update_of_ne ht, hn t ht]; exact st t
    · rw [hcnt]; exact ag'
    · simp only [Books.run]
      have h1 : b.step (Books.Op.retitle (Function.update b.holdings.holding R.taxable (Holding.inCommon H))) =
          some (b1, 0) := rfl
      rw [h1]
      simp only [Option.bind_some]
      rw [hstep]
      simp
    · rw [hbc]
      funext j
      by_cases hj : j = R.taxable
      · subst hj; simp only [Function.update_self, Nat.sub_zero]; rfl
      · simp only [Function.update_of_ne hj]; rfl
    · intro s' i'
      show (Reading.setShard bs o.sleeve (o.pool.val / 8) closing s' i').holdings.holding = _
      rw [Reading.setShard_apply]
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e; exact hchold
      · rfl
    · intro t
      by_cases ht : t = o.sleeve
      · subst ht; rw [hw]; exact (receive_frame _ _ _ _ _ _ _ _ _ _ _ _ _ hout).1
      · rw [hn t ht]

end Step

/-- The shell's opening lots, received in order; a refusal stops it. -/
def Inheriting.openLots : Inheriting → List OpenLot → Result (core.result.Result Unit Str × Inheriting)
  | lots, [] => Result.ok (core.result.Result.Ok (), lots)
  | lots, o :: rest => do
    let (r, lots') ← lots.receiveLot o
    match r with
    | core.result.Result.Ok _ => lots'.openLots rest
    | core.result.Result.Err why => Result.ok (core.result.Result.Err why, lots')

/-- A receipt keeps every sleeve's number of pools. -/
theorem receiveLot_pools (lots : Inheriting) (o : OpenLot) (r : core.result.Result Unit Str) (lots' : Inheriting)
    (h : lots.receiveLot o = Result.ok (r, lots')) (t : Fin 2) :
    (lots'.sleeves t).index.pools.val.length = (lots.sleeves t).index.pools.val.length := by
  unfold Inheriting.receiveLot at h
  obtain ⟨⟨r1, index', shards'⟩, hr, h⟩ := bind_eq_ok' h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  by_cases ht : t = o.sleeve
  · subst ht
    simp only [Inheriting.withSleeve, Function.update_self]
    exact (receive_frame _ _ _ _ _ _ _ _ _ _ _ _ _ hr).2
  · simp [Inheriting.withSleeve, Function.update_of_ne ht]

section All

variable {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}

/-- **The opening lots, received.** If the shell's opening lots are all accepted, the real lots still stand
for books, and the household's books after a history of operations read them. -/
theorem open_all (R : Reading J P Sec N) (os : List OpenLot) :
    ∀ (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (_ : lots.Stand bs)
      (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (b : Books J P (Fin N) Sec W)
      (_ : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b)
      (_ : ∀ o ∈ os, o.holding.val < 3) (_ : ∀ o ∈ os, o.day.val = o.acquired.days)
      (_ : ∀ o ∈ os, o.pool.val < (lots.sleeves o.sleeve).index.pools.val.length) (lots' : Inheriting),
      lots.openLots os = Result.ok (core.result.Result.Ok (), lots') →
      ∃ (bs' : Fin 2 → ℕ → RustSpecBooks 2 Z) (slotOf' : Fin 2 → ℕ → Acct → ℕ → ℕ)
        (ops : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k : J → P → Change),
        lots'.Stand bs' ∧ R.Agree slotOf' (fun s => (lots'.sleeves s).shards.length) bs' b' ∧
        b.run ops = some (b', k) ∧ b'.holdings.cash = b.holdings.cash ∧
        (∀ s i, (bs' s i).holdings.holding = (bs s i).holdings.holding) ∧
        ∀ t, (lots'.sleeves t).index.purchase_pool = (lots.sleeves t).index.purchase_pool := by
  induction os with
  | nil =>
    intro lots bs st slotOf b ag _ _ _ lots' h
    simp only [Inheriting.openLots, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨bs, slotOf, [], b, 0, st, ag, rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | cons o rest ih =>
    intro lots bs st slotOf b ag hold hday inside lots' h
    unfold Inheriting.openLots at h
    obtain ⟨⟨r1, lots1⟩, hr, h⟩ := bind_eq_ok' h
    cases r1 with
    | Err why => cases Prod.mk.inj (Result.ok_injective h) |>.1
    | Ok u =>
      cases u
      obtain ⟨bs1, slot1, ops1, b1, k1, st1, ag1, hrun1, hc1, hh1, hp1⟩ := open_step R lots bs st slotOf b ag o
        ⟨hold o (List.mem_cons_self ..), inside o (List.mem_cons_self ..), hday o (List.mem_cons_self ..)⟩
        lots1 hr
      obtain ⟨bs2, slot2, ops2, b2, k2, st2, ag2, hrun2, hc2, hh2, hp2⟩ := ih lots1 bs1 st1 slot1 b1 ag1
        (fun x hx => hold x (List.mem_cons_of_mem _ hx)) (fun x hx => hday x (List.mem_cons_of_mem _ hx))
        (fun x hx => by
          rw [receiveLot_pools lots o _ lots1 hr]
          exact inside x (List.mem_cons_of_mem _ hx)) lots' h
      refine ⟨bs2, slot2, ops1 ++ ops2, b2, k1 + k2, st2, ag2, ?_, by rw [hc2, hc1],
        fun s i => (hh2 s i).trans (hh1 s i), fun t => (hp2 t).trans (hp1 t)⟩
      rw [Books.run_append, hrun1]
      simp [hrun2]

end All

section Opening

variable {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}

/-- What the shell's `Holdings::new` and the intake of the opening's lots must give for sleeve `s` of the
real lots `lots0` before any lot is received, with `v 0`, `v 1`, `v 2` the weights of its three holdings:
* `built`: its shard is `Books::new(2)` and three `open_account` calls pooled `[false, true]`, whose
  weights are `OwnersOk` (the three the shell sizes for the move), and the sleeve's shards are `k` copies
  of it, enough for every pool (eight to a shard);
* `noLots`, `zeroCache`, `zeroTotals`: its index starts with no lot, no cached pool entry, no total;
* `purchase`: its purchase pool is one of its pools. -/
structure ShellOpening (lots0 : Inheriting) (s : Fin 2) (v : Fin 3 → alloc.vec.Vec books.Part) : Prop where
  built : ∃ (raw : books.Books) (pooled : alloc.vec.Vec Bool) (k : ℕ),
    pooled.val = [false, true] ∧ OwnersOk (v 0) ∧ OwnersOk (v 1) ∧ OwnersOk (v 2) ∧
    (do
      let r ← books.Books.new 2#usize
      let (_, r1) ← books.Books.open_account r pooled (v 0)
      let (_, r2) ← books.Books.open_account r1 pooled (v 1)
      let (_, r3) ← books.Books.open_account r2 pooled (v 2)
      Result.ok r3) = Result.ok raw ∧
    (lots0.sleeves s).shards.val = List.replicate k raw ∧ (lots0.sleeves s).index.pools.val.length ≤ 8 * k
  noLots : (lots0.sleeves s).index.lots.val = []
  zeroCache : ∀ p o, p < (lots0.sleeves s).index.pools.val.length → o < 2 →
    (((lots0.sleeves s).index.pools.val[p]!).val[o]!).1.val = 0 ∧
    (((lots0.sleeves s).index.pools.val[p]!).val[o]!).2.val = 0
  zeroTotals : ∀ o, o < 2 → (((lots0.sleeves s).index.totals.val[o]!).1.val = 0 ∧
    ((lots0.sleeves s).index.totals.val[o]!).2.val = 0)
  purchase : (lots0.sleeves s).index.purchase_pool.val < (lots0.sleeves s).index.pools.val.length

/-- **The opening.** For the opening the shell performs and accepts, the real lots are in the invariant
(`LInv`: both sleeves stand for books, each sleeve's purchase pool is the household's `pool s`) and the
household's books after the opening's history (each lot's holding's owners, then the purchase holding's)
read them (`Rep`). The shell facts it takes: each sleeve built as `ShellOpening` says; the purchase pool of
sleeve `s` is `pool s`; the two sleeves' purchase holdings have the same weights (the shell builds both
from the same three titles); the household's books are empty, their taxable account keyed by lot in the US
and pooled in Canada; every opening lot is named to a holding of the three and a pool of its sleeve's,
dated by its day. -/
theorem opening_reads (R : Reading J P Sec N) (pool : Fin 2 → ℕ) (lots0 : Inheriting)
    (v : Fin 2 → Fin 3 → alloc.vec.Vec books.Part) (sh : ∀ s, ShellOpening lots0 s (v s))
    (hpool : ∀ s, (lots0.sleeves s).index.purchase_pool.val = pool s)
    (same : parts (v 0 2) = parts (v 1 2))
    (b0 : Books J P (Fin N) Sec W)
    (hus : b0.pools R.us (b0.holdings.wrapper R.taxable) = false)
    (hca : b0.pools R.canada (b0.holdings.wrapper R.taxable) = true)
    (hbr : b0.records = fun _ _ => Record.empty)
    (os : List OpenLot) (hold : ∀ o ∈ os, o.holding.val < 3) (hday : ∀ o ∈ os, o.day.val = o.acquired.days)
    (inside : ∀ o ∈ os, o.pool.val < (lots0.sleeves o.sleeve).index.pools.val.length) (lots' : Inheriting)
    (h : lots0.openLots os = Result.ok (core.result.Result.Ok (), lots')) :
    (inheritingSpec (W := W) (Z := Acct) R pool).LInv lots' ∧
    ∃ (ops : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k : J → P → Change),
      b0.run ops = some (b', k) ∧ (inheritingSpec (W := W) (Z := Acct) R pool).Rep lots' b' := by
  have small2 : (Acct.of books.lots.PURCHASE_HOLDING).val = 2 := by rw [purchase_eq]; simp [Acct.of]
  have each : ∀ s : Fin 2, ∃ b : RustSpecBooks 2 Acct, LotsInv (lots0.sleeves s).index (lots0.sleeves s).shards
      (fun _ => b) ∧ (∀ a, b.holdings.lots a = []) ∧ b.records = (fun _ _ => Record.empty) ∧
      (b.holdings.holding (Acct.of books.lots.PURCHASE_HOLDING)).ownership.owners = parts (v s 2) ∧
      ∀ x ∈ (b.holdings.holding (Acct.of books.lots.PURCHASE_HOLDING)).ownership.owners, x.1 < 2 := by
    intro s
    obtain ⟨raw, pooled, k, hp, g0, g1, g2, hbuilt, copies, covers⟩ := (sh s).built
    obtain ⟨r, hr, b, hok, hemp, hrec, htit⟩ := spec_ok_val (opening_shard' pooled hp (v s 0) (v s 1) (v s 2) g0 g1 g2)
    rw [hbuilt] at hr
    obtain rfl := Result.ok_injective hr
    have e2 := htit (Acct.of books.lots.PURCHASE_HOLDING) (by omega)
    rw [small2] at e2
    exact ⟨b, opening_state _ _ _ b hok hemp k copies covers (sh s).noLots (sh s).zeroCache (sh s).zeroTotals
      (sh s).purchase, hemp, hrec, e2, hok.owned _ (by omega)⟩
  choose bsh linv hemp hrec hown hsmall using each
  have st : lots0.Stand (fun s _ => bsh s) := fun s => linv s
  have ag : R.Agree (fun _ _ _ _ => 0) (fun s => (lots0.sleeves s).shards.length) (fun s _ => bsh s) b0 :=
    agree_empty R _ _ _ b0 (fun s _ a => hemp s a) (fun s _ => hrec s) hus hca hbr
  obtain ⟨bs', slotOf', ops, b1, k, st', ag', hrun, -, hh, hp⟩ :=
    open_all R os lots0 _ st _ b0 ag hold hday inside lots' h
  have hpool' : ∀ s, (lots'.sleeves s).index.purchase_pool.val = pool s := fun s => by rw [hp s]; exact hpool s
  let H : Holding P := Holding.inCommon (namedOwners R (((bsh 0).holdings.holding
    (Acct.of books.lots.PURCHASE_HOLDING)).ownership) (hsmall 0))
  let b2 := b1.retitle (Function.update b1.holdings.holding R.taxable H)
  have run2 : b1.run [Books.Op.retitle (Function.update b1.holdings.holding R.taxable H)] = some (b2, 0 + 0) := by
    simp [Books.run, Books.step, b2, change_add_zero]
  refine ⟨⟨bs', st', hpool'⟩, ops ++ [Books.Op.retitle (Function.update b1.holdings.holding R.taxable H)], b2,
    k + (0 + 0), ?_, ⟨bs', slotOf', st', ?_, ?_⟩⟩
  · rw [Books.run_append, hrun]
    simp [run2]
  · exact ag'.congr (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl rfl rfl rfl
  · intro s
    have e1 : (b2.holdings.holding R.taxable) = H := by simp [b2, Books.retitle]
    rw [e1]
    show (namedOwners R _ (hsmall 0)).owners = _
    rw [hh s]
    show _ = ((bsh s).holdings.holding (Acct.of books.lots.PURCHASE_HOLDING)).ownership.owners.map _
    unfold namedOwners
    simp only []
    rw [hown 0, hown s]
    rcases Reading.fin2_cases s with rfl | rfl
    · rfl
    · rw [same]

end Opening

end Merrillfront.Simulator.Ledger.Lots
