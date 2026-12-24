module

public import Merrillfront.Simulator.Ledger.LotsBuy
public import Merrillfront.Simulator.Ledger.LotsOpening

/-!
# The opening: the real lots and the household's books agree at the start

`ledger::open` builds each sleeve by the constructor `lots::open` (its shards, one per eight pools, each
`Books::new(2)` and three `open_account` calls; the index) and then receives the opening lots one by one.
Here the constructor's result is shown to be in the invariant, its shards holding no lot and no record; the household's empty books are shown to
read shards of that kind, and each opening lot's receipt is shown to keep the invariant and the
reading.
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

/-! ## The constructor of a sleeve's opening state -/

/-- The weights a holding's units give: each owner who has units, in order. -/
def titleOf (units : Array U64 2#usize) : List (ℕ × ℕ) :=
  (if (units.val[0]!).val = 0 then [] else [(0, (units.val[0]!).val)]) ++
    (if (units.val[1]!).val = 0 then [] else [(1, (units.val[1]!).val)])

/-- Weights that are each owner's units, some of them and adding up to a `u64`, title a holding. -/
theorem ownersOk_of_units {v : alloc.vec.Vec books.Part} {a b : ℕ}
    (is : parts v = (if a = 0 then [] else [(0, a)]) ++ (if b = 0 then [] else [(1, b)]))
    (some : 0 < a + b) (fits : a + b ≤ U64.max) : OwnersOk v := by
  unfold OwnersOk
  rw [is]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb] <;> omega

/-- **`title`**: the weights returned are the units of each owner who has some, and they title a
holding; units that are none, or do not add up to a `u64`, are refused. -/
theorem title_spec (units : Array U64 2#usize) :
    books.lots.title units ⦃ out => ∀ v, out = some v → OwnersOk v ∧ parts v = titleOf units ⦄ := by
  unfold books.lots.title
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  have sum := U64.checked_add_bv_spec i i1
  cases added : U64.checked_add i i1 with
  | none => simp [WP.spec_ok]
  | some total =>
    rw [added] at sum
    simp only
    by_cases zero : total = 0#u64
    · simp [zero, WP.spec_ok]
    · have pos : 0 < i.val + i1.val := by
        have : total.val ≠ 0 := fun e => zero (UScalar.eq_of_val_eq (by simpa using e))
        omega
      simp only [zero, ↓reduceIte]
      have first : (if i != 0#u64
            then alloc.vec.Vec.push (alloc.vec.Vec.new books.Part) ({ person := 0#usize, shares := i } : books.Part)
            else Result.ok (alloc.vec.Vec.new books.Part))
          ⦃ owners => parts owners = if i.val = 0 then [] else [(0, i.val)] ⦄ := by
        by_cases h0 : i = 0#u64
        · subst h0
          simp [WP.spec_ok, parts]
        · have ne : i.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
          simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte]
          step as ⟨owners, pushed⟩
          simp [parts, part, pushed, ne]
      step with first as ⟨owners, ho⟩
      have done : ∀ v : alloc.vec.Vec books.Part,
          parts v = (if i.val = 0 then [] else [(0, i.val)]) ++ (if i1.val = 0 then [] else [(1, i1.val)]) →
          OwnersOk v ∧ parts v = titleOf units := fun v is =>
        ⟨ownersOk_of_units is pos (by omega), by
          rw [is, titleOf, hi, hi1, getElem!_pos units.val 0 (by scalar_tac),
            getElem!_pos units.val 1 (by scalar_tac)]⟩
      by_cases h1 : i1 = 0#u64
      · subst h1
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        rintro v ⟨⟩
        exact done owners (by simp [ho])
      · have ne : i1.val ≠ 0 := fun e => h1 (UScalar.eq_of_val_eq (by simpa using e))
        simp only [bne_iff_ne, ne_eq, h1, not_false_eq_true, ↓reduceIte]
        have short : owners.val.length < Usize.max := by
          have count := congrArg List.length ho
          simp only [parts, List.length_map] at count
          split at count <;> simp at count <;> scalar_tac
        step with alloc.vec.Vec.push_spec owners _ short as ⟨owners1, pushed⟩
        rintro v ⟨⟩
        exact done owners1 (by simp [parts, part, pushed, ne] at ho ⊢; simp [ho])

/-- **`pooled`**: a holding keys its US costs by lot and pools its Canadian costs. -/
theorem pooled_spec : books.lots.pooled ⦃ flags => flags.val = [false, true] ⦄ := by
  unfold books.lots.pooled
  step as ⟨flags, first⟩
  step as ⟨flags1, second⟩
  simp [second, first]

/-- The cache of a new index, a zero entry for each pool, and no loss for each. -/
theorem open_cache (pools : Usize) :
    books.lots.open_loop pools (alloc.vec.Vec.with_capacity (Array (U64 × U64) 2#usize) pools)
      (alloc.vec.Vec.with_capacity (Option U64) pools) 0#usize
      ⦃ out => out.1.val = List.replicate pools.val (Array.repeat 2#usize (0#u64, 0#u64)) ⦄ := by
  unfold books.lots.open_loop
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec (Array (U64 × U64) 2#usize) × alloc.vec.Vec (Option U64) × Usize) =>
      pools.val - x.2.2.val)
    (inv := fun (x : alloc.vec.Vec (Array (U64 × U64) 2#usize) × alloc.vec.Vec (Option U64) × Usize) =>
      x.2.2.val ≤ pools.val ∧ x.2.1.val.length = x.2.2.val ∧
      x.1.val = List.replicate x.2.2.val (Array.repeat 2#usize (0#u64, 0#u64)))
  · rintro ⟨cache, losses, pool⟩ ⟨le, len, eq⟩
    simp only at le len eq ⊢
    unfold books.lots.open_loop.body
    split
    · have room : cache.val.length < Usize.max := by
        rw [eq]; simp; scalar_tac
      step with alloc.vec.Vec.push_spec _ _ room as ⟨cache1, cache1_eq⟩
      step with alloc.vec.Vec.push_spec losses _ (by rw [len]; scalar_tac) as ⟨losses1, losses1_eq⟩
      step as ⟨pool1, pool1_eq⟩
      refine ⟨by scalar_tac, by rw [losses1_eq]; simp [len, pool1_eq], ?_, by scalar_tac⟩
      rw [cache1_eq, eq, pool1_eq, List.replicate_succ']
    · have : pool.val = pools.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [eq, this]
  · exact ⟨by scalar_tac, rfl, rfl⟩

/-- **`blank`, the books every shard of a sleeve opens as**: books `b` with no lot and no record, their
three holdings titled by the units given. It refuses units that are not weights. -/
theorem blank_spec (units : Array (Array U64 2#usize) 3#usize) :
    books.lots.blank units ⦃ out => ∀ raw, out = some raw → ∃ b : RustSpecBooks 2 Acct,
      ShardOk raw b ∧ (∀ a, b.holdings.lots a = []) ∧ b.records = (fun _ _ => Record.empty) ∧
      ∀ a : Acct, a.val < 3 → (b.holdings.holding a).ownership.owners = titleOf (units.val[a.val]!) ⦄ := by
  unfold books.lots.blank
  step as ⟨u0, hu0⟩
  step with title_spec u0 as ⟨o0, ho0⟩
  cases o0 with
  | none => simp [WP.spec_ok]
  | some first =>
  obtain ⟨g0, p0⟩ := ho0 first rfl
  simp only
  step as ⟨u1, hu1⟩
  step with title_spec u1 as ⟨o1, ho1⟩
  cases o1 with
  | none => simp [WP.spec_ok]
  | some second =>
  obtain ⟨g1, p1⟩ := ho1 second rfl
  simp only
  step as ⟨u2, hu2⟩
  step with title_spec u2 as ⟨o2, ho2⟩
  cases o2 with
  | none => simp [WP.spec_ok]
  | some purchase =>
  obtain ⟨g2, p2⟩ := ho2 purchase rfl
  simp only
  let dummy : Holding ℕ := Holding.inCommon g0.ownership
  step with new_spec (J := 2) (W := Acct) 2#usize rfl id (fun _ => dummy) (fun j _ => decide (j.val = 1))
    as ⟨shard, len, rep⟩
  have st0 : Opened' shard (Books.opening id (fun _ => dummy) (fun _ => 0) (fun j _ => decide (j.val = 1))) 0 [] :=
    ⟨⟨rep, len, rfl, rfl, fun _ _ => rfl, fun a lt => absurd lt (Nat.not_lt_zero _)⟩, rfl, rfl,
      fun a lt => absurd lt (Nat.not_lt_zero _)⟩
  step with pooled_spec as ⟨flags, hflags⟩
  step with open_next' st0 flags hflags first g0 (by omega) as ⟨_, shard1, b1, st1⟩
  step with open_next' st1 flags hflags second g1 (by omega) as ⟨_, shard2, b2, st2⟩
  step with open_next' st2 flags hflags purchase g2 (by omega) as ⟨_, shard3, b3, st3⟩
  rintro raw ⟨⟩
  refine ⟨b3, ⟨st3.represents, fun a => by simp [st3.cash], by simpa using st3.length, fun a small => by simp [st3.pools],
      fun a small => by simp [st3.pools], fun a small x hx => st3.owned a (by omega) x hx,
      fun a small slot blk found => by simp [st3.lots] at found⟩, fun a => by simp [st3.lots], st3.empty, fun a lt => ?_⟩
  rw [st3.titled a lt]
  obtain h | h | h : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  · simp [h, p0, hu0]
  · simp [h, p1, hu1]
  · simp [h, p2, hu2]

/-- The books of the lots, made of the books themselves. -/
abbrev ofBooks : core.convert.From books.Books books.Books := core.convert.FromSame books.Books

/-- **`blanks`**: as many further shards as asked, each the one `blank` gives. -/
theorem blanks_some {units : Array (Array U64 2#usize) 3#usize} {raw : books.Books}
    (built : books.lots.blank units = Result.ok (some raw)) :
    ∀ (n : ℕ) (more : Usize) (shards : alloc.vec.Vec books.Books), more.val = n →
      shards.val.length + n ≤ Usize.max → ∃ v, books.lots.blanks ofBooks units more shards = Result.ok (some v) ∧
        v.val = shards.val ++ List.replicate n raw
  | 0, more, shards, e, _ => by
    have : more = 0#usize := UScalar.eq_of_val_eq (by simpa using e)
    subst this
    exact ⟨shards, by unfold books.lots.blanks; simp, by simp⟩
  | n + 1, more, shards, e, room => by
    have ne : more ≠ 0#usize := fun h => by rw [h] at e; simp at e
    obtain ⟨shards1, h1, p1⟩ := Journal.ok_of_spec (alloc.vec.Vec.push_spec shards raw (by omega))
    obtain ⟨less, h2, p2⟩ := Journal.ok_of_spec (Usize.sub_spec (x := more) (y := 1#usize) (by scalar_tac))
    obtain ⟨v, hv, e2⟩ := blanks_some built n less shards1 (by have := p2.1; scalar_tac)
      (by rw [p1]; simp; omega)
    refine ⟨v, ?_, by rw [e2, p1, List.replicate_succ]; simp⟩
    unfold books.lots.blanks
    simp only [ne, ↓reduceIte, built, bind_ok, core.convert.FromSame.from, h1, h2, hv]

/-- With books that cannot be made, none are. -/
theorem blanks_none {units : Array (Array U64 2#usize) 3#usize}
    (built : books.lots.blank units = Result.ok none) (more : Usize) (ne : more ≠ 0#usize)
    (shards : alloc.vec.Vec books.Books) : books.lots.blanks ofBooks units more shards = Result.ok none := by
  unfold books.lots.blanks
  simp [ne, built]

/-- **`open`, the constructor of a sleeve's opening state.** The sleeve it returns is what the opening
needs: every shard stands for the same books `b` with no lot and no record, its three holdings titled by the
units given; the index has a cache entry for each of the `pools` pools, no lot, nothing received, zero totals
and the purchase pool asked for, one of its pools; and (the point) the index and the shards are in the
invariant, for the books `b` in every shard. It refuses a purchase pool that is not one of the pools and units
that are not weights. -/
theorem open_spec (pools purchase_pool : Usize) (units : Array (Array U64 2#usize) 3#usize) :
    books.lots.open ofBooks pools purchase_pool units ⦃ out => ∀ sl, out = some sl →
      ∃ b : RustSpecBooks 2 Acct, LotsInv sl.index sl.shards.slice (fun _ => b) ∧
        (∀ a, b.holdings.lots a = []) ∧ b.records = (fun _ _ => Record.empty) ∧
        (∀ a : Acct, a.val < 3 → (b.holdings.holding a).ownership.owners = titleOf (units.val[a.val]!)) ∧
        sl.index.pools.val.length = pools.val ∧ sl.index.purchase_pool = purchase_pool ∧ sl.index.received.val = 0 ∧
        ∀ o, o < 2 → (sl.index.totals.val[o]!).1.val = 0 ∧ (sl.index.totals.val[o]!).2.val = 0 ⦄ := by
  unfold books.lots.open
  split
  · simp [WP.spec_ok]
  rename_i above
  have below : purchase_pool.val < pools.val := by scalar_tac
  step with open_cache pools as ⟨cache, losses, hcache⟩
  unfold books.lots.GROUP
  step as ⟨rest, hrest⟩
  have part : (if rest = 0#usize then Result.ok 0#usize else Result.ok 1#usize : Result Usize)
      ⦃ extra => extra.val = if pools.val % 8 = 0 then 0 else 1 ⦄ := by
    by_cases none : rest = 0#usize
    · have : pools.val % 8 = 0 := by rw [none] at hrest; scalar_tac
      simp [none, this, WP.spec_ok]
    · have : pools.val % 8 ≠ 0 := fun e => none (UScalar.eq_of_val_eq (by scalar_tac))
      simp [none, this, WP.spec_ok]
  step with part as ⟨extra, hextra⟩
  step as ⟨whole, hwhole⟩
  have fitsCount : whole.val + extra.val ≤ Usize.max := by
    have : extra.val ≤ 1 := by rw [hextra]; split <;> omega
    scalar_tac
  step as ⟨count, hcount⟩
  have pos : count.val ≠ 0 := by
    have : count.val = pools.val / 8 + if pools.val % 8 = 0 then 0 else 1 := by rw [hcount, hwhole, hextra]
    split at this <;> omega
  obtain ⟨made, hmade, post⟩ := Journal.ok_of_spec (blank_spec units)
  cases made with
  | none =>
    rw [blanks_none hmade count (fun e => pos (by simp [e])) _]
    simp [WP.spec_ok]
  | some raw =>
  obtain ⟨b, shardOk, noBlock, empty, titled⟩ := post raw rfl
  obtain ⟨shards, made, copies⟩ := blanks_some hmade count.val count (alloc.vec.Vec.new books.Books) rfl
    (by simp; scalar_tac)
  rw [made]
  simp only [bind_ok, WP.spec_ok]
  have covers : pools.val ≤ 8 * count.val := by
    have : count.val = pools.val / 8 + if pools.val % 8 = 0 then 0 else 1 := by rw [hcount, hwhole, hextra]
    split at this <;> omega
  have zeroCache : ∀ p o, p < (List.replicate pools.val (Array.repeat 2#usize (0#u64, 0#u64))).length → o < 2 →
      (((List.replicate pools.val (Array.repeat 2#usize (0#u64, 0#u64)))[p]!).val[o]!).1.val = 0 ∧
      (((List.replicate pools.val (Array.repeat 2#usize (0#u64, 0#u64)))[p]!).val[o]!).2.val = 0 := by
    intro p o inside two
    rw [List.length_replicate] at inside
    obtain rfl | rfl : o = 0 ∨ o = 1 := by omega
    all_goals simp [inside, Array.repeat]
  have zeroTotals : ∀ o, o < 2 → (((Array.repeat 2#usize (0#u64, 0#u64)).val[o]!).1.val = 0 ∧
      ((Array.repeat 2#usize (0#u64, 0#u64)).val[o]!).2.val = 0) := by
    intro o two
    obtain rfl | rfl : o = 0 ∨ o = 1 := by omega
    all_goals simp [Array.repeat]
  rintro sl ⟨⟩
  exact ⟨b, opening_state _ shards.slice raw b shardOk noBlock count.val (by have c := copies; simp at c; exact c)
      (by simpa [hcache] using covers) rfl (by simpa [hcache] using zeroCache) zeroTotals (by simpa [hcache] using below),
    noBlock, empty, titled, by simp [hcache], rfl, rfl, zeroTotals⟩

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

theorem Inheriting.receiveLot_eq (lots : Inheriting) (o : OpenLot) {r index' shards'}
    (h : books.lots.receive intake poolBook (lots.sleeves o.sleeve).index (lots.sleeves o.sleeve).shards o.holding
      o.pool o.day o.q o.basis o.cost = Result.ok (r, index', shards')) :
    lots.receiveLot o = Result.ok (r, lots.withSleeve o.sleeve index' shards') := by
  rw [Inheriting.receiveLot, h, bind_ok]
  rfl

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

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- Two ownerships with the same owners are the same. -/
theorem Ownership.eq_of_owners {c d : Ownership P} (h : c.owners = d.owners) : c = d := by
  cases c; cases d; cases h; rfl

/-- **The specification's operations for one opening lot**: the taxable account retitled to the owners `c`
of the holding the lot goes into, every other account held as `base` holds it, then the lot's units of the
pool's security acquired into it for nothing, at the lot's basis in each country. -/
def lotOps (R : Reading J P Sec N) (base : Fin N → Holding P) (c : Ownership P) (o : OpenLot) :
    List (Books.Op J P (Fin N) Sec) :=
  [Books.Op.retitle (Function.update base R.taxable (Holding.inCommon c)),
    Books.Op.acquire R.taxable (R.secOf o.sleeve o.pool.val) o.acquired o.q.val 0
      (R.proceeds fun j => (o.basis.val[j.val]!).val)]

/-- **One opening lot, received.** If the receipt of the opening lot `o` is accepted, the real lots still
stand for books, and the household's books after the lot's operations (`lotOps`: retitled to `c`, the
owners of the holding the lot goes into named by the persons, every other account held as `base` holds
it, and then acquiring the lot's units of the pool's security for nothing) read them. -/
theorem open_step (R : Reading J P Sec N) (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z)
    (st : lots.Stand bs) (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (b : Books J P (Fin N) Sec W)
    (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b) (o : OpenLot) (ok : o.Ok lots)
    (base : Fin N → Holding P) (hbase : ∀ a, a ≠ R.taxable → b.holdings.holding a = base a)
    (c : Ownership P)
    (hc : Ownership.MapsTo R.who c ((bs o.sleeve (o.pool.val / 8)).holdings.holding (Acct.of o.holding)).ownership)
    (lots' : Inheriting) (hr : lots.receiveLot o = Result.ok (core.result.Result.Ok (), lots'))
    (dt : Dated R lots slotOf b) :
    ∃ (bs' : Fin 2 → ℕ → RustSpecBooks 2 Z) (slotOf' : Fin 2 → ℕ → Acct → ℕ → ℕ)
      (b' : Books J P (Fin N) Sec W) (k : J → P → Change),
      lots'.Stand bs' ∧ R.Agree slotOf' (fun s => (lots'.sleeves s).shards.length) bs' b' ∧
      b.run (lotOps R base c o) = some (b', k) ∧ b'.holdings.cash = b.holdings.cash ∧
      (∀ a, a ≠ R.taxable → b'.holdings.holding a = base a) ∧
      (∀ s i, (bs' s i).holdings.holding = (bs s i).holdings.holding) ∧
      (∀ t, (lots'.sleeves t).index.purchase_pool = (lots.sleeves t).index.purchase_pool) ∧
      Dated R lots' slotOf' b' := by
  have st0 := st o.sleeve
  obtain ⟨out, hout, post⟩ := spec_ok_val (receive_spec st0 o.holding o.pool o.acquired o.day o.q o.cost o.basis
    ok.hold ok.inside ok.dayEq)
  obtain ⟨r, index', shards'⟩ := out
  unfold Inheriting.receiveLot at hr
  rw [hout] at hr
  simp only [bind_ok] at hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr)
  have hlen := receive_len _ _ _ _ _ _ _ _ _ _ _ _ _ hout
  rcases post with ⟨-, why, h, -⟩ | ⟨notRef, -, closing, changes, blk, acq, -, lotAt, hsec, htot, hw01, linv, hrec, htot1, htot2,
      hnew⟩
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
    obtain ⟨b', k', ⟨hstep, ag', hcc, hbc, hq⟩, hbhold, hchold, blk', hblk', hbl'⟩ := ag1.acquire (s := o.sleeve) (i := o.pool.val / 8) hlt
      (a := Acct.of o.holding) (sec := o.pool.val) (date := o.acquired) (shares := o.q.val) (paid := 0)
      (paidH := 0) (cost := fun j => (o.basis.val[j.val]!).val) (c := closing) (ch := changes) acq rfl
      ⟨okb.lotKeyed _ small, okb.pooled _ small⟩ (okb.owned _ small)
      (by
        show Ownership.MapsParts R.who (Function.update b.holdings.holding R.taxable (Holding.inCommon H) R.taxable).ownership _
        rw [Function.update_self]
        exact (namedOwners_maps R _ (okb.owned _ small)).parts)
      (Nat.zero_le _)
    have hw : (lots.withSleeve o.sleeve index' shards').sleeves o.sleeve = ⟨index', shards'⟩ := by
      simp
    have hn : ∀ t : Fin 2, t ≠ o.sleeve → (lots.withSleeve o.sleeve index' shards').sleeves t = lots.sleeves t := by
      intro t ht; simp [ht]
    have hcnt : (fun s' => ((lots.withSleeve o.sleeve index' shards').sleeves s').shards.length) =
        fun s' => (lots.sleeves s').shards.length := by
      funext t
      by_cases ht : t = o.sleeve
      · subst ht; rw [hw]; simpa using hlen
      · rw [hn t ht]
    refine ⟨Function.update bs o.sleeve (Function.update (bs o.sleeve) (o.pool.val / 8) closing),
      Reading.extendSlot slotOf o.sleeve (o.pool.val / 8) (Acct.of o.holding)
        ((bs o.sleeve (o.pool.val / 8)).holdings.lots (Acct.of o.holding)).length
        (b.holdings.lots R.taxable).length, b', 0 + (k' + 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      by_cases ht : t = o.sleeve
      · subst ht
        rw [hw]
        simpa using linv
      · rw [Function.update_of_ne ht, hn t ht]; exact st t
    · rw [hcnt]; exact ag'
    · have hHc : c = H := Ownership.eq_of_owners hc
      have hup : Function.update base R.taxable (Holding.inCommon c) =
          Function.update b.holdings.holding R.taxable (Holding.inCommon H) := by
        funext a
        by_cases ha : a = R.taxable
        · subst ha; simp [hHc]
        · simp only [Function.update_of_ne ha]; exact (hbase a ha).symm
      simp only [lotOps, hup, Books.run]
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
    · intro a ha
      rw [hbhold]
      show Function.update b.holdings.holding R.taxable (Holding.inCommon H) a = base a
      rw [Function.update_of_ne ha]
      exact hbase a ha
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
    · have dt1 : Dated R lots slotOf b1 := dt
      have hbl1 : b'.holdings.lots R.taxable = b.holdings.lots R.taxable ++ [some blk'] := hbl'
      exact dt1.extend ag1 st hblk' hbl1 hn fun t mem => by
        rw [hw] at mem
        exact (hnew t mem).imp_right fun ⟨h1, h2, h3, h4⟩ => ⟨by rw [h2], by rw [h1], h3, by rw [h4]⟩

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
    rw [Inheriting.sleeves_withSleeve]
    exact (receive_frame _ _ _ _ _ _ _ _ _ _ _ _ _ hr).2
  · simp [ht]

/-- The opening lots keep the gains and rows the shell lends the lots. -/
theorem openLots_tallies : ∀ (os : List OpenLot) (lots : Inheriting) (r : core.result.Result Unit Str)
    (lots' : Inheriting), lots.openLots os = Result.ok (r, lots') → lots'.gains = lots.gains ∧ lots'.rows = lots.rows
  | [], lots, r, lots', h => by
    simp only [Inheriting.openLots, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | o :: rest, lots, r, lots', h => by
    unfold Inheriting.openLots at h
    obtain ⟨⟨r1, lots1⟩, hr, h⟩ := bind_eq_ok' h
    have one : lots1.gains = lots.gains ∧ lots1.rows = lots.rows := by
      unfold Inheriting.receiveLot at hr
      obtain ⟨⟨r2, index', shards'⟩, -, hr⟩ := bind_eq_ok' hr
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hr)
      exact ⟨rfl, rfl⟩
    cases r1 with
    | Ok _ =>
      obtain ⟨g, w⟩ := openLots_tallies rest lots1 r lots' h
      exact ⟨g.trans one.1, w.trans one.2⟩
    | Err _ =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact one

section All

variable {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}

/-- **The specification's operations for the opening lots**: each lot's (`lotOps`), in order, the taxable
account retitled to `title i` for a lot into the `i`th holding. -/
def openOps (R : Reading J P Sec N) (base : Fin N → Holding P) (title : ℕ → Ownership P)
    (os : List OpenLot) : List (Books.Op J P (Fin N) Sec) :=
  os.flatMap fun o => lotOps R base (title o.holding.val) o

/-- **The opening lots, received.** If the shell's opening lots are all accepted, the real lots still stand
for books, and the household's books after the lots' operations (`openOps`) read them, `title i` being the
owners of the `i`th holding named by the persons. -/
theorem open_all (R : Reading J P Sec N) (base : Fin N → Holding P) (title : ℕ → Ownership P)
    (os : List OpenLot) :
    ∀ (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (_ : lots.Stand bs)
      (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (b : Books J P (Fin N) Sec W)
      (_ : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b)
      (_ : ∀ a, a ≠ R.taxable → b.holdings.holding a = base a)
      (_ : ∀ s i (a : Acct), a.val < 3 →
        Ownership.MapsTo R.who (title a.val) ((bs s i).holdings.holding a).ownership)
      (_ : ∀ o ∈ os, o.holding.val < 3) (_ : ∀ o ∈ os, o.day.val = o.acquired.days)
      (_ : ∀ o ∈ os, o.pool.val < (lots.sleeves o.sleeve).index.pools.val.length) (lots' : Inheriting),
      lots.openLots os = Result.ok (core.result.Result.Ok (), lots') → Dated R lots slotOf b →
      ∃ (bs' : Fin 2 → ℕ → RustSpecBooks 2 Z) (slotOf' : Fin 2 → ℕ → Acct → ℕ → ℕ)
        (b' : Books J P (Fin N) Sec W) (k : J → P → Change),
        lots'.Stand bs' ∧ R.Agree slotOf' (fun s => (lots'.sleeves s).shards.length) bs' b' ∧
        b.run (openOps R base title os) = some (b', k) ∧ b'.holdings.cash = b.holdings.cash ∧
        (∀ a, a ≠ R.taxable → b'.holdings.holding a = base a) ∧
        (∀ s i, (bs' s i).holdings.holding = (bs s i).holdings.holding) ∧
        (∀ t, (lots'.sleeves t).index.purchase_pool = (lots.sleeves t).index.purchase_pool) ∧
        Dated R lots' slotOf' b' := by
  induction os with
  | nil =>
    intro lots bs st slotOf b ag hbase _ _ _ _ lots' h dt
    simp only [Inheriting.openLots, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨bs, slotOf, b, 0, st, ag, rfl, rfl, hbase, fun _ _ => rfl, fun _ => rfl, dt⟩
  | cons o rest ih =>
    intro lots bs st slotOf b ag hbase titled hold hday inside lots' h dt
    unfold Inheriting.openLots at h
    obtain ⟨⟨r1, lots1⟩, hr, h⟩ := bind_eq_ok' h
    cases r1 with
    | Err why => cases Prod.mk.inj (Result.ok_injective h) |>.1
    | Ok u =>
      cases u
      have ho := hold o (List.mem_cons_self ..)
      obtain ⟨bs1, slot1, b1, k1, st1, ag1, hrun1, hc1, hb1, hh1, hp1, dt1⟩ := open_step R lots bs st slotOf b ag o
        ⟨ho, inside o (List.mem_cons_self ..), hday o (List.mem_cons_self ..)⟩ base hbase
        (title o.holding.val) (titled _ _ (Acct.of o.holding) (by simpa [Acct.of] using ho)) lots1 hr dt
      obtain ⟨bs2, slot2, b2, k2, st2, ag2, hrun2, hc2, hb2, hh2, hp2, dt2⟩ := ih lots1 bs1 st1 slot1 b1 ag1 hb1
        (fun s i a ha => by rw [hh1 s i]; exact titled s i a ha)
        (fun x hx => hold x (List.mem_cons_of_mem _ hx)) (fun x hx => hday x (List.mem_cons_of_mem _ hx))
        (fun x hx => by
          rw [receiveLot_pools lots o _ lots1 hr]
          exact inside x (List.mem_cons_of_mem _ hx)) lots' h dt1
      refine ⟨bs2, slot2, b2, k1 + k2, st2, ag2, ?_, by rw [hc2, hc1], hb2,
        fun s i => (hh2 s i).trans (hh1 s i), fun t => (hp2 t).trans (hp1 t), dt2⟩
      have e : openOps R base title (o :: rest) = lotOps R base (title o.holding.val) o ++ openOps R base title rest := by
        simp [openOps]
      rw [e, Books.run_append, hrun1]
      simp [hrun2]

end All

/-- A block a sheltered account opens with: `shares` of `security`, acquired on `acquired`, at
`cost j` in each country `j`. -/
structure ShelterLot (J Sec : Type) (N : ℕ) where
  account : Fin N
  security : Sec
  acquired : Date
  shares : ℕ
  cost : J → ℕ

section Opening

variable {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}

/-- **Sleeve `s` is opened by `lots::open`** for the units `units` of its three holdings: its index and its
shards are those of the sleeve the constructor returned. -/
structure ShellOpening (lots0 : Inheriting) (s : Fin 2) (units : Array (Array U64 2#usize) 3#usize) : Prop where
  opened : ∃ (pools purchase : Usize) (sl : books.lots.Sleeve books.Books),
    books.lots.open ofBooks pools purchase units = Result.ok (some sl) ∧
      lots0.sleeves s = ⟨sl.index, sl.shards.slice⟩

/-- **The specification's operations of the taxable lots' opening**: the opening lots' (`openOps`), then
the taxable account retitled to `title 2`, the owners of the purchase holding named by the persons. -/
def taxableOps (R : Reading J P Sec N) (base : Fin N → Holding P) (title : ℕ → Ownership P)
    (os : List OpenLot) : List (Books.Op J P (Fin N) Sec) :=
  openOps R base title os ++ [Books.Op.retitle (Function.update base R.taxable (Holding.inCommon (title 2)))]

/-- The acquisitions of the sheltered blocks `xs`, each for nothing: the cash a sheltered account opens
with is its own. -/
def shelterOps (xs : List (ShelterLot J Sec N)) : List (Books.Op J P (Fin N) Sec) :=
  xs.map fun x => .acquire x.account x.security x.acquired x.shares 0 x.cost

/-- **The specification's operations of the opening**: the taxable lots' (`taxableOps`), then the
sheltered accounts' blocks `xs` (`shelterOps`). -/
def openingOps (R : Reading J P Sec N) (base : Fin N → Holding P) (title : ℕ → Ownership P)
    (os : List OpenLot) (xs : List (ShelterLot J Sec N)) : List (Books.Op J P (Fin N) Sec) :=
  taxableOps R base title os ++ shelterOps xs

/-- **The opening.** For the opening the shell performs and accepts, the real lots are in the invariant
(`LInv`: both sleeves stand for books, each sleeve's purchase pool is the household's `pool s`) and the
household's books after the taxable lots' operations (`taxableOps`: each lot's holding's owners, then
the purchase holding's, `title i` naming the owners of the `i`th holding by the persons) read them (`Rep`). The
shell facts it takes: each sleeve is what the constructor `lots::open` returned for the same units of the
three holdings (`ShellOpening`); the purchase pool of sleeve `s` is `pool s`; the
household's books are empty, their taxable account keyed by lot in the US and pooled in Canada; every
opening lot is named to a holding of the three and a pool of its sleeve's, dated by its day; and the
owners `title i` are the `i`th holding's units, named by the persons. -/
theorem opening_reads (R : Reading J P Sec N) (pool : Fin 2 → ℕ) (lots0 : Inheriting)
    (units : Array (Array U64 2#usize) 3#usize) (sh : ∀ s, ShellOpening lots0 s units)
    (hpool : ∀ s, (lots0.sleeves s).index.purchase_pool.val = pool s)
    (b0 : Books J P (Fin N) Sec W)
    (hus : b0.pools R.us (b0.holdings.wrapper R.taxable) = false)
    (hca : b0.pools R.canada (b0.holdings.wrapper R.taxable) = true)
    (hbr : b0.records = fun _ _ => Record.empty)
    (title : ℕ → Ownership P)
    (titled : ∀ i, i < 3 → (title i).owners = (titleOf (units.val[i]!)).map fun e => (R.who e.1, e.2))
    (os : List OpenLot) (hold : ∀ o ∈ os, o.holding.val < 3) (hday : ∀ o ∈ os, o.day.val = o.acquired.days)
    (inside : ∀ o ∈ os, o.pool.val < (lots0.sleeves o.sleeve).index.pools.val.length) (lots' : Inheriting)
    (h : lots0.openLots os = Result.ok (core.result.Result.Ok (), lots')) :
    (inheritingSpec (W := W) (Z := Acct) R pool).LInv lots' ∧
    ∃ (b' : Books J P (Fin N) Sec W) (k : J → P → Change),
      b0.run (taxableOps R b0.holdings.holding title os) = some (b', k) ∧
      (inheritingSpec (W := W) (Z := Acct) R pool).Rep lots' b' := by
  have small2 : (Acct.of books.lots.PURCHASE_HOLDING).val = 2 := by rw [purchase_eq]; simp [Acct.of]
  have each : ∀ s : Fin 2, ∃ b : RustSpecBooks 2 Acct, LotsInv (lots0.sleeves s).index (lots0.sleeves s).shards
      (fun _ => b) ∧ (∀ a, b.holdings.lots a = []) ∧ b.records = (fun _ _ => Record.empty) ∧
      ∀ a : Acct, a.val < 3 → (b.holdings.holding a).ownership.owners = titleOf (units.val[a.val]!) := by
    intro s
    obtain ⟨pools, purchase, sl, built, e⟩ := (sh s).opened
    obtain ⟨out, hout, post⟩ := spec_ok_val (open_spec pools purchase units)
    rw [built] at hout
    obtain rfl := Result.ok_injective hout
    obtain ⟨b, linv, hemp, hrec, htit, -⟩ := post sl rfl
    rw [e]
    exact ⟨b, linv, hemp, hrec, htit⟩
  choose bsh linv hemp hrec hown using each
  have st : lots0.Stand (fun s _ => bsh s) := fun s => linv s
  have ag : R.Agree (fun _ _ _ _ => 0) (fun s => (lots0.sleeves s).shards.length) (fun s _ => bsh s) b0 :=
    agree_empty R _ _ _ b0 (fun s _ a => hemp s a) (fun s _ => hrec s) hus hca hbr
  have maps : ∀ s (a : Acct), a.val < 3 →
      Ownership.MapsTo R.who (title a.val) ((bsh s).holdings.holding a).ownership := fun s a ha => by
    unfold Ownership.MapsTo
    rw [titled _ ha, hown s a ha]
  have dt0 : Dated R lots0 (fun _ _ _ _ => 0) b0 := by
    intro s t mem
    obtain ⟨blk, f, -, -⟩ := (st s).live t mem
    rw [hemp s] at f
    simp at f
  obtain ⟨bs', slotOf', b1, k, st', ag', hrun, -, -, hh, hp, dt'⟩ :=
    open_all R b0.holdings.holding title os lots0 _ st _ b0 ag (fun _ _ => rfl) (fun s _ => maps s)
      hold hday inside lots' h dt0
  have hpool' : ∀ s, (lots'.sleeves s).index.purchase_pool.val = pool s := fun s => by rw [hp s]; exact hpool s
  let b2 := b1.retitle (Function.update b0.holdings.holding R.taxable (Holding.inCommon (title 2)))
  have run2 : b1.run [Books.Op.retitle (Function.update b0.holdings.holding R.taxable (Holding.inCommon (title 2)))] =
      some (b2, 0 + 0) := by
    simp [Books.run, Books.step, b2, change_add_zero]
  refine ⟨⟨bs', st', hpool'⟩, b2, k + (0 + 0), ?_, ⟨bs', slotOf', st', ?_, ?_, dt'⟩⟩
  · rw [taxableOps, Books.run_append, hrun]
    simp [run2]
  · exact ag'.congr (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl rfl rfl rfl
  · intro s
    have e1 : (b2.holdings.holding R.taxable) = Holding.inCommon (title 2) := by simp [b2, Books.retitle]
    rw [e1]
    refine Ownership.MapsTo.parts ?_
    show Ownership.MapsTo R.who (title 2) ((bs' s (pool s / 8)).holdings.holding (Acct.of books.lots.PURCHASE_HOLDING)).ownership
    have m := maps s (Acct.of books.lots.PURCHASE_HOLDING) (by omega)
    rw [small2] at m
    rw [hh s]
    exact m

end Opening

end Merrillfront.Simulator.Ledger.Lots
