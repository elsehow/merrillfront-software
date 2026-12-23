module

public import Merrillfront.Simulator.Ledger.LotsBequest
public import Merrillfront.Simulator.Ledger.Sleeves

/-!
# The taxable lots' units and purchases, for the real sleeves

The shell's `Taxable` lots (`Lots for Taxable`) reach the sleeve's `lots::sell_listed` and
`lots::buy_units` at the month's exchange rate and date. Here that is the model `inheritingLots`, with
the listed sale left as a parameter (it is another proof's). The units of sleeve `s` are the index's
totals of the two owners.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger

variable {W Z : Type}

/-- The share units sleeve `s` holds: both owners' units in its index's totals. -/
def inheritingUnits (lots : Inheriting) (s : ℕ) : ℕ :=
  if h : s < 2 then ((lots.sleeves ⟨s, h⟩).index.totals.val[0]!).1.val +
    ((lots.sleeves ⟨s, h⟩).index.totals.val[1]!).1.val else 0

/-- The real taxable lots as the postings reach them: `lots::buy_units` of the sleeve's index and
shards at the month's exchange rate and day; the listed sale is `listed`. -/
def inheritingLots
    (listed : Inheriting → Usize → Slice books.lots.Pick → U64 → Result (Option U64 × Inheriting)) :
    books.postings.Lots Inheriting where
  sell_listed := listed
  buy_units lots s units q charge :=
    if h : s.val < 2 then do
      let (r, index', shards') ← books.lots.buy_units intake poolBook (lots.sleeves ⟨s.val, h⟩).index
        (lots.sleeves ⟨s.val, h⟩).shards units q charge lots.fx lots.day
      Result.ok (r, { lots with sleeves := Function.update lots.sleeves ⟨s.val, h⟩ ⟨index', shards'⟩ })
    else Result.fail Error.panic

theorem inheritingUnits_eq {lots : Inheriting} {bs : Fin 2 → ℕ → RustSpecBooks 2 Z} (st : lots.Stand bs)
    {s : ℕ} (hs : s < 2) :
    inheritingUnits lots s = sleeveTotal (bs ⟨s, hs⟩) (lots.sleeves ⟨s, hs⟩).shards.length := by
  simp only [inheritingUnits, hs, ↓reduceDIte]
  rw [sleeveTotal_eq (st ⟨s, hs⟩), totals_units (st ⟨s, hs⟩) 0 (by omega), totals_units (st ⟨s, hs⟩) 1 (by omega)]

theorem inheriting_bound {lots : Inheriting} (h : ∃ bs : Fin 2 → ℕ → RustSpecBooks 2 Z, lots.Stand bs)
    (s : ℕ) (hs : s < 2) : inheritingUnits lots s ≤ top := by
  obtain ⟨bs, st⟩ := h
  rw [inheritingUnits_eq st hs]
  exact total_units_le (st ⟨s, hs⟩)

theorem bind_eq_ok' {α β : Type} {x : Result α} {f : α → Result β} {y : β} (h : Std.bind x f = Result.ok y) :
    ∃ v, x = Result.ok v ∧ f v = Result.ok y := by
  cases x with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis e k => rw [bind_vis] at h; exact absurd h vis_not_ok
  | div => rw [bind_div] at h; exact absurd h div_not_ok

theorem index_mut_back {α : Type} {v : Slice α} {i : Usize} {x : α} {back : α → Slice α}
    (h : Slice.index_mut_usize v i = Result.ok (x, back)) : back = Slice.set v i := by
  unfold Slice.index_mut_usize at h
  obtain ⟨a, -, h⟩ := bind_eq_ok' h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

/-- A receipt keeps the number of shards. -/
theorem receive_len {S : Type} (I1 : books.lots.Intake S) (I2 : books.lots.PoolBook S)
    (index : books.lots.Index) (records : Slice S) (holding pool : Usize) (day q : U64)
    (basis : Array U64 2#usize) (cost : U64) (r : core.result.Result Unit Str) (index' : books.lots.Index)
    (records' : Slice S)
    (h : books.lots.receive I1 I2 index records holding pool day q basis cost = Result.ok (r, index', records')) :
    records'.length = records.length := by
  have fin : ∀ (r0 : core.result.Result Unit Str) (i0 : books.lots.Index) (rs : Slice S),
      (Result.ok (r0, i0, rs) : Result _) = Result.ok (r, index', records') → rs.length = records'.length := by
    intro r0 i0 rs e
    simp only [Result.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨-, -, rfl⟩ := e
    rfl
  unfold books.lots.receive at h
  split at h
  · exact (fin _ _ _ h).symm
  split at h
  · exact (fin _ _ _ h).symm
  obtain ⟨i, -, h⟩ := bind_eq_ok' h
  split at h
  · exact (fin _ _ _ h).symm
  obtain ⟨i1, -, h⟩ := bind_eq_ok' h
  split at h
  · exact (fin _ _ _ h).symm
  obtain ⟨⟨i2, i3⟩, -, h⟩ := bind_eq_ok' h
  obtain ⟨⟨i4, i5⟩, -, h⟩ := bind_eq_ok' h
  obtain ⟨b, -, h⟩ := bind_eq_ok' h
  split at h
  · obtain ⟨i6, -, h⟩ := bind_eq_ok' h
    obtain ⟨b1, -, h⟩ := bind_eq_ok' h
    split at h
    · obtain ⟨i7, -, h⟩ := bind_eq_ok' h
      split at h
      · exact (fin _ _ _ h).symm
      · obtain ⟨i8, -, h⟩ := bind_eq_ok' h
        obtain ⟨t, -, h⟩ := bind_eq_ok' h
        obtain ⟨slot, -, h⟩ := bind_eq_ok' h
        obtain ⟨⟨t1, back⟩, hv, h⟩ := bind_eq_ok' h
        obtain ⟨t2, -, h⟩ := bind_eq_ok' h
        obtain ⟨index1, -, h⟩ := bind_eq_ok' h
        obtain ⟨i9, -, h⟩ := bind_eq_ok' h
        obtain ⟨lk, -, h⟩ := bind_eq_ok' h
        obtain ⟨at', -, h⟩ := bind_eq_ok' h
        have hb := index_mut_back hv
        dsimp only at h
        split at h
        · obtain ⟨v, -, h⟩ := bind_eq_ok' h
          have := fin _ _ _ h
          rw [← this, hb]; simp
        · obtain ⟨v, -, h⟩ := bind_eq_ok' h
          have := fin _ _ _ h
          rw [← this, hb]; simp
    · exact (fin _ _ _ h).symm
  · exact (fin _ _ _ h).symm

theorem refresh_frame {S : Type} (I2 : books.lots.PoolBook S) (index : books.lots.Index) (records : Slice S)
    (pool : Usize) (o : books.lots.Index) (h : books.lots.refresh I2 index records pool = Result.ok o) :
    o.purchase_pool = index.purchase_pool ∧ o.pools.val.length = index.pools.val.length := by
  unfold books.lots.refresh at h
  obtain ⟨⟨a, back⟩, hv, h⟩ := bind_eq_ok' h
  obtain ⟨⟨a1, a2⟩, -, h⟩ := bind_eq_ok' h
  have hlen : ∀ x, (back x).val.length = index.pools.val.length := by
    intro x
    unfold alloc.vec.Vec.index_mut at hv
    obtain ⟨⟨o1, back0⟩, hv2, hv3⟩ := bind_eq_ok' hv
    have e0 : back0 = Slice.set index.pools.slice pool := by
      apply index_mut_back (x := o1)
      simpa [core.slice.index.SliceIndexUsizeSlice] using hv2
    simp only [pure, Result.ok.injEq, Prod.mk.injEq] at hv3
    obtain ⟨-, rfl⟩ := hv3
    rw [e0]
    exact Slice.set_length _ _ _
  simp at h
  rw [← h]
  exact ⟨rfl, hlen a1⟩

/-- A receipt keeps the purchase pool and the number of pools. -/
theorem receive_frame {S : Type} (I1 : books.lots.Intake S) (I2 : books.lots.PoolBook S)
    (index : books.lots.Index) (records : Slice S) (holding pool : Usize) (day q : U64)
    (basis : Array U64 2#usize) (cost : U64) (r : core.result.Result Unit Str) (index' : books.lots.Index)
    (records' : Slice S)
    (h : books.lots.receive I1 I2 index records holding pool day q basis cost = Result.ok (r, index', records')) :
    index'.purchase_pool = index.purchase_pool ∧ index'.pools.val.length = index.pools.val.length := by
  have fin : ∀ (r0 : core.result.Result Unit Str) (i0 : books.lots.Index) (rs : Slice S),
      (Result.ok (r0, i0, rs) : Result _) = Result.ok (r, index', records') → i0 = index' := by
    intro r0 i0 rs e
    simp only [Result.ok.injEq, Prod.mk.injEq] at e
    exact e.2.1
  unfold books.lots.receive at h
  split at h
  · rw [← fin _ _ _ h]; exact ⟨rfl, rfl⟩
  split at h
  · rw [← fin _ _ _ h]; exact ⟨rfl, rfl⟩
  obtain ⟨i, -, h⟩ := bind_eq_ok' h
  split at h
  · rw [← fin _ _ _ h]; exact ⟨rfl, rfl⟩
  obtain ⟨i1, -, h⟩ := bind_eq_ok' h
  split at h
  · rw [← fin _ _ _ h]; exact ⟨rfl, rfl⟩
  obtain ⟨⟨i2, i3⟩, -, h⟩ := bind_eq_ok' h
  obtain ⟨⟨i4, i5⟩, -, h⟩ := bind_eq_ok' h
  obtain ⟨b, -, h⟩ := bind_eq_ok' h
  split at h
  · obtain ⟨i6, -, h⟩ := bind_eq_ok' h
    obtain ⟨b1, -, h⟩ := bind_eq_ok' h
    split at h
    · obtain ⟨i7, -, h⟩ := bind_eq_ok' h
      split at h
      · rw [← fin _ _ _ h]; exact ⟨rfl, rfl⟩
      · obtain ⟨i8, -, h⟩ := bind_eq_ok' h
        obtain ⟨t, -, h⟩ := bind_eq_ok' h
        obtain ⟨slot, -, h⟩ := bind_eq_ok' h
        obtain ⟨⟨t1, back⟩, hv, h⟩ := bind_eq_ok' h
        obtain ⟨t2, -, h⟩ := bind_eq_ok' h
        obtain ⟨index1, hr, h⟩ := bind_eq_ok' h
        obtain ⟨i9, -, h⟩ := bind_eq_ok' h
        obtain ⟨lk, -, h⟩ := bind_eq_ok' h
        obtain ⟨at', -, h⟩ := bind_eq_ok' h
        have hp := refresh_frame _ _ _ _ _ hr
        dsimp only at h
        split at h
        · obtain ⟨v, -, h⟩ := bind_eq_ok' h
          rw [← fin _ _ _ h]; exact hp
        · obtain ⟨v, -, h⟩ := bind_eq_ok' h
          rw [← fin _ _ _ h]; exact hp
    · rw [← fin _ _ _ h]; exact ⟨rfl, rfl⟩
  · rw [← fin _ _ _ h]; exact ⟨rfl, rfl⟩

/-- The lots after sleeve `s` has its index and shards replaced. -/
def Inheriting.withSleeve (lots : Inheriting) (s : Fin 2) (index : books.lots.Index) (shards : Slice books.Books) :
    Inheriting := { lots with sleeves := Function.update lots.sleeves s ⟨index, shards⟩ }

theorem Inheriting.withSleeve_self (lots : Inheriting) (s : Fin 2) :
    lots.withSleeve s (lots.sleeves s).index (lots.sleeves s).shards = lots := by
  unfold Inheriting.withSleeve
  have : (⟨(lots.sleeves s).index, (lots.sleeves s).shards⟩ : Sleeve) = lots.sleeves s := rfl
  rw [this, Function.update_eq_self]

/-- **What a receipt into a sleeve's purchase pool did**, from books `bs` the real lots stand for:
`receive` returned `(r, index', shards')` as `ReceivePost` says, and the sleeve keeps the new index and
shards. Either it refused and nothing changed, or it is exactly one acquisition in the shard of the
purchase pool, of the units received, paying nothing from the shard and costing the basis in the two
countries; the real lots afterwards stand for the books after that acquisition, hold that many units
more in this sleeve and the same in the other, and have the same shards. Both purchases of the sleeve,
by cents and by units, end in this receipt. -/
theorem received_outcome (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (st : lots.Stand bs)
    (s : Usize) (hs : s.val < 2) {acquired : Date} {q : U64} {basis : Std.Array U64 2#usize}
    {r : core.result.Result Unit Str} {index' : books.lots.Index} {shards' : Slice books.Books}
    (hlen : shards'.length = (lots.sleeves ⟨s.val, hs⟩).shards.length)
    (post : ReceivePost (lots.sleeves ⟨s.val, hs⟩).index (lots.sleeves ⟨s.val, hs⟩).shards (bs ⟨s.val, hs⟩)
      2#usize (lots.sleeves ⟨s.val, hs⟩).index.purchase_pool acquired q basis (r, index', shards')) :
    (lots.withSleeve ⟨s.val, hs⟩ index' shards' = lots ∧ ∃ why, r = core.result.Result.Err why) ∨
    (r = core.result.Result.Ok () ∧ 0 < q.val ∧
      ∃ (closing : RustSpecBooks 2 Z) (changes : Fin 2 → ℕ → Change),
        (lots.sleeves ⟨s.val, hs⟩).index.purchase_pool.val / 8 < (lots.sleeves ⟨s.val, hs⟩).shards.length ∧
        (bs ⟨s.val, hs⟩ ((lots.sleeves ⟨s.val, hs⟩).index.purchase_pool.val / 8)).acquire
            (Acct.of books.lots.PURCHASE_HOLDING) (lots.sleeves ⟨s.val, hs⟩).index.purchase_pool.val acquired
            q.val 0 (fun j => (basis.val[j.val]!).val) = some (closing, changes) ∧
        (lots.withSleeve ⟨s.val, hs⟩ index' shards').Stand (Function.update bs ⟨s.val, hs⟩
          (Function.update (bs ⟨s.val, hs⟩) ((lots.sleeves ⟨s.val, hs⟩).index.purchase_pool.val / 8) closing)) ∧
        (∀ t : Fin 2, t ≠ ⟨s.val, hs⟩ → (lots.withSleeve ⟨s.val, hs⟩ index' shards').sleeves t = lots.sleeves t) ∧
        ((lots.withSleeve ⟨s.val, hs⟩ index' shards').sleeves ⟨s.val, hs⟩).shards.length =
          (lots.sleeves ⟨s.val, hs⟩).shards.length ∧
        inheritingUnits (lots.withSleeve ⟨s.val, hs⟩ index' shards') s.val = inheritingUnits lots s.val + q.val ∧
        (∀ t, t < 2 → t ≠ s.val → inheritingUnits (lots.withSleeve ⟨s.val, hs⟩ index' shards') t =
          inheritingUnits lots t) ∧
        ∀ t ∈ ((lots.withSleeve ⟨s.val, hs⟩ index' shards').sleeves ⟨s.val, hs⟩).index.lots.val,
          t ∈ (lots.sleeves ⟨s.val, hs⟩).index.lots.val ∨ (t.holding = books.lots.PURCHASE_HOLDING ∧
            t.pool = (lots.sleeves ⟨s.val, hs⟩).index.purchase_pool ∧
            t.slot.val = ((bs ⟨s.val, hs⟩ ((lots.sleeves ⟨s.val, hs⟩).index.purchase_pool.val / 8)).holdings.lots
              (Acct.of books.lots.PURCHASE_HOLDING)).length ∧ t.metadata.day.val = acquired.days)) := by
  have st0 := st ⟨s.val, hs⟩
  rcases post with ⟨-, why, hr, h1, h2⟩ | ⟨notRef, hr, closing, changes, blk, acq, -, lotAt, hsec, htot, hw01, linv, hrec, htot1, htot2, hnew⟩
  · simp only at hr h1 h2
    subst h1 h2
    exact Or.inl ⟨Inheriting.withSleeve_self lots _, why, hr⟩
  · simp only at hr
    have pos : 0 < q.val := Nat.pos_of_ne_zero fun h0 => notRef (Or.inl h0)
    have hw : (lots.withSleeve ⟨s.val, hs⟩ index' shards').sleeves ⟨s.val, hs⟩ = ⟨index', shards'⟩ := by
      simp [Inheriting.withSleeve]
    have hn : ∀ t : Fin 2, t ≠ ⟨s.val, hs⟩ → (lots.withSleeve ⟨s.val, hs⟩ index' shards').sleeves t = lots.sleeves t := by
      intro t ht; simp [Inheriting.withSleeve, Function.update_of_ne ht]
    refine Or.inr ⟨hr, pos, closing, changes, st0.routed _ st0.purchase, ?_, ?_, hn, ?_, ?_, ?_, ?_⟩
    · rw [purchase_eq]; exact acq
    · intro t
      by_cases ht : t = ⟨s.val, hs⟩
      · subst ht
        rw [hw]
        simpa using linv
      · rw [Function.update_of_ne ht, hn t ht]; exact st t
    · rw [hw]; simpa using hlen
    · have hs0 := htot1 0 (by omega)
      have hs1 := htot1 1 (by omega)
      simp only [inheritingUnits, hs, ↓reduceDIte, hw]
      simp only at hs0 hs1
      omega
    · intro t ht hne
      simp only [inheritingUnits, ht, ↓reduceDIte]
      rw [hn ⟨t, ht⟩ (fun e => hne (by simpa using congrArg Fin.val e))]
    · rw [hw, purchase_eq]
      exact hnew

/-- **A lot received keeps every lot dated as its block.** The lots stood for `bs`, and the household's
books `b` read them with every lot dated as its block; the household's taxable account then took one
block `blk`, acquired on `date`, at its end, and the lots after are as before but in sleeve `s`, whose
lots are the old ones and lots dated on `date` in slot `n` (the number of the shard's lots of the
account `a`, before) of the account `a` in shard `i`. Then with that slot read as the new block
(`extendSlot`) every lot after is dated as its block. -/
theorem Dated.extend {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    {R : Reading J P Sec N} {lots lots' : Inheriting} {bs : Fin 2 → ℕ → RustSpecBooks 2 Z}
    {slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ} {b b' : Books J P (Fin N) Sec W}
    (dt : Dated R lots slotOf b) (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b)
    (st : lots.Stand bs) {s : Fin 2} {i : ℕ} {a : Acct} {date : Date} {blk : Block P Sec}
    (hblk : blk.acquired = date) (hbl : b'.holdings.lots R.taxable = b.holdings.lots R.taxable ++ [some blk])
    (hother : ∀ t : Fin 2, t ≠ s → lots'.sleeves t = lots.sleeves t)
    (hnew : ∀ t ∈ (lots'.sleeves s).index.lots.val, t ∈ (lots.sleeves s).index.lots.val ∨
      (t.pool.val / 8 = i ∧ Acct.of t.holding = a ∧ t.slot.val = ((bs s i).holdings.lots a).length ∧
        t.metadata.day.val = date.days)) :
    Dated R lots' (Reading.extendSlot slotOf s i a ((bs s i).holdings.lots a).length
      (b.holdings.lots R.taxable).length) b' := by
  have old : ∀ s' (t : books.lots.Ticket books.lots.Scheduling), t ∈ (lots.sleeves s').index.lots.val →
      ∀ y : Block P Sec, (b'.holdings.lots R.taxable)[Reading.extendSlot slotOf s i a
          ((bs s i).holdings.lots a).length (b.holdings.lots R.taxable).length s' (t.pool.val / 8)
          (Acct.of t.holding) t.slot.val]? = some (some y) → y.acquired.days = t.metadata.day.val := by
    intro s' t mem y hy
    obtain ⟨blk0, f0, -, -⟩ := (st s').live t mem
    have l0 := (List.getElem?_eq_some_iff.mp f0).1
    have ne : Reading.extendSlot slotOf s i a ((bs s i).holdings.lots a).length (b.holdings.lots R.taxable).length
        s' (t.pool.val / 8) (Acct.of t.holding) t.slot.val = slotOf s' (t.pool.val / 8) (Acct.of t.holding)
          t.slot.val := by
      unfold Reading.extendSlot
      split_ifs with c
      · obtain ⟨rfl, e1, e2, e3⟩ := c
        rw [e1, e2, e3] at l0
        exact absurd l0 (Nat.lt_irrefl _)
      · rfl
    rw [ne] at hy
    have lt := ag.slot_lt s' _ _ _ ((st s').ticketShard t mem).1 l0
    rw [hbl, List.getElem?_append_left lt] at hy
    exact dt s' t mem y hy
  intro s' t mem y hy
  by_cases e : s' = s
  · subst e
    rcases hnew t mem with hold | ⟨h1, h2, h3, h4⟩
    · exact old _ t hold y hy
    · have at_ : Reading.extendSlot slotOf s' i a ((bs s' i).holdings.lots a).length
          (b.holdings.lots R.taxable).length s' (t.pool.val / 8) (Acct.of t.holding) t.slot.val =
          (b.holdings.lots R.taxable).length := by
        unfold Reading.extendSlot
        simp only [h1, h2, h3, and_self, ↓reduceIte]
      rw [at_, hbl, List.getElem?_append_right le_rfl, Nat.sub_self] at hy
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
      subst hy
      rw [hblk, h4]
  · rw [hother s' e] at mem
    exact old s' t mem y hy

/-- **The household's entry for a receipt into a sleeve's purchase pool.** The real lots stood for `bs`
and the household's books `b` read them; the sleeve's purchase pool took one acquisition of `u` units,
and the lots after stand for the books after it. Then, when the taxable account's cash covers `paid`,
the household's entry is one `acquire` of the `u` units in the taxable account, of the sleeve's
security, paying `paid`: it replays on `b` to books that read the lots after, with the taxable
account's cash `paid` less and the other accounts' cash as it was. -/
theorem received_entries {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    (R : Reading J P Sec N) (pool : Fin 2 → ℕ) {lots lots' : Inheriting}
    {bs : Fin 2 → ℕ → RustSpecBooks 2 Z} {slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ}
    {b : Books J P (Fin N) Sec W} (st : lots.Stand bs)
    (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b)
    (own : ∀ s, Ownership.MapsParts R.who (b.holdings.holding R.taxable).ownership
      ((bs s (pool s / 8)).holdings.holding (Acct.of books.lots.PURCHASE_HOLDING)).ownership)
    (hlpool : ∀ t, (lots.sleeves t).index.purchase_pool.val = pool t)
    (s : Usize) (hs : s.val < 2) {date : Date} {u paid : ℕ} {cost : Fin 2 → ℕ}
    {closing : RustSpecBooks 2 Z} {changes : Fin 2 → ℕ → Change}
    (hlt : (lots.sleeves ⟨s.val, hs⟩).index.purchase_pool.val / 8 < (lots.sleeves ⟨s.val, hs⟩).shards.length)
    (acq : (bs ⟨s.val, hs⟩ ((lots.sleeves ⟨s.val, hs⟩).index.purchase_pool.val / 8)).acquire
        (Acct.of books.lots.PURCHASE_HOLDING) (lots.sleeves ⟨s.val, hs⟩).index.purchase_pool.val date u 0 cost =
      some (closing, changes))
    (st' : lots'.Stand (Function.update bs ⟨s.val, hs⟩ (Function.update (bs ⟨s.val, hs⟩)
      ((lots.sleeves ⟨s.val, hs⟩).index.purchase_pool.val / 8) closing)))
    (hother : ∀ t : Fin 2, t ≠ ⟨s.val, hs⟩ → lots'.sleeves t = lots.sleeves t)
    (hlen : (lots'.sleeves ⟨s.val, hs⟩).shards.length = (lots.sleeves ⟨s.val, hs⟩).shards.length)
    (hcash : paid ≤ b.holdings.cash R.taxable) (dt : Dated R lots slotOf b)
    (hnew : ∀ t ∈ (lots'.sleeves ⟨s.val, hs⟩).index.lots.val,
      t ∈ (lots.sleeves ⟨s.val, hs⟩).index.lots.val ∨ (t.holding = books.lots.PURCHASE_HOLDING ∧
        t.pool = (lots.sleeves ⟨s.val, hs⟩).index.purchase_pool ∧
        t.slot.val = ((bs ⟨s.val, hs⟩ ((lots.sleeves ⟨s.val, hs⟩).index.purchase_pool.val / 8)).holdings.lots
          (Acct.of books.lots.PURCHASE_HOLDING)).length ∧ t.metadata.day.val = date.days)) :
    ∃ (b' : Books J P (Fin N) Sec W) (k : J → P → Change),
      b.run [Books.Op.acquire R.taxable ((inheritingSpec (W := W) (Z := Z) R pool).sleeve ⟨s.val, hs⟩) date
          u paid (R.proceeds cost)] = some (b', k) ∧
      (inheritingSpec (W := W) (Z := Z) R pool).Rep lots' b' ∧
      b'.holdings.cash R.taxable + paid = b.holdings.cash R.taxable ∧
      ∀ a, a ≠ R.taxable → b'.holdings.cash a = b.holdings.cash a := by
  set sl := (lots.sleeves ⟨s.val, hs⟩) with hsl
  have hpool : sl.index.purchase_pool.val = pool ⟨s.val, hs⟩ := hlpool _
  have hown := own ⟨s.val, hs⟩
  rw [← hpool] at hown
  have hoksh : ∃ raw, sl.shards.val[sl.index.purchase_pool.val / 8]? = some raw :=
    ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨raw, hraw⟩ := hoksh
  have ok := (st ⟨s.val, hs⟩).shard _ raw hraw
  have small : (Acct.of books.lots.PURCHASE_HOLDING).val < 3 := by
    rw [purchase_eq]; simp [Acct.of]
  obtain ⟨b', k', ⟨hstep, ag', hcc, hbc, hq⟩, hbhold, hchold, blk, hblk, hbl⟩ := ag.acquire (s := ⟨s.val, hs⟩)
    (i := sl.index.purchase_pool.val / 8) hlt (a := Acct.of books.lots.PURCHASE_HOLDING)
    (sec := sl.index.purchase_pool.val) (date := date) (shares := u) (paid := 0) (paidH := paid)
    (cost := cost) (c := closing) (ch := changes) acq rfl
    ⟨ok.lotKeyed _ small, ok.pooled _ small⟩ (ok.owned _ small) (hown) hcash
  have hcnt : (fun s' => (lots'.sleeves s').shards.length) = fun s' => (lots.sleeves s').shards.length := by
    funext t
    by_cases ht : t = ⟨s.val, hs⟩
    · subst ht; exact hlen
    · rw [hother t ht]
  refine ⟨b', k' + 0, ?_, ⟨Reading.setShard bs ⟨s.val, hs⟩ (sl.index.purchase_pool.val / 8) closing,
    Reading.extendSlot slotOf ⟨s.val, hs⟩ (sl.index.purchase_pool.val / 8) (Acct.of books.lots.PURCHASE_HOLDING)
      ((bs ⟨s.val, hs⟩ (sl.index.purchase_pool.val / 8)).holdings.lots (Acct.of books.lots.PURCHASE_HOLDING)).length
      (b.holdings.lots R.taxable).length, st', ?_, ?_, ?_⟩, ?_, ?_⟩
  · have : (inheritingSpec (W := W) (Z := Z) R pool).sleeve ⟨s.val, hs⟩ = R.secOf ⟨s.val, hs⟩ sl.index.purchase_pool.val := by
      simp only [inheritingSpec]
      rw [hpool]
    rw [this]
    simp only [Books.run]
    rw [hstep]
    rfl
  · rw [hcnt]; exact ag'
  · intro t
    rw [hbhold, Reading.setShard_apply]
    split_ifs with e
    · obtain ⟨he1, he⟩ := e
      subst he1
      rw [hchold, ← he]
      exact own _
    · exact own t
  · exact dt.extend ag st hblk hbl hother fun t mem => (hnew t mem).imp_right fun ⟨h1, h2, h3, h4⟩ =>
      ⟨by rw [h2], by rw [h1], h3, h4⟩
  · rw [hbc]; simp only [Function.update_self]; omega
  · intro a ha
    rw [hbc, Function.update_of_ne ha]

end Merrillfront.Simulator.Ledger.Lots
