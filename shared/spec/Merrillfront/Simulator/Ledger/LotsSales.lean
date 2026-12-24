module

public import Merrillfront.Simulator.Ledger.LotsSellLoop
public import Merrillfront.Simulator.Ledger.LotsBequest
public import Merrillfront.Simulator.Ledger.TieBasket

/-!
# The rows of a listed sale, as the specification's parts of its sales

The real lots record a row for each owner of each lot sold (`rowsFor`, in the order sold); the
specification records each owner's part of each sale (`salesSold`, in the order the pieces run, shard
by shard). Here each row is the part's, its gains held to the range (`sold_row`), shard by shard
(`Agree.runSold`), and so the rows a sale adds are, up to their order, the rows of its parts
(`sold_rows`).
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month Reading

variable {J P Sec W Z : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
  {R : Reading J P Sec N}

/-- **One lot's row is its owner's part of the sale**: the household's sale out of the block `y`,
whose changes for each owner are the lot's (`ch`), records for owner `d` the part whose gains, counted
as the lots count them (`rowsEx`) and held to the range, are the lot's row; an owner with no part of
the block has neither. -/
theorem sold_row {b b1 b1' : Books J P (Fin N) Sec W} {slot shares paid fx : ℕ} {kid ke : J → P → Change}
    {y : Block P Sec} (hy : (b.holdings.lots R.taxable)[slot]? = some (some y))
    (hid : b.sell R.taxable slot shares paid (fun _ x => x) = some (b1, kid))
    (he : b.sell R.taxable slot shares paid (rowsEx R fx) = some (b1', ke)) (fx0 : fx ≠ 0)
    (date : Date) {ch : Fin 2 → ℕ → Change}
    (hq : ∀ (j : Fin 2) d, d < 2 → kid (R.country j) (R.who d) = ch j d) {d : ℕ} (hd : d < 2) (t : ℕ) :
    soldRows R.us R.canada t (Books.soldOf date R.taxable y ke (R.who d)) =
      rowsFor fx (if Books.heldLong y date then 1 else 0) ch d t := by
  obtain ⟨y1, pos, hy1, -, -, -, -, -, -, -, hk1⟩ := Books.sell_inv hid
  obtain ⟨y2, pos2, hy2, -, -, -, -, -, -, -, hk2⟩ := Books.sell_inv he
  rw [hy] at hy1 hy2
  obtain rfl := Option.some.inj (Option.some.inj hy1)
  obtain rfl := Option.some.inj (Option.some.inj hy2)
  have c0 := hq 0 d hd
  have c1 := hq 1 d hd
  rw [hk1, R.country_zero] at c0
  rw [hk1, R.country_one] at c1
  unfold rowsFor changeRow
  rw [← c0, ← c1]
  have ex_us : rowsEx R fx R.us = fun x => x := by
    simp [rowsEx, Reading.proceeds, R.us_ne_canada]
  have ex_ca : rowsEx R fx R.canada = fun x => (convertV x fx).getD top := by
    simp [rowsEx, Reading.proceeds]
  have tk : y.taken shares pos2 = y.taken shares pos := rfl
  simp only [Books.soldOf, sellChange, hk2, tk]
  by_cases w : y.owners.weightOf (R.who d) = 0
  · have w' : (y.taken shares pos).owners.weightOf (R.who d) = 0 := by
      rw [Block.taken, Ownership.weightOf_apportion]
      exact Ownership.partOf_eq_zero _ _ _ w
    have p0 := Ownership.partOf_eq_zero _ paid _ w'
    simp only [w', p0, Record.take_zero, Option.getD_none, w, lt_irrefl, ↓reduceIte, soldRows,
      List.filterMap_nil, convert_nothing fx0, Option.getD_some]
    simp [gainOf_nothing]
  · have pos' : 0 < y.owners.weightOf (R.who d) := Nat.pos_of_ne_zero w
    simp only [pos', ↓reduceIte, soldRows, List.filterMap_cons, List.filterMap_nil, ex_us, ex_ca]
    generalize ((((b.records R.us (R.who d)).take (b.keyOf R.taxable slot y.security R.us)
      ((y.taken shares pos).owners.weightOf (R.who d))).getD (b.records R.us (R.who d), 0)).2) = cu
    generalize ((((b.records R.canada (R.who d)).take (b.keyOf R.taxable slot y.security R.canada)
      ((y.taken shares pos).owners.weightOf (R.who d))).getD (b.records R.canada (R.who d), 0)).2) = cc
    have e1 : ∀ pt : ℕ, (((pt : ℤ) - ((pt : ℤ) - cu)).toNat) = cu := fun pt => by omega
    have e2 : ∀ pt : ℕ, (((pt : ℤ) - ((pt : ℤ) - cc)).toNat) = cc := fun pt => by omega
    simp only [e1, e2, Year.gainOf]
    by_cases ht : t = (if Books.heldLong y date then 1 else 0)
    · subst ht
      split_ifs <;> simp_all
    · have ht' : ¬ (if Books.heldLong y date then 1 else 0) = t := fun e => ht e.symm
      simp [ht, ht']

/-- The household's piece of a lot sold of the sleeve `s`: the household's slot for the lot's, the
same shares and cents. -/
def Sold.piece (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (s : Fin 2) (x : Sold) : Piece :=
  ⟨slotOf s (x.ticket.pool.val / 8) (Acct.of x.ticket.holding) x.ticket.slot.val, x.shares, x.proceeds⟩

/-- The parts of two runs of sales of pieces are the first's, then the second's from the books the
first left. -/
theorem salesSold_append (date : Date) (e : J → ℕ → ℕ) (a : Fin N) (l1 l2 : List Piece)
    (b b1 : Books J P (Fin N) Sec W) (k : J → P → Change) (hrun : b.run (sellOps a e l1) = some (b1, k)) :
    TieBasket.salesSold date e (asSells a (l1 ++ l2)) b =
      fun m => TieBasket.salesSold date e (asSells a l1) b m ++ TieBasket.salesSold date e (asSells a l2) b1 m := by
  rw [asSells, List.map_append]
  exact TieBasket.salesSold_append date e _ _ b b1 k (by simpa [sellOps, asSells, Function.comp_def] using hrun)

variable {slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ} {cnt : Fin 2 → ℕ} {bs : Fin 2 → ℕ → RustSpecBooks 2 Z}

omit [DecidableEq J] in
/-- A sale keeps every block's date: what the books held, in every slot of the account, is held
from the same day after it, if at all. -/
theorem sell_keeps_long {b b1 : Books J P (Fin N) Sec W} {a : Fin N} {slot shares paid : ℕ}
    {pr : J → ℕ → ℕ} {k : J → P → Change} (h : b.sell a slot shares paid pr = some (b1, k)) (date : Date)
    {held : Block P Sec} (found : (b.holdings.lots a)[slot]? = some (some held)) (n : ℕ) (y : Block P Sec)
    (hy : (b1.holdings.lots a)[n]? = some (some y)) :
    ∃ y0, (b.holdings.lots a)[n]? = some (some y0) ∧ Books.heldLong y date = Books.heldLong y0 date := by
  obtain ⟨held', -, found', -, hl, -⟩ := Books.sell_inv h
  rw [found] at found'
  obtain rfl := Option.some.inj (Option.some.inj found')
  rw [hl, Function.update_self] at hy
  by_cases e : n = slot
  · subst e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1] at hy
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp (Option.some.inj hy)
    exact ⟨held, found, rfl⟩
  · rw [List.getElem?_set_ne (Ne.symm e)] at hy
    exact ⟨y, hy, rfl⟩

/-- **A shard's lots sold are the household's parts of its pieces' sales**, row for row in the order
sold: each lot sold is a sale of its household slot, whose parts, counted as the lots count them, are
the lot's rows (`sold_row`), each held long-term exactly when its lot is. -/
theorem Agree.runSold {s : Fin 2} {i : ℕ} (hi : i < cnt s) {fx : ℕ} (fx0 : fx ≠ 0) (date : Date) :
    ∀ (xs : List Sold) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (b : Books J P (Fin N) Sec W)
      (c : RustSpecBooks 2 Z), R.Agree slotOf cnt bs b → Replays (bs s i) xs c →
      (∀ x ∈ xs, x.ticket.pool.val / 8 = i) →
      (∀ x ∈ xs, ∀ y, (b.holdings.lots R.taxable)[(Sold.piece slotOf s x).slot]? = some (some y) →
        x.long = Books.heldLong y date) →
      ∃ (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
        b.run (sellOps R.taxable (rowsEx R fx) (xs.map (Sold.piece slotOf s))) = some (b', k') ∧
        R.Agree slotOf cnt (setShard bs s i c) b' ∧
        ∀ d, d < 2 → ∀ t, soldRows R.us R.canada t
          (TieBasket.salesSold date (rowsEx R fx) (asSells R.taxable (xs.map (Sold.piece slotOf s))) b (R.who d)) =
            xs.flatMap fun x => rowsFor fx (if x.long then 1 else 0) x.changes d t
  | [], bs, b, c, ag, hr, _, _ => by
    simp only [Replays] at hr
    subst hr
    refine ⟨b, 0, by simp [sellOps, Books.run], ?_, fun d _ t => by simp [asSells, TieBasket.salesSold, soldRows]⟩
    simpa [setShard] using ag
  | x :: xs, bs, b, c, ag, ⟨c1, hx, hr⟩, hsh, hlong => by
    have hx' : (bs s i).run (.sell (Acct.of x.ticket.holding) x.ticket.slot.val x.shares x.proceeds
        (fun _ x => x) :: .withdraw (Acct.of x.ticket.holding) x.proceeds :: []) = some (c1, x.changes) := by
      simpa [Sold.ops] using hx
    obtain ⟨⟨c2, ch2⟩, hst2, hr2⟩ := Option.bind_eq_some_iff.mp hx'
    obtain ⟨⟨c3, l3⟩, hr3, he3⟩ := Option.map_eq_some_iff.mp hr2
    simp only [Prod.mk.injEq] at he3
    obtain ⟨rfl, hch⟩ := he3
    obtain ⟨⟨c4, ch4⟩, hst4, hr4⟩ := Option.bind_eq_some_iff.mp hr3
    obtain ⟨⟨c5, l5⟩, hr5, he5⟩ := Option.map_eq_some_iff.mp hr4
    simp only [Books.run, Option.some.injEq, Prod.mk.injEq] at hr5
    obtain ⟨rfl, rfl⟩ := hr5
    simp only [Prod.mk.injEq] at he5
    obtain ⟨rfl, rfl⟩ := he5
    obtain ⟨b1, k1, hb1, ag1, -, -, hq1, -, -⟩ := ag.sell hi hst2
    have hsh2 : (setShard bs s i c2) s i = c2 := by simp [setShard_apply]
    obtain ⟨ag3, rfl, -, -⟩ := ag1.withdraw (by rw [hsh2]; exact hst4)
    rw [setShard_setShard] at ag3
    have hb1' : b.sell R.taxable (slotOf s i (Acct.of x.ticket.holding) x.ticket.slot.val) x.shares x.proceeds
        (fun _ x => x) = some (b1, k1) := by
      rw [← R.proceeds_const (fun x : ℕ => x)]; exact hb1
    have same : (b.sell R.taxable (slotOf s i (Acct.of x.ticket.holding) x.ticket.slot.val) x.shares x.proceeds
        (rowsEx R fx)).map Prod.fst = some b1 := by
      have free : (b.sell R.taxable (slotOf s i (Acct.of x.ticket.holding) x.ticket.slot.val) x.shares x.proceeds
          (rowsEx R fx)).map Prod.fst = (b.sell R.taxable (slotOf s i (Acct.of x.ticket.holding)
            x.ticket.slot.val) x.shares x.proceeds (fun _ x => x)).map Prod.fst := by
        unfold Books.sell
        split <;> rfl
      rw [free, hb1']
      rfl
    obtain ⟨⟨b1e, ke⟩, hbe, he⟩ := Option.map_eq_some_iff.mp same
    simp only at he
    rw [he] at hbe
    obtain ⟨y, -, found, -⟩ := Books.sell_inv hb1'
    have hpiece : Sold.piece slotOf s x =
        ⟨slotOf s i (Acct.of x.ticket.holding) x.ticket.slot.val, x.shares, x.proceeds⟩ := by
      simp [Sold.piece, hsh x (by simp)]
    have hpi : (Sold.piece slotOf s x).slot = slotOf s i (Acct.of x.ticket.holding) x.ticket.slot.val := by
      rw [hpiece]
    have hlx : x.long = Books.heldLong y date := hlong x (by simp) y (by rw [hpi]; exact found)
    have hrest : ∀ x' ∈ xs, ∀ y', (b1.holdings.lots R.taxable)[(Sold.piece slotOf s x').slot]? =
        some (some y') → x'.long = Books.heldLong y' date := by
      intro x' mem y' hy'
      obtain ⟨y0, hy0, e⟩ := sell_keeps_long hb1' date found _ y' hy'
      rw [e]
      exact hlong x' (by simp [mem]) y0 hy0
    obtain ⟨b2, k2, hrun2, ag2, hrows2⟩ :=
      Agree.runSold hi fx0 date xs (setShard bs s i _) b1 c ag3 (by rw [setShard_apply]; simpa using hr)
        (fun x' mem => hsh x' (by simp [mem])) hrest
    rw [setShard_setShard] at ag2
    refine ⟨b2, ke + k2, ?_, ag2, fun d hd t => ?_⟩
    · simp only [List.map_cons, sellOps, Books.run, Books.step]
      rw [hpiece]
      simp only
      rw [hbe]
      simp only [Option.bind_some]
      simp only [sellOps] at hrun2
      rw [hrun2]
      rfl
    · have hq : ∀ (j : Fin 2) d, d < 2 → k1 (R.country j) (R.who d) = x.changes j d := by
        intro j d hd
        rw [hq1 j d hd, ← hch]
        ext <;> simp [Pi.add_apply]
      have row := sold_row (R := R) found hb1' hbe fx0 date hq hd t
      simp only [List.map_cons, asSells, List.flatMap_cons, TieBasket.salesSold]
      rw [hpiece]
      simp only [found, Option.join_some, hbe]
      rw [soldRows, List.filterMap_append, ← soldRows, ← soldRows, row, ← hlx]
      congr 1
      have := hrows2 d hd t
      simpa [asSells] using this

/-- A run of sales keeps every block's date. -/
theorem run_keeps_long (a : Fin N) (e : J → ℕ → ℕ) (date : Date) :
    ∀ (ps : List Piece) (b b' : Books J P (Fin N) Sec W) (k : J → P → Change),
      b.run (sellOps a e ps) = some (b', k) → ∀ (n : ℕ) (y : Block P Sec),
      (b'.holdings.lots a)[n]? = some (some y) →
      ∃ y0, (b.holdings.lots a)[n]? = some (some y0) ∧ Books.heldLong y date = Books.heldLong y0 date
  | [], b, b', k, hrun, n, y, hy => by
    simp only [sellOps, List.map_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, -⟩ := hrun
    exact ⟨y, hy, rfl⟩
  | p :: ps, b, b', k, hrun, n, y, hy => by
    simp only [sellOps, List.map_cons, Books.run, Books.step, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hrun
    obtain ⟨c, kc, hs, b2, k2, hr, rfl, -⟩ := hrun
    obtain ⟨y1, h1, e1⟩ := run_keeps_long a e date ps c b2 k2 hr n y hy
    obtain ⟨held, -, found, -⟩ := Books.sell_inv hs
    obtain ⟨y0, h0, e0⟩ := sell_keeps_long hs date found n y1 h1
    exact ⟨y0, h0, e1.trans e0⟩

/-- Regrouped by a key below `n`, a list's elements are, up to their order, those it has with a key
below `n`. -/
theorem perm_regroup {α : Type} (g : α → ℕ) (l : List α) :
    ∀ n, ((List.range n).flatMap fun i => l.filter fun x => g x = i).Perm (l.filter fun x => g x < n)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ((perm_regroup g l n).append_right _).trans ?_
    have split := List.filter_append_perm (fun x => decide (g x < n)) (l.filter fun x => g x < n + 1)
    rw [List.filter_filter, List.filter_filter] at split
    refine List.Perm.trans ?_ split
    have e1 : (l.filter fun x => decide (g x < n) && decide (g x < n + 1)) = l.filter fun x => g x < n :=
      List.filter_congr fun x _ => by by_cases h : g x < n <;> simp [h]; omega
    have e2 : (l.filter fun x => !decide (g x < n) && decide (g x < n + 1)) = l.filter fun x => g x = n :=
      List.filter_congr fun x _ => by by_cases h : g x < n <;> simp [h] <;> omega
    rw [e1, e2]

/-- **A sleeve's lots sold are the household's parts of its pieces' sales**, shard 0's first, each
shard's in the order sold. -/
theorem Agree.composeSold (ag : R.Agree slotOf cnt bs b) (s : Fin 2) {fx : ℕ} (fx0 : fx ≠ 0) (date : Date)
    (bm : ℕ → RustSpecBooks 2 Z) (sold : List Sold)
    (hrep : ∀ i, i < cnt s → Replays (bs s i) (sold.filter fun x => x.ticket.pool.val / 8 = i) (bm i))
    (hlong : ∀ x ∈ sold, ∀ y, (b.holdings.lots R.taxable)[(Sold.piece slotOf s x).slot]? = some (some y) →
      x.long = Books.heldLong y date) :
    ∃ (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
      b.run (sellOps R.taxable (rowsEx R fx) (((List.range (cnt s)).flatMap fun i =>
        sold.filter fun x => x.ticket.pool.val / 8 = i).map (Sold.piece slotOf s))) = some (b', k') ∧
      ∀ d, d < 2 → ∀ t, soldRows R.us R.canada t (TieBasket.salesSold date (rowsEx R fx)
        (asSells R.taxable (((List.range (cnt s)).flatMap fun i =>
          sold.filter fun x => x.ticket.pool.val / 8 = i).map (Sold.piece slotOf s))) b (R.who d)) =
        ((List.range (cnt s)).flatMap fun i => sold.filter fun x => x.ticket.pool.val / 8 = i).flatMap
          fun x => rowsFor fx (if x.long then 1 else 0) x.changes d t := by
  have key : ∀ n, n ≤ cnt s → ∃ (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
      b.run (sellOps R.taxable (rowsEx R fx) (((List.range n).flatMap fun i =>
        sold.filter fun x => x.ticket.pool.val / 8 = i).map (Sold.piece slotOf s))) = some (b', k') ∧
      R.Agree slotOf cnt (fun s' i' => if s' = s ∧ i' < n then bm i' else bs s' i') b' ∧
      ∀ d, d < 2 → ∀ t, soldRows R.us R.canada t (TieBasket.salesSold date (rowsEx R fx)
        (asSells R.taxable (((List.range n).flatMap fun i =>
          sold.filter fun x => x.ticket.pool.val / 8 = i).map (Sold.piece slotOf s))) b (R.who d)) =
        ((List.range n).flatMap fun i => sold.filter fun x => x.ticket.pool.val / 8 = i).flatMap
          fun x => rowsFor fx (if x.long then 1 else 0) x.changes d t := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨b, 0, by simp [sellOps, Books.run], ?_, fun d _ t => by simp [asSells, TieBasket.salesSold, soldRows]⟩
      simpa using ag
    | succ n ih =>
      intro hn
      obtain ⟨b1, k1, he1, ag1, hr1⟩ := ih (by omega)
      have hrn : Replays ((fun s' i' => if s' = s ∧ i' < n then bm i' else bs s' i') s n)
          (sold.filter fun x => x.ticket.pool.val / 8 = n) (bm n) := by simpa using hrep n (by omega)
      have hl1 : ∀ x ∈ sold.filter (fun x => x.ticket.pool.val / 8 = n), ∀ y,
          (b1.holdings.lots R.taxable)[(Sold.piece slotOf s x).slot]? = some (some y) →
            x.long = Books.heldLong y date := by
        intro x mem y hy
        obtain ⟨y0, h0, e0⟩ := run_keeps_long R.taxable _ date _ b b1 k1 he1 _ y hy
        rw [e0]
        exact hlong x (List.mem_filter.mp mem).1 y0 h0
      obtain ⟨b2, k2, he2, ag2, hr2⟩ := Agree.runSold (R := R) (by omega : n < cnt s) fx0 date
        (sold.filter fun x => x.ticket.pool.val / 8 = n)
        (fun s' i' => if s' = s ∧ i' < n then bm i' else bs s' i') b1 (bm n) ag1 hrn
        (fun x mem => by simpa using (List.mem_filter.mp mem).2) hl1
      have heq : setShard (fun s' i' => if s' = s ∧ i' < n then bm i' else bs s' i') s n (bm n) =
          fun s' i' => if s' = s ∧ i' < n + 1 then bm i' else bs s' i' := by
        funext s' i'
        simp only [setShard_apply]
        by_cases h1 : s' = s
        · by_cases h2 : i' = n
          · subst h1 h2; simp
          · by_cases h3 : i' < n
            · simp [h1, h3, show i' < n + 1 by omega]
              intro h; omega
            · simp [h1, h3, show ¬ i' < n + 1 by omega, h2]
        · simp [h1]
      rw [heq] at ag2
      have split : ((List.range (n + 1)).flatMap fun i => sold.filter fun x => x.ticket.pool.val / 8 = i).map
          (Sold.piece slotOf s) = ((List.range n).flatMap fun i =>
            sold.filter fun x => x.ticket.pool.val / 8 = i).map (Sold.piece slotOf s) ++
            (sold.filter fun x => x.ticket.pool.val / 8 = n).map (Sold.piece slotOf s) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append]
      refine ⟨b2, k1 + k2, ?_, ag2, fun d hd t => ?_⟩
      · rw [split]
        simp only [sellOps, List.map_append] at he1 he2 ⊢
        rw [Books.run_append, he1]
        simp only [Option.bind_some]
        rw [he2]
        rfl
      · rw [split, salesSold_append date _ R.taxable _ _ b b1 k1 he1, soldRows, List.filterMap_append,
          ← soldRows, ← soldRows, hr1 d hd t, hr2 d hd t, List.range_succ, List.flatMap_append,
          List.flatMap_singleton, List.flatMap_append]
  obtain ⟨b', k', h1, -, h3⟩ := key (cnt s) le_rfl
  exact ⟨b', k', h1, h3⟩

end Merrillfront.Simulator.Ledger.Lots
