module

public import Merrillfront.Simulator.Ledger.LotsSale
public import Merrillfront.Simulator.Ledger.LotsPass

/-!
# What the sale of one lot does to a shard's books

The real sale of one lot is a sale followed by a withdrawal of its proceeds. Stated against the
specification books the shard stands for: which lot the sale takes from and what it leaves of it,
that the shard is still as the real code needs, that the shares sold leave the books' total, and
that the only Canadian pool entries touched are those of the security sold, none of which grows.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

variable {W : Type}

/-- The books after a sale and its sweep. The lot is there and the sale takes some and no more than
it holds. The cash, the wrappers and the titles are as they were, the slot keeps what is left of the
lot, the pools are as they were, and each owner's part of the shares sold has left their record in
each country under the lot's key there. -/
private theorem sale_books {b closing : RustSpecBooks 2 W} {a : Acct} {slot shares p : ℕ}
    {changes : Fin 2 → ℕ → Change}
    (ran : b.run [.sell a slot shares p (fun _ x => x), .withdraw a p] = some (closing, changes)) :
    ∃ (held : Block ℕ ℕ) (pos : 0 < shares), (b.holdings.lots a)[slot]? = some (some held) ∧
      shares ≤ held.shares ∧ closing.holdings.cash = b.holdings.cash ∧
      closing.holdings.wrapper = b.holdings.wrapper ∧ closing.holdings.holding = b.holdings.holding ∧
      closing.holdings.lots =
        Function.update b.holdings.lots a ((b.holdings.lots a).set slot (held.less shares)) ∧
      closing.pools = b.pools ∧
      closing.records = fun j m => (leaveOne (b.records j) m (b.keyOf a slot held.security j)
        ((held.taken shares pos).owners.weightOf m)).1 := by
  cases sold : b.sell a slot shares p (fun _ x => x) with
  | none => simp [Books.run, Books.step, sold] at ran
  | some sale =>
    obtain ⟨after, saleChanges⟩ := sale
    cases swept : after.withdraw a p with
    | none => simp [Books.run, Books.step, sold, swept] at ran
    | some final =>
      simp [Books.run, Books.step, sold, swept] at ran
      obtain ⟨rfl, -⟩ := ran
      unfold Books.sell at sold
      split at sold
      · cases sold
      · rename_i mid taken accepted
        obtain ⟨taking, took, rfl⟩ := Holdings.sell_accepted _ _ _ _ _ _ _ accepted
        obtain ⟨held, pos, found, enough, rfl, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj sold)
        obtain ⟨drawn, pools, records⟩ := Books.withdraw_accepted _ _ _ _ swept
        obtain ⟨-, closed⟩ := Holdings.withdraw_accepted _ _ _ _ drawn
        refine ⟨held, pos, found, enough, ?_, ?_, ?_, ?_, pools, records⟩
        · simp [closed, Holdings.deposit, Function.update_idem]
        · simp [closed, Holdings.deposit]
        · simp [closed, Holdings.deposit]
        · simp [closed, Holdings.deposit]

/-- What is left of an ownership once some of it is taken out names the people it named. -/
private theorem less_members {o rest : Ownership ℕ} {amount : ℕ} (left : o.less amount = some rest) :
    rest.members = o.members := by
  unfold Ownership.less at left
  split at left
  · rename_i some_left
    obtain rfl := Option.some.inj left
    exact Ownership.keys_takeEach (o.parts_le amount some_left.le)
  · cases left

/-- The lot a sale takes from: it is there, the sale takes some and no more than it holds, the slot
keeps what is left of it and every other slot is as it was; a lot sold whole leaves its slot empty,
a lot sold in part stays a lot of the same security. -/
theorem sale_block {b closing : RustSpecBooks 2 W} {a : Acct} {slot shares p : ℕ}
    {changes : Fin 2 → ℕ → Change}
    (ran : b.run [.sell a slot shares p (fun _ x => x), .withdraw a p] = some (closing, changes)) :
    ∃ held, (b.holdings.lots a)[slot]? = some (some held) ∧ 0 < shares ∧ shares ≤ held.shares ∧
      closing.holdings.lots =
        Function.update b.holdings.lots a ((b.holdings.lots a).set slot (held.less shares)) ∧
      (shares = held.shares → held.less shares = none) ∧
      (shares < held.shares → ∃ rest, held.less shares = some rest ∧ rest.security = held.security) := by
  obtain ⟨held, pos, found, enough, -, -, -, lots, -, -⟩ := sale_books ran
  refine ⟨held, found, pos, enough, lots, fun all => ?_, fun part => ?_⟩
  · have none_left : ¬ shares < held.owners.total := by rw [all]; exact lt_irrefl _
    simp [Block.less, Ownership.less, none_left]
  · have some_left : shares < held.owners.total := part
    obtain ⟨rest, is⟩ : ∃ rest, held.less shares = some rest := by
      simp [Block.less, Ownership.less, some_left]
    exact ⟨rest, is, Holdings.security_less held shares is⟩

/-- The shard is as the real code needs after a sale and its sweep. -/
theorem shardOk_sale {raw raw' : books.Books} {b closing : RustSpecBooks 2 W} {a : Acct}
    {slot shares p : ℕ} {changes : Fin 2 → ℕ → Change} (ok : ShardOk raw b)
    (ran : b.run [.sell a slot shares p (fun _ x => x), .withdraw a p] = some (closing, changes))
    (rep' : Represents 2 raw' closing) (len : raw'.accounts.length = raw.accounts.length) :
    ShardOk raw' closing := by
  obtain ⟨held, -, found, -, cash, wrapper, holding, lots, pools, -⟩ := sale_books ran
  refine shardOk_of ok rep' cash pools wrapper len
    (fun a' sm x hx => ok.owned a' sm x (by rwa [holding] at hx)) fun a' sm s blk found' x hx => ?_
  rw [lots] at found'
  by_cases same : a' = a
  · subst same
    rw [Function.update_self] at found'
    by_cases here : s = slot
    · subst here
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1] at found'
      have left : held.less shares = some blk := Option.some.inj found'
      simp only [Block.less, Option.map_eq_some_iff] at left
      obtain ⟨owners, left, rfl⟩ := left
      have named : x.1 ∈ owners.members := List.mem_map_of_mem hx
      rw [less_members left] at named
      obtain ⟨y, mem, is⟩ := List.mem_map.mp named
      exact is ▸ ok.blockOwned _ sm _ held found y mem
    · rw [List.getElem?_set_ne (Ne.symm here)] at found'
      exact ok.blockOwned a' sm s blk found' x hx
  · rw [Function.update_of_ne same] at found'
    exact ok.blockOwned a' sm s blk found' x hx

/-- A sale touches only the Canadian pool entry of the security sold, and no owner's entry grows,
in shares or in cost. -/
theorem sale_entries {raw : books.Books} {b closing : RustSpecBooks 2 W} {a : Acct}
    {slot shares p : ℕ} {changes : Fin 2 → ℕ → Change} (ok : ShardOk raw b) (small : a.val < 3)
    (ran : b.run [.sell a slot shares p (fun _ x => x), .withdraw a p] = some (closing, changes))
    {held : Block ℕ ℕ} (found : (b.holdings.lots a)[slot]? = some (some held)) (o q : ℕ) :
    (q ≠ held.security → (closing.records 1 o).get (.pool q) = (b.records 1 o).get (.pool q)) ∧
      sharesIn ((closing.records 1 o).get (.pool q)) ≤ sharesIn ((b.records 1 o).get (.pool q)) ∧
      basisIn ((closing.records 1 o).get (.pool q)) ≤ basisIn ((b.records 1 o).get (.pool q)) := by
  obtain ⟨sold, pos, found', -, -, -, -, -, -, records⟩ := sale_books ran
  obtain rfl : sold = held := Option.some.inj (Option.some.inj (found'.symm.trans found))
  have key : b.keyOf a slot sold.security 1 = .pool sold.security := by
    simp [Books.keyOf, Key.of, ok.pooled a small]
  have entry : closing.records 1 o = (leaveOne (b.records 1) o (.pool sold.security)
      ((sold.taken shares pos).owners.weightOf o)).1 := by
    rw [← key]
    exact congrFun (congrFun records 1) o
  rw [entry]
  obtain ⟨fewer, cheaper, -⟩ := leaveOne_le (b.records 1) o (.pool sold.security) (.pool q)
    ((sold.taken shares pos).owners.weightOf o)
  refine ⟨fun other => ?_, fewer, cheaper⟩
  unfold leaveOne
  cases took : (b.records 1 o).take (.pool sold.security) ((sold.taken shares pos).owners.weightOf o) with
  | none => rfl
  | some result =>
    obtain ⟨after, cost⟩ := result
    obtain ⟨lot, -, -, -, -, rfl⟩ := Record.take_accepted _ _ _ _ _ took
    simp [Record.get_set, other]

/-- A sale and its sweep leave every holding's title as it was. -/
theorem sale_titles {b closing : RustSpecBooks 2 W} {a : Acct} {slot shares p : ℕ}
    {changes : Fin 2 → ℕ → Change}
    (ran : b.run [.sell a slot shares p (fun _ x => x), .withdraw a p] = some (closing, changes)) :
    closing.holdings.holding = b.holdings.holding := by
  obtain ⟨-, -, -, -, -, -, holding, -⟩ := sale_books ran
  exact holding

/-- The shares sold leave the books' total. -/
theorem sale_total {b closing : RustSpecBooks 2 W} {a : Acct} {slot shares p : ℕ}
    {changes : Fin 2 → ℕ → Change}
    (ran : b.run [.sell a slot shares p (fun _ x => x), .withdraw a p] = some (closing, changes)) :
    closing.holdings.totalShares + shares = b.holdings.totalShares := by
  obtain ⟨held, -, found, enough, -, -, -, lots, -, -⟩ := sale_books ran
  have sums := b.holdings.sum_set (fun _ _ => Block.shares) a slot (some held) (held.less shares) found
  have left := held.shares_less shares enough
  simp only [Holdings.totalShares, Holdings.sum, lots, Option.elim_some] at sums ⊢
  omega

end Merrillfront.Simulator.Ledger.Lots
