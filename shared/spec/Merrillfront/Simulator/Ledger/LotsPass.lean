module

public import Merrillfront.Simulator.Ledger.Lots

/-!
# What a death does to one shard

The five things `pass` asks of a shard (`Inherit for Books`): deem a pool sold, pass a lot to the
heir, read the heir's entry of a lot, restate it at a stepped-up cost, retitle the purchase
holding. Each is stated against the specification books the shard stands for, with what the
invariant needs kept: the cash, the pools and the wrappers, the length of every account's lots, and
who owns what.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

variable {W : Type}

/-- `ShardOk` of new books from what a change kept and what it did to the owners. -/
theorem shardOk_of {raw raw' : books.Books} {b b' : RustSpecBooks 2 W} (ok : ShardOk raw b)
    (rep : Represents 2 raw' b') (cash : b'.holdings.cash = b.holdings.cash) (pools : b'.pools = b.pools)
    (wrapper : b'.holdings.wrapper = b.holdings.wrapper) (opened : raw'.accounts.length = raw.accounts.length)
    (owned : ∀ a : Acct, a.val < 3 → ∀ x ∈ (b'.holdings.holding a).ownership.owners, x.1 < 2)
    (blockOwned : ∀ a : Acct, a.val < 3 → ∀ (slot : ℕ) (blk : Block ℕ ℕ),
      (b'.holdings.lots a)[slot]? = some (some blk) → ∀ x ∈ blk.owners.owners, x.1 < 2) :
    ShardOk raw' b' where
  represents := rep
  cash a := by rw [cash]; exact ok.cash a
  opened := by rw [opened]; exact ok.opened
  lotKeyed a small := by rw [pools, wrapper]; exact ok.lotKeyed a small
  pooled a small := by rw [pools, wrapper]; exact ok.pooled a small
  owned := owned
  blockOwned := blockOwned

theorem change_add_zero {α β : Type} (c : α → β → Change) : c + 0 = c := by
  funext a b; ext <;> simp [show (c + 0) a b = c a b + 0 from rfl]

/-- A rebase changes one record and nothing else. -/
theorem rebase_frame {b b' : RustSpecBooks 2 W} {j : Fin 2} {m : ℕ} {k : Key Acct ℕ} {s v c : ℕ}
    (h : b.rebase j m k s v = some (b', c)) :
    b'.holdings = b.holdings ∧ b'.pools = b.pools := by
  unfold Books.rebase at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

/-- **Deeming a pool sold** (the decedent's `q` units of a Canadian pool restated at `value`):
returns the cost they had, and the shard stands for the books after, which differ from the books
before in that record only. -/
theorem deem_spec {raw : books.Books} {b : RustSpecBooks 2 W} (rep : Represents 2 raw b)
    (died pool : Usize) (q value : U64) (held : Lot)
    (found : (b.records 1 died.val).get (.pool pool.val) = some held)
    (pos : 0 < q.val) (enough : q.val ≤ held.shares) (fits : held.basis + value.val ≤ U64.max) :
    books.Books.Insts.BooksLotsInherit.deem raw died pool q value ⦃ out =>
      ∃ closing, out.1.val = held.basisOf q.val ∧ Represents 2 out.2 closing ∧
        out.2.accounts.length = raw.accounts.length ∧
        closing.holdings = b.holdings ∧ closing.pools = b.pools ∧
        b.run [.deemSale 1 died.val (.pool pool.val) q.val value.val] =
          some (closing, Books.only 1 died.val { gain := (value.val : ℤ) - out.1.val }) ⦄ := by
  have accepted : (b.rebase 1 died.val (.pool pool.val) q.val value.val).isSome := by
    rw [Books.rebase_isSome]
    exact ⟨pos, by simpa [Record.sharesAt, found, sharesIn] using enough⟩
  obtain ⟨⟨b', c⟩, reb⟩ := Option.isSome_iff_exists.mp accepted
  have cost : c = held.basisOf q.val := by
    unfold Books.rebase at reb
    split at reb
    · cases reb
    · rename_i r cost' rebased
      cases reb
      simp only [Record.rebase, pos, ↓reduceDIte, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at rebased
      obtain ⟨taken, c', took, -, rfl⟩ := rebased
      obtain ⟨held', found', -, -, rfl, -⟩ := Record.take_accepted _ _ _ _ _ took
      rw [found] at found'
      cases found'
      rfl
  unfold books.Books.Insts.BooksLotsInherit.deem
  have spec := rebase_spec rep 1 books.lots.CANADA died (by simp [books.lots.CANADA]) (.Pool pool) q value
    (by simpa [key, found, basisIn] using fits)
  refine WP.spec_bind spec ?_
  rintro ⟨o, self1⟩ ⟨acc, hrep⟩
  have keyEq : key (books.Key.Pool pool) = .pool pool.val := rfl
  rw [keyEq] at hrep
  simp only [reb, InPlaceReporting] at hrep
  obtain ⟨⟨report, rfl, hr⟩, rep'⟩ := hrep
  refine (WP.spec_ok _).mpr ?_
  obtain ⟨hh, hp⟩ := rebase_frame reb
  refine ⟨b', by simpa [cost] using hr, rep', by simpa using congrArg alloc.vec.Vec.length acc, hh, hp, ?_⟩
  simp [Books.run, Books.step, reb, change_add_zero, hr, cost]

/-- **Restating the heir's units of a lot at a stepped-up cost**: the same, in the US record. -/
theorem step_lot_spec {raw : books.Books} {b : RustSpecBooks 2 W} (rep : Represents 2 raw b)
    (heir holding slot : Usize) (q basis : U64) (held : Lot)
    (found : (b.records 0 heir.val).get (.lot (Acct.of holding) slot.val) = some held)
    (pos : 0 < q.val) (enough : q.val ≤ held.shares) (fits : held.basis + basis.val ≤ U64.max) :
    books.Books.Insts.BooksLotsInherit.step_lot raw heir holding slot q basis ⦃ out =>
      ∃ closing, Represents 2 out closing ∧ out.accounts.length = raw.accounts.length ∧
        closing.holdings = b.holdings ∧ closing.pools = b.pools ∧
        b.run [.stepUp 0 heir.val (.lot (Acct.of holding) slot.val) q.val basis.val] =
          some (closing, Books.only 0 heir.val { stepped := (basis.val : ℤ) - held.basisOf q.val }) ⦄ := by
  have accepted : (b.rebase 0 heir.val (.lot (Acct.of holding) slot.val) q.val basis.val).isSome := by
    rw [Books.rebase_isSome]
    exact ⟨pos, by simpa [Record.sharesAt, found, sharesIn] using enough⟩
  obtain ⟨⟨b', c⟩, reb⟩ := Option.isSome_iff_exists.mp accepted
  have cost : c = held.basisOf q.val := by
    unfold Books.rebase at reb
    split at reb
    · cases reb
    · rename_i r cost' rebased
      cases reb
      simp only [Record.rebase, pos, ↓reduceDIte, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at rebased
      obtain ⟨taken, c', took, -, rfl⟩ := rebased
      obtain ⟨held', found', -, -, rfl, -⟩ := Record.take_accepted _ _ _ _ _ took
      rw [found] at found'
      cases found'
      rfl
  unfold books.Books.Insts.BooksLotsInherit.step_lot
  have spec := rebase_spec rep 0 books.lots.US heir (by simp [books.lots.US]) (.Lot holding slot) q basis
    (by simpa [key, found, basisIn] using fits)
  refine WP.spec_bind spec ?_
  rintro ⟨o, self1⟩ ⟨acc, hrep⟩
  have keyEq : key (books.Key.Lot holding slot) = .lot (Acct.of holding) slot.val := rfl
  rw [keyEq] at hrep
  simp only [reb, InPlaceReporting] at hrep
  obtain ⟨⟨report, rfl, hr⟩, rep'⟩ := hrep
  refine (WP.spec_ok _).mpr ?_
  obtain ⟨hh, hp⟩ := rebase_frame reb
  refine ⟨b', rep', by simpa using congrArg alloc.vec.Vec.length acc, hh, hp, ?_⟩
  simp [Books.run, Books.step, reb, change_add_zero, cost]

/-- **Reading the heir's entry of a lot** is reading the US record. -/
theorem lot_entry_spec {raw : books.Books} {b : RustSpecBooks 2 W} (rep : Represents 2 raw b)
    (heir holding slot : Usize) :
    books.Books.Insts.BooksLotsInherit.lot_entry raw heir holding slot ⦃ e =>
      e.1.val = sharesIn ((b.records 0 heir.val).get (.lot (Acct.of holding) slot.val)) ∧
        e.2.val = basisIn ((b.records 0 heir.val).get (.lot (Acct.of holding) slot.val)) ⦄ := by
  unfold books.Books.Insts.BooksLotsInherit.lot_entry
  exact entry_spec rep 0 books.lots.US heir (by simp [books.lots.US]) (.Lot holding slot)

/-- The ownership of one person, wholly. -/
def sole (heir : ℕ) : Ownership ℕ := ⟨[(heir, 1)], by simp, by simp⟩

/-- **Retitling the purchase holding to the heir**: the books after are the books before with that
holding's owner the heir alone; cash, blocks, pools and records are as they were. -/
theorem retitle_to_spec {raw : books.Books} {b : RustSpecBooks 2 W} (rep : Represents 2 raw b)
    (holding heir : Usize) (lt : holding.val < raw.accounts.length) (heirs : heir.val < 2) :
    books.Books.Insts.BooksLotsInherit.retitle_to raw holding heir ⦃ out =>
      out.accounts.length = raw.accounts.length ∧
        Represents 2 out (b.retitle (Function.update b.holdings.holding (Acct.of holding)
          (Holding.inCommon (sole heir.val)))) ⦄ := by
  unfold books.Books.Insts.BooksLotsInherit.retitle_to
  have three : 3 < Usize.max := by scalar_tac
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new books.Part) ({ person := heir, shares := 1#u64 } : books.Part)
    (by simp; scalar_tac) as ⟨succ, hs⟩
  exact retitle_spec rep holding lt succ (Holding.inCommon (sole heir.val))
    (by simp [hs, parts, part, sole, Holding.ownership]) ⟨by simp [Holding.ownership, sole]; scalar_tac,
      by simp [Holding.ownership, sole]; scalar_tac⟩

/-- **Passing a lot to the heir at carrying cost** (the decedent's part of the block, and of its
records, goes to the heir): the books after are `Books.pass` with the heir as sole successor and no
country valuing. -/
theorem pass_lot_spec {raw : books.Books} {b : RustSpecBooks 2 W} (rep : Represents 2 raw b)
    (holding slot died heir : Usize) (lt : holding.val < raw.accounts.length) (heirs : heir.val < 2)
    (rooms : ∀ held, (b.holdings.lots (Acct.of holding))[slot.val]? = some (some held) → ∀ j member,
      (b.records j member).Room (b.keyOf (Acct.of holding) slot.val held.security j)
        (sharesIn ((b.records j died.val).get (b.keyOf (Acct.of holding) slot.val held.security j)))
        (basisIn ((b.records j died.val).get (b.keyOf (Acct.of holding) slot.val held.security j)))) :
    books.Books.Insts.BooksLotsInherit.pass_lot raw holding slot died heir ⦃ out =>
      out.accounts.length = raw.accounts.length ∧
        Represents 2 out (b.pass (Acct.of holding) slot.val died.val (sole heir.val) (fun _ => none)).1 ∧
        b.run [.pass (Acct.of holding) slot.val died.val (sole heir.val) (fun _ => none)] =
          some ((b.pass (Acct.of holding) slot.val died.val (sole heir.val) (fun _ => none)).1,
            (b.pass (Acct.of holding) slot.val died.val (sole heir.val) (fun _ => none)).2) ⦄ := by
  unfold books.Books.Insts.BooksLotsInherit.pass_lot
  have three : 3 < Usize.max := by scalar_tac
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new books.Part) ({ person := heir, shares := 1#u64 } : books.Part)
    (by simp; scalar_tac) as ⟨succ, hs⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new U64) 0#u64 (by simp; scalar_tac) as ⟨c1, hc1⟩
  step with alloc.vec.Vec.push_spec c1 0#u64 (by simp [hc1]; scalar_tac) as ⟨c2, hc2⟩
  have carryEq : c2.val.map (·.val) = [0, 0] := by simp [hc2, hc1]
  have spec := pass_spec rep holding slot died lt succ (sole heir.val)
    (by simp [hs, parts, part, sole]) ⟨by simp [sole]; scalar_tac, by simp [sole]; scalar_tac⟩ c2 c2
    (fun _ => none) (by simpa using carryEq) (by simpa using carryEq)
    (by simpa using rooms)
  refine WP.spec_mono spec fun out ⟨len, hrep⟩ => ⟨len, hrep, ?_⟩
  simp [Books.run, Books.step, change_add_zero]

/-! ## What the invariant needs kept by a passed lot -/

/-- The people of a passed ownership are its own or the heirs', below any bound both are. -/
theorem passList_lt (n : ℕ) (owners heirs : List (ℕ × ℕ)) (died : ℕ) (below : ∀ x ∈ owners, x.1 < n)
    (heirs_below : ∀ x ∈ heirs, x.1 < n) : ∀ x ∈ passList owners heirs died, x.1 < n := by
  intro x mem
  have : x.1 ∈ (passList owners heirs died).map (·.1) := List.mem_map_of_mem mem
  rcases Ownership.mem_addAll x.1 _ _ this with kept | added
  · obtain ⟨y, mem', is⟩ := List.mem_map.mp kept
    exact is ▸ below y (List.mem_of_mem_filter mem')
  · rw [divideList_fst] at added
    obtain ⟨y, mem', is⟩ := List.mem_map.mp added
    exact is ▸ heirs_below y mem'

/-- Books after a pass differ from the books before only in the lots of one account, and there in
the owners of one block. -/
theorem pass_frame (b : RustSpecBooks 2 W) (a : Acct) (slot died : ℕ) (heirs : Ownership ℕ)
    (valued : Fin 2 → Option Valued) :
    let b' := (b.pass a slot died heirs valued).1
    b'.holdings.cash = b.holdings.cash ∧ b'.holdings.wrapper = b.holdings.wrapper ∧
      b'.holdings.holding = b.holdings.holding ∧ b'.pools = b.pools ∧
      (∀ a', (b'.holdings.lots a').length = (b.holdings.lots a').length) ∧
      ∀ a' s, (b'.holdings.lots a')[s]? = (b.holdings.lots a')[s]? ∨
        ∃ held, (b.holdings.lots a)[slot]? = some (some held) ∧ a' = a ∧ s = slot ∧
          (b'.holdings.lots a')[s]? = some (some (held.pass died heirs)) := by
  dsimp only
  cases found : (b.holdings.lots a)[slot]? with
  | none =>
    rw [pass_none b a slot died heirs valued (by simp [found])]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => Or.inl rfl⟩
  | some o =>
    cases o with
    | none =>
      rw [pass_none b a slot died heirs valued (by simp [found])]
      exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => Or.inl rfl⟩
    | some held =>
      obtain ⟨hh, hp, -⟩ := pass_fields b a slot died heirs valued held found
      have lots : (b.pass a slot died heirs valued).1.holdings.lots = Function.update b.holdings.lots a
          ((b.holdings.lots a).set slot (some (held.pass died heirs))) := by
        rw [hh]; simp [Holdings.passBlock, found]
      refine ⟨by rw [hh, Holdings.cash_passBlock], by rw [hh]; simp [Holdings.passBlock, found],
        by rw [hh]; simp [Holdings.passBlock, found], hp, fun a' => ?_, fun a' s => ?_⟩
      · rw [lots]
        by_cases e : a' = a
        · subst e; simp
        · simp [Function.update_of_ne e]
      · rw [lots]
        by_cases e : a' = a
        · subst e
          by_cases es : s = slot
          · subst es
            right
            refine ⟨held, rfl, rfl, rfl, ?_⟩
            have := (List.getElem?_eq_some_iff.mp found).1
            simp [List.getElem?_set_self this]
          · left; simp [List.getElem?_set_ne (Ne.symm es)]
        · left; simp [Function.update_of_ne e]

/-- **A passed lot keeps `ShardOk`**, whatever shard books stand for the real ones after, when the
heirs are among the two. -/
theorem shardOk_pass {raw raw' : books.Books} {b : RustSpecBooks 2 W} (ok : ShardOk raw b)
    (a : Acct) (small : a.val < 3) (slot died : ℕ) (heirs : Ownership ℕ) (valued : Fin 2 → Option Valued)
    (heirsLt : ∀ x ∈ heirs.owners, x.1 < 2)
    (rep : Represents 2 raw' (b.pass a slot died heirs valued).1)
    (opened : raw'.accounts.length = raw.accounts.length) :
    ShardOk raw' (b.pass a slot died heirs valued).1 := by
  obtain ⟨cash, wrapper, holding, pools, -, blocks⟩ := pass_frame b a slot died heirs valued
  refine shardOk_of ok rep cash pools wrapper opened (fun a' sm x hx => ?_) fun a' sm s blk found x hx => ?_
  · rw [holding] at hx
    exact ok.owned a' sm x hx
  · rcases blocks a' s with same | ⟨held, hfound, rfl, rfl, hnew⟩
    · rw [same] at found
      exact ok.blockOwned a' sm s blk found x hx
    · rw [hnew] at found
      cases found
      have := ok.blockOwned _ sm _ held hfound
      simp only [Block.pass, passShares_eq] at hx
      exact passList_lt 2 _ _ _ this heirsLt x hx

/-- **A rebase keeps `ShardOk`**: the holdings and pools are the books' before. -/
theorem shardOk_rebase {raw raw' : books.Books} {b b' : RustSpecBooks 2 W} (ok : ShardOk raw b)
    (rep : Represents 2 raw' b') (holdings : b'.holdings = b.holdings) (pools : b'.pools = b.pools)
    (opened : raw'.accounts.length = raw.accounts.length) : ShardOk raw' b' :=
  shardOk_of ok rep (by rw [holdings]) pools (by rw [holdings]) opened
    (fun a sm x hx => by rw [holdings] at hx; exact ok.owned a sm x hx)
    (fun a sm s blk found x hx => by rw [holdings] at found; exact ok.blockOwned a sm s blk found x hx)

/-- **A retitle to the heir keeps `ShardOk`**. -/
theorem shardOk_retitle {raw raw' : books.Books} {b : RustSpecBooks 2 W} (ok : ShardOk raw b)
    (holding : Acct) (heir : ℕ) (heirs : heir < 2)
    (rep : Represents 2 raw' (b.retitle (Function.update b.holdings.holding holding
      (Holding.inCommon (sole heir)))))
    (opened : raw'.accounts.length = raw.accounts.length) :
    ShardOk raw' (b.retitle (Function.update b.holdings.holding holding (Holding.inCommon (sole heir)))) :=
  shardOk_of ok rep rfl rfl rfl opened (fun a sm x hx => by
    by_cases e : a = holding
    · subst e
      simp only [Books.retitle, Function.update_self, Holding.ownership, sole, List.mem_singleton] at hx
      rw [hx]; exact heirs
    · simp only [Books.retitle, Function.update_of_ne e] at hx
      exact ok.owned a sm x hx)
    (fun a sm s blk found x hx => ok.blockOwned a sm s blk found x hx)

end Merrillfront.Simulator.Ledger.Lots
