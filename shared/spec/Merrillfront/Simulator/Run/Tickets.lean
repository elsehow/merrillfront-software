module

public import Merrillfront.Simulator.Run.ShardedHoldings

/-! A sale of the taxable lots reaches each lot through its scheduled ticket, which projects its
stored pool, holding and slot. The sale's proof derives routing and readiness from the represented
shard index instead of requiring a new routing contract for each step. -/

@[expose] public section

namespace Merrillfront.Monthly.Scheduled

open Aeneas Aeneas.Std RustBooks

/-- Shares taken from the current lot: what is left to sell, as far as the lot goes; all of it for a
full sale. -/
def takeShares (full : Bool) (left held : ℕ) : ℕ :=
  if full then held else min left held

open RustBooks in
/-- The selected shard and represented lot at a reachable step of a sale. -/
structure RoutedLot (W : Type) (records : Slice books.Books) (selected : books.lots.Selection)
    (held : ℕ) where
  index : Usize
  route : index.val = selected.pool.val / 8
  bound : index.val < records.length
  book : RustSpecBooks 2 W
  represented : Represents 2 records.val[index.val] book
  account : selected.account.val < records.val[index.val].accounts.length
  quantity : ((book.holdings.lots (Acct.of selected.account)).getD selected.slot.val none).elim 0 Block.shares = held

/-- The production scheduled ticket's integer address. -/
def ticketSelection {M : Type} (ticket : books.lots.Ticket M) : books.lots.Selection :=
  ⟨ticket.pool, ticket.holding, ticket.slot⟩

/-- The production adapter itself reads the stored address. Its metadata
is passed to the observer without entering the integer posting. -/
theorem ticket_selection_spec {M : Type} (ticket : books.lots.Ticket M) :
    books.lots.Ticket.select ticket = .ok (ticketSelection ticket) := rfl

/-- Shares held at the selected address, read by the same book method used
when the scheduled sale runs. The active index guarantees a represented
book and an open holding at this address. -/
def indexedVolume {M : Type} (records : Slice books.Books) (ticket : books.lots.Ticket M) : ℕ :=
  match records.val[ticket.pool.val / 8]? with
  | none => 0
  | some book =>
    match (books.Books.shares book ticket.holding ticket.slot).match with
    | .ok q => q.val
    | _ => 0

/-- The indexed read agrees with the represented slot in its routed book. -/
theorem indexed_volume_at {W M : Type} {records : Slice books.Books} {ticket : books.lots.Ticket M}
    {raw : books.Books} {b : RustSpecBooks 2 W} (atShard : records.val[ticket.pool.val / 8]? = some raw)
    (rep : Represents 2 raw b) (atAccount : ticket.holding.val < raw.accounts.length) :
    indexedVolume records ticket =
      ((b.holdings.lots (Acct.of ticket.holding)).getD ticket.slot.val none).elim 0 Block.shares := by
  have read := shares_spec rep ticket.holding ticket.slot atAccount
  unfold indexedVolume
  rw [atShard]
  cases returned : books.Books.shares raw ticket.holding ticket.slot <;> simp_all

/-- The stable index for the active prefix. Each shard represents its book
with zero cash, and each active ticket addresses an allocated lot slot in
its pool's shard. A zero-share slot gives nothing to a sale. -/
structure IndexedBooksReady (W : Type) {M : Type} (tickets : Slice (books.lots.Ticket M))
    (records : Slice books.Books) (active : ℕ) : Prop where
  books : ∀ (i : ℕ) raw, records.val[i]? = some raw →
    ∃ b : RustSpecBooks 2 W, Represents 2 raw b ∧ (∀ a, b.holdings.cash a = 0)
  tickets : ∀ (i : ℕ) ticket, i < active → tickets.val[i]? = some ticket →
    ∃ raw account, records.val[ticket.pool.val / 8]? = some raw ∧
      raw.accounts.val[ticket.holding.val]? = some account ∧ ticket.slot.val < account.lots.length

private theorem routed {W M : Type} {tickets : Slice (books.lots.Ticket M)} {records : Slice books.Books}
    {i : ℕ} {ticket : books.lots.Ticket M}
    (found : tickets.val[i]? = some ticket) (ready : IndexedBooksReady W tickets records (i + 1)) :
    ∃ lot : RoutedLot W records (ticketSelection ticket) (indexedVolume records ticket),
      ∀ a, lot.book.holdings.cash a = 0 := by
  obtain ⟨raw, account, atShard, foundAccount, _⟩ := ready.tickets i ticket (by omega) found
  have atAccount : ticket.holding.val < raw.accounts.length :=
    List.getElem?_eq_some_iff.mp foundAccount |>.choose
  obtain ⟨b, rep, cash⟩ := ready.books _ raw atShard
  have within : ticket.pool.val / 8 < records.length := List.getElem?_eq_some_iff.mp atShard |>.choose
  have fits : ticket.pool.val / 8 < 2 ^ UScalarTy.Usize.numBits := by
    have := records.length_ineq
    scalar_tac
  let index := Usize.ofNatCore (ticket.pool.val / 8) fits
  have indexEq : index.val = ticket.pool.val / 8 := by simp [index]
  have bound : index.val < records.length := indexEq.symm ▸ within
  have getRaw : records.val[index.val] = raw := by
    rw [← indexEq, List.getElem?_eq_getElem bound] at atShard
    exact Option.some.inj atShard
  exact ⟨⟨index, indexEq, bound, b, by simpa [getRaw] using rep, by simpa [getRaw, ticketSelection] using atAccount,
    (indexed_volume_at atShard rep atAccount).symm⟩, cash⟩

end Merrillfront.Monthly.Scheduled
