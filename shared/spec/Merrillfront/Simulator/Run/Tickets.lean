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

end Merrillfront.Monthly.Scheduled
