module

public import Merrillfront.Simulator.Run.Liquidation

/-! The scheduled ticket projects its stored pool, holding and slot. The
liquidation proof derives routing and readiness from the represented shard
index instead of requiring a new routing contract for each step. -/

@[expose] public section

namespace Merrillfront.Monthly.Scheduled

open Aeneas Aeneas.Std RustBooks

/-- The production scheduled ticket's integer address. -/
def ticketSelection {M : Type} (ticket : books.lots.Ticket M) : books.lots.Selection :=
  ⟨ticket.pool, ticket.holding, ticket.slot⟩

/-- The production adapter itself reads the stored address. Its metadata
is passed to the observer without entering the integer posting. -/
theorem ticket_selection_spec {M : Type} (ticket : books.lots.Ticket M) :
    books.lots.Ticket.Insts.BooksLotsSaleTicket.select ticket = .ok (ticketSelection ticket) := rfl

def scheduledTickets {M : Type} : books.lots.SaleTicket (books.lots.Ticket M) :=
  ⟨books.lots.Ticket.Insts.BooksLotsSaleTicket.select⟩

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
its pool's shard. A zero-share slot makes liquidation stop. -/
structure IndexedBooksReady (W : Type) {M : Type} (tickets : Slice (books.lots.Ticket M))
    (records : Slice books.Books) (active : ℕ) : Prop where
  books : ∀ (i : ℕ) raw, records.val[i]? = some raw →
    ∃ b : RustSpecBooks 2 W, Represents 2 raw b ∧ (∀ a, b.holdings.cash a = 0)
  tickets : ∀ (i : ℕ) ticket, i < active → tickets.val[i]? = some ticket →
    ∃ raw account, records.val[ticket.pool.val / 8]? = some raw ∧
      raw.accounts.val[ticket.holding.val]? = some account ∧ ticket.slot.val < account.lots.length

private theorem represented_cash {W : Type} {raw : books.Books} {b c : RustSpecBooks 2 W}
    (opened : Represents 2 raw b) (also : Represents 2 raw c) (a : Acct) :
    b.holdings.cash a = c.holdings.cash a := by
  by_cases inside : a.val < raw.accounts.length
  · have fits : a.val < 2 ^ UScalarTy.Usize.numBits := by
      have := a.isLt
      scalar_tac
    let i := Usize.ofNatCore a.val fits
    have same : Acct.of i = a := Fin.ext (by simp [Acct.of, i])
    have bound : i.val < raw.accounts.length := by simpa [i] using inside
    rw [← same]
    exact (account_at opened i bound).1.symm.trans (account_at also i bound).1
  · have outside : raw.accounts.val.length ≤ a.val := by
      simpa [alloc.vec.Vec.length] using Nat.le_of_not_gt inside
    exact ((opened.1 a outside).1).trans ((also.1 a outside).1).symm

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

/-- Sale and sweep preserve all shard representations, account bounds and
the readiness of every ticket in the retained prefix. This also applies
when a ticket survives its own partial sale. -/
theorem indexed_books_preserved {W M : Type} {tickets : Slice (books.lots.Ticket M)}
    {records after : Slice books.Books} {active : ℕ} {ticket : books.lots.Ticket M}
    {price : ℕ → ℕ → ℕ} {before shares : ℕ} {receipt : books.Sale}
    (ready : IndexedBooksReady W tickets records active)
    (posting : bookLiquidationPosting W indexedVolume ticketSelection price records after ticket before shares
      receipt) :
    IndexedBooksReady W tickets after active := by
  obtain ⟨lot, changed, closing, changes, rfl, represented, accountCount, cash, ran, _⟩ := posting
  have old := ready.books lot.index.val (records.val[lot.index.val]'lot.bound) (List.getElem?_eq_getElem lot.bound)
  obtain ⟨same, sameRep, empty⟩ := old
  have remainsEmpty : ∀ a, closing.holdings.cash a = 0 := by
    intro a
    rw [cash, represented_cash lot.represented sameRep, empty]
  constructor
  · intro j raw h
    simp only [Slice.set_val_eq] at h
    by_cases sameIndex : j = lot.index.val
    · subst j
      rw [List.getElem?_set_self lot.bound] at h
      cases h
      exact ⟨closing, represented, remainsEmpty⟩
    · rw [List.getElem?_set_ne (Ne.symm sameIndex)] at h
      exact ready.books j raw h
  · intro j t hj found
    obtain ⟨raw, account, atShard, atAccount, atSlot⟩ := ready.tickets j t hj found
    simp only [Slice.set_val_eq]
    by_cases sameIndex : t.pool.val / 8 = lot.index.val
    · rw [sameIndex, List.getElem?_eq_getElem lot.bound] at atShard
      cases atShard
      have oldBound := List.getElem?_eq_some_iff.mp atAccount |>.choose
      have newBound : t.holding.val < changed.accounts.length := by simpa [accountCount] using oldBound
      let newAccount := changed.accounts.val[t.holding.val]'newBound
      have reopened : changed.accounts.val[t.holding.val]? = some newAccount := List.getElem?_eq_getElem newBound
      have oldSlots := (lot.represented.2.1 t.holding account atAccount).2.2.2.2.length_eq
      have newSlots := (represented.2.1 t.holding newAccount reopened).2.2.2.2.length_eq
      have sameSlots := sale_slot_count lot.book closing _ _ shares _ changes ran (Acct.of t.holding)
      refine ⟨changed, newAccount, by rw [sameIndex, List.getElem?_set_self lot.bound], reopened, ?_⟩
      change t.slot.val < newAccount.lots.val.length
      rwa [newSlots, sameSlots, ← oldSlots]
    · exact ⟨raw, account, by rwa [List.getElem?_set_ne (Ne.symm sameIndex)], atAccount, atSlot⟩

/-- The active-prefix condition is inherited by every shorter prefix. -/
theorem IndexedBooksReady.prefix {W M : Type} {tickets : Slice (books.lots.Ticket M)}
    {records : Slice books.Books} {n k : ℕ} (ready : IndexedBooksReady W tickets records n)
    (within : k ≤ n) : IndexedBooksReady W tickets records k :=
  ⟨ready.books, fun i ticket hi => ready.tickets i ticket (hi.trans_le within)⟩

/-- The retained tickets still address the closing books, including the
partially sold ticket when the request ended inside it. -/
theorem indexed_history_preserves {W M O : Type} {tickets : Slice (books.lots.Ticket M)}
    {observed : O → Slice books.Books → books.lots.Ticket M → books.Sale → O → Prop}
    {price : ℕ → ℕ → ℕ} {full : Bool} {records closing : Slice books.Books} {active sold left kept remainder : ℕ}
    {state final : O} {sales : List (ℕ × ℕ)}
    (history : LiquidationHistory indexedVolume (bookLiquidationPosting W indexedVolume ticketSelection price)
      observed tickets.val full records active sold left state closing kept remainder final sales)
    (ready : IndexedBooksReady W tickets records active) :
    IndexedBooksReady W tickets closing kept := by
  induction history with
  | empty => exact ready
  | unsold => exact ready
  | partly _ _ _ _ posted _ => exact indexed_books_preserved ready posted
  | exhausted _ _ _ posted _ _ ih =>
    exact ih ((indexed_books_preserved ready posted).prefix (Nat.le_succ _))

/-- The indexed opening is sufficient to apply the actual Books sale and
sweep throughout the production liquidation. No per-step route or prefix
preservation callback is needed. -/
theorem indexed_liquidation_replays {W M Q O C : Type}
    (pricing : books.lots.Proceeds Q) (observer : books.lots.Observe O books.Books (books.lots.Ticket M) books.Sale C)
    (quote : Q) (full : Bool) (tickets : Slice (books.lots.Ticket M))
    (observed : O → Slice books.Books → books.lots.Ticket M → books.Sale → O → Prop)
    (observerReady : O → Slice books.Books → ℕ → Prop)
    (rounded : U64 → U64 → U64) (price : ℕ → ℕ → ℕ)
    (priced : ∀ before q, pricing.cents quote before q = .ok (rounded before q) ∧
      (rounded before q).val = price before.val q.val)
    (observe : SaleObserverContract saleBook pricing observer quote full tickets indexedVolume ticketSelection
      (bookLiquidationPosting W indexedVolume ticketSelection price) observed (IndexedBooksReady W tickets)
      observerReady)
    (records : Slice books.Books) (active : Usize) (left : U64) (state : O) (bound : active.val ≤ tickets.length)
    (ready : IndexedBooksReady W tickets records active.val) (openingObserver : observerReady state records active.val) :
    books.lots.liquidate saleBook scheduledTickets observer pricing records tickets active left full quote state ⦃
      out => ∃ sales, LiquidationHistory indexedVolume (bookLiquidationPosting W indexedVolume ticketSelection price)
        observed tickets.val full records active.val 0 left.val state out.2.1 out.2.2.1.val out.1.val out.2.2.2 sales ∧
        IndexedBooksReady W tickets out.2.1 out.2.2.1.val ∧ observerReady out.2.2.2 out.2.1 out.2.2.1.val ⦄ := by
  classical
  have ops := book_liquidation_operations scheduledTickets pricing quote full tickets ticketSelection
    indexedVolume observer observed (IndexedBooksReady W tickets) observerReady
    ticket_selection_spec (fun _ _ _ found valid => Classical.choose (routed found valid))
    rounded price priced (fun _ _ _ found valid before _ q _ => by
      have empty := Classical.choose_spec (routed found valid)
      simpa only [empty, Nat.zero_add] using (show (rounded before q).val ≤ U64.max by scalar_tac))
    (fun {_ _ _ _ _ _} _ valid posting =>
      (indexed_books_preserved valid posting).prefix (Nat.le_succ _))
    observe
  have replay := liquidate_replays scheduledTickets saleBook pricing observer quote full tickets indexedVolume ticketSelection
    (bookLiquidationPosting W indexedVolume ticketSelection price) observed (IndexedBooksReady W tickets) observerReady
    ops records active left state bound ready openingObserver
  step with replay as ⟨out, sales, history, closingObserver⟩
  exact ⟨sales, history, indexed_history_preserves history ready, closingObserver⟩

end Merrillfront.Monthly.Scheduled
