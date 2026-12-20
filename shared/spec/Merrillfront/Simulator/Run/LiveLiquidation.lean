module

public import Merrillfront.Simulator.Run.IndexedLiquidation

/-! A sale changes the share quantity at one physical slot. The production
liquidation can therefore finish a full request when the opening tickets
name distinct slots and every slot is live. -/

@[expose] public section

namespace Merrillfront.Monthly.Scheduled

open Aeneas Aeneas.Std RustBooks

/-- The physical address of a slot. Pool identifiers in the same shard
share its account and slot numbering. -/
def ticketAddress {M : Type} (ticket : books.lots.Ticket M) : ℕ × Usize × Usize :=
  (ticket.pool.val / 8, ticket.holding, ticket.slot)

/-- An indexed query sees the old shares of its ticket unless the posting
sold those shares. When it did, the query sees exactly the unsold shares. -/
theorem indexed_volume_after_posting {W M : Type} {tickets : Slice (books.lots.Ticket M)}
    {records after : Slice books.Books} {active : ℕ} {ticket other : books.lots.Ticket M}
    {price : ℕ → ℕ → ℕ} {before shares j : ℕ} {receipt : books.Sale}
    (ready : IndexedBooksReady W tickets records active)
    (posting : bookLiquidationPosting W indexedVolume ticketSelection price records after ticket before shares
      receipt)
    (inside : j < active) (found : tickets.val[j]? = some other) :
    indexedVolume after other =
      if ticketAddress other = ticketAddress ticket then indexedVolume records other - shares
      else indexedVolume records other := by
  obtain ⟨lot, changed, closing, changes, rfl, represented, accountCount, _, ran, _⟩ := posting
  have route : lot.index.val = ticket.pool.val / 8 := lot.route
  by_cases sameShard : other.pool.val / 8 = lot.index.val
  · obtain ⟨raw, account, atShard, atAccount, _⟩ := ready.tickets j other inside found
    have oldBound : other.holding.val < raw.accounts.length := (List.getElem?_eq_some_iff.mp atAccount).choose
    have readOld : raw = records.val[lot.index.val]'lot.bound := by
      rw [sameShard, List.getElem?_eq_getElem lot.bound] at atShard
      exact (Option.some.inj atShard).symm
    subst raw
    have newBound : other.holding.val < changed.accounts.length := accountCount.symm ▸ oldBound
    have newShard : (records.set lot.index changed).val[other.pool.val / 8]? = some changed := by
      rw [Slice.set_val_eq, sameShard, List.getElem?_set_self lot.bound]
    have sameAddress :
        ticketAddress other = ticketAddress ticket ↔
          Acct.of other.holding = Acct.of ticket.holding ∧ other.slot.val = ticket.slot.val := by
      simp only [ticketAddress, Prod.mk.injEq, ← route, sameShard, true_and]
      constructor
      · rintro ⟨holding, slot⟩
        exact ⟨congrArg Acct.of holding, congrArg UScalar.val slot⟩
      · rintro ⟨holding, slot⟩
        have same : other.holding.val = ticket.holding.val := congrArg (fun a : Acct => a.val) holding
        exact ⟨UScalar.eq_of_val_eq same, UScalar.eq_of_val_eq slot⟩
    rw [indexed_volume_at newShard represented newBound, indexed_volume_at atShard lot.represented oldBound]
    simpa only [← sameAddress] using
      sale_lot_volume lot.book closing (Acct.of ticket.holding) ticket.slot.val shares _ changes ran
        (Acct.of other.holding) other.slot.val
  · have elsewhere : ticketAddress other ≠ ticketAddress ticket :=
      fun equal => sameShard ((congrArg Prod.fst equal).trans route.symm)
    rw [ite_eq_right elsewhere]
    unfold indexedVolume
    rw [Slice.set_val_eq, List.getElem?_set_ne (Ne.symm sameShard)]

/-- A live active prefix names slots that hold shares. Distinct indices in
the prefix cannot refer to the same physical slot. -/
structure LiveTicketPrefix {M : Type} (tickets : Slice (books.lots.Ticket M))
    (records : Slice books.Books) (active : ℕ) : Prop where
  positive : ∀ (i : ℕ) ticket, i < active → tickets.val[i]? = some ticket →
    0 < indexedVolume records ticket
  distinct : ∀ (i j : ℕ) first second, i < j → j < active →
    tickets.val[i]? = some first → tickets.val[j]? = some second →
    ticketAddress first ≠ ticketAddress second

/-- The expected full-sale receipt indices and share counts, read at
opening in the order the production loop visits them. -/
def openingSaleQuantities {M : Type} (tickets : Slice (books.lots.Ticket M))
    (records : Slice books.Books) (active : ℕ) : List (ℕ × ℕ) :=
  (List.range active).reverse.map fun i => (i, (tickets.val[i]?).elim 0 (indexedVolume records))

private theorem earlier_sale_quantities {W M : Type} {tickets : Slice (books.lots.Ticket M)}
    {records after : Slice books.Books} {price : ℕ → ℕ → ℕ} {i before shares : ℕ} {ticket : books.lots.Ticket M}
    {receipt : books.Sale}
    (ready : IndexedBooksReady W tickets records (i + 1))
    (live : LiveTicketPrefix tickets records (i + 1))
    (found : tickets.val[i]? = some ticket)
    (posting : bookLiquidationPosting W indexedVolume ticketSelection price records after ticket before shares
      receipt) :
    openingSaleQuantities tickets after i = openingSaleQuantities tickets records i := by
  unfold openingSaleQuantities
  apply List.map_congr_left
  intro j member
  have inside := List.mem_range.mp (List.mem_reverse.mp member)
  cases located : tickets.val[j]? with
  | none => simp
  | some other =>
    have apart := live.distinct _ _ _ _ inside (Nat.lt_succ_self _) located found
    have read := indexed_volume_after_posting ready posting (inside.trans (Nat.lt_succ_self _)) located
    simp [read, apart]

private theorem earlier_tickets_live {W M : Type} {tickets : Slice (books.lots.Ticket M)}
    {records after : Slice books.Books} {price : ℕ → ℕ → ℕ} {i before shares : ℕ} {ticket : books.lots.Ticket M}
    {receipt : books.Sale}
    (ready : IndexedBooksReady W tickets records (i + 1))
    (live : LiveTicketPrefix tickets records (i + 1))
    (found : tickets.val[i]? = some ticket)
    (posting : bookLiquidationPosting W indexedVolume ticketSelection price records after ticket before shares
      receipt) :
    LiveTicketPrefix tickets after i := by
  constructor
  · intro j other inside same
    have before := inside.trans (Nat.lt_succ_self _)
    have apart := live.distinct _ _ _ _ inside (Nat.lt_succ_self _) same found
    rw [indexed_volume_after_posting ready posting before same, ite_eq_right apart]
    exact live.positive _ _ before same
  · intro j k first second ordered inside
    exact live.distinct j k first second ordered (inside.trans (Nat.lt_succ_self _))

/-- A partial sale keeps the selected slot live. A complete sale removes it
from the prefix while leaving every earlier slot live. A full request
therefore sells once at every opening index. A limited request can stop
with live tickets only after it has supplied the requested shares. -/
theorem live_liquidation_history {W M O : Type} {tickets : Slice (books.lots.Ticket M)}
    {observed : O → Slice books.Books → books.lots.Ticket M → books.Sale → O → Prop}
    {price : ℕ → ℕ → ℕ} {full : Bool} {records closing : Slice books.Books} {active sold left kept remainder : ℕ}
    {state final : O} {sales : List (ℕ × ℕ)}
    (history : LiquidationHistory indexedVolume (bookLiquidationPosting W indexedVolume ticketSelection price)
      observed tickets.val full records active sold left state closing kept remainder final sales)
    (ready : IndexedBooksReady W tickets records active)
    (live : LiveTicketPrefix tickets records active) :
    LiveTicketPrefix tickets closing kept ∧
      (full = true → kept = 0 ∧ sales = openingSaleQuantities tickets records active) ∧
      (full = false → remainder = 0 ∨ kept = 0) := by
  induction history with
  | empty => exact ⟨live, fun _ => ⟨rfl, rfl⟩, fun _ => Or.inr rfl⟩
  | unsold found stopped =>
    have positive := live.positive _ _ (Nat.lt_succ_self _) found
    refine ⟨live, ?_, ?_⟩
    · intro fullMode
      simp [takeShares, fullMode] at stopped
      omega
    · intro limited
      left
      simp [takeShares, limited] at stopped
      omega
  | @partly i _ _ _ _ _ _ _ _ limited found _ part posted _ =>
    refine ⟨⟨?_, live.distinct⟩, by simp [limited], fun _ => Or.inl rfl⟩
    intro j other inside same
    have read := indexed_volume_after_posting ready posted inside same
    by_cases earlier : j < i
    · have apart := live.distinct _ _ _ _ earlier (Nat.lt_succ_self _) same found
      rw [read, ite_eq_right apart]
      exact live.positive _ _ inside same
    · have last : j = i := by omega
      subst j
      rw [found] at same
      cases same
      rw [read, ite_eq_left rfl]
      omega
  | exhausted found _ _ posted _ _ ih =>
    obtain ⟨closingLive, drained, paid⟩ :=
      ih ((indexed_books_preserved ready posted).prefix (Nat.le_succ _))
        (earlier_tickets_live ready live found posted)
    refine ⟨closingLive, ?_, paid⟩
    intro fullMode
    obtain ⟨noneLeft, exactSales⟩ := drained fullMode
    refine ⟨noneLeft, ?_⟩
    rw [exactSales, earlier_sale_quantities ready live found posted]
    simp [openingSaleQuantities, List.range_succ, List.reverse_append, found]

/-- The translated scheduled liquidation preserves live retained slots.
Under its opening index and observer contracts, full mode sells every
ticket, and limited mode ends with either no request or no tickets. -/
theorem live_liquidation_replays {W M Q O C : Type}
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
    (ready : IndexedBooksReady W tickets records active.val) (live : LiveTicketPrefix tickets records active.val)
    (openingObserver : observerReady state records active.val) :
    books.lots.liquidate saleBook scheduledTickets observer pricing records tickets active left full quote state ⦃
      out => ∃ sales, LiquidationHistory indexedVolume (bookLiquidationPosting W indexedVolume ticketSelection price)
        observed tickets.val full records active.val 0 left.val state out.2.1 out.2.2.1.val out.1.val out.2.2.2 sales ∧
        IndexedBooksReady W tickets out.2.1 out.2.2.1.val ∧ observerReady out.2.2.2 out.2.1 out.2.2.1.val ∧
        LiveTicketPrefix tickets out.2.1 out.2.2.1.val ∧
        (full = true → out.2.2.1.val = 0 ∧ sales = openingSaleQuantities tickets records active.val) ∧
        (full = false → out.1.val = 0 ∨ out.2.2.1.val = 0) ⦄ := by
  step with indexed_liquidation_replays pricing observer quote full tickets observed observerReady rounded price priced
    observe records active left state bound ready openingObserver as ⟨out, sales, history, closing, closingObserver⟩
  exact ⟨sales, history, closing, closingObserver, live_liquidation_history history ready live⟩

end Merrillfront.Monthly.Scheduled
