module

public import Merrillfront.Simulator.Run.ShardedHoldings

/-! The scheduled liquidation reads the active tickets from the end of the
list. Each accepted sale passes its receipt and updated books to the observer
before moving on. The active prefix specifies the tickets kept by Rust. -/

@[expose] public section

namespace Merrillfront.Monthly.Scheduled

open Aeneas Aeneas.Std

variable {B T R O Q : Type}

/-- Shares taken from the current lot. A full liquidation ignores the
requested quantity. -/
def takeShares (full : Bool) (left held : ℕ) : ℕ :=
  if full then held else min left held

/-- Each observed sale is recorded at its ticket's original index. An
exhausted ticket is removed. A partial sale is the last sale and keeps its
ticket. The witnesses carry the book posting and the observation in order. -/
inductive LiquidationHistory (volume : Slice B → T → ℕ)
    (posted : Slice B → Slice B → T → ℕ → R → Prop)
    (observed : O → Slice B → T → R → O → Prop) (tickets : List T) (full : Bool) :
    Slice B → ℕ → ℕ → O → Slice B → ℕ → ℕ → O → List (ℕ × ℕ) → Prop
  | empty : LiquidationHistory volume posted observed tickets full books 0 left state books 0 left state []
  | unsold : tickets[i]? = some t → takeShares full left (volume books t) = 0 →
      LiquidationHistory volume posted observed tickets full books (i + 1) left state books (i + 1) left state []
  | partly : full = false → tickets[i]? = some t → 0 < left → left < volume books t →
      posted books after t left receipt → observed state after t receipt report →
      LiquidationHistory volume posted observed tickets full books (i + 1) left state after (i + 1) 0 report [(i, left)]
  | exhausted : tickets[i]? = some t → 0 < volume books t → (full = false → volume books t ≤ left) →
      posted books after t (volume books t) receipt → observed state after t receipt report →
      LiquidationHistory volume posted observed tickets full after i
        (if full then left else left - volume books t) report closing active remainder final receipts →
      LiquidationHistory volume posted observed tickets full books (i + 1) left state closing active
        remainder final ((i, volume books t) :: receipts)

variable (ticketApi : lot_index.SaleTicket T) (saleApi : lot_index.SaleBook B R)
variable (pricing : lot_index.Proceeds Q) (observer : core.ops.function.FnMut O (Slice B × T × R) Unit)
variable (quote : Q) (full : Bool) (tickets : Slice T)
variable (volume : Slice B → T → ℕ) (select : T → lot_index.Selection)
variable (posted : Slice B → Slice B → T → ℕ → R → Prop)
variable (observed : O → Slice B → T → R → O → Prop)
variable (ready : Slice B → ℕ → Prop)

variable (observerReady : O → Slice B → ℕ → Prop)

/-- The observer is called with the selected ticket, the actual successful
sale result and its journal posting. Its state invariant describes the
active prefix before the sale and the retained prefix after observation. -/
def SaleObserverContract : Prop :=
  ∀ state records after i t left (sale : lot_index.Sale R),
    tickets.val[i]? = some t → ready records (i + 1) → observerReady state records (i + 1) →
    lot_index.sell_lot saleApi pricing records (select t) left full quote = .ok (some sale, after) →
    posted records after t (takeShares full left.val (volume records t)) sale.receipt →
    observer.call_mut state (after, t, sale.receipt) ⦃ out =>
      observed state after t sale.receipt out.2 ∧
        observerReady out.2 after (if sale.exhausted then i else i + 1) ⦄

/-- The lot step supplies the posting, quantity and exhaustion result. The
observer can track receipts and update derived state from the changed books. -/
structure LiquidationOperations : Prop where
  selection : ∀ t, ticketApi.select t = .ok (select t)
  sale : ∀ records i t left, tickets.val[i]? = some t → ready records (i + 1) →
    let count := takeShares full left.val (volume records t)
    lot_index.sell_lot saleApi pricing records (select t) left full quote ⦃ out =>
      if count = 0 then out = (none, records) else
        ∃ sold, out.1 = some sold ∧ posted records out.2 t count sold.receipt ∧
          sold.exhausted = decide (count = volume records t) ∧
          sold.left.val = (if full then left.val else left.val - count) ∧
          (sold.exhausted = true → ready out.2 i) ⦄
  observe : SaleObserverContract saleApi pricing observer quote full tickets volume select posted observed ready observerReady

open RustBooks in
/-- The selected shard and represented lot at a reachable liquidation step. -/
structure RoutedLot (W : Type) (records : Slice books.Books) (selected : lot_index.Selection)
    (held : ℕ) where
  index : Usize
  route : index.val = selected.pool.val / 8
  bound : index.val < records.length
  book : RustSpecBooks 2 W
  represented : Represents 2 records.val[index.val] book
  account : selected.account.val < records.val[index.val].accounts.length
  quantity : ((book.holdings.lots (Acct.of selected.account)).getD selected.slot.val none).elim 0 Block.shares = held

open RustBooks in
/-- The real integer journal for one observed sale, with the matched sweep,
cash restored, and the reported proceeds and costs. -/
def bookLiquidationPosting (W : Type) (volume : Slice books.Books → T → ℕ)
    (select : T → lot_index.Selection) (records after : Slice books.Books)
    (ticket : T) (shares : ℕ) (receipt : books.Sale) : Prop :=
  ∃ (lot : RoutedLot W records (select ticket) (volume records ticket)) (changed : books.Books)
    (closing : RustSpecBooks 2 W) (proceeds : ℕ) (changes : Fin 2 → ℕ → Change),
    after = records.set lot.index changed ∧ Represents 2 changed closing ∧
    changed.accounts.length = (records.val[lot.index.val]'lot.bound).accounts.length ∧
    closing.holdings.cash = lot.book.holdings.cash ∧
    lot.book.run [.sell (Acct.of (select ticket).account) (select ticket).slot.val shares proceeds,
      .withdraw (Acct.of (select ticket).account) proceeds] = some (closing, changes) ∧
    SaleReports (parts receipt.proceeds) (receipt.costs.val.map parts) changes

open RustBooks in
/-- The shared Rust book's sale proof supplies the loop's posting contract
once each active ticket routes to a represented lot and its rounded price
fits. The adapter supplies the remaining-prefix invariant and observer. -/
theorem book_liquidation_operations {W : Type}
    (volume : Slice books.Books → T → ℕ)
    (observer : core.ops.function.FnMut O (Slice books.Books × T × books.Sale) Unit)
    (observed : O → Slice books.Books → T → books.Sale → O → Prop)
    (ready : Slice books.Books → ℕ → Prop) (observerReady : O → Slice books.Books → ℕ → Prop)
    (selection : ∀ t, ticketApi.select t = .ok (select t))
    (route : ∀ records i t, tickets.val[i]? = some t → ready records (i + 1) →
      RoutedLot W records (select t) (volume records t))
    (rounded : U64 → U64) (price : ∀ q, pricing.cents quote q = .ok (rounded q))
    (fits : ∀ records i t (found : tickets.val[i]? = some t) (valid : ready records (i + 1)) (left q : U64),
      q.val = takeShares full left.val (volume records t) →
      (route records i t found valid).book.holdings.cash (Acct.of (select t).account) + (rounded q).val ≤ U64.max)
    (preserves : ∀ {records after i t receipt}, tickets.val[i]? = some t → ready records (i + 1) →
      bookLiquidationPosting W volume select records after t (volume records t) receipt → ready after i)
    (observe : SaleObserverContract saleBook pricing observer quote full tickets volume select
      (bookLiquidationPosting W volume select) observed ready observerReady) :
    LiquidationOperations ticketApi saleBook pricing observer quote full tickets volume select
      (bookLiquidationPosting W volume select) observed ready observerReady := by
  refine ⟨selection, ?_, observe⟩
  intro records i t left found valid
  let lot := route records i t found valid
  have sold := sell_lot_journal pricing quote records (select t) left full lot.index lot.route
    lot.bound lot.book lot.represented lot.account rounded (fun q _ => price q)
    (fun q count => fits records i t found valid left q (by simpa only [takeShares, lot.quantity] using count))
  simp only [lot.quantity] at sold
  step with sold as ⟨out, posting⟩
  by_cases zero : (if full then volume records t else min left.val (volume records t)) = 0
  · simpa only [takeShares, zero, ite_true] using posting
  · simp only [takeShares, zero, ite_false]
    simp only [zero, ite_false] at posting
    obtain ⟨sale, changed, closing, changes, q, agrees, represented, accounts, _, exhausted, remainder, cash, ran, report⟩ := posting
    subst out
    refine ⟨sale, rfl, ⟨lot, changed, closing, (rounded q).val, changes, rfl, represented, accounts, cash, ran, report⟩,
      exhausted, remainder, ?_⟩
    intro all
    have eqHeld : (if full then volume records t else min left.val (volume records t)) = volume records t := by
      exact of_decide_eq_true (exhausted.symm.trans all)
    apply preserves found valid
    rw [eqHeld] at ran
    exact ⟨lot, changed, closing, (rounded q).val, changes, rfl, represented, accounts, cash, ran, report⟩

private theorem spec_with_result {A : Type} {result : Result A} {P : A → Prop}
    (h : WP.spec result P) : WP.spec result (fun out => result = .ok out ∧ P out) := by
  cases result <;> simp_all

/-- The production loop processes the active suffix in descending ticket
order. It returns the prefix length, unsold request, booked changes and
observations that the ordered history specifies. -/
theorem liquidate_replays
    (ops : LiquidationOperations ticketApi saleApi pricing observer quote full tickets volume select posted observed
      ready observerReady)
    (records : Slice B) (active : Usize) (left : U64) (state : O) (bound : active.val ≤ tickets.length)
    (represented : ready records active.val) (openingObserver : observerReady state records active.val) :
    lot_index.liquidate saleApi ticketApi pricing observer records tickets active left full quote state ⦃
      out => ∃ sales, LiquidationHistory volume posted observed tickets.val full records active.val left.val state
        out.2.1 out.2.2.1.val out.1.val out.2.2.2 sales ∧ observerReady out.2.2.2 out.2.1 out.2.2.1.val ⦄ := by
  change lot_index.liquidate_loop saleApi ticketApi pricing observer records tickets active left full quote state ⦃
    out => ∃ sales, LiquidationHistory volume posted observed tickets.val full records active.val left.val state
      out.2.1 out.2.2.1.val out.1.val out.2.2.2 sales ∧ observerReady out.2.2.2 out.2.1 out.2.2.1.val ⦄
  generalize lengthEq : active.val = n at represented openingObserver ⊢
  induction n generalizing records active left state with
  | zero =>
    rw [lot_index.liquidate_loop, loop.eq_1]
    have stop : ¬ active > 0#usize := by scalar_tac
    simp [lot_index.liquidate_loop.body, stop, lengthEq]
    exact ⟨⟨[], .empty⟩, openingObserver⟩
  | succ n ih =>
    rw [lot_index.liquidate_loop, loop.eq_1]
    have more : active > 0#usize := by scalar_tac
    simp only [lot_index.liquidate_loop.body, more, ite_true]
    step with Usize.sub_spec (show (1#usize).val ≤ active.val by scalar_tac) as ⟨last, lastValue, _⟩
    have lastEq : last.val = n := by scalar_tac
    have valid : last.val < tickets.length := by omega
    step with Slice.index_usize_spec tickets last valid as ⟨t, ticketEq⟩
    have top : tickets.val[n]? = some t := by subst t; simp [← lastEq, List.getElem?_eq_getElem valid]
    rw [ops.selection t]
    step with spec_with_result (ops.sale records n t left top represented) as ⟨out, returned, sold⟩
    by_cases zero : takeShares full left.val (volume records t) = 0
    · simp [zero] at sold
      subst out
      simp [lengthEq]
      exact ⟨⟨[], .unsold top zero⟩, openingObserver⟩
    · simp only [zero, ite_false] at sold
      obtain ⟨sale, response, posting, exhausted, remainder, nextReady⟩ := sold
      obtain ⟨reply, after⟩ := out
      dsimp only at response
      subst reply
      step with ops.observe state records after n t left sale top represented openingObserver returned posting
        as ⟨report, reporting, nextObserver⟩
      obtain ⟨done, updated⟩ := report
      cases done
      by_cases drained : takeShares full left.val (volume records t) = volume records t
      · have takePositive : 0 < volume records t := by omega
        have fits : full = false → volume records t ≤ left.val := by
          intro limited
          simp [takeShares, limited] at drained
          exact drained
        have advanced : sale.exhausted = true := by simp [exhausted, drained]
        simp [advanced]
        change lot_index.liquidate_loop saleApi ticketApi pricing observer after tickets last sale.left full quote updated ⦃
          endState => (∃ sales, LiquidationHistory volume posted observed tickets.val full records (n + 1) left.val state
            endState.2.1 endState.2.2.1.val endState.1.val endState.2.2.2 sales) ∧
            observerReady endState.2.2.2 endState.2.1 endState.2.2.1.val ⦄
        have continuing : observerReady updated after n := by simpa [advanced] using nextObserver
        step with ih after last sale.left updated (by omega) lastEq (nextReady advanced) continuing
          as ⟨out, sales, history, closingObserver⟩
        refine ⟨⟨(n, volume records t) :: sales, .exhausted top takePositive fits ?_ reporting ?_⟩, closingObserver⟩
        · simpa only [drained] using posting
        · simpa only [lastEq, remainder, drained] using history
      · have limited : full = false := by cases full <;> simp_all [takeShares]
        have partFits : left.val < volume records t := by
          simp [takeShares, limited] at drained
          omega
        have quantity : takeShares full left.val (volume records t) = left.val := by simp [takeShares, limited, Nat.min_eq_left partFits.le]
        have positive : 0 < left.val := by omega
        have stopped : sale.exhausted = false := by simp [exhausted, drained]
        have paid : sale.left.val = 0 := by rw [remainder, quantity, limited]; simp
        simp [stopped, lengthEq, paid, limited]
        exact ⟨⟨_, .partly rfl top positive partFits (quantity ▸ posting) reporting⟩, by simpa [stopped] using nextObserver⟩

/-- Limited sales conserve the integer request. Full liquidation leaves the
request unchanged and has no partial-sale constructor. -/
theorem LiquidationHistory.conserves
    {opening closing : Slice B} {active left kept remainder : ℕ} {state final : O}
    {sales : List (ℕ × ℕ)}
    (history : LiquidationHistory volume posted observed tickets.val full opening active left state
      closing kept remainder final sales) :
    if full then remainder = left else remainder + (sales.map Prod.snd).sum = left := by
  induction history with
  | empty => cases full <;> simp
  | unsold => cases full <;> simp
  | partly limited => simp [limited]
  | exhausted _ positive fits _ _ _ ih =>
    cases full with
    | true => simpa using ih
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons] at ih ⊢
      have := fits rfl
      omega

/-- The returned prefix can only shrink. Every sale names a distinct
opening ticket, in descending order of its original index. -/
theorem LiquidationHistory.ordered
    {opening closing : Slice B} {active left kept remainder : ℕ} {state final : O}
    {sales : List (ℕ × ℕ)}
    (history : LiquidationHistory volume posted observed tickets.val full opening active left state
      closing kept remainder final sales) :
    kept ≤ active ∧ sales.Pairwise (fun earlier later => later.1 < earlier.1) ∧
      ∀ sale ∈ sales, sale.1 < active := by
  induction history with
  | empty => simp
  | unsold => simp
  | partly => simp
  | exhausted _ _ _ _ _ _ ih =>
    obtain ⟨le, ordered, earlier⟩ := ih
    refine ⟨le.trans (Nat.le_succ _), List.pairwise_cons.mpr ⟨earlier, ordered⟩, ?_⟩
    intro sale member
    rcases List.mem_cons.mp member with rfl | rest
    · exact Nat.lt_succ_self _
    · exact (earlier sale rest).trans (Nat.lt_succ_self _)

end Merrillfront.Monthly.Scheduled
