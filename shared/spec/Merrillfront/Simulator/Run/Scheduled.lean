module

public import Merrillfront.Simulator.Run.MonthlyProof

/-! The scheduled account runner agrees with the specified policy and month
composition. The ledger's month supplies its journal contract. -/

@[expose] public section

namespace Merrillfront.Monthly.Scheduled

open Aeneas.Std monthly.scheduled

variable {B P Level Choice Spending Market Receipt Record E J Person Account Security Wrapper BE : Type}
  [DecidableEq J] [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account]

variable (journal : BookJournal B J Person Account Security Wrapper)
variable (book : Book B Level Spending Market Receipt BE)

/-- The book's month accounts for the postings it applied, including any
prefix applied before its own refusal. -/
def BookOperations : Prop :=
  ∀ b month level target spending market last,
    Preserves journal.appends b (book.run_month b month level target spending market last)

variable (policy : Policy P B Level Spending Market Receipt BE Choice Record E)

/-- Allocation and budget both read the opening book, before any of the month's
trades, and market sampling follows budget. The book then runs its month on the
allocation, the budget's spending and the market, and the observer sees the
receipt and the closed book. -/
def phases : monthly.Turn (AccountTurn B P) (Allocation Choice Level)
    (Spending × Record × Market) (Receipt × Record) E where
  decide := fun state => do
    let (choice, p') ← policy.decide state.policy state.book state.month
    .ok (choice, {state with policy := p'})
  draw := fun state allocation => do
    let ((spending, record), budgeted) ← policy.budget state.policy state.book state.month allocation.decision
    let (market, sampled) ← policy.market budgeted state.month
    .ok (.Ok (spending, record, market), {state with policy := sampled})
  settle := fun state allocation (spending, record, market) => do
    let (run, b') ← book.run_month state.book state.month allocation.level allocation.target spending market
      state.last
    match run with
    | .Ok receipt => .ok (.Ok (receipt, record), {state with book := b'})
    | .Err reason =>
      let error ← policy.accounting reason
      .ok (.Err error, {state with book := b'})
  close := fun state (receipt, record) => do
    let (result, p') ← policy.observe state.policy state.book state.month receipt record
    .ok (result, {state with policy := p'})

/-- The production Turn implementation invokes the specified phases. -/
theorem phases_agree :
    AccountTurn.Insts.MonthlyTurnAllocationTupleClause0_SpendingClause1_RecordClause0_MarketPairClause1_Error
      book policy = phases book policy := by
  rfl

/-- The accounting evidence belongs to the ledger. -/
def stateJournal : BookJournal (AccountTurn B P) J Person Account Security Wrapper where
  books := journal.books ∘ AccountTurn.book
  entries := journal.entries ∘ AccountTurn.book

/-- The policy and sampler leave the book unchanged. Each accounting phase
preserves the journal, including before a refusal from the observer. -/
theorem bookPhases (contracts : BookOperations journal book) :
    BookPhases (stateJournal (P := P) journal) (phases book policy) := by
  constructor
  · intro state _ closing returned
    obtain ⟨⟨_, _⟩, _, ended⟩ := bind_returned returned
    have same := (Prod.mk.inj (Result.ok_injective ended)).2
    rw [← same]
    exact ⟨rfl, rfl⟩
  · intro state allocation _ closing returned
    obtain ⟨⟨⟨_, _⟩, _⟩, _, rest⟩ := bind_returned returned
    obtain ⟨⟨_, _⟩, _, ended⟩ := bind_returned rest
    have same := (Prod.mk.inj (Result.ok_injective ended)).2
    rw [← same]
    exact ⟨rfl, rfl⟩
  · intro state allocation ⟨spending, _, market⟩ _ closing returned
    obtain ⟨⟨response, b'⟩, ran, rest⟩ := bind_returned returned
    have appended := contracts _ _ _ _ _ _ _ response b' ran
    cases response with
    | Ok receipt =>
      rw [← (Prod.mk.inj (Result.ok_injective rest)).2]
      exact appended
    | Err reason =>
      obtain ⟨_, _, ended⟩ := bind_returned rest
      rw [← (Prod.mk.inj (Result.ok_injective ended)).2]
      exact appended
  · intro state ⟨receipt, record⟩ _ closing returned
    obtain ⟨⟨_, _⟩, _, ended⟩ := bind_returned returned
    rw [← (Prod.mk.inj (Result.ok_injective ended)).2]
    exact journal.appends_of_unchanged ⟨rfl, rfl⟩

/-- The range end determines the terminal month. The observer may stop the
run earlier, and each callback still receives its absolute month index. -/
def callback : AccountTurn B P → Usize → Result (TurnResult E × AccountTurn B P) :=
  fun state month => do
    let next ← month + 1#usize
    turn (phases book policy) {state with month, last := decide (next = state.end)}

/-- The extracted callback agrees on order, index, stop and refusal. -/
theorem callback_agrees :
    (AccountTurn.Insts.MonthlyMonthStep book policy).step = callback book policy := by
  funext state month
  unfold AccountTurn.Insts.MonthlyMonthStep AccountTurn.Insts.MonthlyMonthStep.step callback
  simp only [phases_agree, step_turn_in_place]

/-- The production schedule uses the translated callback for the requested
range, returning its completion count or the first refusal. -/
theorem run_agrees (range : core.ops.range.Range Usize) (b : B) (p : P) :
    monthly.scheduled.run book policy b p range = (do
      let (result, _) ← months (callback book policy) (range.end.val - range.start.val)
        range.start 0#usize ⟨range.start, range.end, false, b, p⟩
      .ok result) := by
  rw [monthly.scheduled.run, advance_in_place, callback_agrees]

/-- The loop used by the production schedule replays accepted journal entries
through the final attempted month and reconciles each jurisdiction. -/
theorem advance_books_balance [Fintype Person] (contracts : BookOperations journal book)
    (range : core.ops.range.Range Usize) (opening closing : AccountTurn B P) (result : core.result.Result Usize E)
    (returned : monthly.advance_in_place (AccountTurn.Insts.MonthlyMonthStep book policy) range opening =
      .ok (result, closing)) :
    (stateJournal journal).reconciles opening closing := by
  apply advance_journal_balance (stateJournal journal) _ _ range opening closing result returned
  intro state month status after stepped
  rw [callback_agrees] at stepped
  obtain ⟨next, _, ran⟩ := bind_returned stepped
  exact turn_appends (stateJournal journal) (bookPhases journal book policy contracts)
    {state with month, last := decide (next = state.end)} status after ran

end Merrillfront.Monthly.Scheduled
