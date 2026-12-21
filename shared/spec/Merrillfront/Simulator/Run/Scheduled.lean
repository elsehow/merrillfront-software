module

public import Merrillfront.Simulator.Run.MonthlyProof

/-! The scheduled account runner agrees with the specified policy and ledger
phase composition. The ledger operations supply their journal contracts. -/

@[expose] public section

namespace Merrillfront.Monthly.Scheduled

open Aeneas.Std monthly.scheduled

variable {B P Level Choice Spending Market Paid Receipt Record E J Person Account Security Wrapper BE : Type}
  [DecidableEq J] [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account]

variable (journal : BookJournal B J Person Account Security Wrapper)
variable (book : settlement.Book B Level Spending Market Paid Receipt BE)

/-- Each ledger operation that takes a mutable book accounts for the postings
it applied, including any prefix applied before its own refusal. -/
structure BookOperations : Prop where
  rebalance : ∀ b month level target spending,
    Preserves journal.appends b (book.rebalance b month level target spending)
  wages : ∀ {b after month level spending},
    book.record_wages b month level spending = .ok after → journal.appends b after
  income : ∀ {b after level spending},
    book.record_income b level spending = .ok after → journal.appends b after
  pay : ∀ b month level spending,
    Preserves journal.appends b (book.pay b month level spending)
  grow : ∀ {b after spending market},
    book.grow b spending market = .ok after → journal.appends b after
  death : ∀ {b after month level},
    book.pass_at_death b month level = .ok after → journal.appends b after
  assess : ∀ {b after month level last receipt report},
    book.assess b month level last receipt = .ok (after, report) → journal.appends b after

private theorem appends_self (b : B) : journal.appends b b :=
  journal.appends_of_unchanged ⟨rfl, rfl⟩

attribute [local simp] bind_tc_eq core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- A review uses the opening book, and a skipped review posts nothing. -/
theorem review_appends (contracts : BookOperations journal book) (b : B) (month : Usize)
    (level target : Level) (spending : Spending) :
    Preserves journal.appends b (settlement.review book b month level target spending) := by
  intro result closing returned
  unfold settlement.review at returned
  obtain ⟨reviews, _, ended⟩ := bind_returned returned
  cases reviews with
  | false =>
    have same := (Prod.mk.inj (Result.ok_injective ended)).2
    exact same ▸ appends_self journal b
  | true =>
    obtain ⟨⟨response, after⟩, ran, ended⟩ := bind_returned ended
    have same : after = closing := by
      cases response <;> simp_all
    exact same ▸ contracts.rebalance b month level target spending response after ran

/-- A payment refusal returns the book left by payment. Successful payment
is followed by growth, and the mark reads the resulting book. -/
theorem settle_appends (contracts : BookOperations journal book) (b : B) (month : Usize)
    (level : Level) (spending : Spending) (market : Market) :
    Preserves journal.appends b (settlement.settle book b month level spending market) := by
  intro result closing returned
  unfold settlement.settle at returned
  obtain ⟨withWages, wages, rest⟩ := bind_returned returned
  obtain ⟨withIncome, income, rest⟩ := bind_returned rest
  obtain ⟨⟨response, paidBook⟩, paid, rest⟩ := bind_returned rest
  have postings := journal.appends_trans (contracts.wages wages)
    (journal.appends_trans (contracts.income income) (contracts.pay _ _ _ _ _ _ paid))
  cases response with
  | Err reason =>
    have returned : (.ok (.Err reason, paidBook) : Result _) = .ok (result, closing) := by
      simpa using rest
    exact (Prod.mk.inj (Result.ok_injective returned)).2 ▸ postings
  | Ok receipt =>
    simp at rest
    obtain ⟨grown, grew, rest⟩ := bind_returned rest
    obtain ⟨_, _, ended⟩ := bind_returned rest
    have same := (Prod.mk.inj (Result.ok_injective ended)).2
    exact same ▸ journal.appends_trans postings (contracts.grow grew)

/-- Death postings precede assessment. A terminal month always assesses,
and the terminal mark reads the post-assessment book. -/
theorem close_appends (contracts : BookOperations journal book) (b : B) (month : Usize)
    (level : Level) (last : Bool) (receipt : Receipt) :
    Preserves journal.appends b (settlement.close book b month level last receipt) := by
  intro result closing returned
  unfold settlement.close at returned
  obtain ⟨afterDeath, death, rest⟩ := bind_returned returned
  obtain ⟨⟨afterYear, yearReceipt⟩, assessed, ended⟩ := bind_returned rest
  have year : journal.appends afterDeath afterYear := by
    cases last with
    | true => exact contracts.assess assessed
    | false =>
      obtain ⟨closesYear, _, branch⟩ := bind_returned assessed
      cases closesYear with
      | true => exact contracts.assess branch
      | false =>
        have same := (Prod.mk.inj (Result.ok_injective branch)).1
        exact same ▸ appends_self journal afterDeath
  have same : afterYear = closing := by
    cases last with
    | false => exact (Prod.mk.inj (Result.ok_injective ended)).2
    | true =>
      obtain ⟨_, _, marked⟩ := bind_returned ended
      exact (Prod.mk.inj (Result.ok_injective marked)).2
  exact same ▸ journal.appends_trans (contracts.death death) year

variable (policy : Policy P B Level Spending Market Receipt BE Choice Record E)

/-- Allocation and budget both read the opening book, before any of the month's
trades, and market sampling follows budget. The review is given the budget's
spending and nothing else of the draw. Settlement uses the opening level. The
close uses the market's closing level before the observer sees the receipt. -/
def phases : monthly.Turn (AccountTurn B P) (Allocation Choice Level)
    (Spending × Record × Market) (Receipt × Record × Level) E where
  decide := fun state => do
    let (choice, p') ← policy.decide state.policy state.book state.month
    .ok (choice, {state with policy := p'})
  draw := fun state allocation => do
    let ((spending, record), budgeted) ← policy.budget state.policy state.book state.month allocation.decision
    let (market, sampled) ← policy.market budgeted state.month
    .ok (.Ok (spending, record, market), {state with policy := sampled})
  trade := fun state allocation (spending, _, _) => do
    let (traded, b') ← settlement.review book state.book state.month allocation.level allocation.target
      spending
    match traded with
    | .Ok _ => .ok (.Ok (), {state with book := b'})
    | .Err reason =>
      let error ← policy.accounting reason
      .ok (.Err error, {state with book := b'})
  settle := fun state allocation (spending, record, market) => do
    let (paid, b') ← settlement.settle book state.book state.month allocation.level spending market
    match paid with
    | .Ok receipt =>
      let level ← policy.closing_level market
      .ok (.Ok (receipt, record, level), {state with book := b'})
    | .Err reason =>
      let error ← policy.accounting reason
      .ok (.Err error, {state with book := b'})
  close := fun state (receipt, record, level) => do
    let (receipt', b') ← settlement.close book state.book state.month level state.last receipt
    let (result, p') ← policy.observe state.policy state.month receipt' record
    .ok (result, {state with book := b', policy := p'})

/-- The production Turn implementation invokes the specified phases. -/
theorem phases_agree :
    AccountTurn.Insts.MonthlyTurnAllocationTupleClause0_SpendingClause1_RecordClause0_MarketTupleClause0_ReceiptClause1_RecordClause0_LevelClause1_Error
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
  · intro state allocation ⟨spending, _, _⟩ _ closing returned
    obtain ⟨⟨response, b'⟩, reviewed, rest⟩ := bind_returned returned
    have appended := review_appends journal book contracts state.book state.month allocation.level
      allocation.target spending response b' reviewed
    cases response with
    | Ok value =>
      rw [← (Prod.mk.inj (Result.ok_injective rest)).2]
      exact appended
    | Err reason =>
      obtain ⟨_, _, ended⟩ := bind_returned rest
      rw [← (Prod.mk.inj (Result.ok_injective ended)).2]
      exact appended
  · intro state allocation ⟨spending, _, market⟩ _ closing returned
    obtain ⟨⟨response, b'⟩, settled, rest⟩ := bind_returned returned
    have appended := settle_appends journal book contracts state.book state.month allocation.level spending market response b' settled
    cases response <;> obtain ⟨_, _, ended⟩ := bind_returned rest <;>
      rw [← (Prod.mk.inj (Result.ok_injective ended)).2] <;> exact appended
  · intro state ⟨receipt, record, level⟩ _ closing returned
    obtain ⟨⟨report, b'⟩, closed, rest⟩ := bind_returned returned
    obtain ⟨⟨_, _⟩, _, ended⟩ := bind_returned rest
    have same := (Prod.mk.inj (Result.ok_injective ended)).2
    rw [← same]
    exact close_appends journal book contracts state.book state.month level state.last receipt report b' closed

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
