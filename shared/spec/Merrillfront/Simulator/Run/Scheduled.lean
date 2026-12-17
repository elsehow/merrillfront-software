module

public import Merrillfront.Simulator.Run.MonthlyProof
public import Merrillfront.Simulator.Run.Settlement

/-! Book obligations for the scheduled account runner. The review, settlement and
close functions come from Rust. The ledger methods they call and their correspondence
to the operation journal are supplied as contracts. -/

@[expose] public section

namespace Merrillfront.Monthly.Scheduled

open Aeneas.Std

variable {B P Level Choice Spending Market Paid Receipt Record E J Person Account Security Wrapper : Type}
  [DecidableEq J] [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account]

variable (journal : BookJournal B J Person Account Security Wrapper)
variable (book : settlement.Book B Level Spending Market Paid Receipt E)

/-- Each ledger operation that takes a mutable book accounts for the postings
it applied, including any prefix applied before its own refusal. -/
structure BookOperations : Prop where
  rebalance : ∀ b month level target,
    Preserves journal.appends b (book.rebalance b month level target)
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
    (level target : Level) : Preserves journal.appends b (settlement.review book b month level target) := by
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
    exact same ▸ contracts.rebalance b month level target response after ran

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

/-- Policy callbacks have read-only access to the ledger. Budget reads the
reviewed ledger, and market sampling follows budget. -/
structure Policy (B P Level Choice Spending Market Receipt Record E : Type) where
  decide : P → B → Usize → Result (core.result.Result (Level × Level × Choice) E × P)
  budget : P → B → Usize → Choice → Result ((Spending × Record) × P)
  market : P → Usize → Result (Market × P)
  observe : P → Usize → Receipt → Record → Result (TurnResult E × P)
  closingLevel : Market → Level

/-- The state consists of the ledger and the policy's separate mutable state.
The decision carries opening level and target, and close uses closing level. -/
def phases (policy : Policy B P Level Choice Spending Market Receipt Record E)
    (month : Usize) (last : Bool) :
    monthly.Turn (B × P) (Level × Level × Choice) (Spending × Record × Market)
      (Receipt × Record × Level) E where
  decide := fun (b, p) => do
    let (choice, p') ← policy.decide p b month
    .ok (choice, (b, p'))
  trade := fun (b, p) (level, target, _) => do
    let (traded, b') ← settlement.review book b month level target
    .ok (traded, (b', p))
  draw := fun (b, p) (_, _, choice) => do
    let ((spending, record), budgeted) ← policy.budget p b month choice
    let (market, sampled) ← policy.market budgeted month
    .ok (.Ok (spending, record, market), (b, sampled))
  settle := fun (b, p) (level, _, _) (spending, record, market) => do
    let (paid, b') ← settlement.settle book b month level spending market
    match paid with
    | .Ok receipt => .ok (.Ok (receipt, record, policy.closingLevel market), (b', p))
    | .Err reason => .ok (.Err reason, (b', p))
  close := fun (b, p) (receipt, record, level) => do
    let (receipt', b') ← settlement.close book b month level last receipt
    let (result, p') ← policy.observe p month receipt' record
    .ok (result, (b', p'))

/-- The accounting evidence belongs to the ledger component. -/
def stateJournal : BookJournal (B × P) J Person Account Security Wrapper where
  books := journal.books ∘ Prod.fst
  entries := journal.entries ∘ Prod.fst

/-- The translated phases supply all mutable-book obligations of the shared
monthly driver. In particular a refusal from the observer keeps the closed book. -/
theorem bookPhases (contracts : BookOperations journal book)
    (policy : Policy B P Level Choice Spending Market Receipt Record E) (month : Usize) (last : Bool) :
    BookPhases (stateJournal journal) (phases book policy month last) := by
  constructor
  · intro ⟨b, p⟩ _ closing returned
    obtain ⟨⟨_, _⟩, _, ended⟩ := bind_returned returned
    have same := (Prod.mk.inj (Result.ok_injective ended)).2
    rw [← same]
    exact ⟨rfl, rfl⟩
  · intro ⟨b, p⟩ ⟨level, target, _⟩ _ closing returned
    obtain ⟨⟨response, b'⟩, reviewed, ended⟩ := bind_returned returned
    have same := (Prod.mk.inj (Result.ok_injective ended)).2
    rw [← same]
    exact review_appends journal book contracts b month level target response b' reviewed
  · intro ⟨b, p⟩ ⟨_, _, choice⟩ _ closing returned
    obtain ⟨⟨⟨_, _⟩, _⟩, _, rest⟩ := bind_returned returned
    obtain ⟨⟨_, _⟩, _, ended⟩ := bind_returned rest
    have same := (Prod.mk.inj (Result.ok_injective ended)).2
    rw [← same]
    exact ⟨rfl, rfl⟩
  · intro ⟨b, p⟩ ⟨level, _, _⟩ ⟨spending, _, market⟩ _ closing returned
    obtain ⟨⟨response, b'⟩, settled, ended⟩ := bind_returned returned
    have appended := settle_appends journal book contracts b month level spending market response b' settled
    cases response <;> rw [← (Prod.mk.inj (Result.ok_injective ended)).2] <;> exact appended
  · intro ⟨b, p⟩ ⟨receipt, record, level⟩ _ closing returned
    obtain ⟨⟨report, b'⟩, closed, rest⟩ := bind_returned returned
    obtain ⟨⟨_, _⟩, _, ended⟩ := bind_returned rest
    have same := (Prod.mk.inj (Result.ok_injective ended)).2
    rw [← same]
    exact close_appends journal book contracts b month level last receipt report b' closed

/-- The scheduled adapter passes absolute months to each callback and uses
the range end to identify the terminal month, even if an observer stops early. -/
def callback (policy : Policy B P Level Choice Spending Market Receipt Record E) (endMonth : Usize) :
    core.ops.function.FnMut (B × P) Usize (TurnResult E) where
  FnOnceInst.call_once := fun state month =>
    monthly.step_turn (phases book policy month (decide (month.val + 1 = endMonth.val))) state
  call_mut := fun state month =>
    monthly.step_turn_in_place (phases book policy month (decide (month.val + 1 = endMonth.val))) state

/-- The translated driver on the scheduled phases replays their accepted
journal through the final attempted month, whether it completes or refuses.
The returned ledger reconciles in each jurisdiction. -/
theorem advance_books_balance [Fintype Person] (contracts : BookOperations journal book)
    (policy : Policy B P Level Choice Spending Market Receipt Record E)
    (range : core.ops.range.Range Usize) (opening closing : B × P) (result : core.result.Result Usize E)
    (returned : monthly.advance_in_place (callback book policy range.end) range opening =
      .ok (result, closing)) :
    ∃ added changes, journal.entries closing.1 = journal.entries opening.1 ++ added ∧
      (journal.books opening.1).run added = some (journal.books closing.1, changes) ∧
      ∀ j, ((journal.books closing.1).holdings.totalCash : ℤ)
            + ∑ member, (((journal.books closing.1).records j member).basis : ℤ)
        = (journal.books opening.1).holdings.totalCash
            + ∑ member, (((journal.books opening.1).records j member).basis : ℤ)
          + (added.map fun op => (op.deposited : ℤ)).sum
          - (added.map fun op => (op.withdrawn : ℤ)).sum
          + (added.map (Books.Op.received j)).sum + Books.realized changes j := by
  exact Monthly.advance_books_balance (stateJournal journal) (callback book policy range.end)
    (fun month => phases book policy month (decide (month.val + 1 = range.end.val)))
    (fun _ _ => rfl) (fun month => bookPhases journal book contracts policy month _) range opening closing result returned

end Merrillfront.Monthly.Scheduled
