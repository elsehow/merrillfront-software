module

public import Merrillfront.Simulator.Run.Monthly
public import Merrillfront.Simulator.Funding.Spec

/-! The shared Rust monthly driver's order and its treatment of refusal.

The transition operations are parameters, so the order proof applies to the
scheduled account, event and pooled runners. The state models what each
operation can change before the next operation reads it.
-/

@[expose] public section

namespace Merrillfront.Monthly

open Aeneas.Std

abbrev TurnResult (E : Type) :=
  core.result.Result (core.ops.control_flow.ControlFlow Unit Unit) E

/-- Continue on success, or keep the state left by the refusing operation. -/
def thenPhase {S A B E : Type}
    (phase : Result (core.result.Result A E × S))
    (next : A → S → Result (core.result.Result B E × S)) :
    Result (core.result.Result B E × S) := do
  let (result, updated) ← phase
  match result with
  | .Ok value => next value updated
  | .Err reason => .ok (.Err reason, updated)

/-- The opening decision prices the trade. The draw sees the opening state, before
any trade; the trade receives the decision and the draw; settlement receives
them both and sees the traded state, and close sees the settled state. -/
def turn {S Decision Draw Settlement E : Type}
    (ops : monthly.Turn S Decision Draw Settlement E) (opening : S) :
    Result (TurnResult E × S) :=
  thenPhase (ops.decide opening) fun decision decided =>
    thenPhase (ops.draw decided decision) fun draw observed =>
      thenPhase (ops.trade observed decision draw) fun _ traded =>
        thenPhase (ops.settle traded decision draw) fun settlement settled =>
          ops.close settled settlement

section

attribute [local simp] bind_tc_eq core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- Rust follows the specified order and threads the state through each
operation. The first refusal returns that operation's state. -/
theorem step_turn_in_place {S Decision Draw Settlement E : Type}
    (ops : monthly.Turn S Decision Draw Settlement E) (opening : S) :
    monthly.step_turn_in_place ops opening = turn ops opening := by
  simp only [monthly.step_turn_in_place, turn, thenPhase]
  congr 1
  funext decided
  obtain ⟨decision, state⟩ := decided
  cases decision <;> simp
  case Ok decision =>
    congr 1
    funext observed
    obtain ⟨draw, state⟩ := observed
    cases draw <;> simp
    case Ok draw =>
      congr 1
      funext traded
      obtain ⟨trade, state⟩ := traded
      cases trade <;> simp
      case Ok =>
        congr 1
        funext settled
        obtain ⟨settlement, state⟩ := settled
        cases settlement <;> simp

end

/-- The public driver returns the result of the same composed turn. -/
theorem step_turn {S Decision Draw Settlement E : Type}
    (ops : monthly.Turn S Decision Draw Settlement E) (opening : S) :
    monthly.step_turn ops opening = (do
      let (result, _) ← turn ops opening
      .ok result) := by
  rw [monthly.step_turn, step_turn_in_place]

/-- A month can finish normally, finish and stop, or refuse to finish. A
completed month counts once even when it stops the run. The state left by
each callback is the opening state of the next month, if there is one. -/
def months {S E : Type} (step : S → Usize → Result (TurnResult E × S)) :
    Nat → Usize → Usize → S → Result (core.result.Result Usize E × S)
  | 0, _, completed, state => .ok (.Ok completed, state)
  | n + 1, month, completed, state => do
    let (result, updated) ← step state month
    match result with
    | .Err reason => .ok (.Err reason, updated)
    | .Ok (.Break _) =>
      let completed ← completed + 1#usize
      .ok (.Ok completed, updated)
    | .Ok (.Continue _) =>
      let completed ← completed + 1#usize
      let next ← month + 1#usize
      months step n next completed updated

private theorem value_of_spec {A : Type} {result : Result A} {P : A → Prop}
    (h : WP.spec result P) : ∃ value, result = .ok value ∧ P value := by
  cases result <;> simp_all

private theorem advance_loop {S E : Type}
    (step : monthly.MonthStep S E)
    (range : core.ops.range.Range Usize) (state : S) (completed : Usize)
    (length : Nat) (remaining : range.end.val - range.start.val = length) :
    monthly.advance_in_place_loop step range state completed =
      months step.step length range.start completed state := by
  induction length generalizing range state completed with
  | zero =>
    obtain ⟨⟨index, next⟩, iter, h⟩ := value_of_spec
      (core.iter.range.IteratorRange.next_Usize_none_spec range (by omega))
    obtain ⟨rfl, rfl⟩ := h
    rw [monthly.advance_in_place_loop, loop.eq_1]
    simp [monthly.advance_in_place_loop.body, iter, months]
  | succ n ih =>
    have nonempty : range.start.val < range.end.val := by omega
    obtain ⟨⟨index, next⟩, iter, h⟩ := value_of_spec
      (core.iter.range.IteratorRange.next_Usize_some_spec range nonempty)
    obtain ⟨rfl, nextIndex, nextEnd⟩ := h
    have one : (1#usize).val = 1 := by scalar_tac
    have indexBound : range.start.val + (1#usize).val ≤ Usize.max := by scalar_tac
    obtain ⟨index, indexAdd, indexVal⟩ := value_of_spec (Usize.add_spec indexBound)
    have indexEq : index = next.start := UScalar.eq_of_val_eq (by omega)
    subst index
    have rest : next.end.val - next.start.val = n := by
      rw [nextEnd, nextIndex]
      omega
    rw [monthly.advance_in_place_loop, loop.eq_1]
    simp [monthly.advance_in_place_loop.body, iter, months, Aeneas.Std.bind_assoc]
    congr 1
    funext outcome
    obtain ⟨result, state⟩ := outcome
    cases result with
    | Err reason =>
      simp [bind_tc_eq, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok flow =>
      cases flow <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        Aeneas.Std.bind_assoc, indexAdd]
      congr 1
      funext completed
      exact ih next state completed rest

/-- The extracted horizon loop processes exactly the half-open calendar
range unless a callback stops or refuses. It returns the callback state left
by the final attempted month. -/
theorem advance_in_place {S E : Type}
    (step : monthly.MonthStep S E)
    (range : core.ops.range.Range Usize) (opening : S) :
    monthly.advance_in_place step range opening =
      months step.step (range.end.val - range.start.val) range.start 0#usize opening := by
  exact advance_loop step range opening 0#usize _ rfl

/-- A callback that runs a turn for the given month composes those turns.
The adapter supplies the phase operations and the state they share. -/
theorem advance_with_turns {S Decision Draw Settlement E : Type}
    (step : monthly.MonthStep S E)
    (ops : Usize → monthly.Turn S Decision Draw Settlement E)
    (runsTurn : ∀ state month, step.step state month =
      monthly.step_turn_in_place (ops month) state)
    (range : core.ops.range.Range Usize) (opening : S) :
    monthly.advance_in_place step range opening =
      months (fun state month => turn (ops month) state)
        (range.end.val - range.start.val) range.start 0#usize opening := by
  have same : step.step = fun state month => turn (ops month) state := by
    funext state month
    rw [runsTurn, step_turn_in_place]
  rw [advance_in_place, same]

/-- The public driver returns the completion count or the first refusal. -/
theorem advance {S E : Type}
    (step : core.ops.function.FnMut S Usize (TurnResult E))
    (range : core.ops.range.Range Usize) (opening : S) :
    monthly.advance step range opening = (do
      let (result, _) ← months step.call_mut
        (range.end.val - range.start.val) range.start 0#usize opening
      .ok result) := by
  rw [monthly.advance, advance_in_place]
  rfl

/-! ## Carrying the books through a run -/

/-- Every returned state bears the relation to the opening state. The outer
Aeneas result models execution. A Rust refusal is in the returned value and
therefore has the same state obligation as a Rust success. -/
def Preserves {S A : Type} (rel : S → S → Prop) (opening : S)
    (execution : Result (A × S)) : Prop :=
  ∀ value closing, execution = .ok (value, closing) → rel opening closing

/-- A returned computation has an intermediate value returned by its first action. -/
theorem bind_returned {A B : Type} {action : Result A} {next : A → Result B}
    {value : B} (returned : (do let a ← action; next a) = .ok value) :
    ∃ a, action = .ok a ∧ next a = .ok value := by
  cases action with
  | ret a => exact ⟨a, rfl, by simpa [bind_tc_eq] using returned⟩
  | vis _ _ | div => simp [bind_tc_eq] at returned

private theorem thenPhase_preserves {S A B E : Type} {rel : S → S → Prop}
    (trans : ∀ {a b c}, rel a b → rel b c → rel a c) {opening : S}
    {phase : Result (core.result.Result A E × S)}
    {next : A → S → Result (core.result.Result B E × S)}
    (first : Preserves rel opening phase)
    (later : ∀ a state, Preserves rel state (next a state)) :
    Preserves rel opening (thenPhase phase next) := by
  intro value closing returned
  unfold thenPhase at returned
  obtain ⟨⟨result, state⟩, took, ended⟩ := bind_returned returned
  have moved := first result state took
  cases result with
  | Ok a => exact trans moved (later a state value closing ended)
  | Err _ =>
    have same : state = closing := (Prod.mk.inj (Result.ok_injective ended)).2
    simpa only [same] using moved

private theorem months_preserves {S E : Type} {rel : S → S → Prop}
    (refl : ∀ s, rel s s) (trans : ∀ {a b c}, rel a b → rel b c → rel a c)
    {step : S → Usize → Result (TurnResult E × S)}
    (each : ∀ state month, Preserves rel state (step state month))
    (n : ℕ) (month completed : Usize) (opening : S) :
    Preserves rel opening (months step n month completed opening) := by
  induction n generalizing opening month completed with
  | zero =>
    intro _ closing returned
    have same : opening = closing := (Prod.mk.inj (Result.ok_injective returned)).2
    simpa only [← same] using refl opening
  | succ n ih =>
    intro result closing returned
    simp only [months] at returned
    obtain ⟨⟨response, updated⟩, ran, ended⟩ := bind_returned returned
    have moved := each opening month response updated ran
    cases response with
    | Err _ =>
      have same : updated = closing := (Prod.mk.inj (Result.ok_injective ended)).2
      simpa only [same] using moved
    | Ok flow =>
      cases flow with
      | Break _ =>
        obtain ⟨_, _, closed⟩ := bind_returned ended
        have same : updated = closing := (Prod.mk.inj (Result.ok_injective closed)).2
        simpa only [same] using moved
      | Continue _ =>
        obtain ⟨count, _, continued⟩ := bind_returned ended
        obtain ⟨next, _, closed⟩ := bind_returned continued
        exact trans moved (ih next count updated result closing closed)

section Books

variable {S Jurisdiction Person Account Security Wrapper : Type}
  [DecidableEq Jurisdiction] [DecidableEq Person] [DecidableEq Account] [DecidableEq Security]
  [Fintype Account]

/-- The accounting evidence read from the adapter's state. The operations
are recorded in execution order. They may also be carried as proof evidence
alongside the production state. -/
structure BookJournal (S Jurisdiction Person Account Security Wrapper : Type)
    [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] where
  books : S → Books Jurisdiction Person Account Security Wrapper
  entries : S → List (Books.Op Jurisdiction Person Account Security)

variable (journal : BookJournal S Jurisdiction Person Account Security Wrapper)

/-- A read-only phase can still update policy or sampler state. -/
def BookJournal.unchanged (before after : S) : Prop :=
  journal.books after = journal.books before ∧ journal.entries after = journal.entries before

/-- A state change executes exactly the added journal entries on the Lean
books. A refused phase may leave an accepted prefix in the journal. -/
def BookJournal.appends (before after : S) : Prop :=
  ∃ added changes, journal.entries after = journal.entries before ++ added ∧
    (journal.books before).run added = some (journal.books after, changes)

/-- An unchanged pair of books and entries replays the empty history. -/
theorem BookJournal.appends_of_unchanged {before after : S}
    (same : journal.unchanged before after) : journal.appends before after := by
  exact ⟨[], 0, by simpa using same.2, by simp [Books.run, same.1]⟩

/-- A subsequent journal suffix replays after the preceding suffix. -/
theorem BookJournal.appends_trans {opening mid closing : S}
    (first : journal.appends opening mid) (later : journal.appends mid closing) :
    journal.appends opening closing := by
  obtain ⟨a, ac, alog, arun⟩ := first
  obtain ⟨b, bc, blog, brun⟩ := later
  exact ⟨a ++ b, ac + bc, by rw [blog, alog, List.append_assoc],
    by simp [Books.run_append, arun, brun]⟩

/-- Phase obligations for a turn. Decision and draw read the books. Trade,
settlement and close certify the entries their respective operations applied. -/
structure BookPhases {Decision Draw Settlement E : Type}
    (ops : monthly.Turn S Decision Draw Settlement E) : Prop where
  decide : ∀ s, Preserves journal.unchanged s (ops.decide s)
  draw : ∀ s d, Preserves journal.unchanged s (ops.draw s d)
  trade : ∀ s d w, Preserves journal.appends s (ops.trade s d w)
  settle : ∀ s d w, Preserves journal.appends s (ops.settle s d w)
  close : ∀ s t, Preserves journal.appends s (ops.close s t)

theorem turn_appends {Decision Draw Settlement E : Type}
    {ops : monthly.Turn S Decision Draw Settlement E} (phases : BookPhases journal ops)
    (opening : S) : Preserves journal.appends opening (turn ops opening) := by
  unfold turn
  apply thenPhase_preserves (rel := journal.appends) journal.appends_trans (fun result after h =>
    journal.appends_of_unchanged (phases.decide opening result after h))
  intro decision decided
  apply thenPhase_preserves (rel := journal.appends) journal.appends_trans (fun result after h =>
    journal.appends_of_unchanged (phases.draw decided decision result after h))
  intro draw observed
  apply thenPhase_preserves (rel := journal.appends) journal.appends_trans
    (phases.trade observed decision draw)
  intro _ traded
  exact thenPhase_preserves (rel := journal.appends) journal.appends_trans
    (phases.settle traded decision draw) (fun settlement settled => phases.close settled settlement)

/-- A funding phase that records the Lean withdrawal operations for a
spending or tax bill certifies those entries. Its exact cash reduction is the
amount paid, including when part of the bill remains unpaid. -/
theorem BookJournal.funds (before after : S) (order : FundingOrder Account) (due : ℕ)
    (entries : journal.entries after =
      journal.entries before ++ ((journal.books before).fund order.accounts due).1)
    (ran : (journal.books before).run ((journal.books before).fund order.accounts due).1 =
      some (journal.books after, 0)) :
    journal.appends before after ∧
      (journal.books after).holdings.totalCash + due =
        (journal.books before).holdings.totalCash + ((journal.books before).fund order.accounts due).2 := by
  obtain ⟨funded, ran', consumed, _⟩ := (journal.books before).fund_consumed order due
  have same : journal.books after = funded := (Prod.mk.inj (Option.some.inj (ran.symm.trans ran'))).1
  exact ⟨⟨_, 0, entries, ran⟩, by simpa only [← same] using consumed⟩

/-- The accepted operation history replays the book and reconciles cash plus
basis in each jurisdiction. -/
def BookJournal.reconciles [Fintype Person] (opening closing : S) : Prop :=
  ∃ added changes, journal.entries closing = journal.entries opening ++ added ∧
      (journal.books opening).run added = some (journal.books closing, changes) ∧
      ∀ j, ((journal.books closing).holdings.totalCash : ℤ)
            + ∑ member, (((journal.books closing).records j member).basis : ℤ)
        = (journal.books opening).holdings.totalCash
            + ∑ member, (((journal.books opening).records j member).basis : ℤ)
          + (added.map fun op => (op.deposited : ℤ)).sum
          - (added.map fun op => (op.withdrawn : ℤ)).sum
          + (added.map (Books.Op.received j)).sum + Books.translated changes j + Books.realized changes j

/-- The history includes the final attempted step, even when it refuses. -/
theorem advance_journal_balance [Fintype Person] {E : Type}
    (step : monthly.MonthStep S E)
    (posts : ∀ state month, Preserves journal.appends state (step.step state month))
    (range : core.ops.range.Range Usize) (opening closing : S) (result : core.result.Result Usize E)
    (returned : monthly.advance_in_place step range opening = .ok (result, closing)) :
    journal.reconciles opening closing := by
  rw [advance_in_place] at returned
  have refl : ∀ s, journal.appends s s := fun _ => journal.appends_of_unchanged ⟨rfl, rfl⟩
  obtain ⟨added, changes, entries, ran⟩ :=
    months_preserves refl journal.appends_trans posts _ _ _ opening result closing returned
  exact ⟨added, changes, entries, ran, Books.run_balances _ _ added changes ran⟩

/-- When a callback is a turn, the phase contracts supply its journal proof. -/
theorem advance_books_balance [Fintype Person] {Decision Draw Settlement E : Type}
    (step : monthly.MonthStep S E)
    (ops : Usize → monthly.Turn S Decision Draw Settlement E)
    (runsTurn : ∀ state month, step.step state month =
      monthly.step_turn_in_place (ops month) state)
    (phases : ∀ month, BookPhases journal (ops month))
    (range : core.ops.range.Range Usize) (opening closing : S) (result : core.result.Result Usize E)
    (returned : monthly.advance_in_place step range opening = .ok (result, closing)) :
    journal.reconciles opening closing := by
  apply advance_journal_balance journal step _ range opening closing result returned
  intro state month
  rw [runsTurn, step_turn_in_place]
  exact turn_appends journal (phases month) state

end Books

end Merrillfront.Monthly
