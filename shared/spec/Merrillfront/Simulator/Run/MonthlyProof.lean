module

public import Merrillfront.Simulator.Run.Monthly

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

/-- The opening decision prices the trade. The draw sees the traded state;
settlement receives the decision and draw, and close sees the settled state. -/
def turn {S Decision Draw Settlement E : Type}
    (ops : monthly.Turn S Decision Draw Settlement E) (opening : S) :
    Result (TurnResult E × S) :=
  thenPhase (ops.decide opening) fun decision decided =>
    thenPhase (ops.trade decided decision) fun _ traded =>
      thenPhase (ops.draw traded decision) fun draw observed =>
        thenPhase (ops.settle observed decision draw) fun settlement settled =>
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
    funext traded
    obtain ⟨trade, state⟩ := traded
    cases trade <;> simp
    case Ok =>
      congr 1
      funext observed
      obtain ⟨draw, state⟩ := observed
      cases draw <;> simp
      case Ok draw =>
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
    (step : core.ops.function.FnMut S Usize (TurnResult E))
    (range : core.ops.range.Range Usize) (state : S) (completed : Usize)
    (length : Nat) (remaining : range.end.val - range.start.val = length) :
    monthly.advance_in_place_loop step range state completed =
      months step.call_mut length range.start completed state := by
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
    (step : core.ops.function.FnMut S Usize (TurnResult E))
    (range : core.ops.range.Range Usize) (opening : S) :
    monthly.advance_in_place step range opening =
      months step.call_mut (range.end.val - range.start.val) range.start 0#usize opening := by
  exact advance_loop step range opening 0#usize _ rfl

/-- A callback that runs a turn for the given month composes those turns.
The adapter supplies the phase operations and the state they share. -/
theorem advance_with_turns {S Decision Draw Settlement E : Type}
    (step : core.ops.function.FnMut S Usize (TurnResult E))
    (ops : Usize → monthly.Turn S Decision Draw Settlement E)
    (runsTurn : ∀ state month, step.call_mut state month =
      monthly.step_turn_in_place (ops month) state)
    (range : core.ops.range.Range Usize) (opening : S) :
    monthly.advance_in_place step range opening =
      months (fun state month => turn (ops month) state)
        (range.end.val - range.start.val) range.start 0#usize opening := by
  have same : step.call_mut = fun state month => turn (ops month) state := by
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

end Merrillfront.Monthly
