module

public import Merrillfront.Law.Engine.Proof.Year

/-! Preservation of the filing tables during annual sale preparation. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

namespace SalesShape

theorem bind_success {α β : Type} {m : Result α} {k : α → Result β} {r : β}
    (ok : Std.bind m k = .ok r) : ∃ a, m = .ok a ∧ k a = .ok r := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa [bind_tc_eq] using ok⟩
  | vis e tail => simp at ok
  | div => simp at ok

theorem successful_loop {α β : Type} (body : α → Result (ControlFlow α β))
    (inv : α → Prop) (post : β → Prop) (measure : α → ℕ)
    (step : ∀ x out, inv x → body x = .ok out →
      match out with
      | .done y => post y
      | .cont y => inv y ∧ measure y < measure x) :
    ∀ x out, inv x → loop body x = .ok out → post out := by
  intro x out hi run
  induction h : measure x using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rw [loop.eq_1] at run
    obtain ⟨result, bodyOk, res⟩ := bind_success run
    have hs := step x result hi bodyOk
    cases result with
    | done final =>
      simp only [Result.ok.injEq] at res
      subst final
      exact hs
    | cont next =>
      exact ih (measure next) (h ▸ hs.2) next hs.1 res rfl

end SalesShape

open SalesShape

private theorem same_trans {a b c : taxes.returns.Year1}
    (ab : FilingTablesUnchanged a b) (bc : FilingTablesUnchanged b c) : FilingTablesUnchanged a c :=
  ⟨bc.paid.trans ab.paid, bc.xsUS.trans ab.xsUS, bc.usGain.trans ab.usGain,
    bc.caGain.trans ab.caGain, bc.filed.trans ab.filed⟩

theorem prepare_body_preserves (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes))
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale)) (empty : alloc.vec.Vec taxes.returns.sales.Sale)
    (y : taxes.returns.Year1) (basis : alloc.vec.Vec Weights) (rows : alloc.vec.Vec taxes.returns.sales.Sources)
    (p : Usize) (out) (run : taxes.returns.sales.prepare_loop0.body input paid quotes sales empty y basis rows p = .ok out) :
    match out with
    | .done (people, joint, final, _, _) => people = input.people ∧ joint = input.joint ∧ FilingTablesUnchanged y final
    | .cont (next, _, _, q) => FilingTablesUnchanged y next ∧ q.val = p.val + 1 ∧ p.val < input.people.length := by
  unfold taxes.returns.sales.prepare_loop0.body at run
  dsimp only at run
  by_cases hp : p < input.people.len
  · have lt : p.val < input.people.length := by scalar_tac
    simp only [hp, ↓reduceIte] at run
    repeat'
      obtain ⟨value, read, rest⟩ := bind_success run
      clear run
      have run := rest
      clear rest
    obtain rfl := Result.ok_injective run
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, lt⟩
    have arithmetic := UScalar.add_equiv p 1#usize
    rw [read] at arithmetic
    exact arithmetic.2.1
  · simp only [hp, ↓reduceIte] at run
    obtain rfl := Result.ok_injective run
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem prepare_first_pass_preserves_filing_tables (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes))
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale)) (y : taxes.returns.Year1)
    (people joint next basis rows)
    (checked : taxes.returns.sales.prepare_loop0 input paid quotes sales y (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = .ok (people, joint, next, basis, rows)) :
    people = input.people ∧ joint = input.joint ∧ FilingTablesUnchanged y next := by
  unfold taxes.returns.sales.prepare_loop0 at checked
  exact successful_loop
    (fun (t, b, r, p) => taxes.returns.sales.prepare_loop0.body input paid quotes sales (alloc.vec.Vec.new _) t b r p)
    (fun (t, _, _, _) => FilingTablesUnchanged y t)
    (fun (people, joint, t, _, _) => people = input.people ∧ joint = input.joint ∧ FilingTablesUnchanged y t)
    (fun (_, _, _, p) => input.people.length - p.val) (by
      rintro ⟨t, b, r, p⟩ output invariance hBody
      have hs := prepare_body_preserves input paid quotes sales (alloc.vec.Vec.new _) t b r p output hBody
      cases output with
      | done final => exact ⟨hs.1, hs.2.1, same_trans invariance hs.2.2⟩
      | cont next => exact ⟨same_trans invariance hs.1, by simp only; omega⟩)
    (y, alloc.vec.Vec.new _, alloc.vec.Vec.new _, 0#usize) (people, joint, next, basis, rows)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ checked

/-- The annual sale adapter keeps the original people, payments, realized
annual gains, and filed Canadian return in the assembler. This invariant
holds on every successful preparation, independent of the sale amounts. -/
theorem prepare_preserves_filing_tables (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes))
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale)) (y : taxes.returns.Year1)
    (out) (run : taxes.returns.sales.prepare input paid quotes sales y = .ok out) :
    FilingTablesUnchanged y out.2 := by
  unfold taxes.returns.sales.prepare at run
  obtain ⟨⟨people, joint, next, basis, rows⟩, checked, rest⟩ := bind_success run
  have same := (prepare_first_pass_preserves_filing_tables input paid quotes sales y _ _ _ _ _ checked).2.2
  obtain ⟨_, _, rest⟩ := bind_success rest
  obtain ⟨_, _, rest⟩ := bind_success rest
  obtain ⟨_, _, rest⟩ := bind_success rest
  obtain ⟨_, _, rest⟩ := bind_success rest
  obtain rfl := Result.ok_injective rest
  exact same

theorem prepare_filing_tables_spec (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes))
    (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale)) (y : taxes.returns.Year1)
    (P : (alloc.vec.Vec Weights × alloc.vec.Vec taxes.returns.sales.Sources) × taxes.returns.Year1 → Prop)
    (ready : taxes.returns.sales.prepare input paid quotes sales y ⦃ r => P r ⦄) :
    taxes.returns.sales.prepare input paid quotes sales y ⦃ r => FilingTablesUnchanged y r.2 ∧ P r ⦄ := by
  cases ok : taxes.returns.sales.prepare input paid quotes sales y with
  | ret r =>
    simp only [ok, WP.spec_ok] at ready ⊢
    exact ⟨prepare_preserves_filing_tables input paid quotes sales y r ok, ready⟩
  | vis e k => simp [ok] at ready
  | div => simp [ok] at ready

end Merrillfront.Law.RustTaxes
