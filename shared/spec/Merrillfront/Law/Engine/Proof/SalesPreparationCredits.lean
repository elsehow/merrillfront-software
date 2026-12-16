module

public import Merrillfront.Law.Engine.Proof.SalesPreparationShape

/-! Read the gain source and treaty rows written by sale preparation. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

open SalesShape

abbrev SaleCreditRows := List taxes.Source × List taxes.returns.FromUs

/-- Outside the Canadian residence rule the US receives the gain source.
A person outside the Canadian tax view has zero modeled treaty credit. -/
def saleCreditStep (people : alloc.vec.Vec taxes.returns.Person) (rows : SaleCreditRows) (p : ℕ) : SaleCreditRows :=
  match people.val[p]? with
  | none => rows
  | some member =>
    (if member.facts.status.resident_in_canada then rows.1 else rows.1.set p .Us,
      if member.canada_view.taxes then rows.2 else rows.2.set p ⟨0#u128, 0#u128, 0#u128⟩)

def saleCreditPrefix (input : taxes.returns.Input) (base : taxes.returns.Year1) (i : ℕ) : SaleCreditRows :=
  (List.range i).foldl (saleCreditStep input.people) (base.gain_at.val, base.treaty.val)

private theorem saleCreditPrefix_lookup (input : taxes.returns.Input) (base : taxes.returns.Year1)
    (p : Fin input.people.length) (gain : taxes.Source) (treaty : taxes.returns.FromUs)
    (hg : base.gain_at.val[p.val]? = some gain) (ht : base.treaty.val[p.val]? = some treaty) (i : ℕ) :
    let m := input.people.val[p.val]'p.isLt
    let rows := saleCreditPrefix input base i
    (rows.1[p.val]?, rows.2[p.val]?) =
      (some (if p.val < i ∧ !m.facts.status.resident_in_canada then .Us else gain),
        some (if p.val < i ∧ !m.canada_view.taxes then ⟨0#u128, 0#u128, 0#u128⟩ else treaty)) := by
  dsimp only
  induction i with
  | zero => simp [saleCreditPrefix, hg, ht]
  | succ i ih =>
    have grow : saleCreditPrefix input base (i + 1) =
        saleCreditStep input.people (saleCreditPrefix input base i) i := by
      simp [saleCreditPrefix, List.range_succ, List.foldl_append]
    rw [grow]
    by_cases same : i = p.val
    · subst i
      simp only [lt_self_iff_false, false_and, ↓reduceIte, Nat.lt_succ_self, true_and] at ih ⊢
      obtain ⟨priorGain, priorTreaty⟩ := Prod.mk.inj ih
      obtain ⟨gInside, _⟩ := List.getElem?_eq_some_iff.mp priorGain
      obtain ⟨tInside, _⟩ := List.getElem?_eq_some_iff.mp priorTreaty
      rw [saleCreditStep, List.getElem?_eq_getElem p.isLt]
      cases abroad : input.people.val[p.val].facts.status.resident_in_canada <;>
        cases taxed : input.people.val[p.val].canada_view.taxes <;>
        simp only [abroad, taxed, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.getElem?_set_self gInside, List.getElem?_set_self tInside, priorGain, priorTreaty]
    · have visited : p.val < i + 1 ↔ p.val < i := by omega
      simp only [visited]
      unfold saleCreditStep
      split
      · exact ih
      · rename_i member _
        cases member.facts.status.resident_in_canada <;> cases member.canada_view.taxes <;>
          simpa [List.getElem?_set_ne same] using ih

/-- Every member keeps their preliminary treaty credits when subject to
Canadian tax and receives zero otherwise. A member outside Canada sources
their gain to the US. -/
theorem saleCreditRows_at (input : taxes.returns.Input) (base : taxes.returns.Year1)
    (p : Fin input.people.length) (gain : taxes.Source) (treaty : taxes.returns.FromUs)
    (hg : base.gain_at.val[p.val]? = some gain) (ht : base.treaty.val[p.val]? = some treaty) :
    let m := input.people.val[p.val]'p.isLt
    let rows := saleCreditPrefix input base input.people.length
    rows.1[p.val]? = some (if m.facts.status.resident_in_canada then gain else .Us) ∧
      rows.2[p.val]? = some (if m.canada_view.taxes then treaty else ⟨0#u128, 0#u128, 0#u128⟩) := by
  have read := saleCreditPrefix_lookup input base p gain treaty hg ht input.people.length
  dsimp only at ⊢
  cases abroad : input.people.val[p.val].facts.status.resident_in_canada <;>
    cases taxed : input.people.val[p.val].canada_view.taxes <;>
    simpa [p.isLt, abroad, taxed] using read

private theorem index_set_of_success {α : Type} {v : alloc.vec.Vec α} {i : Usize}
    {old : α} {back : α → alloc.vec.Vec α}
    (ok : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = .ok (old, back)) :
    back = v.set i := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at ok
  obtain ⟨_, _, ends⟩ := bind_success ok
  exact (Prod.mk.inj (Result.ok_injective ends)).2.symm

private theorem person_read {input : taxes.returns.Input} {p : Usize} {person : taxes.returns.Person}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice taxes.returns.Person) input.people p = .ok person) :
    input.people.val[p.val]? = some person := by
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at read
  split at read
  · simp at read
  · rename_i value eq
    exact eq.trans (congrArg some (Result.ok_injective read))

theorem prepare_body_credits (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes)) (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale))
    (empty : alloc.vec.Vec taxes.returns.sales.Sale) (y : taxes.returns.Year1) (basis : alloc.vec.Vec Weights)
    (rows : alloc.vec.Vec taxes.returns.sales.Sources) (p : Usize) (out)
    (run : taxes.returns.sales.prepare_loop0.body input paid quotes sales empty y basis rows p = .ok out) :
    match out with
    | .done (_, _, final, _, _) => (final.gain_at.val, final.treaty.val) = (y.gain_at.val, y.treaty.val)
    | .cont (after, _, _, _) => (after.gain_at.val, after.treaty.val) = saleCreditStep input.people (y.gain_at.val, y.treaty.val) p.val := by
  unfold taxes.returns.sales.prepare_loop0.body at run
  dsimp only at run
  by_cases inside : p < input.people.len
  · simp only [inside, ↓reduceIte] at run
    obtain ⟨member, readMember, run⟩ := bind_success run
    have haveMember := person_read readMember
    -- Quote, return, capital inclusion, loss deduction and net inclusion.
    iterate 5
      obtain ⟨_, _, rest⟩ := bind_success run
      clear run
      have run := rest
      clear rest
    obtain ⟨⟨treaty, _⟩, zeroed, run⟩ := bind_success run
    have treatyRead : treaty.val = if member.canada_view.taxes then y.treaty.val
        else y.treaty.val.set p.val ⟨0#u128, 0#u128, 0#u128⟩ := by
      split at zeroed
      · rename_i taxed
        have kept := congrArg (fun r : alloc.vec.Vec taxes.returns.FromUs × alloc.vec.Vec Weights => r.1.val)
          (Result.ok_injective zeroed)
        simpa only [taxed, ↓reduceIte] using kept.symm
      · rename_i untaxed
        obtain ⟨_, _, zeroed⟩ := bind_success zeroed
        obtain ⟨_, _, zeroed⟩ := bind_success zeroed
        obtain ⟨⟨_, back⟩, readBack, closed⟩ := bind_success zeroed
        have backEq := index_set_of_success readBack
        have changed := congrArg (fun r : alloc.vec.Vec taxes.returns.FromUs × alloc.vec.Vec Weights => r.1.val)
          (Result.ok_injective closed)
        rw [← changed]
        simp only [backEq, alloc.vec.Vec.set_val_eq, untaxed, Bool.false_eq_true, ↓reduceIte]
    -- Initial credit base, pool, sale summaries, residual and loss treatment.
    iterate 15
      obtain ⟨_, _, rest⟩ := bind_success run
      clear run
      have run := rest
      clear rest
    obtain ⟨_, _, run⟩ := bind_success run
    obtain ⟨gainAt, sourced, run⟩ := bind_success run
    have gainRead : gainAt.val = if member.facts.status.resident_in_canada then y.gain_at.val
        else y.gain_at.val.set p.val .Us := by
      split at sourced
      · rename_i abroad
        have kept := congrArg alloc.vec.Vec.val (Result.ok_injective sourced)
        simpa only [abroad, ↓reduceIte] using kept.symm
      · rename_i domestic
        obtain ⟨⟨_, back⟩, readBack, closed⟩ := bind_success sourced
        have backEq := index_set_of_success readBack
        have changed := congrArg alloc.vec.Vec.val (Result.ok_injective closed)
        rw [← changed]
        simp only [backEq, alloc.vec.Vec.set_val_eq, domestic, Bool.false_eq_true, ↓reduceIte]
    repeat'
      obtain ⟨_, _, rest⟩ := bind_success run
      clear run
      have run := rest
      clear rest
    obtain rfl := Result.ok_injective run
    simp only [saleCreditStep, haveMember, gainRead, treatyRead]
  · simp only [inside, ↓reduceIte] at run
    obtain rfl := Result.ok_injective run
    rfl

/-- On success, the per-person preparation visits every member in order
and applies exactly the modeled source and treaty updates. -/
theorem prepare_first_pass_credit_rows (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes)) (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale))
    (base : taxes.returns.Year1) (people joint y basis rows)
    (run : taxes.returns.sales.prepare_loop0 input paid quotes sales base
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = .ok (people, joint, y, basis, rows)) :
    (y.gain_at.val, y.treaty.val) = saleCreditPrefix input base input.people.length := by
  unfold taxes.returns.sales.prepare_loop0 at run
  refine successful_loop _
    (fun (t, _, _, i) => i.val ≤ input.people.length ∧ (t.gain_at.val, t.treaty.val) = saleCreditPrefix input base i.val)
    (fun (_, _, t, _, _) => (t.gain_at.val, t.treaty.val) = saleCreditPrefix input base input.people.length)
    (fun (_, _, _, i) => input.people.length - i.val) ?_ _ _ ⟨by simp, rfl⟩ run
  rintro ⟨t, b, r, p⟩ out ⟨le, ih⟩ ok
  have credit := prepare_body_credits input paid quotes sales (alloc.vec.Vec.new _) t b r p out ok
  have shape := prepare_body_shape input paid quotes sales (alloc.vec.Vec.new _) t b r p out ok
  cases out with
  | done final =>
    have endAt : p.val = input.people.length := by have := shape.2.2.2; omega
    rw [← endAt]
    exact credit.trans ih
  | cont next =>
    obtain ⟨after, afterBasis, afterRows, q⟩ := next
    obtain ⟨_, _, _, raised, inside⟩ := shape
    have atStep : q.val = p.val + 1 := raised
    simp only
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    rw [atStep, saleCreditPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← saleCreditPrefix, ← ih]
    exact credit

/-- The allocated basis changes weights. The additional filing-group pass
carries forward exactly the source and treaty rows computed for members. -/
theorem prepare_credit_rows (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes)) (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale))
    (base : taxes.returns.Year1) (out)
    (run : taxes.returns.sales.prepare input paid quotes sales base = .ok out) :
    (out.2.gain_at.val, out.2.treaty.val) = saleCreditPrefix input base input.people.length := by
  unfold taxes.returns.sales.prepare at run
  obtain ⟨⟨people, joint, y, basis, rows⟩, first, run⟩ := bind_success run
  have read := prepare_first_pass_credit_rows input paid quotes sales base people joint y basis rows first
  iterate 4
    obtain ⟨_, _, run⟩ := bind_success run
  obtain rfl := Result.ok_injective run
  exact read

theorem prepare_credit_rows_spec (input : taxes.returns.Input) (paid : alloc.vec.Vec taxes.Payment)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes)) (sales : Slice (alloc.vec.Vec taxes.returns.sales.Sale))
    (base : taxes.returns.Year1)
    (P : (alloc.vec.Vec Weights × alloc.vec.Vec taxes.returns.sales.Sources) × taxes.returns.Year1 → Prop)
    (ready : taxes.returns.sales.prepare input paid quotes sales base ⦃ r => P r ⦄) :
    taxes.returns.sales.prepare input paid quotes sales base ⦃ r =>
      (r.2.gain_at.val, r.2.treaty.val) = saleCreditPrefix input base input.people.length ∧ P r ⦄ := by
  cases run : taxes.returns.sales.prepare input paid quotes sales base with
  | ret out =>
    simp only [run, WP.spec_ok] at ready ⊢
    exact ⟨prepare_credit_rows input paid quotes sales base out run, ready⟩
  | vis _ _ | div => simp [run] at ready

end Merrillfront.Law.RustTaxes
