module

public import Merrillfront.Simulator.Ledger.Year

/-!
# The year's sales as the tax engine's rows

`books::year::real_sales` gives the engine each owner's sales of the year, as the simulator assesses
them (`AccountLedger::realized_rows`): for each row the ledger kept (`tallies.rows`, by owner and
term), the real US and Canadian gains of `real_row` as a planning projection (`Sale::projection`),
whose long-term part is its US gain when the row is long-term; the owner's short-term rows first.
A row whose real gains do not fit refuses the whole (`Err Range`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Year

open Merrillfront

/-- What the engine reads of a sale: its US gain, its Canadian gain, its long-term part, the US tax
paid on it, and its loss rule (taxed abroad, and the rate it is taken at). -/
def engineRow (s : books.taxes.returns.sales.Sale) : ℤ × ℤ × ℤ × Option ℕ × Bool × ℕ :=
  (s.us.val, s.canada.val, s.long.val, s.paid_us.map (·.val), s.loss_rule.taxable_abroad,
    s.loss_rule.highest_rate_ppm.val)

/-- The planning projection of a sale of real gains `us` and `ca` (`Sale::projection`): its long-term
part the US gain when `long`, no US tax paid on it, taxed abroad, at 26.75 percent. -/
def projected (long : Bool) (us ca : ℤ) : ℤ × ℤ × ℤ × Option ℕ × Bool × ℕ :=
  (us, ca, if long then us else 0, none, true, 267500)

/-- One term's rows `[US, Canadian]` as the engine's sales, each at its real gains (`realRow`); none
when any does not fit. -/
def realTerm (long : Bool) (level fx : ℕ) : List (List ℤ) → Option (List (ℤ × ℤ × ℤ × Option ℕ × Bool × ℕ))
  | [] => some []
  | r :: rest =>
    match r with
    | [us, ca] =>
      match realRow us ca level fx, realTerm long level fx rest with
      | some [x, y], some t => some (projected long x y :: t)
      | _, _ => none
    | _ => none

/-- **Each owner's sales of the year as the engine's rows**: the short-term rows, then the long-term. -/
def realSalesV (rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize) (level fx : ℕ) :
    Option (List (List (ℤ × ℤ × ℤ × Option ℕ × Bool × ℕ))) :=
  match realTerm false level fx (rowsOf rows 0 0), realTerm true level fx (rowsOf rows 0 1),
      realTerm false level fx (rowsOf rows 1 0), realTerm true level fx (rowsOf rows 1 1) with
  | some a, some b, some c, some d => some [a ++ b, c ++ d]
  | _, _, _, _ => none

theorem realTerm_append (long : Bool) (level fx : ℕ) (a b : List (List ℤ)) :
    realTerm long level fx (a ++ b) =
      (realTerm long level fx a).bind fun x => (realTerm long level fx b).map (x ++ ·) := by
  induction a with
  | nil => cases h : realTerm long level fx b <;> simp [realTerm, h]
  | cons r rest ih =>
    simp only [List.cons_append, realTerm]
    rcases r with _ | ⟨us, _ | ⟨ca, _ | ⟨_, _⟩⟩⟩ <;> simp
    rw [ih]
    unfold realRow
    cases deflate us level <;> cases deflateAt ca fx level <;>
      cases realTerm long level fx rest <;> cases realTerm long level fx b <;> rfl

/-- A row's value read as `[US, Canadian]`. -/
def rowView (a : Array I64 2#usize) : List ℤ := a.val.map (·.val)

/-- What a fallible pass over rows returns, against the pure value: `Ok` with the rows the pure value
says, or `Err Range` exactly when it is none. -/
def RowsGot {β : Type} (r : core.result.Result Unit books.postings.Fault) (v : β) (o : Option β) : Prop :=
  match r, o with
  | .Ok (), some n => v = n
  | .Err .Range, none => True
  | _, _ => False

theorem projection_spec (us ca long : I128) :
    books.taxes.returns.sales.Sale.projection us ca long ⦃ s =>
      engineRow s = (us.val, ca.val, long.val, none, true, 267500) ⦄ := by
  unfold books.taxes.returns.sales.Sale.projection
  simp [engineRow]

theorem real_term_loop_spec (rows : alloc.vec.Vec (Array I64 2#usize)) (long : Bool) (level fx : U64)
    (sales : alloc.vec.Vec books.taxes.returns.sales.Sale) (room : sales.length + rows.length ≤ Usize.max) :
    books.year.real_term_loop rows long level fx sales 0#usize ⦃ out =>
      RowsGot out.1 (out.2.val.map engineRow)
        ((realTerm long level fx (rows.val.map rowView)).map (sales.val.map engineRow ++ ·)) ⦄ := by
  unfold books.year.real_term_loop
  apply loop.spec_decr_nat (measure := fun x : alloc.vec.Vec books.taxes.returns.sales.Sale × Usize =>
      rows.length - x.2.val)
    (inv := fun x => x.2.val ≤ rows.length ∧ x.1.length + (rows.length - x.2.val) ≤ Usize.max ∧
      ∃ pre, realTerm long level fx ((rows.val.take x.2.val).map rowView) = some pre ∧
        x.1.val.map engineRow = sales.val.map engineRow ++ pre)
  · rintro ⟨acc, j⟩ ⟨hj, hroom, pre, hpre, hacc⟩
    simp only at hj hroom hpre hacc
    simp only [books.year.real_term_loop.body]
    split
    · rename_i lt
      have lt' : j.val < rows.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt' as ⟨a, a_eq⟩
      have ha : a.val.length = 2 := a.property
      obtain ⟨us, ca, hrow⟩ : ∃ us ca, a.val = [us, ca] := by
        match h : a.val, ha with
        | [us, ca], _ => exact ⟨us, ca, rfl⟩
      have take_succ : (rows.val.take (j.val + 1)).map rowView =
          (rows.val.take j.val).map rowView ++ [[us.val, ca.val]] := by
        rw [List.take_add_one, List.map_append, List.getElem?_eq_getElem lt']
        simp [rowView, ← a_eq, hrow]
      apply WP.spec_bind (real_row_spec a us ca hrow level fx)
      rintro (v | e) hv
      · obtain ⟨x, y, hxy, hv'⟩ : ∃ x y, realRow us.val ca.val level.val fx.val = some [x, y] ∧
            v.val.map (·.val) = [x, y] := by
          unfold realRow at hv ⊢
          cases h1 : deflate us.val level.val <;> cases h2 : deflateAt ca.val fx.val level.val <;>
            simp_all [Got]
        have hvlen : v.val.length = 2 := v.property
        obtain ⟨u, c, hvv⟩ : ∃ u c, v.val = [u, c] := by
          match h : v.val, hvlen with
          | [u, c], _ => exact ⟨u, c, rfl⟩
        rw [hvv] at hv'
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv'
        obtain ⟨hu, hc⟩ := hv'
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        step as ⟨u', hu'⟩
        step as ⟨c', hc'⟩
        have hu'' : u' = u := by simp [hvv] at hu'; simpa using hu'
        have hc'' : c' = c := by simp [hvv] at hc'; simpa using hc'
        subst hu'' hc''
        have hif : (if long then Result.ok (IScalar.cast .I128 u') else Result.ok 0#i128) =
            Result.ok (if long then IScalar.cast .I128 u' else 0#i128) := by split <;> rfl
        rw [hif]
        simp only [bind_ok]
        have hpart : (if long then IScalar.cast .I128 u' else 0#i128).val = if long then u'.val else 0 := by
          split <;> simp
        generalize (if long then IScalar.cast .I128 u' else 0#i128) = part at hpart ⊢
        simp only [lift, bind_ok]
        apply WP.spec_bind (projection_spec _ _ part)
        intro s hs
        have hlen : acc.length < Usize.max := by scalar_tac
        step with alloc.vec.Vec.push_spec acc s hlen as ⟨acc', hacc'⟩
        step as ⟨j', hj'⟩
        have hl' : acc'.length = acc.length + 1 := by
          simp only [alloc.vec.Vec.length, hacc', List.length_append, List.length_singleton]
        refine ⟨by scalar_tac, by rw [hl']; scalar_tac, ⟨pre ++ [projected long x y], ?_, ?_⟩, by scalar_tac⟩
        · rw [hj', take_succ, realTerm_append, hpre]
          simp [realTerm, hxy, projected]
        · rw [hacc', List.map_append, hacc, List.map_singleton, hs, List.append_assoc, ← hu, ← hc]
          simp [projected, hpart]
      · have hnone : realRow us.val ca.val level.val fx.val = none := by
          cases e <;> cases h : realRow us.val ca.val level.val fx.val <;> simp_all [Got]
        have he : e = .Range := by
          cases e <;> simp_all [Got]
        subst he
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok,
          core.convert.FromSame.from]
        have whole : rows.val.map rowView = (rows.val.take (j.val + 1)).map rowView ++
            (rows.val.drop (j.val + 1)).map rowView := by
          rw [← List.map_append, List.take_append_drop]
        rw [whole, realTerm_append, take_succ, realTerm_append, hpre]
        simp [RowsGot, realTerm, hnone]
    · rename_i ge
      have hj' : j.val = rows.length := by scalar_tac
      simp only [WP.spec_ok, RowsGot]
      have : rows.val.take j.val = rows.val := by rw [hj']; exact List.take_length
      rw [this] at hpre
      simp [hpre, hacc]
  · refine ⟨by simp, by simpa using room, [], by simp [realTerm], by simp⟩

theorem realTerm_length {long : Bool} {level fx : ℕ} :
    ∀ {l : List (List ℤ)} {t}, realTerm long level fx l = some t → t.length = l.length
  | [], t, h => by simp [realTerm] at h; subst h; rfl
  | r :: rest, t, h => by
    rcases r with _ | ⟨us, _ | ⟨ca, _ | ⟨_, _⟩⟩⟩ <;> simp [realTerm] at h
    unfold realRow at h
    cases h1 : deflate us level <;> cases h2 : deflateAt ca fx level <;>
      cases h3 : realTerm long level fx rest <;> simp_all
    subst h
    simp [realTerm_length h3]

theorem rowsGot_ok {β : Type} {v : β} {o : Option β} (h : RowsGot (.Ok ()) v o) : o = some v := by
  cases o <;> simp_all [RowsGot]

theorem rowsGot_err {β : Type} {e : books.postings.Fault} {v : β} {o : Option β} (h : RowsGot (.Err e) v o) :
    e = .Range ∧ o = none := by
  cases e <;> cases o <;> simp_all [RowsGot]

theorem rowsOf_at (rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize) (k t : ℕ)
    (hk : k < 2) (ht : t < 2) (a : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize)
    (v : alloc.vec.Vec (Array I64 2#usize)) (ha : a = rows.val[k]!) (hv : v = a.val[t]!) :
    rowsOf rows k t = v.val.map rowView := by
  have hr : rows.val.length = 2 := rows.property
  have hl : a.val.length = 2 := a.property
  simp only [rowsOf]
  rw [List.getElem?_eq_getElem (by omega), ← getElem!_pos rows.val k (by omega), ← ha]
  simp [List.getElem?_eq_getElem (show t < a.val.length by omega), ← getElem!_pos a.val t (by omega), ← hv, rowView]

theorem rowsGot_ok_map {β : Type} {acc v : List β} {o : Option (List β)}
    (h : RowsGot (.Ok ()) v (o.map (acc ++ ·))) : ∃ t, o = some t ∧ v = acc ++ t := by
  cases o <;> simp_all [RowsGot]

theorem rowsGot_err_map {β : Type} {e : books.postings.Fault} {acc v : List β} {o : Option (List β)}
    (h : RowsGot (.Err e) v (o.map (acc ++ ·))) : e = .Range ∧ o = none := by
  cases e <;> cases o <;> simp_all [RowsGot]

theorem new_rows : (alloc.vec.Vec.new books.taxes.returns.sales.Sale).val.map engineRow = [] := by
  simp [alloc.vec.Vec.new]

/-- **The engine's rows of the year's sales are each owner's rows at their real gains**
(`AccountLedger::realized_rows`), or `Err Range` when a row's do not fit; when each owner's rows
number no more than `usize` holds. -/
theorem real_sales_spec (rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize)
    (level fx : U64) (room : ∀ k, k < 2 → (rowsOf rows k 0).length + (rowsOf rows k 1).length ≤ Usize.max) :
    books.year.real_sales rows level fx ⦃ r =>
      Got (fun a => a.val.map fun v => v.val.map engineRow) r (realSalesV rows level.val fx.val) ⦄ := by
  have n0 : (alloc.vec.Vec.new books.taxes.returns.sales.Sale).length = 0 := by
    simp [alloc.vec.Vec.new, alloc.vec.Vec.length]
  have len : ∀ (x : alloc.vec.Vec books.taxes.returns.sales.Sale) l t, x.val.map engineRow = t →
      realTerm false level.val fx.val l = some t ∨ realTerm true level.val fx.val l = some t →
      x.length = l.length := by
    intro x l t hx ht
    have : x.val.length = t.length := by rw [← hx, List.length_map]
    rcases ht with ht | ht <;> exact this.trans (realTerm_length ht)
  unfold books.year.real_sales books.year.real_term
  step as ⟨a, a_eq⟩
  step as ⟨v, v_eq⟩
  have r00 := rowsOf_at rows 0 0 (by decide) (by decide) a v (by simpa using a_eq) (by simpa using v_eq)
  have room0 := room 0 (by decide)
  have room1 := room 1 (by decide)
  step with real_term_loop_spec v false level fx (alloc.vec.Vec.new _)
    (by rw [r00, List.length_map] at room0; simp only [alloc.vec.Vec.length] at *; omega) as ⟨r0, first, h0⟩
  rcases r0 with ⟨⟩ | e0
  · obtain ⟨t0, ht0, hf0⟩ := rowsGot_ok_map h0
    rw [new_rows, List.nil_append] at hf0
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    step as ⟨v1, v1_eq⟩
    have r01 := rowsOf_at rows 0 1 (by decide) (by decide) a v1 (by simpa using a_eq) (by simpa using v1_eq)
    have hl0 := len first _ t0 hf0 (.inl ht0)
    step with real_term_loop_spec v1 true level fx first
      (by rw [List.length_map] at hl0; rw [r00, r01, List.length_map, List.length_map] at room0;
          simp only [alloc.vec.Vec.length] at *; omega) as ⟨r1, first1, h1⟩
    rcases r1 with ⟨⟩ | e1
    · obtain ⟨t1, ht1, hf1⟩ := rowsGot_ok_map h1
      simp only
      step as ⟨a1, a1_eq⟩
      step as ⟨v2, v2_eq⟩
      have r10 := rowsOf_at rows 1 0 (by decide) (by decide) a1 v2 (by simpa using a1_eq) (by simpa using v2_eq)
      step with real_term_loop_spec v2 false level fx (alloc.vec.Vec.new _)
        (by rw [r10, List.length_map] at room1; simp only [alloc.vec.Vec.length] at *; omega) as ⟨r2, second, h2⟩
      rcases r2 with ⟨⟩ | e2
      · obtain ⟨t2, ht2, hf2⟩ := rowsGot_ok_map h2
        rw [new_rows, List.nil_append] at hf2
        simp only
        step as ⟨v3, v3_eq⟩
        have r11 := rowsOf_at rows 1 1 (by decide) (by decide) a1 v3 (by simpa using a1_eq) (by simpa using v3_eq)
        have hl2 := len second _ t2 hf2 (.inl ht2)
        step with real_term_loop_spec v3 true level fx second
          (by rw [List.length_map] at hl2; rw [r10, r11, List.length_map, List.length_map] at room1;
              simp only [alloc.vec.Vec.length] at *; omega) as ⟨r3, second1, h3⟩
        rcases r3 with ⟨⟩ | e3
        · obtain ⟨t3, ht3, hf3⟩ := rowsGot_ok_map h3
          simp only [bind_ok, WP.spec_ok]
          apply got_some
          simp only [realSalesV, r00, r01, r10, r11, ht0, ht1, ht2, ht3, Option.map_some]
          rw [← hf0, ← hf2, ← hf1, ← hf3]
          simp [Array.make]
        · obtain ⟨rfl, hn⟩ := rowsGot_err_map h3
          simp only [            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok,
          bind_tc_ok, core.convert.FromSame.from, WP.spec_ok]
          apply got_none
          simp [realSalesV, r00, r01, r10, r11, ht0, ht1, ht2, hn]
      · obtain ⟨rfl, hn⟩ := rowsGot_err_map h2
        simp only [          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok,
          bind_tc_ok, core.convert.FromSame.from, WP.spec_ok]
        apply got_none
        simp [realSalesV, r00, r01, r10, ht0, ht1, hn]
    · obtain ⟨rfl, hn⟩ := rowsGot_err_map h1
      simp only [        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok,
          bind_tc_ok, core.convert.FromSame.from, WP.spec_ok]
      apply got_none
      simp [realSalesV, r00, r01, ht0, hn]
  · obtain ⟨rfl, hn⟩ := rowsGot_err_map h0
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, bind_tc_ok,
      core.convert.FromSame.from, WP.spec_ok]
    apply got_none
    simp [realSalesV, r00, hn]

end Merrillfront.Simulator.Ledger.Year
