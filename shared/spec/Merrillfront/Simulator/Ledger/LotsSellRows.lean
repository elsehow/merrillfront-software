module

public import Merrillfront.Simulator.Ledger.LotsSale
public import Merrillfront.Simulator.Ledger.Year

/-! # The rows a sale records for one lot

After each lot sold, the sale's observer walks the parts of the proceeds that the receipt lists and
records a row for each owner: the US gain, and the Canadian gain on the part converted at the
exchange rate. This file says what that loop leaves in the year's tallies and rows (`recordParts`,
`partRow`), and says the same in terms of what the specification's sale changed for each owner
(`changeRow`, `saleCells`): a receipt names each owner once, so each owner gets at most one row. -/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
open Merrillfront.Simulator.Ledger.Year

/-! ## What a list lists against a person it names once -/

/-- A list that names each person once lists nothing against a person before their own entry. -/
theorem amountOf_before {l : List (ℕ × ℕ)} (once : (l.map (·.1)).Nodup) (i : ℕ) (lt : i < l.length) :
    Ownership.amountOf l[i].1 (l.take i) = 0 := by
  refine Ownership.amountOf_eq_zero _ _ fun found => ?_
  obtain ⟨x, mem, same⟩ := List.mem_map.mp found
  obtain ⟨j, lt', rfl⟩ := List.mem_take_iff_getElem.mp mem
  have here : j = i :=
    (once.getElem_inj_iff (hi := by rw [List.length_map]; omega) (hj := by rw [List.length_map]; exact lt)).mp
      (by simpa using same)
  omega

/-- `amount_of` on a list that names each person once: no sum can overflow. -/
theorem amount_of_once (person : Usize) (v : alloc.vec.Vec books.Part) (once : ((parts v).map (·.1)).Nodup) :
    books.amount_of person v ⦃ s => s.val = Ownership.amountOf person.val (parts v) ⦄ := by
  unfold books.amount_of books.amount_of_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => v.length - i.val)
    (inv := fun (sum, i) => i.val ≤ v.length ∧ sum.val = Ownership.amountOf person.val ((parts v).take i.val))
  · rintro ⟨sum, i⟩ ⟨le, eq⟩
    simp only
    unfold books.amount_of_loop.body
    dsimp only
    split
    · have lt : i.val < v.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨p, p_eq⟩
      have more := amountOf_take_succ person.val (parts v) i.val (by simpa using lt)
      have before := amountOf_before once i.val (by simpa using lt)
      rw [parts_getElem v i.val lt, ← p_eq] at more before
      simp only [part] at more before
      by_cases same : p.person = person
      · have same' : p.person.val = person.val := by rw [same]
        simp only [same, ↓reduceIte]
        have : sum.val + p.shares.val ≤ U64.max := by
          rw [eq, ← same', before]
          scalar_tac
        step as ⟨s, s_eq⟩
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, by rw [i1_eq, s_eq, more, eq]; simp [same'], by omega⟩
      · have other : p.person.val ≠ person.val := fun same' => same ((UScalar.eq_equiv _ _).mpr same')
        simp only [same, ↓reduceIte]
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, by rw [i1_eq, more, eq]; simp [other], by omega⟩
    · have : i.val = v.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [eq, this, ← length_parts, List.take_length]
  · simp [Ownership.amountOf]

/-- No part kept for one person is in a list that does not name them. -/
private theorem filter_absent {l : List (ℕ × ℕ)} {k : ℕ} (absent : k ∉ l.map (·.1)) {keep : ℕ × ℕ → Bool}
    (theirs : ∀ x, keep x = true → x.1 = k) : l.filter keep = [] :=
  List.filter_eq_nil_iff.mpr fun x mem kept => absent (List.mem_map.mpr ⟨x, mem, theirs x kept⟩)

/-! ## The rows of one receipt -/

/-- The row a part of a sale's proceeds gives its owner: the US gain, and the Canadian gain on the
part converted at `fx` (the largest amount when the conversion does not fit). -/
def partRow (fx : ℕ) (sold : books.Sale) (x : ℕ × ℕ) : ℤ × ℤ :=
  (gainOf x.2 (Ownership.amountOf x.1 (parts (sold.costs.val[0]!))),
   gainOf ((convertV x.2 fx).getD top) (Ownership.amountOf x.1 (parts (sold.costs.val[1]!))))

/-- The tallies once the parts are recorded in turn; a part whose row is zero records nothing. -/
def recordParts (fx term : ℕ) (sold : books.Sale) : (ℕ → ℕ → ℤ) → List (ℕ × ℕ) → ℕ → ℕ → ℤ
  | f, [] => f
  | f, x :: rest => recordParts fx term sold
      (if partRow fx sold x = (0, 0) then f
        else recordCells f x.1 term (partRow fx sold x).1 (partRow fx sold x).2) rest

/-- A row is zero when both its gains are. -/
private theorem row_zero (row : ℤ × ℤ) : row = (0, 0) ↔ row.1 = 0 ∧ row.2 = 0 := Prod.ext_iff

/-- The tallies once a part is recorded and then the rest are those once all are recorded. -/
private theorem cells_step {fx term : ℕ} {sold : books.Sale} {x : ℕ × ℕ} {f g : ℕ → ℕ → ℤ}
    (rest : List (ℕ × ℕ))
    (recorded : ∀ i j, g i j = if (partRow fx sold x).1 = 0 ∧ (partRow fx sold x).2 = 0 then f i j
      else recordCells f x.1 term (partRow fx sold x).1 (partRow fx sold x).2 i j) :
    recordParts fx term sold g rest = recordParts fx term sold f (x :: rest) := by
  have same : g = if partRow fx sold x = (0, 0) then f
      else recordCells f x.1 term (partRow fx sold x).1 (partRow fx sold x).2 := by
    funext i j
    rw [recorded i j]
    by_cases zero : partRow fx sold x = (0, 0)
    · rw [ite_eq_left zero, ite_eq_left ((row_zero _).mp zero)]
    · rw [ite_eq_right zero, ite_eq_right fun both => zero ((row_zero _).mpr both)]
  subst same
  rfl

/-- An owner's rows once a part's row joins them, if it is theirs and not zero, followed by the
rows of the later parts, are their rows followed by the rows of the part and the later parts: both
cut at `n`, as the part's row was when it joined. -/
private theorem rows_step {fx n : ℕ} {sold : books.Sale} {x : ℕ × ℕ} {q : ℕ} {before after : List (List ℤ)}
    (rest : List (ℕ × ℕ))
    (grown : after = if q = x.1 ∧ ¬((partRow fx sold x).1 = 0 ∧ (partRow fx sold x).2 = 0)
      then (before ++ [[(partRow fx sold x).1, (partRow fx sold x).2]]).take n else before) :
    (after ++ ((rest.filter fun y => y.1 = q ∧ partRow fx sold y ≠ (0, 0)).map
        fun y => [(partRow fx sold y).1, (partRow fx sold y).2])).take n =
      (before ++ (((x :: rest).filter fun y => y.1 = q ∧ partRow fx sold y ≠ (0, 0)).map
        fun y => [(partRow fx sold y).1, (partRow fx sold y).2])).take n := by
  rw [grown, List.filter_cons]
  by_cases mine : x.1 = q ∧ partRow fx sold x ≠ (0, 0)
  · have kept : q = x.1 ∧ ¬((partRow fx sold x).1 = 0 ∧ (partRow fx sold x).2 = 0) :=
      ⟨mine.1.symm, fun both => mine.2 ((row_zero _).mpr both)⟩
    rw [ite_eq_left kept, ite_eq_left (decide_eq_true mine), take_append_take, List.map_cons, List.append_assoc,
      List.singleton_append]
  · have dropped : ¬(q = x.1 ∧ ¬((partRow fx sold x).1 = 0 ∧ (partRow fx sold x).2 = 0)) :=
      fun kept => mine ⟨kept.1.symm, fun zero => kept.2 ((row_zero _).mp zero)⟩
    have skip : ¬decide (x.1 = q ∧ partRow fx sold x ≠ (0, 0)) = true :=
      fun keep => mine (of_decide_eq_true keep)
    rw [ite_eq_right dropped, ite_eq_right skip]

/-- **The observer's loop over one receipt.** Each part of the proceeds is recorded in turn for
its owner; the tallies are `recordParts`, and each owner's rows of the sale's `term` gain the rows of
their parts that are not zero, in order, cut at what a vector holds. It asks for no room in the rows. -/
theorem observe_loop_spec (fx : U64) (gains : Array (Array I64 3#usize) 2#usize)
    (rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize) (sold : books.Sale)
    (term : Usize)
    (ht : term.val < 2) (two : sold.costs.val.length = 2)
    (people : ∀ x ∈ parts sold.proceeds, x.1 < 2)
    (once : ∀ c ∈ sold.costs.val, ((parts c).map (·.1)).Nodup) :
    books.lots.Effects.observe_loop
        fx gains rows sold term 0#usize ⦃ out =>
      (∀ i j, cell out.1 i j = recordParts fx.val term.val sold (cell gains) (parts sold.proceeds) i j) ∧
      (∀ k t, rowsOf out.2 k t = (rowsOf rows k t ++ if t = term.val then
        (((parts sold.proceeds).filter fun x => x.1 = k ∧ partRow fx.val sold x ≠ (0, 0)).map
          fun x => [(partRow fx.val sold x).1, (partRow fx.val sold x).2]) else []).take Usize.max) ⦄ := by
  unfold books.lots.Effects.observe_loop
  apply loop.spec_decr_nat (measure := fun (_, _, k) => sold.proceeds.length - k.val)
    (inv := fun (g, r, k) => k.val ≤ sold.proceeds.length ∧
      recordParts fx.val term.val sold (cell g) ((parts sold.proceeds).drop k.val) =
        recordParts fx.val term.val sold (cell gains) (parts sold.proceeds) ∧
      (∀ q t, (rowsOf r q t ++ if t = term.val then
          ((((parts sold.proceeds).drop k.val).filter fun x => x.1 = q ∧ partRow fx.val sold x ≠ (0, 0)).map
            fun x => [(partRow fx.val sold x).1, (partRow fx.val sold x).2]) else []).take Usize.max =
        (rowsOf rows q t ++ if t = term.val then
          (((parts sold.proceeds).filter fun x => x.1 = q ∧ partRow fx.val sold x ≠ (0, 0)).map
            fun x => [(partRow fx.val sold x).1, (partRow fx.val sold x).2]) else []).take Usize.max))
  · rintro ⟨g, r, k⟩ ⟨le, cells, rws⟩
    simp only
    unfold books.lots.Effects.observe_loop.body
    dsimp only
    split
    · have lt : k.val < sold.proceeds.length := by scalar_tac
      have lt' : k.val < (parts sold.proceeds).length := by simpa using lt
      have us0 : books.lots.US = 0#usize := by unfold books.lots.US; rfl
      have lt0 : (0#usize).val < sold.costs.length := by scalar_tac
      have lt1 : (1#usize).val < sold.costs.length := by scalar_tac
      rw [us0, canada_eq]
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨p, p_eq⟩
      have here : (parts sold.proceeds).drop k.val = part p :: (parts sold.proceeds).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons lt', parts_getElem sold.proceeds k.val lt, ← p_eq]
      have person : p.person.val < 2 :=
        people (part p) (by rw [p_eq]; exact List.mem_map_of_mem (List.getElem_mem _))
      step with alloc.vec.Vec.index_usize_spec _ _ lt0 as ⟨c0, c0_eq⟩
      have at0 : sold.costs.val[0]! = c0 := by rw [c0_eq]; exact getElem!_pos sold.costs.val 0 _
      step with amount_of_once p.person c0 (by rw [c0_eq]; exact once _ (List.getElem_mem _))
        as ⟨cost0, cost0_eq⟩
      step with gain_of_spec p.shares cost0 as ⟨us, us_eq⟩
      step with convert_spec p.shares fx as ⟨o, o_eq⟩
      apply WP.spec_bind (Pₘ := fun c : U64 => c.val = (convertV p.shares.val fx.val).getD top)
      · cases o with
        | none =>
          simp only [Option.map_none] at o_eq
          simp [WP.spec_ok, ← o_eq, top, U64.rMax]
        | some c =>
          simp only [Option.map_some] at o_eq
          simp [WP.spec_ok, ← o_eq]
      intro converted (converted_eq : converted.val = (convertV p.shares.val fx.val).getD top)
      step with alloc.vec.Vec.index_usize_spec _ _ lt1 as ⟨c1, c1_eq⟩
      have at1 : sold.costs.val[1]! = c1 := by rw [c1_eq]; exact getElem!_pos sold.costs.val 1 _
      step with amount_of_once p.person c1 (by rw [c1_eq]; exact once _ (List.getElem_mem _))
        as ⟨cost1, cost1_eq⟩
      step with gain_of_spec converted cost1 as ⟨ca, ca_eq⟩
      have us_row : us.val = (partRow fx.val sold (part p)).1 := by
        rw [us_eq, cost0_eq, ← at0]
        rfl
      have ca_row : ca.val = (partRow fx.val sold (part p)).2 := by
        rw [ca_eq, converted_eq, cost1_eq, ← at1]
        rfl
      step with record_spec g r p.person term us ca person ht as ⟨g', r', cells', rows'⟩
      rw [us_row, ca_row] at cells' rows'
      step as ⟨k1, k1_eq⟩
      refine ⟨by omega, ?_, fun q t => ?_, by omega⟩
      · rw [k1_eq, cells_step (x := part p) _ cells', ← here]
        exact cells
      · by_cases same : t = term.val
        · subst same
          have grown := rows' q term.val
          simp only [true_and] at grown
          have before := rws q term.val
          simp only [↓reduceIte] at before ⊢
          rw [k1_eq, rows_step (x := part p) _ grown, ← here]
          exact before
        · have kept : rowsOf r' q t = rowsOf r q t := by
            rw [rows' q t, ite_eq_right fun h => same h.2.1]
          have before := rws q t
          simp only [same, ↓reduceIte] at before ⊢
          rw [kept]
          exact before
    · have stop : k.val = sold.proceeds.length := by scalar_tac
      have spent : (parts sold.proceeds).drop k.val = [] := by
        rw [stop, ← length_parts, List.drop_length]
      rw [spent] at cells rws
      rw [recordParts] at cells
      simp only [WP.spec_ok]
      refine ⟨fun i j => congrFun (congrFun cells i) j, fun q t => ?_⟩
      have rest := rws q t
      rw [List.filter_nil, List.map_nil, ite_self, List.append_nil,
        List.take_of_length_le (rowsOf_length r q t)] at rest
      exact rest
  · exact ⟨by simp, by simp, by simp⟩

/-- Whether some part of `l` gives its owner a gain below zero in the country `f` reads of its row. -/
def partsBelow (fx : ℕ) (sold : books.Sale) (f : ℤ × ℤ → ℤ) (l : List (ℕ × ℕ)) : Bool :=
  l.any fun x => decide (f (partRow fx sold x) < 0)

/-- **`losses_of`.** Whether some part of the receipt gives its owner a US gain below zero, and
whether some part gives its owner a Canadian gain below zero: the rows the observer records of it. -/
theorem losses_of_spec (sold : books.Sale) (fx : U64) (two : sold.costs.val.length = 2)
    (once : ∀ c ∈ sold.costs.val, ((parts c).map (·.1)).Nodup) :
    books.lots.losses_of sold fx ⦃ out =>
      out.val = [partsBelow fx.val sold Prod.fst (parts sold.proceeds),
        partsBelow fx.val sold Prod.snd (parts sold.proceeds)] ⦄ := by
  unfold books.lots.losses_of books.lots.losses_of_loop
  apply loop.spec_decr_nat (measure := fun (_, k) => sold.proceeds.length - k.val)
    (inv := fun (lost, k) => k.val ≤ sold.proceeds.length ∧
      lost.val = [partsBelow fx.val sold Prod.fst ((parts sold.proceeds).take k.val),
        partsBelow fx.val sold Prod.snd ((parts sold.proceeds).take k.val)])
  · rintro ⟨lost, k⟩ ⟨le, flags⟩
    simp only
    unfold books.lots.losses_of_loop.body
    dsimp only
    split
    · have lt : k.val < sold.proceeds.length := by scalar_tac
      have lt' : k.val < (parts sold.proceeds).length := by simpa using lt
      have us0 : books.lots.US = 0#usize := by unfold books.lots.US; rfl
      have lt0 : (0#usize).val < sold.costs.length := by scalar_tac
      have lt1 : (1#usize).val < sold.costs.length := by scalar_tac
      have len : lost.val.length = 2 := by simp [flags]
      rw [us0, canada_eq]
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨p, p_eq⟩
      step with alloc.vec.Vec.index_usize_spec _ _ lt0 as ⟨c0, c0_eq⟩
      have at0 : sold.costs.val[0]! = c0 := by rw [c0_eq]; exact getElem!_pos sold.costs.val 0 _
      step with amount_of_once p.person c0 (by rw [c0_eq]; exact once _ (List.getElem_mem _))
        as ⟨cost0, cost0_eq⟩
      step with gain_of_spec p.shares cost0 as ⟨us, us_eq⟩
      have us_row : us.val = (partRow fx.val sold (part p)).1 := by
        rw [us_eq, cost0_eq, ← at0]
        rfl
      apply WP.spec_bind (Pₘ := fun l : Array Bool 2#usize =>
        l.val = [lost.val[0]! || decide (us.val < 0), lost.val[1]!])
      · split
        · rename_i neg
          step with Array.update_spec lost 0#usize true (by simp [len]) as ⟨l, l_eq⟩
          have : us.val < 0 := by scalar_tac
          rw [l_eq]
          simp only [Array.set_val_eq, this, decide_true, Bool.or_true]
          rw [flags]; rfl
        · rename_i pos
          have : ¬us.val < 0 := by scalar_tac
          simp only [WP.spec_ok, this, decide_false, Bool.or_false]
          rw [flags]; rfl
      intro lost1 lost1_eq
      step with convert_spec p.shares fx as ⟨o, o_eq⟩
      apply WP.spec_bind (Pₘ := fun c : U64 => c.val = (convertV p.shares.val fx.val).getD top)
      · cases o with
        | none =>
          simp only [Option.map_none] at o_eq
          simp [WP.spec_ok, ← o_eq, top, U64.rMax]
        | some c =>
          simp only [Option.map_some] at o_eq
          simp [WP.spec_ok, ← o_eq]
      intro converted (converted_eq : converted.val = (convertV p.shares.val fx.val).getD top)
      step with alloc.vec.Vec.index_usize_spec _ _ lt1 as ⟨c1, c1_eq⟩
      have at1 : sold.costs.val[1]! = c1 := by rw [c1_eq]; exact getElem!_pos sold.costs.val 1 _
      step with amount_of_once p.person c1 (by rw [c1_eq]; exact once _ (List.getElem_mem _))
        as ⟨cost1, cost1_eq⟩
      step with gain_of_spec converted cost1 as ⟨ca, ca_eq⟩
      have ca_row : ca.val = (partRow fx.val sold (part p)).2 := by
        rw [ca_eq, converted_eq, cost1_eq, ← at1]
        rfl
      have len1 : lost1.val.length = 2 := by simp [lost1_eq]
      apply WP.spec_bind (Pₘ := fun l : Array Bool 2#usize =>
        l.val = [lost1.val[0]!, lost1.val[1]! || decide (ca.val < 0)])
      · split
        · step with Array.update_spec lost1 1#usize true (by simp [len1]) as ⟨l, l_eq⟩
          have : ca.val < 0 := by scalar_tac
          rw [l_eq]
          simp only [Array.set_val_eq, this, decide_true, Bool.or_true]
          rw [lost1_eq]; rfl
        · have : ¬ca.val < 0 := by scalar_tac
          simp only [WP.spec_ok, this, decide_false, Bool.or_false]
          rw [lost1_eq]; rfl
      intro lost2 lost2_eq
      step as ⟨k1, k1_eq⟩
      have taken : (parts sold.proceeds).take k1.val = (parts sold.proceeds).take k.val ++ [part p] := by
        rw [k1_eq, List.take_add_one, List.getElem?_eq_getElem lt', parts_getElem sold.proceeds k.val lt,
          ← p_eq, Option.toList_some]
      refine ⟨by omega, ?_, by omega⟩
      rw [lost2_eq, lost1_eq, flags, taken]
      simp [partsBelow, List.any_append, us_row, ca_row]
    · have stop : k.val = sold.proceeds.length := by scalar_tac
      have whole : (parts sold.proceeds).take k.val = parts sold.proceeds := by
        rw [stop, ← length_parts, List.take_length]
      simp only [WP.spec_ok]
      rw [flags, whole]
  · refine ⟨by simp, ?_⟩
    simp [partsBelow]

/-! ## The same rows from the specification's changes -/

/-- The row the changes of one lot's sale give owner `o`. -/
def changeRow (fx : ℕ) (ch : Fin 2 → ℕ → Change) (o : ℕ) : ℤ × ℤ :=
  (gainOf (ch 0 o).left (((ch 0 o).left : ℤ) - (ch 0 o).gain).toNat,
   gainOf ((convertV (ch 1 o).left fx).getD top) (((ch 1 o).left : ℤ) - (ch 1 o).gain).toNat)

/-- The tallies after one lot's sale, from its changes. -/
def saleCells (fx term : ℕ) (ch : Fin 2 → ℕ → Change) (f : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun i j =>
  if changeRow fx ch i = (0, 0) then f i j
  else recordCells f i term (changeRow fx ch i).1 (changeRow fx ch i).2 i j

/-- No proceeds at no cost is no gain. -/
private theorem gainOf_nothing : gainOf 0 0 = 0 := by
  rw [gainOf, clampV, Ledger.lo, Ledger.hi]
  omega

/-- Nothing converts to nothing at a rate that is not zero. -/
private theorem convert_nothing {fx : ℕ} (ne : fx ≠ 0) : convertV 0 fx = some 0 := by
  have whole := nearest_mul 0 fx (Nat.pos_of_ne_zero ne)
  rw [Nat.zero_mul] at whole
  rw [convertV, Nat.zero_mul, ratioV_ne ne, whole, ite_eq_left (Nat.zero_le _)]

/-- The row of a part the proceeds list is the row the changes give its owner. -/
theorem partRow_of_change {fx : ℕ} {sold : books.Sale} {ch : Fin 2 → ℕ → Change}
    (reports : SaleReports (parts sold.proceeds) (sold.costs.val.map parts) ch)
    (once : ((parts sold.proceeds).map (·.1)).Nodup) {x : ℕ × ℕ} (mem : x ∈ parts sold.proceeds) :
    partRow fx sold x = changeRow fx ch x.1 := by
  obtain ⟨two, each⟩ := reports
  obtain ⟨a, b, costs⟩ := List.length_eq_two.mp (by simpa using two)
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
  have mine := amountOf_nodup _ once i lt
  simp [partRow, changeRow, each, costs, mine]

/-- Someone the proceeds do not name has no row from the changes, at a rate that is not zero. -/
theorem changeRow_absent {fx : ℕ} {sold : books.Sale} {ch : Fin 2 → ℕ → Change}
    (reports : SaleReports (parts sold.proceeds) (sold.costs.val.map parts) ch)
    (same : ∀ c ∈ sold.costs.val, (parts c).map (·.1) = (parts sold.proceeds).map (·.1))
    (ne : fx ≠ 0) {k : ℕ} (absent : k ∉ (parts sold.proceeds).map (·.1)) :
    changeRow fx ch k = (0, 0) := by
  obtain ⟨two, each⟩ := reports
  obtain ⟨a, b, costs⟩ := List.length_eq_two.mp (by simpa using two)
  have nothing := Ownership.amountOf_eq_zero k _ absent
  have nothing0 := Ownership.amountOf_eq_zero k (parts a) (by rw [same a (by simp [costs])]; exact absent)
  have nothing1 := Ownership.amountOf_eq_zero k (parts b) (by rw [same b (by simp [costs])]; exact absent)
  simp [changeRow, each, costs, nothing, nothing0, nothing1, convert_nothing ne, gainOf_nothing]

/-- The rows of owner `k` among parts that name each person once: their one row, if it is not
zero. -/
private theorem rows_of_once {R : ℕ × ℕ → ℤ × ℤ} {C : ℕ → ℤ × ℤ} (k : ℕ) {l : List (ℕ × ℕ)}
    (once : (l.map (·.1)).Nodup) (each : ∀ x ∈ l, R x = C x.1) (absent : k ∉ l.map (·.1) → C k = (0, 0)) :
    ((l.filter fun x => x.1 = k ∧ R x ≠ (0, 0)).map fun x => [(R x).1, (R x).2]) =
      if C k = (0, 0) then [] else [[(C k).1, (C k).2]] := by
  induction l with
  | nil => rw [ite_eq_left (absent (by simp)), List.filter_nil, List.map_nil]
  | cons y rest ih =>
    rw [List.map_cons, List.nodup_cons] at once
    rw [List.filter_cons]
    by_cases mine : y.1 = k
    · subst mine
      have gone : (rest.filter fun x => x.1 = y.1 ∧ R x ≠ (0, 0)) = [] :=
        filter_absent once.1 fun x keep => (of_decide_eq_true keep).1
      rw [gone, each y List.mem_cons_self]
      by_cases zero : C y.1 = (0, 0)
      · have skip : ¬decide (y.1 = y.1 ∧ C y.1 ≠ (0, 0)) = true :=
          fun keep => (of_decide_eq_true keep).2 zero
        rw [ite_eq_right skip, ite_eq_left zero, List.map_nil]
      · have keep : decide (y.1 = y.1 ∧ C y.1 ≠ (0, 0)) = true := decide_eq_true ⟨rfl, zero⟩
        rw [ite_eq_left keep, ite_eq_right zero, List.map_cons, List.map_nil, each y List.mem_cons_self]
    · have skip : ¬decide (y.1 = k ∧ R y ≠ (0, 0)) = true := fun keep => mine (of_decide_eq_true keep).1
      rw [ite_eq_right skip]
      refine ih once.2 (fun x mem => each x (List.mem_cons_of_mem _ mem)) fun gone => absent fun found => ?_
      rw [List.map_cons, List.mem_cons] at found
      exact found.elim (fun here => mine here.symm) gone

/-- **An owner's rows from the changes.** The rows one receipt gives owner `k` are the one row
the changes give them, if it is not zero. Someone the proceeds do not name has no row, and the
changes give them none unless the rate is zero, where a conversion of nothing does not fit. -/
theorem rows_of_changes {fx : ℕ} {sold : books.Sale} {ch : Fin 2 → ℕ → Change}
    (reports : SaleReports (parts sold.proceeds) (sold.costs.val.map parts) ch)
    (once : ((parts sold.proceeds).map (·.1)).Nodup)
    (same : ∀ c ∈ sold.costs.val, (parts c).map (·.1) = (parts sold.proceeds).map (·.1)) (k : ℕ)
    (listed : k ∈ (parts sold.proceeds).map (·.1) ∨ fx ≠ 0) :
    (((parts sold.proceeds).filter fun x => x.1 = k ∧ partRow fx sold x ≠ (0, 0)).map
        fun x => [(partRow fx sold x).1, (partRow fx sold x).2]) =
      if changeRow fx ch k = (0, 0) then [] else [[(changeRow fx ch k).1, (changeRow fx ch k).2]] :=
  rows_of_once k once (fun _ mem => partRow_of_change reports once mem)
    fun absent => changeRow_absent reports same (listed.resolve_left absent) absent

/-- A sale's tallies move only in the owner's row. -/
private theorem recordCells_other {f : ℕ → ℕ → ℤ} {owner i : ℕ} (other : i ≠ owner) (term : ℕ) (us ca : ℤ)
    (j : ℕ) : recordCells f owner term us ca i j = f i j := by
  simp [recordCells, other]

/-- The owner's row after a sale depends only on their row before. -/
private theorem recordCells_row {f g : ℕ → ℕ → ℤ} {owner : ℕ} (row : ∀ j, f owner j = g owner j) (term : ℕ)
    (us ca : ℤ) (j : ℕ) : recordCells f owner term us ca owner j = recordCells g owner term us ca owner j := by
  simp only [recordCells, row]

/-- Recording parts that name each person once moves each named person's row once, by their
row. -/
private theorem recordParts_once {fx term : ℕ} {sold : books.Sale} {C : ℕ → ℤ × ℤ} (i j : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (f : ℕ → ℕ → ℤ), (l.map (·.1)).Nodup → (∀ x ∈ l, partRow fx sold x = C x.1) →
      recordParts fx term sold f l i j =
        if i ∈ l.map (·.1) ∧ C i ≠ (0, 0) then recordCells f i term (C i).1 (C i).2 i j else f i j
  | [], f, _, _ => by
    have nobody : ¬(i ∈ ([] : List (ℕ × ℕ)).map (·.1) ∧ C i ≠ (0, 0)) := fun both => by simpa using both.1
    rw [ite_eq_right nobody, recordParts]
  | y :: rest, f, once, each => by
    rw [List.map_cons, List.nodup_cons] at once
    rw [recordParts, recordParts_once i j rest _ once.2 fun x mem => each x (List.mem_cons_of_mem _ mem),
      each y List.mem_cons_self]
    by_cases mine : i = y.1
    · subst mine
      have gone : ¬(y.1 ∈ rest.map (·.1) ∧ C y.1 ≠ (0, 0)) := fun both => once.1 both.1
      have here : y.1 ∈ (y :: rest).map (·.1) := by simp
      rw [ite_eq_right gone]
      by_cases zero : C y.1 = (0, 0)
      · have dropped : ¬(y.1 ∈ (y :: rest).map (·.1) ∧ C y.1 ≠ (0, 0)) := fun both => both.2 zero
        rw [ite_eq_left zero, ite_eq_right dropped]
      · have kept : y.1 ∈ (y :: rest).map (·.1) ∧ C y.1 ≠ (0, 0) := ⟨here, zero⟩
        rw [ite_eq_right zero, ite_eq_left kept]
    · have row : ∀ j, (if C y.1 = (0, 0) then f
          else recordCells f y.1 term (C y.1).1 (C y.1).2) i j = f i j := by
        intro j
        by_cases zero : C y.1 = (0, 0)
        · rw [ite_eq_left zero]
        · rw [ite_eq_right zero, recordCells_other mine]
      have tail : i ∈ (y :: rest).map (·.1) → i ∈ rest.map (·.1) := fun found => by
        rw [List.map_cons, List.mem_cons] at found
        exact found.resolve_left mine
      by_cases listed : i ∈ rest.map (·.1) ∧ C i ≠ (0, 0)
      · have kept : i ∈ (y :: rest).map (·.1) ∧ C i ≠ (0, 0) :=
          ⟨by rw [List.map_cons]; exact List.mem_cons_of_mem _ listed.1, listed.2⟩
        rw [ite_eq_left listed, ite_eq_left kept, recordCells_row row]
      · have dropped : ¬(i ∈ (y :: rest).map (·.1) ∧ C i ≠ (0, 0)) :=
          fun both => listed ⟨tail both.1, both.2⟩
        rw [ite_eq_right listed, ite_eq_right dropped, row j]

/-- **The tallies from the changes.** Recording the parts of one receipt moves each owner's row
by the row the changes give them. The rate must not be zero: at a zero rate the changes would
give a row to everyone the proceeds do not name. -/
theorem cells_of_changes {fx term : ℕ} {sold : books.Sale} {ch : Fin 2 → ℕ → Change}
    (reports : SaleReports (parts sold.proceeds) (sold.costs.val.map parts) ch)
    (once : ((parts sold.proceeds).map (·.1)).Nodup)
    (same : ∀ c ∈ sold.costs.val, (parts c).map (·.1) = (parts sold.proceeds).map (·.1))
    (ne : fx ≠ 0) (f : ℕ → ℕ → ℤ) :
    recordParts fx term sold f (parts sold.proceeds) = saleCells fx term ch f := by
  funext i j
  rw [recordParts_once i j _ f once fun x mem => partRow_of_change reports once mem]
  simp only [saleCells]
  by_cases zero : changeRow fx ch i = (0, 0)
  · have dropped : ¬(i ∈ (parts sold.proceeds).map (·.1) ∧ changeRow fx ch i ≠ (0, 0)) :=
      fun both => both.2 zero
    rw [ite_eq_left zero, ite_eq_right dropped]
  · have listed : i ∈ (parts sold.proceeds).map (·.1) := by
      by_contra absent
      exact zero (changeRow_absent reports same ne absent)
    have kept : i ∈ (parts sold.proceeds).map (·.1) ∧ changeRow fx ch i ≠ (0, 0) := ⟨listed, zero⟩
    rw [ite_eq_right zero, ite_eq_left kept]

/-- Whether one of the two owners has a gain below zero, in the country `f` reads of a row, from the
changes. -/
def lostIn (fx : ℕ) (ch : Fin 2 → ℕ → Change) (f : ℤ × ℤ → ℤ) : Bool :=
  decide (f (changeRow fx ch 0) < 0) || decide (f (changeRow fx ch 1) < 0)

/-- Whether the rows one lot's sale gives the two owners, from what it changed, include a gain
below zero, US or Canadian: a loss. -/
def lostFor (fx : ℕ) (ch : Fin 2 → ℕ → Change) : Bool :=
  lostIn fx ch Prod.fst || lostIn fx ch Prod.snd

/-- **The loss in one country from the changes.** Some part of one receipt gives its owner a gain
below zero in the country `f` reads exactly when the changes give one of the two owners such a
row. -/
theorem partsBelow_changes {fx : ℕ} {sold : books.Sale} {ch : Fin 2 → ℕ → Change} (f : ℤ × ℤ → ℤ)
    (zero : f (0, 0) = 0)
    (reports : SaleReports (parts sold.proceeds) (sold.costs.val.map parts) ch)
    (once : ((parts sold.proceeds).map (·.1)).Nodup)
    (same : ∀ c ∈ sold.costs.val, (parts c).map (·.1) = (parts sold.proceeds).map (·.1))
    (people : ∀ x ∈ parts sold.proceeds, x.1 < 2) (ne : fx ≠ 0) :
    partsBelow fx sold f (parts sold.proceeds) = lostIn fx ch f := by
  have named : ∀ k, decide (f (changeRow fx ch k) < 0) = true → ∃ x ∈ parts sold.proceeds, x.1 = k := by
    intro k neg
    by_contra none
    have absent : k ∉ (parts sold.proceeds).map (·.1) := fun mem => by
      obtain ⟨x, xmem, hx⟩ := List.mem_map.mp mem
      exact none ⟨x, xmem, hx⟩
    rw [changeRow_absent reports same ne absent, zero] at neg
    simp at neg
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro lost
    obtain ⟨x, mem, hx⟩ := List.any_eq_true.mp lost
    rw [partRow_of_change reports once mem] at hx
    have small := people x mem
    unfold lostIn
    rcases (show x.1 = 0 ∨ x.1 = 1 by omega) with h | h
    · rw [h] at hx
      simp only [Bool.or_eq_true, hx, true_or]
    · rw [h] at hx
      simp only [Bool.or_eq_true, hx, or_true]
  · intro lost
    unfold lostIn at lost
    rcases Bool.or_eq_true_iff.mp lost with neg | neg
    · obtain ⟨x, mem, hx⟩ := named 0 neg
      refine List.any_eq_true.mpr ⟨x, mem, ?_⟩
      rw [partRow_of_change reports once mem, hx]
      exact neg
    · obtain ⟨x, mem, hx⟩ := named 1 neg
      refine List.any_eq_true.mpr ⟨x, mem, ?_⟩
      rw [partRow_of_change reports once mem, hx]
      exact neg

end Merrillfront.Simulator.Ledger.Lots
