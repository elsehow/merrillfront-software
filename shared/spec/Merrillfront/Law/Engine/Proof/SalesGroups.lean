module

public import Merrillfront.Law.Engine.Proof.SalesAllocator
public import Merrillfront.Law.Engine.Proof.Stages

/-!
# A return's sales, read as the specification's

The allocator's model (`allocatedSaleBasisModel`) works on the household's
baskets as a list, by position; the specification (`StockSales.allocate`) on
them as a function of the person. On the people of a return, read in the
household's order, the two are the same (`allocate_model`), and so are the
returns taken one after another (`allocatedGroupPrefix_model`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

variable {n : ℕ} (rows : alloc.vec.Vec taxes.returns.sales.Sources) (sources : Fin n → StockSales.Sourced)

/-! ## Lists of baskets as functions of the person -/

theorem ofFn_getD {α : Type} (b : Fin n → α) (d : α) (p : Fin n) : (List.ofFn b)[p.val]?.getD d = b p := by
  simp [p.isLt]

theorem ofFn_set_update {α : Type} (b : Fin n → α) (p : Fin n) (v : α) :
    (List.ofFn b).set p.val v = List.ofFn (Function.update b p v) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_set, List.getElem_ofFn, Function.update]
    by_cases same : p.val = j
    · have : (⟨j, by simpa using h2⟩ : Fin n) = p := Fin.ext same.symm
      simp [same, this]
    · have : (⟨j, by simpa using h2⟩ : Fin n) ≠ p := fun h => same (congrArg Fin.val h).symm
      simp [same, this]

/-! ## The rows of the summaries -/

/-- The rows read as the summaries, one per person. -/
def RowsRead : Prop := rows.val.map sourced = List.ofFn sources

variable {rows sources}

theorem RowsRead.length (read : RowsRead rows sources) : rows.length = n := by
  simpa using congrArg List.length read

theorem RowsRead.at (read : RowsRead rows sources) (p : Usize) (h : p.val < n) :
    sourced (saleAt rows p) = sources ⟨p.val, h⟩ := by
  have len := read.length
  have inside : p.val < rows.val.length := by simp only [alloc.vec.Vec.length] at len; omega
  have := congrArg (fun l => l[p.val]?) read
  simp only [List.getElem?_map, List.getElem?_ofFn, h, List.getElem?_eq_getElem inside, Option.map_some] at this
  simp only [saleAt, List.getElem?_eq_getElem inside, Option.getD_some]
  simpa using this

theorem capitalGainAt_sourced (row : taxes.returns.sales.Sources) (s : Source) :
    capitalGainAt row s = (sourced row).gainAt s := by
  cases s <;> rfl

theorem salesGains_sourced (row : taxes.returns.sales.Sources) : salesGains row = (sourced row).gains := rfl

/-! ## The members of a return -/

/-- The people of a return, as Rust numbers them and as the specification's. -/
structure MembersRead (members : alloc.vec.Vec Usize) (grp : List (Fin n)) : Prop where
  same : grp.map (·.val) = members.val.map (·.val)

variable {members : alloc.vec.Vec Usize} {grp : List (Fin n)}

theorem MembersRead.mem (m : MembersRead members grp) (p : Fin n) :
    p.val ∈ members.val.map (·.val) ↔ p ∈ grp := by
  rw [← m.same, List.mem_map]
  exact ⟨fun ⟨q, hq, e⟩ => Fin.ext e ▸ hq, fun h => ⟨p, h, rfl⟩⟩

theorem MembersRead.length (m : MembersRead members grp) : grp.length = members.length := by
  simpa using congrArg List.length m.same

theorem MembersRead.get (m : MembersRead members grp) (i : ℕ) (hi : i < grp.length) (hm : i < members.val.length) :
    grp[i].val = members.val[i].val := by
  have := congrArg (fun l => l[i]?) m.same
  simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hm] using this

theorem MembersRead.inRange (m : MembersRead members grp) (q : Usize) (mem : q ∈ members.val) : q.val < n := by
  have : q.val ∈ grp.map (·.val) := by rw [m.same]; exact List.mem_map_of_mem mem
  obtain ⟨p, -, e⟩ := List.mem_map.mp this
  rw [← e]; exact p.isLt

private theorem total_read (read : RowsRead rows sources) (f : taxes.returns.sales.Sources → ℕ)
    (F : StockSales.Sourced → ℕ) (hf : ∀ r, f r = F (sourced r)) :
    ∀ (l : List Usize) (grp : List (Fin n)), grp.map (·.val) = l.map (·.val) → (∀ q ∈ l, q.val < n) →
      total l (fun p => f (saleAt rows p)) = (grp.map fun q => F (sources q)).sum
  | [], grp, same, _ => by simp at same; simp [same, total]
  | q :: ms, [], same, _ => by simp at same
  | q :: ms, p :: ps, same, inRange => by
    simp only [List.map_cons, List.cons.injEq] at same
    have qlt : q.val < n := inRange q (by simp)
    have rest := total_read read f F hf ms ps same.2 (fun r mem => inRange r (by simp [mem]))
    have pq : p = ⟨q.val, qlt⟩ := Fin.ext same.1
    simp only [total, List.map_cons, List.sum_cons] at rest ⊢
    rw [rest, hf, read.at q qlt, pq]

/-- A sum over a return's members, read as the specification's. -/
theorem MembersRead.total (m : MembersRead members grp) (read : RowsRead rows sources)
    (f : taxes.returns.sales.Sources → ℕ) (F : StockSales.Sourced → ℕ) (hf : ∀ r, f r = F (sourced r)) :
    total members.val (fun p => f (saleAt rows p)) = (grp.map fun q => F (sources q)).sum :=
  total_read read f F hf members.val grp m.same m.inRange

theorem RowsRead.get (read : RowsRead rows sources) (j : ℕ) (h : j < n) :
    ∃ r, rows.val[j]? = some r ∧ sourced r = sources ⟨j, h⟩ := by
  have len := read.length
  have inside : j < rows.val.length := by simp only [alloc.vec.Vec.length] at len; omega
  have := congrArg (fun l => l[j]?) read
  simp only [List.getElem?_map, List.getElem?_ofFn, h, List.getElem?_eq_getElem inside, Option.map_some] at this
  exact ⟨_, List.getElem?_eq_getElem inside, by simpa using this⟩

theorem RowsRead.gainAt (read : RowsRead rows sources) (j : ℕ) (h : j < n) (s : Source) :
    (rows.val[j]?.map fun row => capitalGainAt row s).getD 0 = (sources ⟨j, h⟩).gainAt s := by
  obtain ⟨r, hr, e⟩ := read.get j h
  rw [hr, Option.map_some, Option.getD_some, capitalGainAt_sourced, e]

/-! ## The loss limitation -/

theorem capitalAfterLimit_model (m : MembersRead members grp) (read : RowsRead rows sources) :
    candidateLosses members rows = (grp.map fun p => (sources p).foreignLoss).sum +
        (grp.map fun p => (sources p).domesticLoss).sum ∧
      totalCapital members rows = (grp.map fun p => (sources p).gains).sum ∧
      foreignCandidates members rows = (grp.map fun p => (sources p).foreignLoss).sum ∧
      ∀ s, grossCapital members rows s = (grp.map fun p => (sources p).gainAt s).sum := by
  have foreign := m.total read (·.foreign_loss.val) (·.foreignLoss) fun _ => rfl
  have domestic := m.total read (·.domestic_loss.val) (·.domesticLoss) fun _ => rfl
  refine ⟨?_, m.total read salesGains _ salesGains_sourced, foreign, fun s =>
    m.total read (fun r => capitalGainAt r s) (·.gainAt s) fun r => capitalGainAt_sourced r s⟩
  simp only [candidateLosses, foreignCandidates, domesticCandidates, groupSum]
  rw [foreign, domestic]

/-! ## The gains stripped and restored -/

theorem strip_model (m : MembersRead members grp) (read : RowsRead rows sources) (b : Fin n → StockSales.Basket) :
    stripCapitalModel members rows (List.ofFn b) = List.ofFn fun p c s =>
      if c = .passive ∧ p ∈ grp then b p c s - (sources p).gainAt s else b p c s := by
  apply List.ext_getElem
  · simp [stripCapitalModel]
  · intro j h1 h2
    have jn : j < n := by simpa using h2
    have mem := m.mem ⟨j, jn⟩
    simp only at mem
    simp only [stripCapitalModel, List.getElem_ofFn]
    rw [List.getElem?_ofFn]
    simp only [jn, ↓reduceDIte, Option.map_some, Option.getD_some]
    funext c s
    simp only [mem, read.gainAt j jn s]

/-- The return's members in Rust's numbering, from the `i`th on. -/
private theorem restore_step (m : MembersRead members grp) (read : RowsRead rows sources) (i : ℕ)
    (lt : i < members.val.length) (B : Fin n → StockSales.Basket) (L : Source → ℕ) :
    let p := grp[i]'(by rw [m.length]; exact lt)
    restoreMember rows members (List.ofFn B, L) i =
      (List.ofFn (Function.update B p fun c s => B p c s + if c = .passive then
          share (L s) ((sources p).gainAt s) ((sources p).gainAt s +
            ((grp.drop (i + 1)).map fun q => (sources q).gainAt s).sum) else 0),
        fun s => L s - share (L s) ((sources p).gainAt s) ((sources p).gainAt s +
            ((grp.drop (i + 1)).map fun q => (sources q).gainAt s).sum)) := by
  intro p
  have gi : i < grp.length := by rw [m.length]; exact lt
  have pv : p.val = members.val[i].val := m.get i gi lt
  have mi : members.val[i]?.getD 0#usize = members.val[i] := by simp [List.getElem?_eq_getElem lt]
  have gain : ∀ s, capitalGainAt (saleAt rows members.val[i]) s = (sources p).gainAt s := by
    intro s
    rw [capitalGainAt_sourced, read.at _ (pv ▸ p.isLt)]
    congr 2
    exact Fin.ext pv.symm
  have rest : ∀ s, remainingGain rows members i s =
      (sources p).gainAt s + ((grp.drop (i + 1)).map fun q => (sources q).gainAt s).sum := by
    intro s
    unfold remainingGain
    have same : (grp.drop i).map (·.val) = (members.val.drop i).map (·.val) := by
      rw [List.map_drop, List.map_drop, m.same]
    rw [total_read read (fun r => capitalGainAt r s) (·.gainAt s) (fun r => capitalGainAt_sourced r s)
      (members.val.drop i) (grp.drop i) same (fun q mem => m.inRange q (List.mem_of_mem_drop mem)),
      List.drop_eq_getElem_cons gi, List.map_cons, List.sum_cons]
  have pidx : p.val = (members.val[i]).val := pv
  simp only [restoreMember, mi, gain, rest]
  rw [← pidx, ofFn_getD, ofFn_set_update]

private theorem restored_from (m : MembersRead members grp) (read : RowsRead rows sources)
    (basis : List StockSales.Basket) (left : Source → ℕ) :
    ∀ k i, i + k = members.val.length → ∀ B L, restoredPrefix rows members basis left i = (List.ofFn B, L) →
      (restoredPrefix rows members basis left members.val.length).1 =
        List.ofFn (StockSales.restore sources (grp.drop i) B L)
  | 0, i, eq, B, L, at' => by
    have hi : i = members.val.length := by omega
    subst hi
    have drop : grp.drop members.val.length = [] := List.drop_eq_nil_of_le (by rw [m.length])
    rw [at', drop]
    rfl
  | k + 1, i, eq, B, L, at' => by
    have lt : i < members.val.length := by omega
    have gi : i < grp.length := by rw [m.length]; exact lt
    have next : restoredPrefix rows members basis left (i + 1) =
        restoreMember rows members (restoredPrefix rows members basis left i) i := by
      simp [restoredPrefix, List.range_succ, List.foldl_append]
    rw [at', restore_step m read i lt B L] at next
    rw [restored_from m read basis left k (i + 1) (by omega) _ _ next, List.drop_eq_getElem_cons gi]
    rfl

theorem restore_model (m : MembersRead members grp) (read : RowsRead rows sources)
    (B : Fin n → StockSales.Basket) (L : Source → ℕ) :
    (restoredPrefix rows members (List.ofFn B) L members.length).1 = List.ofFn (StockSales.restore sources grp B L) := by
  have := restored_from m read (List.ofFn B) L members.val.length 0 (by omega) B L (by simp [restoredPrefix])
  simpa using this

/-! ## The reductions -/

theorem reduceRow_same : RustTaxes.reduceRow = StockSales.reduceRow := rfl

theorem capacity_same : RustTaxes.capacity = StockSales.capacity := rfl

private theorem sum_ite_filter {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] (f : α → ℕ) :
    (l.map fun x => if P x then f x else 0).sum = ((l.filter P).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : P a <;> simp [h, ih]

private theorem range_finRange (n : ℕ) : List.range n = (List.finRange n).map (·.val) := by
  apply List.ext_getElem <;> simp

theorem capacities_model (m : MembersRead members grp) (cols : List Cell) (B : Fin n → StockSales.Basket) :
    (modeledCapacities members cols (List.ofFn B)).sum =
      (((List.finRange n).filter (· ∈ grp)).map fun p => StockSales.capacity cols (B p)).sum := by
  rw [← sum_ite_filter]
  unfold modeledCapacities
  rw [List.length_ofFn, range_finRange, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, List.getElem?_ofFn, p.isLt, ↓reduceDIte, Option.map_some, Option.getD_some,
    capacity_same]
  have mem := m.mem p
  by_cases h : p ∈ grp
  · simp [h, mem.mpr h]
  · have nm : p.val ∉ members.val.map (·.val) := fun x => h (mem.mp x)
    simp only [h, nm, ↓reduceIte]

/-- One step of the household's reduction, as the specification takes it. -/
def reduceAcrossStep (members : List (Fin n)) (cols : List Cell)
    (st : (Fin n → StockSales.Basket) × ℕ × ℕ) (p : Fin n) : (Fin n → StockSales.Basket) × ℕ × ℕ :=
  if p ∈ members then
    let row := StockSales.reduceRow cols (st.1 p) st.2.1 st.2.2
    (Function.update st.1 p row.1, row.2.1, row.2.2)
  else st

private theorem reduce_prefix (m : MembersRead members grp) (cols : List Cell)
    (B : Fin n → StockSales.Basket) (l t : ℕ) :
    ∀ i, i ≤ n → reduceModelPrefix members cols (List.ofFn B) l t i =
      let r := ((List.finRange n).take i).foldl (reduceAcrossStep grp cols) (B, l, t)
      (List.ofFn r.1, r.2.1, r.2.2)
  | 0, _ => by simp [reduceModelPrefix]
  | i + 1, h => by
    have ih := reduce_prefix m cols B l t i (by omega)
    have take : (List.finRange n).take (i + 1) = (List.finRange n).take i ++ [⟨i, by omega⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    unfold reduceModelPrefix at ih ⊢
    rw [List.range_succ, List.foldl_append, ih, take, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    generalize ((List.finRange n).take i).foldl (reduceAcrossStep grp cols) (B, l, t) = r
    obtain ⟨b, l', t'⟩ := r
    have mem := m.mem ⟨i, by omega⟩
    simp only at mem
    unfold modeledReductionStep reduceAcrossStep
    by_cases inside : (⟨i, by omega⟩ : Fin n) ∈ grp
    · simp only [mem.mpr inside, inside, ↓reduceIte, reduceRow_same]
      have := ofFn_getD b (fun _ _ => 0) ⟨i, by omega⟩
      simp only at this
      rw [this, ofFn_set_update b ⟨i, by omega⟩]
    · have nm : i ∉ members.val.map (·.val) := fun x => inside (mem.mp x)
      simp only [nm, inside, ↓reduceIte]

theorem reduce_model (m : MembersRead members grp) (cols : List Cell) (B : Fin n → StockSales.Basket) (l : ℕ) :
    let r := reduceModelPrefix members cols (List.ofFn B) l (modeledCapacities members cols (List.ofFn B)).sum
      (List.ofFn B).length
    let s := StockSales.reduceAcross (List.finRange n) grp cols B l
    r.1 = List.ofFn s.1 ∧ r.2.1 = s.2 ∧ r.1.length = n := by
  intro r s
  have h := reduce_prefix m cols B l (modeledCapacities members cols (List.ofFn B)).sum n le_rfl
  rw [List.take_of_length_le (by simp), capacities_model m] at h
  simp only [r, s, List.length_ofFn]
  rw [capacities_model m, h]
  exact ⟨rfl, rfl, by simp⟩

/-! ## A return's sales -/

theorem phases_model (m : MembersRead members grp) (R : Fin n → StockSales.Basket) (a b : ℕ) :
    afterBasisReductions members (List.ofFn R) a b = List.ofFn
      (let ordinary := StockSales.reduceAcross (List.finRange n) grp [(.passive, .canada)] R a
      let other := StockSales.reduceAcross (List.finRange n) grp
        [(.passive, .resourced), (.general, .canada), (.general, .resourced)] ordinary.1 ordinary.2
      (StockSales.reduceAcross (List.finRange n) grp [(.passive, .us), (.general, .us)] other.1 (other.2 + b)).1) := by
  simp only [afterBasisReductions]
  obtain ⟨o1, o2, -⟩ := reduce_model m ordinaryColumns R a
  rw [o1, o2]
  obtain ⟨t1, t2, -⟩ := reduce_model m otherColumns
    (StockSales.reduceAcross (List.finRange n) grp ordinaryColumns R a).1
    (StockSales.reduceAcross (List.finRange n) grp ordinaryColumns R a).2
  rw [t1, t2]
  obtain ⟨d1, -, -⟩ := reduce_model m domesticColumns
    (StockSales.reduceAcross (List.finRange n) grp otherColumns
      (StockSales.reduceAcross (List.finRange n) grp ordinaryColumns R a).1
      (StockSales.reduceAcross (List.finRange n) grp ordinaryColumns R a).2).1
    ((StockSales.reduceAcross (List.finRange n) grp otherColumns
      (StockSales.reduceAcross (List.finRange n) grp ordinaryColumns R a).1
      (StockSales.reduceAcross (List.finRange n) grp ordinaryColumns R a).2).2 + b)
  rw [d1]
  rfl

/-- **One return's sales on the household's baskets are the
specification's** (`StockSales.allocate`). -/
theorem allocate_model (m : MembersRead members grp) (read : RowsRead rows sources) (f : taxes.us.Filing)
    (B : Fin n → StockSales.Basket) :
    allocatedSaleBasisModel members f rows (List.ofFn B) =
      List.ofFn (StockSales.allocate (List.finRange n) grp (filing f) sources B) := by
  obtain ⟨cand, tot, forc, gross⟩ := capitalAfterLimit_model m read
  have admitted : (capitalAfterLimit members f rows).gain = fun s =>
      let sum := fun F : StockSales.Sourced → ℕ => (grp.map fun p => F (sources p)).sum
      let candidates := sum (·.foreignLoss) + sum (·.domesticLoss)
      let used := min candidates (sum StockSales.Sourced.gains + US.lossLimit (filing f))
      let foreign := share used (sum (·.foreignLoss)) candidates
      let domestic := used - foreign
      let w := StockSales.capitalWeights (sum (·.gainAt .canada)) (sum (·.gainAt .resourced)) foreign
        (domestic - sum (·.gainAt .us))
      match s with
      | .us => sum (·.gainAt .us) - domestic
      | .canada => w.1
      | .resourced => w.2.1 := by
    funext s
    simp only [capitalAfterLimit, cand, tot, forc, gross]
    cases s <;> rfl
  have remainders :
      let sum := fun F : StockSales.Sourced → ℕ => (grp.map fun p => F (sources p)).sum
      let candidates := sum (·.foreignLoss) + sum (·.domesticLoss)
      let used := min candidates (sum StockSales.Sourced.gains + US.lossLimit (filing f))
      let foreign := share used (sum (·.foreignLoss)) candidates
      let domestic := used - foreign
      let w := StockSales.capitalWeights (sum (·.gainAt .canada)) (sum (·.gainAt .resourced)) foreign
        (domestic - sum (·.gainAt .us))
      (capitalAfterLimit members f rows).foreignRemainder = w.2.2.1 ∧
        (capitalAfterLimit members f rows).domesticRemainder = w.2.2.2 := by
    refine ⟨?_, ?_⟩ <;> simp only [capitalAfterLimit, cand, tot, forc, gross]
  dsimp only at admitted remainders
  unfold allocatedSaleBasisModel StockSales.allocate
  dsimp only
  rw [cand]
  by_cases zero : (grp.map fun p => (sources p).foreignLoss).sum +
      (grp.map fun p => (sources p).domesticLoss).sum = 0
  · simp only [zero, ↓reduceIte]
  · simp only [zero, ↓reduceIte]
    rw [strip_model m read, admitted, remainders.1, remainders.2, restore_model m read, phases_model m]
    rfl

theorem filterMap_person_read : ∀ (l : List Usize), (∀ m ∈ l, m.val < n) →
    (l.filterMap (person n)).map (·.val) = l.map (·.val)
  | [], _ => rfl
  | q :: l, h => by
    have qlt : q.val < n := h q (by simp)
    have rest := filterMap_person_read l fun m mem => h m (by simp [mem])
    simp [person, qlt, rest]

private theorem groups_fold (read : RowsRead rows sources) :
    ∀ (L : List (alloc.vec.Vec Usize × taxes.us.Filing)), (∀ grp ∈ L, ∀ m ∈ grp.1.val, m.val < n) →
      ∀ B : Fin n → StockSales.Basket,
      L.foldl (fun w group => allocatedSaleBasisModel group.1 group.2 rows w) (List.ofFn B) =
        List.ofFn ((L.map (groupAs n)).foldl
          (fun b grp => StockSales.allocate (List.finRange n) grp.1 grp.2 sources b) B)
  | [], _, _ => rfl
  | grp :: L, h, B => by
    have m : MembersRead grp.1 (grp.1.val.filterMap (person n)) :=
      ⟨filterMap_person_read _ (h grp (by simp))⟩
    simp only [List.foldl_cons, List.map_cons]
    rw [allocate_model m read]
    exact groups_fold read L (fun g mem => h g (by simp [mem])) _

/-- **The returns' sales, one return after another, are the specification's.** -/
theorem allocatedGroupPrefix_model (read : RowsRead rows sources)
    (groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing))
    (inRange : ∀ grp ∈ groups.val, ∀ m ∈ grp.1.val, m.val < n) (B : Fin n → StockSales.Basket) (i : ℕ) :
    allocatedGroupPrefix rows groups (List.ofFn B) i = List.ofFn (((groups.val.map (groupAs n)).take i).foldl
      (fun b grp => StockSales.allocate (List.finRange n) grp.1 grp.2 sources b) B) := by
  unfold allocatedGroupPrefix
  rw [groups_fold read _ (fun g mem => inRange g (List.mem_of_mem_take mem)) B, List.map_take]

end Merrillfront.Law.RustTaxes

/-! ## The household's returns, in the specification -/

namespace Merrillfront.Law.Returns

variable {Person Account : Type} [DecidableEq Person] [DecidableEq Account] [FinEnum Person]
  {year : TaxYear} (g : Given Person Account) (us : TaxTreatment year Person Wrapper Status US.Rates)

omit [DecidableEq Account] [FinEnum Person] in
/-- Who is on the return a filer names: themselves, or a spouse who names
them back and comes later on the list. -/
theorem usGroups_mem (filers : List Person) (a p : Person) (grp : List Person × US.Filing)
    (named : (match (us.view (g.facts a)).spouse.filter (· ∈ filers) with
      | none => some ([a], .other)
      | some q =>
        if g.joint year && (us.view (g.facts q)).spouse.filter (· ∈ filers) == some a && q != a then
          if filers.idxOf a < filers.idxOf q then some ([a, q], .joint) else none
        else some ([a], .separate)) = some grp)
    (mem : p ∈ grp.1) :
    p = a ∨ ((us.view (g.facts a)).spouse.filter (· ∈ filers) = some p ∧
      (us.view (g.facts p)).spouse.filter (· ∈ filers) = some a ∧ g.joint year = true ∧ p ≠ a ∧
        filers.idxOf a < filers.idxOf p) := by
  split at named
  · obtain rfl := Option.some.inj named
    simp at mem
    exact Or.inl mem
  · rename_i q partner
    split at named
    · rename_i cond
      split at named
      · rename_i order
        obtain rfl := Option.some.inj named
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact Or.inl rfl
        · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at cond
          exact Or.inr ⟨partner, cond.1.2, cond.1.1, cond.2, order⟩
      · simp at named
    · obtain rfl := Option.some.inj named
      simp at mem
      exact Or.inl mem

omit [DecidableEq Account] [FinEnum Person] in
theorem usGroups_own (filers : List Person) (p q : Person) (grp : List Person × US.Filing)
    (named : (match (us.view (g.facts p)).spouse.filter (· ∈ filers) with
      | none => some ([p], .other)
      | some q =>
        if g.joint year && (us.view (g.facts q)).spouse.filter (· ∈ filers) == some p && q != p then
          if filers.idxOf p < filers.idxOf q then some ([p, q], .joint) else none
        else some ([p], .separate)) = some grp)
    (partner : (us.view (g.facts p)).spouse.filter (· ∈ filers) = some q)
    (back : (us.view (g.facts q)).spouse.filter (· ∈ filers) = some p) (joint : g.joint year = true) (other : q ≠ p) :
    filers.idxOf p < filers.idxOf q := by
  rw [partner] at named
  simp only [joint, back, beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq, other, not_false_eq_true,
    ↓reduceIte] at named
  split at named
  · assumption
  · simp at named

omit [DecidableEq Account] [FinEnum Person] in
/-- **Each US return names at most two people, none twice, and no one is on
two returns.** -/
theorem usGroups_disjoint (filers : List Person) (nodup : filers.Nodup) :
    (∀ grp ∈ usGroups g us filers, grp.1.Nodup ∧ grp.1.length ≤ 2) ∧
      (usGroups g us filers).Pairwise fun a b => ∀ p ∈ a.1, p ∉ b.1 := by
  unfold usGroups
  dsimp only
  constructor
  · intro grp mem
    obtain ⟨a, -, named⟩ := List.mem_filterMap.mp mem
    split at named
    · obtain rfl := Option.some.inj named; simp
    · split at named
      · rename_i cond
        split at named
        · obtain rfl := Option.some.inj named
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at cond
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
            List.length_cons, List.length_nil]
          exact ⟨⟨fun h => cond.2 h.symm, by simp⟩, by omega⟩
        · simp at named
      · obtain rfl := Option.some.inj named; simp
  · refine List.Pairwise.filterMap _ ?_ nodup
    intro a a' different b inA b' inA' p inB inB'
    have namedA : _ = some b := inA
    have namedA' : _ = some b' := inA'
    rcases usGroups_mem g us filers a p b namedA inB with rfl | ⟨pa, ap, joint, pa_ne, order⟩ <;>
      rcases usGroups_mem g us filers a' p b' namedA' inB' with rfl | ⟨pa', ap', joint', pa_ne', order'⟩
    · exact different rfl
    · have := usGroups_own g us filers p a' b namedA ap' pa' joint' (Ne.symm pa_ne')
      omega
    · have := usGroups_own g us filers p a b' namedA' ap pa joint (Ne.symm pa_ne)
      omega
    · rw [ap] at ap'
      exact different (Option.some.inj ap')

end Merrillfront.Law.Returns

/-! ## Allocations never raise a basket -/

namespace Merrillfront.Law.StockSales

theorem share_part_le {a b r : ℕ} (h : a ≤ b + r) : share a b (b + r) ≤ b := by
  unfold share
  rw [Nat.min_eq_left (Nat.le_add_right _ _)]
  rcases Nat.eq_zero_or_pos (b + r) with zero | pos
  · simp [zero]
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right b h)

theorem share_rest_le {a b r : ℕ} (h : a ≤ b + r) : a - share a b (b + r) ≤ r := by
  unfold share
  rw [Nat.min_eq_left (Nat.le_add_right _ _)]
  rcases Nat.eq_zero_or_pos (b + r) with zero | pos
  · rw [zero, Nat.div_zero]
    omega
  · by_cases small : a ≤ r
    · exact (Nat.sub_le _ _).trans small
    · have : a - r ≤ a * b / (b + r) := by
        rw [Nat.le_div_iff_mul_le pos]
        obtain ⟨t, rfl⟩ : ∃ t, a = r + t := ⟨a - r, by omega⟩
        rw [Nat.add_sub_cancel_left, Nat.mul_add, Nat.add_mul]
        have tle : t ≤ b := by omega
        have : t * r ≤ r * b := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left r tle
        omega
      omega

theorem reduceCell_le (st : Basket × ℕ × ℕ) (cell : US.Category × Source) (c : US.Category) (s : Source) :
    (reduceCell st cell).1 c s ≤ st.1 c s := by
  obtain ⟨row, left, total⟩ := st
  simp only [reduceCell, reduceBalance, Basket.put]
  split <;> rename_i h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact Nat.sub_le _ _
  · exact le_rfl

private theorem reduceCells_le (c : US.Category) (s : Source) :
    ∀ (columns : List (US.Category × Source)) (st : Basket × ℕ × ℕ),
      (columns.foldl reduceCell st).1 c s ≤ st.1 c s
  | [], _ => le_rfl
  | cell :: rest, st => (reduceCells_le c s rest _).trans (reduceCell_le st cell c s)

theorem reduceRow_le (columns : List (US.Category × Source)) (row : Basket) (left total : ℕ)
    (c : US.Category) (s : Source) : (reduceRow columns row left total).1 c s ≤ row c s :=
  reduceCells_le c s columns (row, left, total)

section Group

variable {Person : Type} [DecidableEq Person]

private theorem reduceAcross_fold_le (members : List Person) (columns : List (US.Category × Source)) :
    ∀ (order : List Person) (st : (Person → Basket) × ℕ × ℕ) (p : Person) (c : US.Category) (s : Source),
      (order.foldl (fun (st : (Person → Basket) × ℕ × ℕ) p =>
        if p ∈ members then
          let row := reduceRow columns (st.1 p) st.2.1 st.2.2
          (Function.update st.1 p row.1, row.2.1, row.2.2)
        else st) st).1 p c s ≤ st.1 p c s ∧
      (p ∉ members → (order.foldl (fun (st : (Person → Basket) × ℕ × ℕ) p =>
        if p ∈ members then
          let row := reduceRow columns (st.1 p) st.2.1 st.2.2
          (Function.update st.1 p row.1, row.2.1, row.2.2)
        else st) st).1 p = st.1 p)
  | [], _, _, _, _ => ⟨le_rfl, fun _ => rfl⟩
  | q :: rest, st, p, c, s => by
    simp only [List.foldl_cons]
    by_cases mem : q ∈ members
    · simp only [mem, ↓reduceIte]
      obtain ⟨le, same⟩ := reduceAcross_fold_le members columns rest _ p c s
      refine ⟨le.trans ?_, fun out => (same out).trans ?_⟩
      · by_cases pq : p = q
        · subst pq
          simp only [Function.update_self]
          exact reduceRow_le _ _ _ _ _ _
        · simp [Function.update_of_ne pq]
      · have pq : p ≠ q := fun h => out (h ▸ mem)
        simp [Function.update_of_ne pq]
    · simp only [mem, ↓reduceIte]
      exact reduceAcross_fold_le members columns rest st p c s

theorem reduceAcross_le (order members : List Person) (columns : List (US.Category × Source))
    (basis : Person → Basket) (left : ℕ) (p : Person) (c : US.Category) (s : Source) :
    (reduceAcross order members columns basis left).1 p c s ≤ basis p c s :=
  (reduceAcross_fold_le members columns order _ p c s).1

theorem reduceAcross_other (order members : List Person) (columns : List (US.Category × Source))
    (basis : Person → Basket) (left : ℕ) (p : Person) (out : p ∉ members) :
    (reduceAcross order members columns basis left).1 p = basis p :=
  (reduceAcross_fold_le members columns order _ p .passive .us).2 out

theorem restore_le (rows : Person → Sourced) :
    ∀ (ms : List Person) (b : Person → Basket) (left : Source → ℕ), ms.Nodup →
      (∀ s, left s ≤ (ms.map fun q => (rows q).gainAt s).sum) →
      ∀ p c s, restore rows ms b left p c s ≤ b p c s + if c = .passive ∧ p ∈ ms then (rows p).gainAt s else 0
  | [], b, left, _, _, p, c, s => by simp [restore]
  | q :: rest, b, left, nodup, enough, p, c, s => by
    obtain ⟨notIn, restNodup⟩ := List.nodup_cons.mp nodup
    let R := fun s => (rest.map fun q => (rows q).gainAt s).sum
    have fits : ∀ s, left s ≤ (rows q).gainAt s + R s := fun s => by
      simpa [R] using enough s
    simp only [restore]
    have rest' := restore_le rows rest
      (Function.update b q fun c s => b q c s +
        if c = .passive then share (left s) ((rows q).gainAt s) ((rows q).gainAt s + R s) else 0)
      (fun s => left s - share (left s) ((rows q).gainAt s) ((rows q).gainAt s + R s)) restNodup
      (fun s => share_rest_le (fits s)) p c s
    refine rest'.trans ?_
    by_cases pq : p = q
    · subst pq
      simp only [Function.update_self, notIn, and_false, ↓reduceIte, Nat.add_zero, List.mem_cons, true_or,
        and_true]
      split
      · exact Nat.add_le_add_left (share_part_le (fits s)) _
      · exact le_rfl
    · simp only [Function.update_of_ne pq, List.mem_cons, pq, false_or]
      exact le_rfl

theorem restore_other (rows : Person → Sourced) :
    ∀ (ms : List Person) (b : Person → Basket) (left : Source → ℕ) (p : Person), p ∉ ms →
      restore rows ms b left p = b p
  | [], _, _, _, _ => rfl
  | q :: rest, b, left, p, out => by
    simp only [List.mem_cons, not_or] at out
    simp only [restore]
    rw [restore_other rows rest _ _ p out.2, Function.update_of_ne out.1]

theorem split_le (first second cut : ℕ) : (split first second cut).1 ≤ first ∧ (split first second cut).2 ≤ second := by
  simp only [split]
  have fits : first + second - cut ≤ first + second := Nat.sub_le _ _
  exact ⟨share_part_le fits, share_rest_le fits⟩

/-- **A return's sales never raise a basket**, when each member's passive
basket holds the gains their sales source there. -/
theorem allocate_le (order members : List Person) (filing : US.Filing) (rows : Person → Sourced)
    (basis : Person → Basket) (nodup : members.Nodup)
    (covers : ∀ p ∈ members, ∀ s, (rows p).gainAt s ≤ basis p .passive s) (p : Person) (c : US.Category)
    (s : Source) : allocate order members filing rows basis p c s ≤ basis p c s := by
  unfold allocate
  dsimp only
  split
  · exact le_rfl
  · refine (reduceAcross_le _ _ _ _ _ _ _ _).trans ((reduceAcross_le _ _ _ _ _ _ _ _).trans
      ((reduceAcross_le _ _ _ _ _ _ _ _).trans ?_))
    refine (restore_le rows members _ _ nodup ?_ p c s).trans ?_
    · intro s
      cases s
      · exact Nat.sub_le _ _
      · exact (split_le _ _ _).1.trans (Nat.sub_le _ _)
      · exact (split_le _ _ _).2
    · by_cases cell : c = .passive ∧ p ∈ members
      · obtain ⟨rfl, mem⟩ := cell
        simp only [mem, and_self, ↓reduceIte]
        have := covers p mem s
        omega
      · simp only [cell, ↓reduceIte, Nat.add_zero]
        exact le_rfl

theorem allocate_other (order members : List Person) (filing : US.Filing) (rows : Person → Sourced)
    (basis : Person → Basket) (p : Person) (out : p ∉ members) :
    allocate order members filing rows basis p = basis p := by
  unfold allocate
  dsimp only
  split
  · rfl
  · rw [reduceAcross_other _ _ _ _ _ p out, reduceAcross_other _ _ _ _ _ p out,
      reduceAcross_other _ _ _ _ _ p out, restore_other rows members _ _ p out]
    funext c s
    simp [out]

end Group

end Merrillfront.Law.StockSales


namespace Merrillfront.Law.RustTaxes

variable {n : ℕ} {rows : alloc.vec.Vec taxes.returns.sales.Sources} {sources : Fin n → StockSales.Sourced}
  {members : alloc.vec.Vec Usize} {grp : List (Fin n)}

private theorem ofFn_total_le (B : Fin n → ℕ) (K : ℕ) (le : ∀ p, B p ≤ K) : total (List.ofFn B) id ≤ n * K := by
  have := List.sum_le_length_nsmul (List.ofFn B) K (by
    intro a mem
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp mem
    exact le p)
  simpa [total] using this

/-- **A return's allocation can run** on baskets whose cells are at most
`K`, holding each member's gains in their passive cells, for members with at
most `G` of gains and `L` of losses. -/
theorem group_ready (read : RowsRead rows sources) (m : MembersRead members grp) (f : taxes.us.Filing)
    (nodup : members.val.Nodup) (two : grp.length ≤ 2)
    (current : alloc.vec.Vec Weights) (B : Fin n → StockSales.Basket) (cur : current.val.map baskets = List.ofFn B)
    (included : ∀ p ∈ grp, ∀ s, (sources p).gainAt s ≤ B p .passive s)
    (K G L : ℕ) (cellLe : ∀ p c s, B p c s ≤ K) (gainsLe : ∀ p, (sources p).gains ≤ G)
    (lossLe : ∀ p, (sources p).foreignLoss + (sources p).domesticLoss ≤ L)
    (limitLe : US.lossLimit (filing f) ≤ 2 ^ 50) (lossFit : 2 * L ≤ big) (gainFit : 2 * G + 2 ^ 50 ≤ big)
    (restoreFit : n * K + 2 * G ≤ U128.max) (capacityFit : 2 * (3 * K) ≤ big) :
    SaleAllocationReady members f rows current := by
  have curLength : current.length = n := by simpa using congrArg List.length cur
  have rowsLength := read.length
  have twoSum : ∀ F : StockSales.Sourced → ℕ, ∀ M, (∀ p, F (sources p) ≤ M) → (grp.map fun p => F (sources p)).sum ≤ 2 * M := by
    intro F M le
    have := List.sum_le_length_nsmul (grp.map fun p => F (sources p)) M (by
      intro a mem
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp mem
      exact le p)
    simp only [List.length_map, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ two)
  obtain ⟨cand, tot, -, gross⟩ := capitalAfterLimit_model m read
  have totalLe : totalCapital members rows ≤ 2 * G := by rw [tot]; exact twoSum _ G gainsLe
  have stripped := strip_model m read B
  rw [← cur] at stripped
  refine ⟨nodup, fun p mem => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := m.inRange p mem
    exact ⟨by omega, by omega⟩
  · intro p mem b r atB atR s
    have lt := m.inRange p mem
    let P : Fin n := ⟨p.val, lt⟩
    have inGrp : P ∈ grp := (m.mem P).mp (List.mem_map_of_mem mem)
    have bRead : baskets b = B P := by
      have := congrArg (fun l => l[p.val]?) cur
      simp only [List.getElem?_map, atB, Option.map_some, List.getElem?_ofFn, lt] at this
      simpa using this
    obtain ⟨r', atR', e⟩ := read.get p.val lt
    rw [atR] at atR'
    obtain rfl := Option.some.inj atR'
    rw [capitalGainAt_sourced, e, bRead]
    exact included P inGrp s
  · rw [cand]
    have := twoSum (fun r => r.foreignLoss + r.domesticLoss) L lossLe
    simp only [List.sum_map_add] at this
    omega
  · omega
  · intro s
    rw [basisWithoutCapital_model, stripped]
    have strippedLe : ∀ p : Fin n, (fun p c s => if c = .passive ∧ p ∈ grp then B p c s - (sources p).gainAt s
        else B p c s) p .passive s ≤ K := by
      intro p
      simp only
      split
      · exact (Nat.sub_le _ _).trans (cellLe p _ _)
      · exact cellLe p _ _
    have sumLe := ofFn_total_le (fun p => (fun p c s => if c = .passive ∧ p ∈ grp then B p c s - (sources p).gainAt s
        else B p c s) p .passive s) K strippedLe
    have gainLe := (limited_gain_le members f rows s).trans (grossCapital_le members rows s)
    simp only [total, List.map_ofFn, Function.comp_def, id] at sumLe ⊢
    omega
  · intro cols mem
    have grpNodup : grp.Nodup := by
      have : (members.val.map (·.val)).Nodup := nodup.map (fun _ _ h => UScalar.eq_of_val_eq h)
      rw [← m.same] at this
      exact this.of_map _
    unfold basisWithAdmitted
    rw [basisWithoutCapital_model, stripped, restore_model m read, capacities_model m]
    let R := StockSales.restore sources grp (fun p c s => if c = .passive ∧ p ∈ grp then B p c s - (sources p).gainAt s
        else B p c s) (capitalAfterLimit members f rows).gain
    have cells : ∀ p c s, R p c s ≤ K := by
      intro p c s
      refine (StockSales.restore_le sources grp _ _ grpNodup (fun s => ?_) p c s).trans ?_
      · rw [← gross s]; exact limited_gain_le members f rows s
      · by_cases cell : c = .passive ∧ p ∈ grp
        · obtain ⟨rfl, inGrp⟩ := cell
          have := included p inGrp s
          simp only [inGrp, and_self, ↓reduceIte]
          have := cellLe p .passive s
          omega
        · simp only [cell, ↓reduceIte, Nat.add_zero]
          exact cellLe p c s
    have capacity : ∀ p, StockSales.capacity cols (R p) ≤ 3 * K := by
      intro p
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;>
        simp only [StockSales.capacity, ordinaryColumns, otherColumns, domesticColumns, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil] <;>
        have := cells p <;> grind
    have count : ((List.finRange n).filter (· ∈ grp)).length ≤ 2 :=
      ((List.nodup_finRange n).filter _ |>.length_le_of_subset (fun p mem => by simpa using (List.mem_filter.mp mem).2)).trans two
    have := List.sum_le_length_nsmul (((List.finRange n).filter (· ∈ grp)).map fun p => StockSales.capacity cols (R p))
      (3 * K) (by
        intro a mem
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp mem
        exact capacity p)
    simp only [List.length_map, smul_eq_mul] at this
    exact this.trans ((Nat.mul_le_mul_right _ count).trans capacityFit)

/-- **The returns' allocations, one after another, never raise a basket and
leave anyone on none of them alone**, when no one is on two returns and each
member's passive baskets hold the gains their sales source there. -/
theorem allocations_le (sources : Fin n → StockSales.Sourced) :
    ∀ (groups : List (List (Fin n) × US.Filing)) (B : Fin n → StockSales.Basket),
      (∀ grp ∈ groups, grp.1.Nodup) → groups.Pairwise (fun a b => ∀ p ∈ a.1, p ∉ b.1) →
      (∀ grp ∈ groups, ∀ p ∈ grp.1, ∀ s, (sources p).gainAt s ≤ B p .passive s) →
      let after := groups.foldl (fun b grp => StockSales.allocate (List.finRange n) grp.1 grp.2 sources b) B
      (∀ p c s, after p c s ≤ B p c s) ∧ ∀ p, (∀ grp ∈ groups, p ∉ grp.1) → after p = B p
  | [], _, _, _, _ => ⟨fun _ _ _ => le_rfl, fun _ _ => rfl⟩
  | grp :: rest, B, nodup, pairwise, covers => by
    simp only [List.foldl_cons]
    obtain ⟨apart, restPairwise⟩ := List.pairwise_cons.mp pairwise
    let B' := StockSales.allocate (List.finRange n) grp.1 grp.2 sources B
    have kept : ∀ p, p ∉ grp.1 → B' p = B p := fun p out => StockSales.allocate_other _ _ _ _ _ p out
    have restCovers : ∀ g ∈ rest, ∀ p ∈ g.1, ∀ s, (sources p).gainAt s ≤ B' p .passive s := by
      intro g mem p inG s
      have out : p ∉ grp.1 := fun inGrp => apart g mem p inGrp inG
      rw [kept p out]
      exact covers g (List.mem_cons_of_mem _ mem) p inG s
    obtain ⟨le, same⟩ := allocations_le sources rest B' (fun g mem => nodup g (List.mem_cons_of_mem _ mem))
      restPairwise restCovers
    refine ⟨fun p c s => (le p c s).trans ?_, fun p out => ?_⟩
    · exact StockSales.allocate_le _ _ _ _ _ (nodup grp (List.mem_cons_self ..))
        (fun p mem s => covers grp (List.mem_cons_self ..) p mem s) p c s
    · rw [same p (fun g mem => out g (List.mem_cons_of_mem _ mem))]
      exact kept p (out grp (List.mem_cons_self ..))

end Merrillfront.Law.RustTaxes
