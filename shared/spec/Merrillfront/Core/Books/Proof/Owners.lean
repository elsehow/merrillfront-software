module

public import Merrillfront.Core.Ownership.Spec
public import Merrillfront.Core.Extracted.Books

/-!
# The Rust books divide among owners as the specification does

The loops of `rust/src/lib.rs` that work on a list of owners, each a person
and an amount (`books.Part`), compute the specification's functions on its
`Ownership`s: all the weights (`total`), what a member is listed with
(`amountOf`), an amount divided among the owners (`divide`), what is left once
some is taken out (`less`), and a dead owner's shares passing to successors
(`passShares`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.RustBooks

/-- A Rust part as a person and an amount. -/
def part (p : books.Part) : ℕ × ℕ := (p.person.val, p.shares.val)

/-- A Rust list of parts as the specification's list of people and amounts. -/
def parts (v : alloc.vec.Vec books.Part) : List (ℕ × ℕ) := v.val.map part

@[simp] theorem length_parts (v : alloc.vec.Vec books.Part) : (parts v).length = v.length := by
  simp [parts]

theorem parts_getElem (v : alloc.vec.Vec books.Part) (i : ℕ) (lt : i < v.length) :
    (parts v)[i]'(by simpa using lt) = part (v.val[i]'(by simpa using lt)) := by
  simp [parts]

theorem parts_push (v : alloc.vec.Vec books.Part) (p : books.Part) (w : alloc.vec.Vec books.Part)
    (pushed : w.val = v.val ++ [p]) : parts w = parts v ++ [part p] := by
  simp [parts, pushed]

/-- The amounts of a list. -/
def amounts (l : List (ℕ × ℕ)) : ℕ := (l.map (·.2)).sum

theorem amounts_take_succ (l : List (ℕ × ℕ)) (i : ℕ) (lt : i < l.length) :
    amounts (l.take (i + 1)) = amounts (l.take i) + l[i].2 := by
  rw [amounts, amounts, List.take_succ_eq_append_getElem lt]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero]

theorem amounts_take_le (l : List (ℕ × ℕ)) (i : ℕ) : amounts (l.take i) ≤ amounts l := by
  rw [amounts, amounts, List.map_take]
  exact (List.take_sublist i _).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem amounts_take_length (l : List (ℕ × ℕ)) : amounts (l.take l.length) = amounts l := by
  rw [List.take_length]

/-! ## Adding up -/

theorem total_spec (v : alloc.vec.Vec books.Part) (fits : amounts (parts v) ≤ U64.max) :
    books.total v ⦃ s => s.val = amounts (parts v) ⦄ := by
  unfold books.total books.total_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => v.length - i.val)
    (inv := fun (sum, i) => i.val ≤ v.length ∧ sum.val = amounts ((parts v).take i.val))
  · rintro ⟨sum, i⟩ ⟨le, eq⟩
    simp only
    unfold books.total_loop.body
    dsimp only
    split
    · have lt : i.val < v.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨p, p_eq⟩
      have more := amounts_take_succ (parts v) i.val (by simpa using lt)
      rw [parts_getElem v i.val lt, ← p_eq] at more
      have := amounts_take_le (parts v) (i.val + 1)
      have : sum.val + p.shares.val ≤ U64.max := by simp only [part] at more; omega
      step as ⟨sum1, sum1_eq⟩
      step as ⟨i1, i1_eq⟩
      simp only [part] at more
      refine ⟨by omega, by rw [i1_eq, more, sum1_eq, eq], by omega⟩
    · have : i.val = v.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [eq, this, ← length_parts, amounts_take_length]
  · simp [amounts]

/-- What `l` lists against `member`, from its `i`th entry on, is what all of
it does when none before matches. -/
theorem amountOf_take_succ (member : ℕ) (l : List (ℕ × ℕ)) (i : ℕ) (lt : i < l.length) :
    Ownership.amountOf member (l.take (i + 1))
      = Ownership.amountOf member (l.take i) + if l[i].1 = member then l[i].2 else 0 := by
  rw [List.take_succ_eq_append_getElem lt]
  simp only [Ownership.amountOf, List.filter_append, List.map_append, List.sum_append, List.filter_cons,
    List.filter_nil]
  split <;> simp_all

theorem amountOf_le_amounts (member : ℕ) (l : List (ℕ × ℕ)) : Ownership.amountOf member l ≤ amounts l :=
  Ownership.amountOf_le_sum member l

theorem amount_of_spec (person : Usize) (v : alloc.vec.Vec books.Part) (fits : amounts (parts v) ≤ U64.max) :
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
      rw [parts_getElem v i.val lt, ← p_eq] at more
      have := amountOf_le_amounts person.val ((parts v).take (i.val + 1))
      have := amounts_take_le (parts v) (i.val + 1)
      simp only [part] at more
      by_cases same : p.person = person
      · have same' : p.person.val = person.val := by rw [same]
        simp only [same, ↓reduceIte]
        have : sum.val + p.shares.val ≤ U64.max := by simp only [same', ite_true] at more; omega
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

/-! ## Dividing an amount among owners -/

/-- `amount` divided among `owners` by their amounts, each with their person:
`Ownership.divide` on a bare list. -/
def divideList (owners : List (ℕ × ℕ)) (amount : ℕ) : List (ℕ × ℕ) :=
  (owners.map (·.1)).zip (Shares.divide amount (amounts owners) 0 (owners.map (·.2)))

theorem divide_eq (o : Ownership ℕ) (amount : ℕ) : o.divide amount = divideList o.owners amount := rfl

/-- The parts of the owners from the `i`th on, the amounts before them adding
up to `before`. -/
def divideFrom (owners : List (ℕ × ℕ)) (amount total before i : ℕ) : List (ℕ × ℕ) :=
  ((owners.map (·.1)).drop i).zip (Shares.divide amount total before ((owners.map (·.2)).drop i))

theorem divideFrom_succ (owners : List (ℕ × ℕ)) (amount total before i : ℕ) (lt : i < owners.length) :
    divideFrom owners amount total before i
      = (owners[i].1, amount * (before + owners[i].2) / total - amount * before / total)
        :: divideFrom owners amount total (before + owners[i].2) (i + 1) := by
  unfold divideFrom
  have names : (owners.map (·.1)).drop i = owners[i].1 :: (owners.map (·.1)).drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by simpa using lt)]; simp
  have weights : (owners.map (·.2)).drop i = owners[i].2 :: (owners.map (·.2)).drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by simpa using lt)]; simp
  rw [names, weights]
  simp [Shares.divide]

theorem divideFrom_length (owners : List (ℕ × ℕ)) (amount total before : ℕ) :
    divideFrom owners amount total before owners.length = [] := by
  simp [divideFrom]

theorem portion_spec (amount upto total : U64) (pos : 0 < total.val) (le : upto.val ≤ total.val) :
    books.portion amount upto total ⦃ r => r.val = amount.val * upto.val / total.val ⦄ := by
  unfold books.portion
  have nonzero : total ≠ 0#u64 := by scalar_tac
  simp only [bne_iff_ne]
  rw [ite_eq_left nonzero]
  split
  · subst upto
    simp [Nat.mul_div_cancel _ pos]
  split
  · subst upto
    simp
  step with UScalar.cast_inBounds_spec .U128 amount (by scalar_tac) as ⟨a, a_eq⟩
  step with UScalar.cast_inBounds_spec .U128 upto (by scalar_tac) as ⟨u, u_eq⟩
  have : a.val * u.val ≤ U128.max := by
    rw [a_eq, u_eq]
    have : amount.val * upto.val ≤ U64.max * U64.max := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
    exact this.trans (by simp [U64.max_eq, U128.max_eq])
  step as ⟨product, product_eq⟩
  step with UScalar.cast_inBounds_spec .U128 total (by scalar_tac) as ⟨t, t_eq⟩
  have : t.val ≠ 0 := by omega
  step as ⟨quotient, quotient_eq⟩
  have small : quotient.val ≤ amount.val := by
    rw [quotient_eq, product_eq, a_eq, u_eq, t_eq]
    exact Nat.div_le_of_le_mul (Nat.mul_comm total.val amount.val ▸ Nat.mul_le_mul_left _ le)
  have : amount.val ≤ U64.max := by scalar_tac
  rw [U64.max_eq] at this
  simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
  rw [Nat.mod_eq_of_lt (show quotient.val < 2 ^ 64 by norm_num; omega)]
  rw [quotient_eq, product_eq, a_eq, u_eq, t_eq]

theorem divide_spec (v : alloc.vec.Vec books.Part) (amount : U64) (pos : 0 < amounts (parts v))
    (fits : amounts (parts v) ≤ U64.max) :
    books.divide v amount ⦃ w => parts w = divideList (parts v) amount.val ⦄ := by
  unfold books.divide alloc.vec.Vec.with_capacity
  step with total_spec v fits as ⟨all, all_eq⟩
  unfold books.divide_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => v.length - i.val)
    (inv := fun (acc, before, i) => i.val ≤ v.length ∧ acc.length = i.val ∧
      before.val = amounts ((parts v).take i.val) ∧
      parts acc ++ divideFrom (parts v) amount.val (amounts (parts v)) before.val i.val
        = divideList (parts v) amount.val)
  · rintro ⟨acc, before, i⟩ ⟨le, length, before_eq, eq⟩
    simp only
    unfold books.divide_loop.body
    dsimp only
    split
    · have lt : i.val < v.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨p, p_eq⟩
      have next := amounts_take_succ (parts v) i.val (by simpa using lt)
      have succ := divideFrom_succ (parts v) amount.val (amounts (parts v)) before.val i.val (by simpa using lt)
      rw [parts_getElem v i.val lt, ← p_eq] at next succ
      have := amounts_take_le (parts v) (i.val + 1)
      simp only [part] at next succ
      have end_le : before.val + p.shares.val ≤ amounts (parts v) := by omega
      step as ⟨e, e_eq⟩
      step with portion_spec amount e all (by omega) (by omega) as ⟨upper, upper_eq⟩
      step with portion_spec amount before all (by omega) (by omega) as ⟨lower, lower_eq⟩
      have : lower.val ≤ upper.val := by
        rw [upper_eq, lower_eq, e_eq]
        exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
      step as ⟨part, part_eq⟩
      have room : acc.val.length < Usize.max := by
        have := v.property
        simp only [alloc.vec.Vec.length] at *
        omega
      step with alloc.vec.Vec.push_spec _ _ room as ⟨acc1, acc1_eq⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, by simp [alloc.vec.Vec.length, acc1_eq, length, i1_eq], by rw [i1_eq, e_eq, next, before_eq],
        ?_, by simp only [alloc.vec.Vec.length] at lt ⊢; omega⟩
      rw [parts_push acc _ acc1 acc1_eq, ← eq, succ, i1_eq, e_eq]
      simp [RustBooks.part, part_eq, upper_eq, lower_eq, e_eq, all_eq]
    · have : i.val = v.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [← eq, this, ← length_parts, divideFrom_length, List.append_nil]
  · refine ⟨by simp, by simp, by simp [amounts], ?_⟩
    simp [parts, divideFrom, divideList]

/-- The parts of an amount add up to it, one per owner, each with its owner. -/
theorem divideList_fst (owners : List (ℕ × ℕ)) (amount : ℕ) :
    (divideList owners amount).map (·.1) = owners.map (·.1) :=
  List.map_fst_zip (by simp [Shares.length_divide])

theorem divideList_snd (owners : List (ℕ × ℕ)) (amount : ℕ) :
    (divideList owners amount).map (·.2) = Shares.divide amount (amounts owners) 0 (owners.map (·.2)) :=
  List.map_snd_zip (by simp [Shares.length_divide])

theorem amounts_divideList (owners : List (ℕ × ℕ)) (amount : ℕ) (pos : 0 < amounts owners) :
    amounts (divideList owners amount) = amount := by
  rw [amounts, divideList_snd, Shares.sum_divide]
  simp only [Nat.zero_add, Nat.mul_zero, Nat.zero_div, Nat.sub_zero]
  exact Nat.mul_div_cancel _ pos

@[simp] theorem length_divideList (owners : List (ℕ × ℕ)) (amount : ℕ) :
    (divideList owners amount).length = owners.length := by
  simpa using congrArg List.length (divideList_fst owners amount)

/-! ## What is left once some is taken out -/

/-- What is left of `owners` once `amount` is taken out, each giving their
part: `Ownership.less` on a bare list, when some is left. -/
def lessList (owners : List (ℕ × ℕ)) (amount : ℕ) : List (ℕ × ℕ) :=
  Ownership.takeEach owners (Shares.divide amount (amounts owners) 0 (owners.map (·.2)))

theorem less_eq (o : Ownership ℕ) (amount : ℕ) :
    (o.less amount).map (·.owners) = if amount < amounts o.owners then some (lessList o.owners amount) else none := by
  have total : o.total = amounts o.owners := rfl
  unfold Ownership.less
  by_cases lt : amount < o.total
  · have lt' : amount < amounts o.owners := total ▸ lt
    simp only [lt, lt', ↓reduceDIte, ↓reduceIte]
    simp [lessList, Ownership.shares, Shares.parts, amounts]
  · have lt' : ¬ amount < amounts o.owners := total ▸ lt
    simp only [lt, lt', ↓reduceDIte, ↓reduceIte]
    rfl

theorem lessList_take_succ (owners : List (ℕ × ℕ)) (amount i : ℕ) (lt : i < owners.length) :
    (lessList owners amount).take (i + 1)
      = (lessList owners amount).take i
        ++ [(owners[i].1, owners[i].2 - ((divideList owners amount)[i]'(by simpa using lt)).2)] := by
  have len : (lessList owners amount).length = owners.length := by
    simp [lessList, Ownership.takeEach, Shares.length_divide]
  rw [List.take_succ_eq_append_getElem (by omega)]
  simp [lessList, Ownership.takeEach, divideList]

/-- No owner's part of an amount no more than all the weights is more than
their weight. -/
theorem divideList_le (owners : List (ℕ × ℕ)) (amount : ℕ) (le : amount ≤ amounts owners)
    (pos : 0 < amounts owners) (i : ℕ) (lt : i < owners.length) :
    ((divideList owners amount)[i]'(by simpa using lt)).2 ≤ (owners[i]'lt).2 := by
  have each := Shares.divide_le amount (amounts owners) le pos 0 (owners.map (·.2))
  have := each.get (by simpa using lt) (by simpa [Shares.length_divide] using lt)
  simpa [divideList] using this

theorem less_spec (v : alloc.vec.Vec books.Part) (amount : U64) (pos : 0 < amounts (parts v))
    (fits : amounts (parts v) ≤ U64.max) :
    books.less v amount ⦃ r => r.map parts
      = if amount.val < amounts (parts v) then some (lessList (parts v) amount.val) else none ⦄ := by
  unfold books.less alloc.vec.Vec.with_capacity
  step with total_spec v fits as ⟨all, all_eq⟩
  split
  · have some_left : amount.val < amounts (parts v) := by scalar_tac
    step with divide_spec v amount pos fits as ⟨dv, dv_eq⟩
    have dv_length : dv.length = v.length := by
      rw [← length_parts, ← length_parts, dv_eq, length_divideList]
    have loop : books.less_loop v dv (alloc.vec.Vec.new books.Part) 0#usize
        ⦃ left => parts left = lessList (parts v) amount.val ⦄ := by
      unfold books.less_loop
      apply loop.spec_decr_nat (measure := fun (_, i) => v.length - i.val)
        (inv := fun (left, i) => i.val ≤ v.length ∧ left.length = i.val ∧
          parts left = (lessList (parts v) amount.val).take i.val)
      · rintro ⟨left, i⟩ ⟨le, length, eq⟩
        simp only
        unfold books.less_loop.body
        dsimp only
        split
        · have lt : i.val < v.length := by scalar_tac
          step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨p, p_eq⟩
          step with alloc.vec.Vec.index_usize_spec _ _ (dv_length ▸ lt) as ⟨q, q_eq⟩
          have le_part := divideList_le (parts v) amount.val some_left.le pos i.val (by simpa using lt)
          have q_part : part q = (divideList (parts v) amount.val)[i.val]'(by simpa using lt) := by
            simp only [← dv_eq, parts_getElem dv i.val (dv_length ▸ lt), q_eq]
          rw [← q_part, parts_getElem v i.val lt, ← p_eq] at le_part
          simp only [part] at le_part
          step as ⟨d, d_eq⟩
          have room : left.val.length < Usize.max := by
            have h1 : left.val.length = i.val := by simpa [alloc.vec.Vec.length] using length
            have h2 : v.val.length ≤ Usize.max := v.property
            have h3 : i.val < v.val.length := by simpa [alloc.vec.Vec.length] using lt
            omega
          step with alloc.vec.Vec.push_spec _ _ room as ⟨left1, left1_eq⟩
          step as ⟨i1, i1_eq⟩
          refine ⟨by omega, by simp [alloc.vec.Vec.length, left1_eq, length, i1_eq], ?_,
            by simp only [alloc.vec.Vec.length] at lt ⊢; omega⟩
          rw [parts_push left _ left1 left1_eq, eq, i1_eq, lessList_take_succ _ _ _ (by simpa using lt), ← q_part,
            parts_getElem v i.val lt, ← p_eq]
          simp [part, d_eq]
        · have : i.val = v.length := by scalar_tac
          simp only [WP.spec_ok]
          rw [eq, this]
          apply List.take_of_length_le
          simp [lessList, Ownership.takeEach, Shares.length_divide]
      · simp [parts]
    step with loop as ⟨left, left_eq⟩
    simp [left_eq, some_left]
  · have : ¬ amount.val < amounts (parts v) := by scalar_tac
    simp [this]

/-! ## Adding to what a person is listed with -/

theorem addTo_found (member amount : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (i : ℕ) (lt : i < l.length), (∀ x ∈ l.take i, x.1 ≠ member) →
      l[i].1 = member → Ownership.addTo member amount l = l.set i (l[i].1, l[i].2 + amount)
  | [], _, lt, _, _ => absurd lt (by simp)
  | entry :: rest, 0, _, _, here => by simp_all [Ownership.addTo]
  | entry :: rest, i + 1, lt, before, here => by
    have first : entry.1 ≠ member := before entry (by simp)
    simp only [Ownership.addTo, first, ↓reduceIte, List.getElem_cons_succ, List.set_cons_succ]
    congr 1
    exact addTo_found member amount rest i (by simpa using lt)
      (fun x mem => before x (by simp [List.take_succ_cons, mem])) (by simpa using here)

theorem addTo_absent (member amount : ℕ) :
    ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, x.1 ≠ member) → Ownership.addTo member amount l = l ++ [(member, amount)]
  | [], _ => rfl
  | entry :: rest, absent => by
    have first : entry.1 ≠ member := absent entry (by simp)
    simp only [Ownership.addTo, first, ↓reduceIte, List.cons_append]
    congr 1
    exact addTo_absent member amount rest fun x mem => absent x (by simp [mem])

theorem add_to_spec (v : alloc.vec.Vec books.Part) (person : Usize) (amount : U64)
    (fits : amounts (parts v) + amount.val ≤ U64.max)
    (room : person.val ∉ (parts v).map (·.1) → v.length < Usize.max) :
    books.add_to v person amount ⦃ w => parts w = Ownership.addTo person.val amount.val (parts v) ⦄ := by
  unfold books.add_to books.add_to_loop
  apply loop.spec_decr_nat (measure := fun i => v.length - i.val)
    (inv := fun i => i.val ≤ v.length ∧ ∀ x ∈ (parts v).take i.val, x.1 ≠ person.val)
  · rintro i ⟨le, before⟩
    unfold books.add_to_loop.body
    dsimp only
    split
    · have lt : i.val < v.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨p, p_eq⟩
      have at_i := parts_getElem v i.val lt
      rw [← p_eq] at at_i
      by_cases same : p.person = person
      · have same' : p.person.val = person.val := by rw [same]
        simp only [same, ↓reduceIte]
        step with alloc.vec.Vec.index_mut_usize_spec _ _ lt as ⟨p1, back, p1_eq, back_eq⟩
        have hp1 : p1 = p := by rw [p1_eq, p_eq]
        rw [hp1, back_eq]
        have : p.shares.val ≤ amounts (parts v) := by
          have := List.le_sum_of_mem (List.mem_map_of_mem (f := (·.2))
            (List.getElem_mem (l := parts v) (by simpa using lt)))
          rw [at_i] at this
          simpa [amounts, part] using this
        step as ⟨sum, sum_eq⟩
        rw [addTo_found person.val amount.val (parts v) i.val (by simpa using lt) before (by rw [at_i]; exact same')]
        simp [parts, List.map_set, part, sum_eq, p_eq]
      · have other : p.person.val ≠ person.val := fun same' => same ((UScalar.eq_equiv _ _).mpr same')
        simp only [same, ↓reduceIte]
        step as ⟨i1, i1_eq⟩
        have lt' : i.val < (parts v).length := by simpa using lt
        refine ⟨by omega, fun x mem => ?_, by simp only [alloc.vec.Vec.length] at lt ⊢; omega⟩
        rw [i1_eq, List.take_succ_eq_append_getElem lt'] at mem
        simp only [List.mem_append, List.mem_singleton] at mem
        rcases mem with earlier | rfl
        · exact before x earlier
        · rw [at_i]; exact other
    · have all : i.val = v.length := by scalar_tac
      have absent : ∀ x ∈ parts v, x.1 ≠ person.val := by
        intro x mem
        apply before x
        rw [all, ← length_parts, List.take_length]
        exact mem
      have room' : v.val.length < Usize.max := by
        have := room fun found => by
          obtain ⟨x, mem, is⟩ := List.mem_map.mp found
          exact absent x mem is
        simpa using this
      step with alloc.vec.Vec.push_spec _ _ room' as ⟨w, w_eq⟩
      rw [parts_push v _ w w_eq, addTo_absent person.val amount.val (parts v) absent]
      rfl
  · simp

/-! ## A dead owner's shares passing -/

/-- A list of distinct numbers below `bound` that leaves one of them out has
fewer than `bound`. -/
theorem length_lt_of_nodup (l : List ℕ) (bound member : ℕ) (once : l.Nodup) (below : ∀ x ∈ l, x < bound)
    (lt : member < bound) (absent : member ∉ l) : l.length < bound := by
  have sub : l.toFinset ⊆ (Finset.range bound).erase member := by
    intro x mem
    simp only [List.mem_toFinset] at mem
    simp only [Finset.mem_erase, Finset.mem_range]
    exact ⟨fun same => absent (same ▸ mem), below x mem⟩
  have := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup once, Finset.card_erase_of_mem (by simpa using lt), Finset.card_range] at this
  omega

/-- The owners once `died`'s shares pass to `successors`:
`Ownership.passShares` on bare lists. -/
def passList (owners successors : List (ℕ × ℕ)) (died : ℕ) : List (ℕ × ℕ) :=
  Ownership.addAll (divideList successors (Ownership.amountOf died owners)) (owners.filter fun entry => entry.1 ≠ died)

theorem passShares_eq (o successors : Ownership ℕ) (died : ℕ) :
    (o.passShares died successors).owners = passList o.owners successors.owners died := rfl

theorem pass_shares_spec (v : alloc.vec.Vec books.Part) (died : Usize) (s : alloc.vec.Vec books.Part)
    (once : ((parts v).map (·.1)).Nodup) (fits : amounts (parts v) ≤ U64.max)
    (below : ∀ x ∈ parts v, x.1 < Usize.max)
    (pos : 0 < amounts (parts s)) (sfits : amounts (parts s) ≤ U64.max) (sbelow : ∀ x ∈ parts s, x.1 < Usize.max) :
    books.pass_shares v died s ⦃ w => parts w = passList (parts v) (parts s) died.val ⦄ := by
  unfold books.pass_shares
  step with amount_of_spec died v fits as ⟨dying, dying_eq⟩
  step with divide_spec s dying pos sfits as ⟨ps, ps_eq⟩
  -- Every owner but the dead one, in order.
  have kept_spec : books.pass_shares_loop0 v died (alloc.vec.Vec.new books.Part) 0#usize
      ⦃ kept => parts kept = (parts v).filter fun entry => entry.1 ≠ died.val ⦄ := by
    unfold books.pass_shares_loop0
    apply loop.spec_decr_nat (measure := fun (_, i) => v.length - i.val)
      (inv := fun (kept, i) => i.val ≤ v.length ∧ kept.length ≤ i.val ∧
        parts kept = ((parts v).take i.val).filter fun entry => entry.1 ≠ died.val)
    · rintro ⟨kept, i⟩ ⟨le, length, eq⟩
      simp only
      unfold books.pass_shares_loop0.body
      dsimp only
      split
      · have lt : i.val < v.length := by scalar_tac
        step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨p, p_eq⟩
        have at_i := parts_getElem v i.val lt
        rw [← p_eq] at at_i
        have lt' : i.val < (parts v).length := by simpa using lt
        have taken : (parts v).take (i.val + 1) = (parts v).take i.val ++ [part p] := by
          rw [List.take_succ_eq_append_getElem lt', at_i]
        by_cases same : p.person = died
        · have same' : p.person.val = died.val := by rw [same]
          simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          step as ⟨i1, i1_eq⟩
          refine ⟨by omega, by omega, ?_, by simp only [alloc.vec.Vec.length] at lt ⊢; omega⟩
          rw [i1_eq, taken, List.filter_append, eq]
          simp [part, same']
        · have other : p.person.val ≠ died.val := fun same' => same ((UScalar.eq_equiv _ _).mpr same')
          have : (p.person != died) = true := by simpa using same
          simp only [this, ↓reduceIte]
          have room : kept.val.length < Usize.max := by
            have h1 : kept.val.length ≤ i.val := by simpa [alloc.vec.Vec.length] using length
            have h2 : v.val.length ≤ Usize.max := v.property
            have h3 : i.val < v.val.length := by simpa [alloc.vec.Vec.length] using lt
            omega
          step with alloc.vec.Vec.push_spec _ _ room as ⟨kept1, kept1_eq⟩
          step as ⟨i1, i1_eq⟩
          refine ⟨by omega, by simp [alloc.vec.Vec.length, kept1_eq] at length ⊢; omega, ?_,
            by simp only [alloc.vec.Vec.length] at lt ⊢; omega⟩
          rw [parts_push kept _ kept1 kept1_eq, i1_eq, taken, List.filter_append, eq]
          simp [part, other]
      · have all : i.val = v.length := by scalar_tac
        simp only [WP.spec_ok]
        rw [eq, all, ← length_parts, List.take_length]
    · simp [parts]
  step with kept_spec as ⟨kept, kept_eq⟩
  -- The successors' parts, each added in turn.
  have kept_once : ((parts kept).map (·.1)).Nodup := by
    rw [kept_eq]
    exact Ownership.nodup_filter _ _ once
  have kept_below : ∀ x ∈ parts kept, x.1 < Usize.max := by
    rw [kept_eq]
    exact fun x mem => below x (List.mem_of_mem_filter mem)
  have whole : amounts (parts kept) + amounts (parts ps) = amounts (parts v) := by
    rw [kept_eq, ps_eq, amounts_divideList _ _ pos, dying_eq]
    exact Ownership.sum_filter_ne died.val (parts v)
  have ps_below : ∀ x ∈ parts ps, x.1 < Usize.max := by
    intro x mem
    have : x.1 ∈ (parts ps).map (·.1) := List.mem_map_of_mem mem
    rw [ps_eq, divideList_fst] at this
    obtain ⟨y, mem', is⟩ := List.mem_map.mp this
    exact is ▸ sbelow y mem'
  unfold books.pass_shares_loop1
  apply loop.spec_decr_nat (measure := fun (_, k) => ps.length - k.val)
    (inv := fun (acc, k) => k.val ≤ ps.length ∧
      parts acc = Ownership.addAll ((parts ps).take k.val) (parts kept))
  · rintro ⟨acc, k⟩ ⟨le, eq⟩
    simp only
    unfold books.pass_shares_loop1.body
    dsimp only
    split
    · have lt : k.val < ps.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨p, p_eq⟩
      have at_k := parts_getElem ps k.val lt
      rw [← p_eq] at at_k
      have lt' : k.val < (parts ps).length := by simpa using lt
      have taken : (parts ps).take (k.val + 1) = (parts ps).take k.val ++ [part p] := by
        rw [List.take_succ_eq_append_getElem lt', at_k]
      have sum_acc : amounts (parts acc) = amounts (parts kept) + amounts ((parts ps).take k.val) := by
        rw [eq, amounts, Ownership.sum_addAll]; rfl
      have more := amounts_take_succ (parts ps) k.val lt'
      rw [at_k] at more
      have := amounts_take_le (parts ps) (k.val + 1)
      have fits' : amounts (parts acc) + p.shares.val ≤ U64.max := by
        simp only [part] at more
        omega
      have acc_once : ((parts acc).map (·.1)).Nodup := by
        rw [eq]; exact Ownership.nodup_addAll _ _ kept_once
      have acc_below : ∀ x ∈ (parts acc).map (·.1), x < Usize.max := by
        intro x mem
        rw [eq] at mem
        rcases Ownership.mem_addAll x _ _ mem with earlier | added
        · obtain ⟨y, mem', rfl⟩ := List.mem_map.mp earlier
          exact kept_below y mem'
        · obtain ⟨y, mem', rfl⟩ := List.mem_map.mp added
          exact ps_below y (List.mem_of_mem_take mem')
      have p_below : p.person.val < Usize.max := by
        have := ps_below (part p) (by rw [← at_k]; exact List.getElem_mem lt')
        simpa [part] using this
      have room : p.person.val ∉ (parts acc).map (·.1) → acc.length < Usize.max := by
        intro absent
        have := length_lt_of_nodup _ Usize.max p.person.val acc_once acc_below p_below absent
        simpa using this
      step with add_to_spec acc p.person p.shares fits' room as ⟨acc1, acc1_eq⟩
      step as ⟨k1, k1_eq⟩
      refine ⟨by omega, ?_, by simp only [alloc.vec.Vec.length] at lt ⊢; omega⟩
      rw [acc1_eq, eq, k1_eq, taken, Ownership.addAll, Ownership.addAll, List.foldl_append]
      rfl
    · have all : k.val = ps.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [eq, all, ← length_parts, List.take_length, ps_eq, dying_eq, kept_eq]
      rfl
  · simp [kept_eq, Ownership.addAll]

end Merrillfront.RustBooks
