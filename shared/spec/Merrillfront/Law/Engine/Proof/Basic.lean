module

public import Merrillfront.Law.Engine.Contract
public import Merrillfront.Law.Extracted.Taxes

/-!
# The Rust tax engine's arithmetic and schedules

What the translated Rust (`Extracted/Taxes.lean`) means for the pieces every
other part uses: subtraction and division as the specification's natural
numbers do them (`taxes.sub`, `taxes.div`), `min` and `max`, a gain's and a
loss's natural number, the comparisons of kinds, sources and wrappers, and
`schedule.rs`: a bracket schedule (`Schedule.owed`, `Schedule.tax`), a flat
rate (`Rate.of`), `share` and `credit`, an amount carried and absorbed
(`absorb`), and the lists the carryovers keep.

**Reading Rust values.** An amount is its value. A rate is read as at most
100% (`rate`), so a Rust rate stands for a specification `Rate` exactly when
it is at most a million millionths, which the lemmas assume where they read
one. A schedule is its bands read so, and its top rate.

**Overflow.** Each lemma assumes what keeps the Rust's integers in range, in
the specification's terms: that the amount, or the product it forms, fits in
128 bits. A schedule's tax in millionths is at most a million times the
income (`owed_le`), so `tax_spec` asks only that.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-! ## Reading Rust values -/

/-- A Rust rate, read as at most 100%. -/
def rate (r : U128) : Rate := ⟨min r.val 1000000, Nat.min_le_right _ _⟩

theorem rate_millionths {r : U128} (ok : r.val ≤ 1000000) : (rate r).millionths = r.val := by
  simp [rate, ok]

/-- A Rust band. -/
def band (b : taxes.schedule.Band) : Band := ⟨b.width.val, rate b.rate⟩

/-- A Rust schedule. -/
def schedule (s : taxes.schedule.Schedule) : Schedule := ⟨s.bands.val.map band, rate s.top⟩

/-- Every rate of a Rust schedule is at most 100%. -/
def scheduleOk (s : taxes.schedule.Schedule) : Prop := (∀ b ∈ s.bands.val, b.rate.val ≤ 1000000) ∧ s.top.val ≤ 1000000

/-- A Rust list of amounts. -/
def nums (v : alloc.vec.Vec U128) : List ℕ := v.val.map (·.val)

@[simp] theorem length_nums (v : alloc.vec.Vec U128) : (nums v).length = v.length := by simp [nums]

/-! ## Arithmetic -/

@[step]
theorem sub_spec (a b : U128) : taxes.sub a b ⦃ r => r.val = a.val - b.val ⦄ := by
  unfold taxes.sub
  split
  · simp only [WP.spec_ok]; scalar_tac
  · step as ⟨r, r_eq⟩
    scalar_tac

@[step]
theorem div_spec (a b : U128) : taxes.div a b ⦃ r => r.val = a.val / b.val ⦄ := by
  unfold taxes.div
  split
  · rename_i zero
    simp only [WP.spec_ok]
    have : b.val = 0 := by rw [zero]; rfl
    simp [this]
  · rename_i nonzero
    have : b.val ≠ 0 := fun h => nonzero (UScalar.eq_equiv _ _ |>.mpr (by simp [h]))
    step as ⟨r, r_eq⟩
    exact r_eq

@[step]
theorem min_spec (a b : U128) : taxes.min a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold taxes.min
  split <;> simp only [WP.spec_ok] <;> scalar_tac

@[step]
theorem max_spec (a b : U128) : taxes.max a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold taxes.max
  split <;> simp only [WP.spec_ok] <;> scalar_tac

@[step]
theorem to_nat_spec (g : I128) : taxes.to_nat g ⦃ r => r.val = g.val.toNat ⦄ := by
  unfold taxes.to_nat
  split
  · simp only [WP.spec_ok, IScalar.hcast_val_eq]
    have : (0 : ℤ) < g.val := by scalar_tac
    have : g.val < 2 ^ 127 := by scalar_tac
    have : g.val % 2 ^ UScalarTy.U128.numBits = g.val :=
      Int.emod_eq_of_lt (by omega) (by simp [UScalarTy.numBits]; omega)
    rw [this]
  · simp only [WP.spec_ok]
    have : g.val ≤ 0 := by scalar_tac
    simp [Int.toNat_of_nonpos this]

@[step]
theorem loss_spec (g : I128) (fits : I128.min < g.val) : taxes.loss g ⦃ r => r.val = (-g.val).toNat ⦄ := by
  unfold taxes.loss
  split
  · step as ⟨n, n_eq⟩
    simp only [IScalar.hcast_val_eq]
    have : (0 : ℤ) < n.val := by scalar_tac
    have : n.val < 2 ^ 127 := by scalar_tac
    have : n.val % 2 ^ UScalarTy.U128.numBits = n.val :=
      Int.emod_eq_of_lt (by omega) (by simp [UScalarTy.numBits]; omega)
    rw [this, n_eq]
    simp
  · simp only [WP.spec_ok]
    have : 0 ≤ g.val := by scalar_tac
    simp [Int.toNat_of_nonpos (by omega : -g.val ≤ 0)]

/-! ## Comparing kinds, sources and wrappers -/

/-- A Rust kind. -/
def kind : taxes.Kind → Kind
  | .Wages => .wages
  | .Interest => .interest
  | .Dividends => .dividends
  | .Gains => .gains
  | .Pensions => .pensions
  | .Benefits => .benefits

/-- A Rust source. -/
def source : taxes.Source → Source
  | .Us => .us
  | .Canada => .canada
  | .Resourced => .resourced

/-- A Rust wrapper. -/
def wrapper : taxes.Wrapper → Wrapper
  | .Ordinary => .ordinary
  | .Rrsp => .rrsp
  | .Tfsa => .tfsa
  | .Ira => .ira
  | .Plan529 => .plan529
  | .Hsa => .hsa
  | .Elective => .elective
  | .Governmental => .governmental

@[step]
theorem same_kind_spec (a b : taxes.Kind) : taxes.same_kind a b ⦃ r => r = decide (kind a = kind b) ⦄ := by
  cases a <;> cases b <;> simp [taxes.same_kind, taxes.kind_index, kind]

@[step]
theorem same_source_spec (a b : taxes.Source) :
    taxes.same_source a b ⦃ r => r = decide (source a = source b) ⦄ := by
  cases a <;> cases b <;> simp [taxes.same_source, taxes.source_index, source]

@[step]
theorem same_wrapper_spec (a b : taxes.Wrapper) :
    taxes.same_wrapper a b ⦃ r => r = decide (wrapper a = wrapper b) ⦄ := by
  cases a <;> cases b <;> simp [taxes.same_wrapper, taxes.wrapper_index, wrapper]

theorem kind_injective {a b : taxes.Kind} (same : kind a = kind b) : a = b := by
  cases a <;> cases b <;> simp_all [kind]

theorem source_injective {a b : taxes.Source} (same : source a = source b) : a = b := by
  cases a <;> cases b <;> simp_all [source]

theorem wrapper_injective {a b : taxes.Wrapper} (same : wrapper a = wrapper b) : a = b := by
  cases a <;> cases b <;> simp_all [wrapper]

/-! ## Schedules -/

/-- A flat rate, in millionths. -/
theorem Rate.of_eq (r : Rate) (amount : ℕ) : r.of amount = r.millionths * amount / 1000000 := by
  simp [Rate.of, Schedule.tax, Schedule.owed]

@[step]
theorem rate_of_spec (r amount : U128) (fits : r.val * amount.val ≤ U128.max) :
    taxes.schedule.rate_of r amount ⦃ x => x.val = r.val * amount.val / 1000000 ⦄ := by
  unfold taxes.schedule.rate_of
  step as ⟨p, p_eq⟩
  step as ⟨q, q_eq⟩
  rw [q_eq, p_eq]

/-- **A schedule's tax in millionths is at most a million times the
income.** -/
theorem owed_le (bands : List Band) (top : Rate) (income : ℕ) :
    Schedule.owed bands top income ≤ 1000000 * income := by
  have := Schedule.owed_raise bands top 0 income
  rw [Schedule.owed_zero, Nat.zero_add] at this
  simpa using this

theorem band_rate_le (b : taxes.schedule.Band) : (band b).rate.millionths ≤ 1000000 := (band b).rate.le_whole

theorem owed_cons (b : Band) (rest : List Band) (top : Rate) (income : ℕ) :
    Schedule.owed (b :: rest) top income = b.rate.millionths * min income b.width + Schedule.owed rest top (income - b.width) :=
  rfl

@[step]
theorem owed_spec (bands : alloc.vec.Vec taxes.schedule.Band) (top : U128) (rates : ∀ b ∈ bands.val, b.rate.val ≤ 1000000)
    (top_ok : top.val ≤ 1000000) :
    ∀ (i : Usize) (income : U128), 1000000 * income.val ≤ U128.max →
      taxes.schedule.owed bands i top income ⦃ r => r.val = Schedule.owed ((bands.val.map band).drop i.val) (rate top) income.val ⦄ := by
  intro i
  induction h : bands.length - i.val generalizing i with
  | zero =>
    intro income fits
    rw [taxes.schedule.owed]
    have : ¬ i < alloc.vec.Vec.len bands := by scalar_tac
    simp only [this, ↓reduceIte]
    have done : (bands.val.map band).drop i.val = [] := by simp; scalar_tac
    rw [done]
    have : top.val * income.val ≤ U128.max := by
      have := Nat.mul_le_mul_right income.val top_ok; omega
    step as ⟨r, r_eq⟩
    simp [Schedule.owed, rate_millionths top_ok, r_eq]
  | succ n ih =>
    intro income fits
    rw [taxes.schedule.owed]
    have lt : i.val < bands.length := by omega
    have : i < alloc.vec.Vec.len bands := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨b, b_eq⟩
    have b_ok : b.rate.val ≤ 1000000 := rates b (by rw [b_eq]; exact List.getElem_mem _)
    step as ⟨m, m_eq⟩
    have : b.rate.val * m.val ≤ U128.max := by
      have := Nat.mul_le_mul_right m.val b_ok
      have : m.val ≤ income.val := by rw [m_eq]; exact Nat.min_le_left _ _
      have := Nat.mul_le_mul_left 1000000 this
      omega
    step as ⟨p, p_eq⟩
    step as ⟨i1, i1_eq⟩
    step as ⟨rest, rest_eq⟩
    have : 1000000 * rest.val ≤ U128.max := by
      have := Nat.mul_le_mul_left 1000000 (show rest.val ≤ income.val by rw [rest_eq]; omega)
      omega
    have drop : (bands.val.map band).drop i.val = band b :: (bands.val.map band).drop i1.val := by
      have lt' : i.val < (bands.val.map band).length := by simpa using lt
      rw [b_eq, List.drop_eq_getElem_cons lt', i1_eq]
      simp
    have whole := owed_le ((bands.val.map band).drop i.val) (rate top) income.val
    rw [drop, owed_cons] at whole
    step with ih i1 (by rw [i1_eq]; omega) rest this as ⟨o, o_eq⟩
    have band_rate : (band b).rate.millionths = b.rate.val := rate_millionths b_ok
    have band_width : (band b).width = b.width.val := rfl
    rw [band_rate, band_width, ← rest_eq, ← o_eq, ← m_eq, ← p_eq] at whole
    step as ⟨s, s_eq⟩
    rw [s_eq, drop, owed_cons, band_rate, band_width, p_eq, m_eq, o_eq, rest_eq]

@[step]
theorem owed_all_spec (s : taxes.schedule.Schedule) (income : U128) (ok : scheduleOk s)
    (fits : 1000000 * income.val ≤ U128.max) :
    taxes.schedule.owed_all s income ⦃ r => r.val = Schedule.owed (schedule s).bands (schedule s).top income.val ⦄ := by
  unfold taxes.schedule.owed_all
  step with owed_spec s.bands s.top ok.1 ok.2 0#usize income fits as ⟨r, r_eq⟩
  simpa [schedule] using r_eq

/-- **The Rust schedule's tax is the specification's.** -/
@[step]
theorem tax_spec (s : taxes.schedule.Schedule) (income : U128) (ok : scheduleOk s)
    (fits : 1000000 * income.val ≤ U128.max) :
    taxes.schedule.tax s income ⦃ r => r.val = (schedule s).tax income.val ⦄ := by
  unfold taxes.schedule.tax
  step as ⟨o, o_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, o_eq]
  rfl

@[simp]
theorem credit_amount_common (a : U128) : taxes.returns.credit_amount a none = Result.ok a := rfl

/-! ## Shares and credits -/

@[step]
theorem share_spec (amount part whole : U128) (fits : amount.val * min part.val whole.val ≤ U128.max) :
    taxes.schedule.share amount part whole ⦃ r => r.val = share amount.val part.val whole.val ⦄ := by
  unfold taxes.schedule.share
  step as ⟨m, m_eq⟩
  step as ⟨p, p_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, p_eq, m_eq]
  rfl

@[step]
theorem credit_spec (tax whole part paid : U128) (fits : tax.val * min part.val whole.val ≤ U128.max) :
    taxes.schedule.credit tax whole part paid ⦃ r => r.val = credit tax.val whole.val part.val paid.val ⦄ := by
  unfold taxes.schedule.credit
  step as ⟨s, s_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, s_eq]
  rfl

/-! ## Lists of amounts -/

theorem nums_push (v w : alloc.vec.Vec U128) (x : U128) (pushed : w.val = v.val ++ [x]) :
    nums w = nums v ++ [x.val] := by
  simp [nums, pushed]

/-- What `absorb` leaves after the first `i` years. -/
theorem absorb_take_succ (l : List ℕ) (room : ℕ) (i : ℕ) (lt : i < l.length) :
    absorb room (l.take (i + 1)) =
      ((absorb room (l.take i)).1 ++ [l[i] - (absorb room (l.take i)).2], (absorb room (l.take i)).2 - l[i]) := by
  rw [List.take_succ_eq_append_getElem lt]
  generalize l.take i = pre
  induction pre generalizing room with
  | nil => simp [absorb]
  | cons a rest ih => simp [absorb, ih]

@[step]
theorem absorb_spec (room : U128) (l : alloc.vec.Vec U128) :
    taxes.schedule.absorb room l ⦃ r => nums r.1 = (absorb room.val (nums l)).1 ∧ r.2.val = (absorb room.val (nums l)).2 ⦄ := by
  unfold taxes.schedule.absorb taxes.schedule.absorb_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => l.length - i.val)
    (inv := fun (left, r, i) => i.val ≤ l.length ∧ left.length = i.val ∧
      nums left = (absorb room.val ((nums l).take i.val)).1 ∧ r.val = (absorb room.val ((nums l).take i.val)).2)
  · rintro ⟨left, r, i⟩ ⟨le, len, left_eq, r_eq⟩
    simp only
    unfold taxes.schedule.absorb_loop.body
    dsimp only
    split
    · have lt : i.val < l.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨a, a_eq⟩
      step as ⟨d, d_eq⟩
      have space : left.val.length < Usize.max := by
        have := l.property; simp only [alloc.vec.Vec.length] at len lt; omega
      step with alloc.vec.Vec.push_spec _ _ space as ⟨left1, left1_eq⟩
      step as ⟨r1, r1_eq⟩
      step as ⟨i1, i1_eq⟩
      have at_i : (nums l)[i.val]'(by simpa using lt) = a.val := by simp [nums, a_eq]
      have := absorb_take_succ (nums l) room.val i.val (by simpa using lt)
      rw [at_i] at this
      refine ⟨by omega, by simp [left1_eq, len, i1_eq], ?_, ?_, by omega⟩
      · rw [nums_push _ _ _ left1_eq, i1_eq, this, left_eq, d_eq, r_eq]
      · rw [r1_eq, i1_eq, this, r_eq]
    · have all : i.val = l.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [all, ← length_nums, List.take_length] at left_eq r_eq
      exact ⟨left_eq, r_eq⟩
  · simp [absorb, nums]

theorem shift_loop_spec (l : alloc.vec.Vec U128) :
    taxes.schedule.shift_loop l (alloc.vec.Vec.new U128) 1#usize ⦃ out =>
      nums out = (nums l).drop 1 ∧ out.length < Usize.max ⦄ := by
  unfold taxes.schedule.shift_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => l.length + 1 - i.val)
    (inv := fun (out, i) => 1 ≤ i.val ∧ i.val ≤ l.length + 1 ∧ out.length + 1 = i.val ∧
      nums out = ((nums l).take i.val).drop 1)
  · rintro ⟨out, i⟩ ⟨one, le, len, out_eq⟩
    simp only
    unfold taxes.schedule.shift_loop.body
    dsimp only
    split
    · have lt : i.val < l.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨a, a_eq⟩
      have room : out.val.length < Usize.max := by
        have := l.property; simp only [alloc.vec.Vec.length] at len lt; omega
      step with alloc.vec.Vec.push_spec _ _ room as ⟨out1, out1_eq⟩
      step as ⟨i1, i1_eq⟩
      have len' : out.val.length + 1 = i.val := by simpa only [alloc.vec.Vec.length] using len
      have lt' : i.val < l.val.length := by simpa only [alloc.vec.Vec.length] using lt
      have len1 : out1.length + 1 = i1.val := by
        simp only [alloc.vec.Vec.length, out1_eq, List.length_append, List.length_singleton]; omega
      refine ⟨by omega, by omega, len1, ?_, by omega⟩
      rw [nums_push _ _ _ out1_eq, out_eq, i1_eq, List.take_succ_eq_append_getElem (by simpa using lt),
        List.drop_append_of_le_length (by simp [nums]; omega)]
      simp [nums, a_eq]
    · have all : i.val ≥ l.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨?_, by scalar_tac⟩
      rw [out_eq, List.take_of_length_le (by simpa using all)]
  · refine ⟨by simp, by simp, by simp, by simp [nums]⟩

@[step]
theorem shift_spec (l : alloc.vec.Vec U128) (last : U128) :
    taxes.schedule.shift l last ⦃ r => nums r = (nums l).tail ++ [last.val] ⦄ := by
  unfold taxes.schedule.shift
  step with shift_loop_spec l as ⟨out, out_eq, room⟩
  step with alloc.vec.Vec.push_spec _ _ room as ⟨r, r_eq⟩
  rw [nums_push _ _ _ r_eq, out_eq, List.drop_one]

@[step]
theorem head_spec (l : alloc.vec.Vec U128) : taxes.schedule.head l ⦃ r => r.val = (nums l).headD 0 ⦄ := by
  unfold taxes.schedule.head
  dsimp only
  split
  · have lt : (0#usize).val < l.length := by scalar_tac
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨a, a_eq⟩
    obtain ⟨xs, xs_eq⟩ : ∃ xs, l.val = xs := ⟨_, rfl⟩
    cases xs with
    | nil => simp [xs_eq] at lt
    | cons x rest => simp [nums, xs_eq, a_eq]
  · have : l.length = 0 := by scalar_tac
    simp only [WP.spec_ok]
    have : l.val = [] := by simpa using this
    simp [nums, this]

@[step]
theorem copy_list_spec (v : alloc.vec.Vec U128) : taxes.copy_list v ⦃ r => r.val = v.val ⦄ := by
  unfold taxes.copy_list taxes.copy_list_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => v.length - i.val)
    (inv := fun (out, i) => i.val ≤ v.length ∧ out.val = v.val.take i.val)
  · rintro ⟨out, i⟩ ⟨le, out_eq⟩
    simp only
    unfold taxes.copy_list_loop.body
    dsimp only
    split
    · have lt : i.val < v.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨a, a_eq⟩
      have room : out.val.length < Usize.max := by
        have := v.property; rw [out_eq]; simp only [alloc.vec.Vec.length] at lt; simp; omega
      step with alloc.vec.Vec.push_spec _ _ room as ⟨out1, out1_eq⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [out1_eq, out_eq, i1_eq, a_eq, List.take_succ_eq_append_getElem (by simpa using lt)]
    · have all : i.val = v.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [out_eq, all]
      simp
  · simp

@[step]
theorem list_sum_spec (v : alloc.vec.Vec U128) (fits : (nums v).sum ≤ U128.max) :
    ∀ i : Usize, taxes.list_sum v i ⦃ r => r.val = ((nums v).drop i.val).sum ⦄ := by
  intro i
  induction h : v.length - i.val generalizing i with
  | zero =>
    rw [taxes.list_sum]
    have : ¬ i < alloc.vec.Vec.len v := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : (nums v).drop i.val = [] := by simp; scalar_tac
    simp [this]
  | succ n ih =>
    rw [taxes.list_sum]
    have lt : i.val < v.length := by omega
    have : i < alloc.vec.Vec.len v := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨a, a_eq⟩
    step as ⟨i1, i1_eq⟩
    step with ih i1 (by rw [i1_eq]; omega) as ⟨rest, rest_eq⟩
    have drop : (nums v).drop i.val = a.val :: (nums v).drop i1.val := by
      rw [i1_eq, List.drop_eq_getElem_cons (by simpa using lt)]
      simp [nums, a_eq]
    have : ((nums v).drop i.val).sum ≤ (nums v).sum := by
      have := List.sum_take_add_sum_drop (nums v) i.val
      omega
    rw [drop, List.sum_cons, ← rest_eq] at this
    step as ⟨r, r_eq⟩
    rw [r_eq, drop, List.sum_cons, rest_eq]

end Merrillfront.Law.RustTaxes
