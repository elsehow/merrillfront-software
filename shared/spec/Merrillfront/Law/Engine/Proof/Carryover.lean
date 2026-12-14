module

public import Merrillfront.Law.Engine.Proof.Reading

/-!
# The Rust carryover of unused foreign tax

What the translated Rust of `us.rs`'s carryover computes, read as
`US/Carryover.lean` and `US/Paying.lean` say: a year's unused tax and excess
limitation (`unused`, `excess`), a year of one taxpayer's carried tax
(`carried_year`, as `US.Carried.year`), two spouses' tax absorbed by two
rooms, for one year and for every year (`absorb_pair`, `absorb_both`, as
`absorbPair` and `absorbBoth`), two spouses' parts of a limit
(`limit_shares`), a year of two spouses' carried tax (`couple`, as
`US.Carried.couple`), a copy of what is carried (`copy_carried`), and the
year before's part of the required annual payment (`prior_year`, as
`US.priorYear`).

**Reading.** A carryover is read with `carried`, ten years long; the lemmas
that read one assume the Rust list is ten long, so the reading loses nothing,
and say the result's is too.

**Overflow.** Most of these only subtract and compare, and need nothing.
`limit_shares` assumes its three amounts at most `big`; `couple` sums each
spouse's carried tax, and assumes each sum at most `big`; `prior_year`
multiplies the tax by 110, and assumes it at most `big`. The bounds callers
need of the results (`Carried.year_bounds`, `Carried.couple_bounds`) are
proved of the specification: nothing carried, absorbed or left as room
exceeds what came in.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-! ## A year -/

@[step]
theorem unused_spec (y : taxes.us.Year) : taxes.us.unused y ⦃ r => r.val = (year y).unused ⦄ := by
  unfold taxes.us.unused
  rcases y with ⟨limit, paid, _ | _⟩
  · simp only [bind_ok, ↓reduceIte]
    step as ⟨r, r_eq⟩
    simp [r_eq, year, US.Year.unused, relief]
  · simp [year, US.Year.unused, relief]

@[step]
theorem excess_spec (y : taxes.us.Year) : taxes.us.excess y ⦃ r => r.val = (year y).excess ⦄ := by
  unfold taxes.us.excess
  step as ⟨r, r_eq⟩
  simp [r_eq, year, US.Year.excess]

/-! ## One taxpayer's carried tax -/

theorem carried_left {c : taxes.us.Carried} (ten : c.left.length = 10) : (carried c).left = nums c.left :=
  years_eq (by simpa using ten)

/-- **A year of one taxpayer's carried tax is the specification's.** -/
@[step]
theorem carried_year_spec (c : taxes.us.Carried) (y : taxes.us.Year) (ten : c.left.length = 10) :
    taxes.us.carried_year c y ⦃ r => carried r.1 = ((carried c).year (year y)).1 ∧
      moved r.2 = ((carried c).year (year y)).2 ∧ r.1.left.length = 10 ⦄ := by
  unfold taxes.us.carried_year
  step as ⟨e, e_eq⟩
  step as ⟨left, room, left_eq, room_eq⟩
  step as ⟨u, u_eq⟩
  step as ⟨d, d_eq⟩
  step as ⟨v, v_eq⟩
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  step as ⟨h, h_eq⟩
  have len : (nums left).length = 10 := by
    rw [left_eq, absorb_length]; simpa using ten
  have vlen : (nums v).length = 10 := by
    rw [v_eq]; cases hl : nums left <;> simp_all
  refine ⟨?_, ?_, by simpa using vlen⟩
  · simp only [carried, US.Carried.year, US.Carried.mk.injEq]
    rw [years_eq vlen, years_eq (by simpa using ten), v_eq, d_eq, left_eq, u_eq, room_eq, e_eq]
    exact ⟨rfl, rfl⟩
  · simp only [moved, US.Carried.year, US.Moved.mk.injEq, carried]
    rw [years_eq (by simpa using ten), a_eq, b_eq, h_eq, u_eq, room_eq, left_eq, e_eq]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- **What a year of one taxpayer's carried tax leaves is no more than came
in**: the tax carried on, at most what was carried in and what was paid; the
room left, at most the limit; the year's unused tax and what it carries back,
at most what was paid; what is absorbed, at most the limit; and what
expires, at most what was carried in. -/
theorem US.Carried.year_bounds (c : US.Carried) (y : US.Year) :
    ((c.year y).1.left.sum ≤ c.left.sum + y.paid ∧ (c.year y).1.room ≤ y.limit) ∧
      (c.year y).2.unused ≤ y.paid ∧ (c.year y).2.absorbed ≤ y.limit ∧ (c.year y).2.back ≤ y.paid ∧
      (c.year y).2.expired ≤ c.left.sum := by
  have cons := US.Carried.year_conserves c y
  have := absorb_room_le y.excess c.left
  have := absorb_sum y.excess c.left
  have := sum_headD_tail (absorb y.excess c.left).1
  have unused_le : y.unused ≤ y.paid := by
    unfold US.Year.unused; split <;> omega
  have excess_le : y.excess ≤ y.limit := by unfold US.Year.excess; omega
  simp only [US.Carried.year] at cons ⊢
  refine ⟨⟨by omega, by omega⟩, unused_le, by omega, by omega, by omega⟩

/-! ## Two spouses -/

@[step]
theorem absorb_pair_spec (shared : Bool) (a b ra rb : U128) :
    taxes.schedule.absorb_pair shared a b ra rb ⦃ r => ((r.1.1.val, r.1.2.val), (r.2.1.val, r.2.2.val)) =
      absorbPair shared a.val b.val ra.val rb.val ⦄ := by
  unfold taxes.schedule.absorb_pair
  split
  · step*
    simp_all [absorbPair]
  · step*
    simp_all [absorbPair]

/-- `absorbBoth` on two lists, each one longer. -/
theorem absorbBoth_append (shared : Bool) : ∀ (rooms : ℕ × ℕ) (xs ys : List ℕ) (x y : ℕ), xs.length = ys.length →
    absorbBoth shared rooms (xs ++ [x]) (ys ++ [y]) =
      (((absorbBoth shared rooms xs ys).1.1 ++
          [(absorbPair shared x y (absorbBoth shared rooms xs ys).2.1 (absorbBoth shared rooms xs ys).2.2).1.1],
        (absorbBoth shared rooms xs ys).1.2 ++
          [(absorbPair shared x y (absorbBoth shared rooms xs ys).2.1 (absorbBoth shared rooms xs ys).2.2).1.2]),
        (absorbPair shared x y (absorbBoth shared rooms xs ys).2.1 (absorbBoth shared rooms xs ys).2.2).2)
  | rooms, [], [], x, y, _ => by simp [absorbBoth]
  | rooms, a :: xs, b :: ys, x, y, same => by
    have := absorbBoth_append shared (absorbPair shared a b rooms.1 rooms.2).2 xs ys x y (by simpa using same)
    simp only [List.cons_append, absorbBoth, this, List.cons_append]
  | _, [], _ :: _, _, _, same | _, _ :: _, [], _, _, same => by simp at same

/-- `absorbBoth` stops at the shorter list. -/
theorem absorbBoth_take (shared : Bool) : ∀ (rooms : ℕ × ℕ) (xs ys : List ℕ) (n : ℕ),
    min xs.length ys.length ≤ n → absorbBoth shared rooms (xs.take n) (ys.take n) = absorbBoth shared rooms xs ys
  | rooms, [], ys, n, _ => by cases ys <;> simp [absorbBoth]
  | rooms, _ :: _, [], n, _ => by simp [absorbBoth]
  | rooms, a :: xs, b :: ys, 0, le => by simp at le
  | rooms, a :: xs, b :: ys, n + 1, le => by
    have := absorbBoth_take shared (absorbPair shared a b rooms.1 rooms.2).2 xs ys n
      (by simp at le; omega)
    simp only [List.take_succ_cons, absorbBoth, this]

theorem absorb_both_loop_spec (shared : Bool) (rooms : U128 × U128) (a b : alloc.vec.Vec U128) :
    taxes.schedule.absorb_both_loop shared a b (alloc.vec.Vec.new U128) (alloc.vec.Vec.new U128) rooms 0#usize ⦃ r =>
      ((nums r.1, nums r.2.1), (r.2.2.1.val, r.2.2.2.val)) =
        absorbBoth shared (rooms.1.val, rooms.2.val) (nums a) (nums b) ⦄ := by
  unfold taxes.schedule.absorb_both_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, i) => a.length - i.val)
    (inv := fun (la, lb, rs, i) => i.val ≤ a.length ∧ i.val ≤ b.length ∧ la.length = i.val ∧ lb.length = i.val ∧
      ((nums la, nums lb), (rs.1.val, rs.2.val)) =
        absorbBoth shared (rooms.1.val, rooms.2.val) ((nums a).take i.val) ((nums b).take i.val))
  · rintro ⟨la, lb, ⟨r1, r2⟩, i⟩ ⟨lea, leb, lena, lenb, inv⟩
    simp only
    unfold taxes.schedule.absorb_both_loop.body
    dsimp only
    split
    · split
      · have lta : i.val < a.length := by scalar_tac
        have ltb : i.val < b.length := by scalar_tac
        step with alloc.vec.Vec.index_usize_spec _ _ lta as ⟨x, x_eq⟩
        step with alloc.vec.Vec.index_usize_spec _ _ ltb as ⟨y, y_eq⟩
        step as ⟨p, q, next, pq_eq⟩
        have spa : la.val.length < Usize.max := by
          have := a.property; simp only [alloc.vec.Vec.length] at lena lta; omega
        have spb : lb.val.length < Usize.max := by
          have := b.property; simp only [alloc.vec.Vec.length] at lenb ltb; omega
        step with alloc.vec.Vec.push_spec _ _ spa as ⟨la1, la1_eq⟩
        step with alloc.vec.Vec.push_spec _ _ spb as ⟨lb1, lb1_eq⟩
        step as ⟨i1, i1_eq⟩
        have xa : (nums a)[i.val]'(by simpa using lta) = x.val := by simp [nums, x_eq]
        have yb : (nums b)[i.val]'(by simpa using ltb) = y.val := by simp [nums, y_eq]
        have step := absorbBoth_append shared (rooms.1.val, rooms.2.val) ((nums a).take i.val)
          ((nums b).take i.val) x.val y.val (by simp only [List.length_take, length_nums]; omega)
        rw [← inv] at step
        refine ⟨by omega, by omega, by simp [la1_eq, lena, i1_eq], by simp [lb1_eq, lenb, i1_eq], ?_, by omega⟩
        rw [i1_eq, List.take_succ_eq_append_getElem (by simpa using lta),
          List.take_succ_eq_append_getElem (by simpa using ltb), xa, yb, step, nums_push _ _ _ la1_eq,
          nums_push _ _ _ lb1_eq]
        simp only at pq_eq ⊢
        rw [← pq_eq]
      · simp only [WP.spec_ok]
        have : b.length ≤ i.val := by scalar_tac
        rw [absorbBoth_take shared _ (nums a) (nums b) i.val (by simp only [length_nums]; omega)] at inv
        exact inv
    · simp only [WP.spec_ok]
      have : a.length ≤ i.val := by scalar_tac
      rw [absorbBoth_take shared _ (nums a) (nums b) i.val (by simp only [length_nums]; omega)] at inv
      exact inv
  · simp [absorbBoth, nums]

/-- **Two spouses' carried tax absorbed year by year is the specification's.** -/
@[step]
theorem absorb_both_spec (shared : Bool) (rooms : U128 × U128) (a b : alloc.vec.Vec U128) :
    taxes.schedule.absorb_both shared rooms a b ⦃ r => ((nums r.1.1, nums r.1.2), (r.2.1.val, r.2.2.val)) =
      absorbBoth shared (rooms.1.val, rooms.2.val) (nums a) (nums b) ⦄ := by
  unfold taxes.schedule.absorb_both
  step with absorb_both_loop_spec shared rooms a b as ⟨la, lb, rs, r_eq⟩
  exact r_eq

/-- **Two spouses' parts of a limit are the specification's**, for amounts
at most `big`. -/
@[step]
theorem limit_shares_spec (limit first second : U128) (hl : limit.val ≤ big) (hf : first.val ≤ big)
    (hs : second.val ≤ big) :
    taxes.us.limit_shares limit first second ⦃ r => (r.1.val, r.2.val) = US.limitShares limit.val first.val second.val ⦄ := by
  unfold taxes.us.limit_shares
  step as ⟨w, w_eq⟩
  · simp only [big] at *; scalar_tac
  have : limit.val * min first.val w.val ≤ U128.max := by
    have := Nat.mul_le_mul hl (show min first.val w.val ≤ big from (Nat.min_le_left _ _).trans hf)
    simp only [big] at this; scalar_tac
  step as ⟨s, s_eq⟩
  step as ⟨d, d_eq⟩
  simp [d_eq, s_eq, w_eq, US.limitShares]

/-- **Two spouses' parts of a joint return's capital losses carried are the
specification's.** -/
@[step]
theorem split_spec (out : taxes.us.Losses) (a b : taxes.us.Capital) (hs : out.short.val ≤ big)
    (hl : out.long.val ≤ big) (ha : a.short.val ≤ big) (al : a.long.val ≤ big) (bs : b.short.val ≤ big)
    (bl : b.long.val ≤ big) :
    taxes.us.split out a b ⦃ r => (losses r.1, losses r.2) = (losses out).split (capital a) (capital b) ⦄ := by
  unfold taxes.us.split
  step with limit_shares_spec out.short a.short b.short hs ha bs as ⟨x, x_eq⟩
  step with limit_shares_spec out.long a.long b.long hl al bl as ⟨y, y_eq⟩
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  show WP.spec (Result.ok _) _
  simp only [WP.spec_ok, losses, capital, US.Losses.split, Prod.mk.injEq, US.Losses.mk.injEq]
  rw [← x_eq, ← y_eq]
  simp

/-- **A year of two spouses' carried tax is the specification's**, for ten
years of each, each spouse's carried tax summing to at most `big`. -/
@[step]
theorem couple_spec (a b : taxes.us.Carried) (ya yb : taxes.us.Year) (shared sharedBack : Bool)
    (ta : a.left.length = 10) (tb : b.left.length = 10) (sa : (carried a).left.sum ≤ big)
    (sb : (carried b).left.sum ≤ big) :
    taxes.us.couple a b ya yb shared sharedBack ⦃ r =>
      carried r.1.1 = (US.Carried.couple (carried a) (carried b) (year ya) (year yb) shared sharedBack).1.1 ∧
      carried r.1.2 = (US.Carried.couple (carried a) (carried b) (year ya) (year yb) shared sharedBack).1.2 ∧
      moved r.2.1 = (US.Carried.couple (carried a) (carried b) (year ya) (year yb) shared sharedBack).2.1 ∧
      moved r.2.2 = (US.Carried.couple (carried a) (carried b) (year ya) (year yb) shared sharedBack).2.2 ∧
      r.1.1.left.length = 10 ∧ r.1.2.left.length = 10 ⦄ := by
  unfold taxes.us.couple
  step as ⟨u, u_eq⟩
  step as ⟨u1, u1_eq⟩
  step as ⟨e, e_eq⟩
  step as ⟨e1, e1_eq⟩
  step as ⟨p, p1, p_eq⟩
  obtain ⟨q, q1⟩ := p
  step as ⟨c, c_eq⟩
  obtain ⟨⟨la, lb⟩, r1, r2⟩ := c
  step as ⟨k, k1, kr, k_eq⟩
  simp only at p_eq c_eq
  have same : (nums a.left).length = (nums b.left).length := by simp [ta, tb]
  have cons := absorbBoth_conserves shared (p1.1.val, p1.2.val) (nums a.left) (nums b.left) same
  have lens := absorbBoth_length shared (p1.1.val, p1.2.val) (nums a.left) (nums b.left) same
  simp only [← c_eq] at cons lens
  have ca := carried_left ta
  have cb := carried_left tb
  rw [ca] at sa
  rw [cb] at sb
  step as ⟨v, v_eq⟩
  step as ⟨v1, v1_eq⟩
  step as ⟨s, s_eq⟩
  · simp only [big] at sa; scalar_tac
  step as ⟨s1, s1_eq⟩
  · simp only [big] at sa; scalar_tac
  step as ⟨d, d_eq⟩
  step as ⟨d1, d1_eq⟩
  step as ⟨h, h_eq⟩
  step as ⟨t, t_eq⟩
  · simp only [big] at sb; scalar_tac
  step as ⟨t1, t1_eq⟩
  · simp only [big] at sb; scalar_tac
  step as ⟨w, w_eq⟩
  step as ⟨w1, w1_eq⟩
  step as ⟨h1, h1_eq⟩
  have la10 : (nums la).length = 10 := by rw [lens.1]; simp [ta]
  have lb10 : (nums lb).length = 10 := by rw [lens.2]; simp [tb]
  have vlen : (nums v).length = 10 := by
    rw [v_eq]; cases hl : nums la <;> simp_all
  have v1len : (nums v1).length = 10 := by
    rw [v1_eq]; cases hl : nums lb <;> simp_all
  have ya10 : years 10 (nums a.left) = nums a.left := years_eq (by simpa using ta)
  have yb10 : years 10 (nums b.left) = nums b.left := years_eq (by simpa using tb)
  simp only [US.Carried.couple, carried, moved, US.Carried.mk.injEq, US.Moved.mk.injEq, ya10, yb10,
    years_eq vlen, years_eq v1len]
  rw [← u_eq, ← u1_eq, ← e_eq, ← e1_eq, ← p_eq]
  simp only
  rw [← c_eq, ← k_eq]
  simp only
  simp only [List.drop_zero] at s_eq s1_eq t_eq t1_eq
  refine ⟨⟨v_eq, trivial⟩, ⟨v1_eq, trivial⟩, ⟨trivial, by rw [d_eq, s_eq, s1_eq], d1_eq, h_eq⟩,
    ⟨trivial, by rw [w_eq, t_eq, t1_eq], w1_eq, h1_eq⟩, by simpa using vlen, by simpa using v1len⟩

/-- **What a year of two spouses' carried tax leaves is no more than came
in**, for each spouse: the tax carried on, at most what they carried in and
paid; the year's unused tax and what it carries back, at most what they
paid; what is absorbed and what expires, at most what they carried in; and
the two rooms left together, at most the two limits. -/
theorem US.Carried.couple_bounds (a b : US.Carried) (ya yb : US.Year) (shared sharedBack : Bool) :
    let r := US.Carried.couple a b ya yb shared sharedBack
    (r.1.1.left.sum ≤ a.left.sum + ya.paid ∧ r.1.2.left.sum ≤ b.left.sum + yb.paid ∧
      r.1.1.room + r.1.2.room ≤ ya.limit + yb.limit) ∧
    (r.2.1.unused ≤ ya.paid ∧ r.2.1.absorbed ≤ a.left.sum ∧ r.2.1.back ≤ ya.paid ∧ r.2.1.expired ≤ a.left.sum) ∧
    (r.2.2.unused ≤ yb.paid ∧ r.2.2.absorbed ≤ b.left.sum ∧ r.2.2.back ≤ yb.paid ∧ r.2.2.expired ≤ b.left.sum) := by
  intro r
  have cons := US.Carried.couple_conserves a b ya yb shared sharedBack
  have net := absorbPair_conserves shared ya.unused yb.unused ya.excess yb.excess
  have both := absorbBoth_conserves shared (absorbPair shared ya.unused yb.unused ya.excess yb.excess).2
    a.left b.left (a.ten.trans b.ten.symm)
  have := sum_headD_tail (absorbBoth shared (absorbPair shared ya.unused yb.unused ya.excess yb.excess).2
    a.left b.left).1.1
  have := sum_headD_tail (absorbBoth shared (absorbPair shared ya.unused yb.unused ya.excess yb.excess).2
    a.left b.left).1.2
  have ua : ya.unused ≤ ya.paid := by unfold US.Year.unused; split <;> omega
  have ub : yb.unused ≤ yb.paid := by unfold US.Year.unused; split <;> omega
  have ea : ya.excess ≤ ya.limit := by unfold US.Year.excess; omega
  have eb : yb.excess ≤ yb.limit := by unfold US.Year.excess; omega
  simp only [r, US.Carried.couple] at cons ⊢
  omega

/-! ## Copies and payments -/

/-- A copy of what is carried reads as what is carried. -/
@[step]
theorem copy_carried_spec (c : taxes.us.Carried) :
    taxes.us.copy_carried c ⦃ r => carried r = carried c ∧ r.left.length = c.left.length ⦄ := by
  unfold taxes.us.copy_carried
  step as ⟨v, v_eq⟩
  simp [carried, nums, v_eq]

/-- **The year before's part of the required annual payment is the
specification's**, for a tax at most `big`. -/
@[step]
theorem prior_year_spec (tax agi : U128) (separate : Bool) (fits : tax.val ≤ big) :
    taxes.us.prior_year tax agi separate ⦃ r => r.val = US.priorYear tax.val agi.val separate ⦄ := by
  unfold taxes.us.prior_year
  have : tax.val * 110 ≤ U128.max := by simp only [big] at fits; scalar_tac
  cases separate <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] <;> split
  all_goals first
    | (step as ⟨m, m_eq⟩
       step as ⟨r, r_eq⟩
       simp_all [US.priorYear, US.priorThreshold])
    | (simp only [WP.spec_ok]; simp_all [US.priorYear, US.priorThreshold])

end Merrillfront.Law.RustTaxes
