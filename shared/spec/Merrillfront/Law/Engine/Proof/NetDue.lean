module

public import Merrillfront.Law.Engine.Proof.SalesAssembly
public import Merrillfront.Law.Engine.Proof.Gifts
public import Merrillfront.Law.US.Shelters
public import Merrillfront.Law.Canada.Shelters

/-!
# What an assessment begins with and what it comes to

A person who carries nothing in (`carry_none_spec`), the wrappers each country
shelters (`us_shelters_read`, `canada_shelters_read`), a loss in the other
currency (`half_up_spec`), and each country's tax on the returns, the US's less
what they refund of the year before's (`net_due_spec`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

open Merrillfront.Law.Engine

/-- `cents` at `num` over `den`, to the nearest cent, a half up. -/
def halfUp (num den cents : ℕ) : ℕ := (2 * cents * num + den) / (2 * den)

/-- Every list a Rust carry holds is of zeros. -/
def zerosOnly (c : taxes.returns.Carry) : Prop :=
  (∀ k s, ∀ a ∈ nums (perSource id (perCategory id c.foreign k) s).left, a = 0) ∧
    (∀ a ∈ nums c.investment, a = 0) ∧ (∀ a ∈ nums c.minimum, a = 0) ∧ (∀ a ∈ nums c.gifts, a = 0)

@[step]
theorem half_up_spec (cents num den : U128) (npos : 0 < num.val) (pos : 0 < den.val)
    (fits : 2 * cents.val * num.val + den.val ≤ U128.max) (two : 2 * den.val ≤ U128.max) :
    taxes.currency.half_up cents num den ⦃ r => r.val = halfUp num.val den.val cents.val ⦄ := by
  unfold taxes.currency.half_up
  have h2 : 2 * cents.val * num.val ≤ U128.max := le_trans (Nat.le_add_right _ _) fits
  have h1 : 2 * cents.val ≤ U128.max := le_trans (Nat.le_mul_of_pos_right _ npos) h2
  step as ⟨a, ha⟩
  have : a.val * num.val ≤ U128.max := by rw [ha]; exact h2
  step as ⟨b, hb⟩
  have : b.val + den.val ≤ U128.max := by rw [hb, ha]; exact fits
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨r, hr⟩
  rw [hr, hc, hb, ha, hd]
  rfl

/-- The engine's nothing carried, read, is nothing carried, and needs no
clamping. -/
@[step]
theorem carry_none_spec (accounts : Usize) :
    taxes.returns.carry_none accounts ⦃ c => carry c = Carry.none ∧ carryValid c ∧ zerosOnly c ⦄ := by
  unfold taxes.returns.carry_none
  step with zeros_spec 10#usize as ⟨v, v_eq⟩
  step with (show taxes.returns.carry_none_loop accounts (alloc.vec.Vec.new U128) 0#usize ⦃ r =>
      nums r = List.replicate accounts.val 0 ⦄ by
    unfold taxes.returns.carry_none_loop
    apply loop.spec_decr_nat (measure := fun (_, i) => accounts.val - i.val)
      (inv := fun (out, i) => i.val ≤ accounts.val ∧ nums out = List.replicate i.val 0)
    · rintro ⟨out, i⟩ ⟨le, out_eq⟩
      simp only
      unfold taxes.returns.carry_none_loop.body
      split
      · have lt : i.val < accounts.val := by scalar_tac
        have len : out.val.length = i.val := by simpa [nums] using congrArg List.length out_eq
        have room : out.val.length < Usize.max := by scalar_tac
        step with alloc.vec.Vec.push_spec _ _ room as ⟨out1, out1_eq⟩
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [nums_push _ _ _ out1_eq, out_eq, i1_eq, List.replicate_succ']
        rfl
      · have all : i.val = accounts.val := by scalar_tac
        simp only [WP.spec_ok]
        rw [out_eq, all]
    · simp [nums]) as ⟨inv, inv_eq⟩
  step with copy_carried_spec ⟨v, 0#u128⟩ as ⟨c, c_eq, c_len⟩
  step with zeros_spec 7#usize as ⟨m, m_eq⟩
  step with zeros_spec 5#usize as ⟨g, g_eq⟩
  have v_len : v.val.length = 10 := by simpa [nums] using congrArg List.length v_eq
  have zeros_of : ∀ {w : alloc.vec.Vec U128} {k : ℕ}, nums w = List.replicate k 0 → ∀ a ∈ nums w, a = 0 := by
    intro w k h a ha
    rw [h] at ha
    exact List.eq_of_mem_replicate ha
  have c_none : carried c = US.Carried.none := by
    rw [c_eq]
    simp only [carried, US.Carried.none, US.Carried.mk.injEq]
    rw [v_eq]
    exact ⟨years_eq List.length_replicate, rfl⟩
  have c_zero : ∀ a ∈ nums c.left, a = 0 := by
    have : years 10 (nums c.left) = years 10 (nums v) := by
      have := congrArg US.Carried.left c_eq
      simpa [carried] using this
    intro a ha
    have c_len' : (nums c.left).length = 10 := by simpa [nums, alloc.vec.Vec.length] using c_len.trans v_len
    rw [years_eq c_len', v_eq, years_eq List.length_replicate] at this
    rw [this] at ha
    exact List.eq_of_mem_replicate ha
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, zeros_of inv_eq, zeros_of m_eq, zeros_of g_eq⟩⟩
  · simp only [carry, Carry.none, Carry.mk.injEq]
    refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · funext k s; cases k <;> cases s <;> exact c_none
    · funext a
      rw [inv_eq, List.getD_eq_getElem?_getD]
      cases e : (List.replicate accounts.val 0)[a]? with
      | none => rfl
      | some w => exact List.eq_of_mem_replicate (List.mem_of_getElem? e)
    · simp only [forward, Forward.none, m_eq, Forward.mk.injEq]
      exact years_eq List.length_replicate
    · simp only [forward, Forward.none, g_eq, Forward.mk.injEq]
      exact years_eq List.length_replicate
  · intro k s; cases k <;> cases s <;> exact c_len.trans v_len
  · simpa [nums, alloc.vec.Vec.length] using congrArg List.length m_eq
  · simpa [nums, alloc.vec.Vec.length] using congrArg List.length g_eq
  · intro k s; cases k <;> cases s <;> exact c_zero

/-- What the US shelters, of the wrappers the engine has. -/
theorem us_shelters_read (w : taxes.Wrapper) :
    taxes.shelters taxes.US_SHELTERS w = .ok (US.shelters (wrapper w)) := by
  unfold taxes.shelters taxes.US_SHELTERS; cases w <;> rfl

/-- What Canada shelters, of the wrappers the engine has. -/
theorem canada_shelters_read (w : taxes.Wrapper) :
    taxes.shelters taxes.CANADA_SHELTERS w = .ok (Canada.shelters (wrapper w)) := by
  unfold taxes.shelters taxes.CANADA_SHELTERS; cases w <;> rfl

/-- What a Canadian return owes, in Rust. -/
def caDue (c : taxes.returns.CanadaReturn) : ℕ := c.federal.val + c.provincial.val + c.recovery.val + c.contributions.val

theorem sum_take_succ {α : Type} (l : List α) (f : α → ℕ) (i : ℕ) (h : i < l.length) :
    ((l.take (i + 1)).map f).sum = ((l.take i).map f).sum + f l[i] := by
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.sum_append]; simp

theorem sum_take_le {α : Type} (l : List α) (f : α → ℕ) (i : ℕ) : ((l.take i).map f).sum ≤ (l.map f).sum := by
  have := List.take_append_drop i l
  conv => rhs; rw [← this]
  simp only [List.map_append, List.sum_append]; omega

theorem net_due_canada {x : taxes.returns.Input} (l : List taxes.returns.CanadaReturn)
    (ok : ∀ c ∈ l, CaReturnOk x c) :
    ((l.filterMap (canadaReturnOf x.people.length)).map CanadaReturn.due).sum = (l.map caDue).sum := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.filterMap_cons, canadaReturnOf_ok (ok c (by simp))]
    simp only [List.map_cons, List.sum_cons, CanadaReturn.due, caDue]
    rw [ih (fun c m => ok c (by simp [m]))]

/-- **Each country's tax on the returns**, in Rust: the US returns' tax less
what they refund of the year before's, and the Canadian returns' tax. -/
@[step]
theorem net_due_spec {x : taxes.returns.Input} (r : taxes.returns.Returns) (r_ok : ReturnsOk x r)
    (hn : x.people.length < 2 ^ 32) :
    taxes.returns.net_due r ⦃ d =>
      d.1.val = (((returns x.people.length r).us.map USReturn.due).sum : ℤ) - (returns x.people.length r).refund ∧
      d.2.val = ((returns x.people.length r).canada.map CanadaReturn.due).sum ∧
      -(2 ^ 114 : ℤ) ≤ d.1.val ∧ d.1.val ≤ 2 ^ 114 ∧ 0 ≤ d.2.val ∧ d.2.val ≤ 2 ^ 126 ⦄ := by
  have hbig := us_big_eq
  have ul : r.us.val.length ≤ 2 ^ 32 := le_of_lt (lt_of_le_of_lt r_ok.usLen hn)
  have cl : r.canada.val.length ≤ 2 ^ 32 := le_of_lt (lt_of_le_of_lt r_ok.canadaLen hn)
  have per1 : ∀ u ∈ r.us.val, (u.carried.val.map backsOf).sum ≤ 2 * 2 ^ 80 := by
    intro u um
    have h2 := (r_ok.us u um).carriedLen
    simp only [alloc.vec.Vec.length] at h2
    exact sum_le_of_count u.carried.val backsOf _ 2 (r_ok.us u um).backs h2
  have fits1 : (r.us.val.map fun u => (u.carried.val.map backsOf).sum).sum ≤ wide :=
    le_trans (sum_le_of_count r.us.val _ _ _ per1 ul) (by norm_num [wide])
  have refund_le : (r.us.val.map fun u => (u.carried.val.map backsOf).sum).sum ≤ 2 ^ 32 * (2 * 2 ^ 80) :=
    sum_le_of_count r.us.val _ _ _ per1 ul
  have ow : ∀ u ∈ r.us.val, (owed u.owed).total ≤ 64 * big := by
    intro u um
    obtain ⟨o1, o2, o3, o4⟩ := (r_ok.us u um).owed
    simp only [US.Owed.total, owed]; omega
  have owSum : (r.us.val.map fun u => (owed u.owed).total).sum ≤ 2 ^ 32 * (64 * big) :=
    sum_le_of_count r.us.val _ _ _ ow ul
  have ca : ∀ c ∈ r.canada.val, caDue c ≤ 2 ^ 94 := by
    intro c cm
    have h := r_ok.canada c cm
    have := h.parts; have := h.contributions
    simp only [caDue]; omega
  have caSum : (r.canada.val.map caDue).sum ≤ 2 ^ 32 * 2 ^ 94 := sum_le_of_count r.canada.val _ _ _ ca cl
  unfold taxes.returns.net_due
  -- The US returns' tax.
  apply WP.spec_bind (Pₘ := fun o => o.1 = r.us ∧ o.2.1 = r.canada ∧ o.2.2.1 = r.carried ∧ o.2.2.2.1 = r.sources ∧
    o.2.2.2.2.val = (r.us.val.map fun u => (owed u.owed).total).sum)
  · unfold taxes.returns.net_due_loop0
    apply loop.spec_decr_nat (measure := fun (_, i) => r.us.length - i.val)
      (inv := fun (acc, i) => i.val ≤ r.us.length ∧
        acc.val = ((r.us.val.take i.val).map fun u => (owed u.owed).total).sum)
    · rintro ⟨acc, i⟩ ⟨le, acc_eq⟩
      simp only
      unfold taxes.returns.net_due_loop0.body
      dsimp only
      split
      · have lt : i.val < r.us.val.length := by scalar_tac
        step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨u, u_eq⟩
        have umem : u ∈ r.us.val := by rw [u_eq]; exact List.getElem_mem _
        obtain ⟨o1, o2, o3, o4⟩ := (r_ok.us u umem).owed
        step with owed_total_spec u.owed o1 o2 o3 o4 as ⟨t, t_eq⟩
        have next := sum_take_succ r.us.val (fun u => (owed u.owed).total) i.val lt
        have upto := sum_take_le r.us.val (fun u => (owed u.owed).total) (i.val + 1)
        rw [← u_eq] at next
        have : acc.val + t.val ≤ U128.max := by rw [acc_eq, t_eq]; scalar_tac
        step as ⟨acc1, acc1_eq⟩
        step as ⟨i1, i1_eq⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [acc1_eq, i1_eq, next, acc_eq, t_eq]
      · have all : i.val = r.us.length := by scalar_tac
        simp only [WP.spec_ok]
        refine ⟨trivial, trivial, trivial, trivial, ?_⟩
        rw [acc_eq, all, List.take_of_length_le (by simp [alloc.vec.Vec.length])]
    · simp
  rintro ⟨v, v1, v2, v3, acc⟩ ⟨rfl, rfl, rfl, rfl, acc_eq⟩
  -- The Canadian returns' tax.
  apply WP.spec_bind (Pₘ := fun c => c.val = (r.canada.val.map caDue).sum)
  · unfold taxes.returns.net_due_loop1
    apply loop.spec_decr_nat (measure := fun (_, j) => r.canada.length - j.val)
      (inv := fun (acc, j) => j.val ≤ r.canada.length ∧ acc.val = ((r.canada.val.take j.val).map caDue).sum)
    · rintro ⟨acc, j⟩ ⟨le, acc_eq⟩
      simp only
      unfold taxes.returns.net_due_loop1.body
      dsimp only
      split
      · have lt : j.val < r.canada.val.length := by scalar_tac
        step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨c, c_eq⟩
        have cmem : c ∈ r.canada.val := by rw [c_eq]; exact List.getElem_mem _
        have hc := r_ok.canada c cmem
        have := hc.parts; have := hc.contributions
        have next := sum_take_succ r.canada.val caDue j.val lt
        have upto := sum_take_le r.canada.val caDue (j.val + 1)
        rw [← c_eq] at next
        simp only [caDue] at next upto caSum
        step as ⟨a1, a1_eq⟩
        step as ⟨a2, a2_eq⟩
        step as ⟨a3, a3_eq⟩
        have : acc.val + a3.val ≤ U128.max := by rw [acc_eq, a3_eq, a2_eq, a1_eq]; scalar_tac
        step as ⟨acc1, acc1_eq⟩
        step as ⟨j1, j1_eq⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [acc1_eq, j1_eq, next, acc_eq, a3_eq, a2_eq, a1_eq]
      · have all : j.val = r.canada.length := by scalar_tac
        simp only [WP.spec_ok]
        rw [acc_eq, all, List.take_of_length_le (by simp [alloc.vec.Vec.length])]
    · simp
  rintro canadian canadian_eq
  have hc : ∀ u ∈ r.us.val, ∀ m ∈ u.carried.val, m.1.val < x.people.length :=
    fun u um m mm => ((r_ok.us u um).carried m mm).1
  step with UScalar.hcast_inBounds_spec .I128 acc (by rw [acc_eq]; scalar_tac) as ⟨i, i_eq⟩
  step with refund_wide_spec r (n := x.people.length) hc fits1 as ⟨rf, rf_eq⟩
  have rf_le : rf.val ≤ 2 ^ 32 * (2 * 2 ^ 80) := by
    rw [rf_eq, returns_refund_eq r hc]; exact refund_le
  step with UScalar.hcast_inBounds_spec .I128 rf (by scalar_tac) as ⟨i2, i2_eq⟩
  step as ⟨i3, i3_eq⟩
  step with UScalar.hcast_inBounds_spec .I128 canadian (by rw [canadian_eq]; scalar_tac) as ⟨i4, i4_eq⟩
  have owSum' : acc.val ≤ 2 ^ 94 := by rw [acc_eq]; simp only [big] at owSum; omega
  have caSum' : canadian.val ≤ 2 ^ 126 := by rw [canadian_eq]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · rw [i3_eq, i_eq, i2_eq]; omega
  · rw [i3_eq, i_eq, i2_eq]; omega
  · rw [i4_eq]; omega
  · rw [i4_eq]; omega
  · rw [i3_eq, i_eq, i2_eq, acc_eq, rf_eq]
    simp only [returns, List.map_map]
    rfl
  · rw [i4_eq, canadian_eq]
    simp only [returns]
    rw [net_due_canada r.canada.val r_ok.canada]

end Merrillfront.Law.RustTaxes
