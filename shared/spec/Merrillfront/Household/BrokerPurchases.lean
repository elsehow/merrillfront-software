module

public import Merrillfront.Household.BrokerRounding
public import Merrillfront.Household.BrokerPostingProof
import all Aeneas.Std.Scalar.SaturatingOps

/-!
# Sizing a basket's purchases

The rule sizes each fund's purchase in whole shares and whole cents. A limit
price is the nearest cent to the mark times a factor. A priced row rounds each
figure once, from the share count and the quote. A purchase takes from either
cash view the larger of its marked and limit amounts, its commission and its
spread. Funds are sized one after another on the power the earlier ones left.

The theorems say that, whatever the quotes, every purchase fits in the power
that was left, that the rows posted are priced from the share counts that were
sized, and that all purchases together leave the protected cash. The caller
supplies the quotes and charges as integers, the share counts wanted, the
Canadian basis, and the rows to post.
-/

@[expose] public section

open Aeneas Aeneas.Std books.broker_cash

namespace Merrillfront.BrokerCash.Native

private theorem plus128 {x y z : U128} (h : x.checked_add y = some z) : z.val = x.val + y.val := by
  have spec := U128.checked_add_bv_spec x y
  rw [h] at spec
  exact spec.2.1

private theorem times128 {x y z : U128} (h : x.checked_mul y = some z) : z.val = x.val * y.val := by
  have spec := U128.checked_mul_bv_spec x y
  rw [h] at spec
  exact spec.2.1

private theorem plus64 {x y z : U64} (h : x.checked_add y = some z) : z.val = x.val + y.val := by
  have spec := U64.checked_add_bv_spec x y
  rw [h] at spec
  exact spec.2.1

private theorem times64 {x y z : U64} (h : x.checked_mul y = some z) : z.val = x.val * y.val := by
  have spec := U64.checked_mul_bv_spec x y
  rw [h] at spec
  exact spec.2.1

private theorem plus32 {x y z : U32} (h : x.checked_add y = some z) : z.val = x.val + y.val := by
  have spec := U32.checked_add_bv_spec x y
  rw [h] at spec
  exact spec.2.1

private theorem minus64 {x y z : U64} (h : x.checked_sub y = some z) :
    z.val + y.val = x.val ∧ y.val ≤ x.val := by
  have spec := U64.checked_sub_bv_spec x y
  rw [h] at spec
  have := spec.2.1
  have := spec.1
  omega

/-- The cent figure a conversion reports. -/
abbrev Cents (x scale out : ℕ) : Prop := Rounding.Scaled x scale 2 false out

private theorem narrow_spec (x : U128) :
    narrow x ⦃ r => ∀ v, r = some v → v.val = x.val ⦄ := by
  unfold narrow
  split
  · simp
  · rename_i h
    have ha := UScalar.cast_inBounds_spec .U64 x (by scalar_tac)
    rw [lift, WP.spec_ok] at ha
    simp only [lift, bind_ok, WP.spec_ok]
    intro w hw
    cases hw
    exact ha

/-- A limit price is the nearest cent to the mark times the factor, and is
never zero. -/
theorem limit_price_spec (mark : U128) (ms : U32) (factor : U128) (fs : U32) :
    limit_price mark ms factor fs ⦃ r => ∀ l, r = some l →
      Cents (mark.val * factor.val) (ms.val + fs.val) l.val ∧ 0 < l.val ⦄ := by
  unfold limit_price
  simp only [lift, bind_ok]
  cases hp : mark.checked_mul factor with
  | none => simp
  | some product =>
    simp only
    cases hs : ms.checked_add fs with
    | none => simp
    | some scale =>
      simp only
      apply WP.spec_bind (Rounding.units_spec product scale 2#u32 false)
      rintro (_|cents) hc
      · simp
      · simp only
        apply WP.spec_bind (narrow_spec cents)
        rintro (_|c) hn
        · simp
        · simp only
          have hv := hn c rfl
          have hcc := hc cents rfl
          rw [times128 hp, plus32 hs] at hcc
          split
          · simp
          · rename_i nz
            simp only [WP.spec_ok]
            intro l hl
            cases hl
            refine ⟨by simpa [hv] using hcc, ?_⟩
            have : c.val ≠ 0 := fun h => nz (UScalar.eq_of_val_eq (by rw [h]; rfl))
            omega

/-- Every figure of a priced purchase is the stated function of the share
count and the quote, each rounded once. -/
theorem price_spec (q : Quote) (c : Charges) (n : U64) :
    price q c n ⦃ r => ∀ row s, r = some (row, s) →
      row.security = q.security ∧ row.shares.val = n.val * c.unit.val ∧
      Cents (n.val * q.mark.val) q.mark_scale.val row.marked.val ∧
      row.limit.val = n.val * q.limit.val ∧
      Cents (max c.minimum.val (c.per_share.val * n.val)) c.fee_scale.val row.commission.val ∧
      Cents (c.spread.val * n.val * q.mark.val) (c.spread_scale.val + q.mark_scale.val) s.val ∧
      row.cad_basis = none ⦄ := by
  unfold price
  step with UScalar.cast_inBounds_spec .U128 n (by scalar_tac) as ⟨w, hw⟩
  simp only [lift, bind_ok]
  cases h1 : q.mark.checked_mul w with
  | none => simp
  | some value =>
  simp only
  apply WP.spec_bind (Rounding.units_spec value q.mark_scale 2#u32 false)
  rintro (_|marked) hm
  · simp
  simp only
  apply WP.spec_bind (narrow_spec marked)
  rintro (_|marked1) hm1
  · simp
  simp only
  cases h3 : q.limit.checked_mul n with
  | none => simp
  | some limit =>
  simp only
  cases h4 : c.per_share.checked_mul w with
  | none => simp
  | some per =>
  simp only
  obtain ⟨fee, hfee, hfv⟩ : ∃ fee : U128, (if per > c.minimum then Result.ok per else Result.ok c.minimum) = Result.ok fee ∧
      fee.val = max c.minimum.val per.val := by
    by_cases hg : per > c.minimum
    · refine ⟨per, by simp [hg], ?_⟩
      have : c.minimum.val < per.val := hg
      omega
    · refine ⟨c.minimum, by simp [hg], ?_⟩
      have : ¬ c.minimum.val < per.val := hg
      omega
  rw [hfee]
  simp only [bind_ok]
  apply WP.spec_bind (Rounding.units_spec fee c.fee_scale 2#u32 false)
  rintro (_|commission) hc
  · simp
  simp only
  apply WP.spec_bind (narrow_spec commission)
  rintro (_|commission1) hc1
  · simp
  simp only
  cases h7 : c.spread.checked_mul value with
  | none => simp
  | some weighted =>
  simp only
  cases h8 : c.spread_scale.checked_add q.mark_scale with
  | none => simp
  | some scale =>
  simp only
  apply WP.spec_bind (Rounding.units_spec weighted scale 2#u32 false)
  rintro (_|spread) hs
  · simp
  simp only
  apply WP.spec_bind (narrow_spec spread)
  rintro (_|spread1) hs1
  · simp
  simp only
  cases h11 : n.checked_mul c.unit with
  | none => simp
  | some book =>
  simp only [WP.spec_ok]
  rintro row s e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have vm := times128 h1
  have vl := times64 h3
  have vp := times128 h4
  have vw := times128 h7
  have vb := times64 h11
  have vsc := plus32 h8
  have a1 := hm marked rfl
  have a2 := hm1 marked1 rfl
  have a3 := hc commission rfl
  have a4 := hc1 commission1 rfl
  have a5 := hs spread rfl
  have a6 := hs1 spread1 rfl
  refine ⟨rfl, by simpa [Nat.mul_comm] using vb, ?_, by simpa [Nat.mul_comm] using vl, ?_, ?_, rfl⟩
  · simp only [Cents] at a1 ⊢
    rw [a2, vm, hw, Nat.mul_comm] at *
    simpa [a2, vm, hw, Nat.mul_comm] using a1
  · simp only [Cents] at a3 ⊢
    rw [a4, hfv, vp, hw] at *
    simpa [Nat.mul_comm] using a3
  · simp only [Cents] at a5 ⊢
    rw [a6, vw, vm, hw, vsc] at *
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using a5

private theorem add64_some (x y : U64) (h : x.val + y.val ≤ U64.max) :
    ∃ z, x.checked_add y = some z ∧ z.val = x.val + y.val := by
  have spec := U64.checked_add_bv_spec x y
  cases eq : x.checked_add y with
  | none => rw [eq] at spec; simp only at spec; omega
  | some z => rw [eq] at spec; exact ⟨z, rfl, spec.2.1⟩

private theorem add64_none {x y : U64} (h : x.checked_add y = none) : U64.max < x.val + y.val := by
  have spec := U64.checked_add_bv_spec x y
  rw [h] at spec
  exact spec

private theorem sub64_some (x y : U64) (h : y.val ≤ x.val) :
    ∃ z, x.checked_sub y = some z ∧ z.val = x.val - y.val := by
  have spec := U64.checked_sub_bv_spec x y
  cases eq : x.checked_sub y with
  | none => rw [eq] at spec; simp only at spec; omega
  | some z => rw [eq] at spec; exact ⟨z, rfl, spec.2.1⟩

private theorem sub64_none {x y : U64} (h : x.checked_sub y = none) : x.val < y.val := by
  have spec := U64.checked_sub_bv_spec x y
  rw [h] at spec
  exact spec

/-- What a purchase takes from either cash view: the larger of its marked and
limit amounts, its commission and its spread. -/
def amount (row : books.broker_cash.Purchase) (spread : U64) : ℕ :=
  max row.marked.val row.limit.val + row.commission.val + spread.val

/-- The cost is the purchase amount when it fits in 64 bits, and none otherwise. -/
theorem cost_spec (row : books.broker_cash.Purchase) (spread : U64) :
    cost row spread ⦃ r => (∀ t, r = some t → t.val = amount row spread) ∧
      (amount row spread ≤ U64.max → ∃ t, r = some t) ⦄ := by
  unfold cost
  obtain ⟨held, hh, hv⟩ : ∃ held : U64, (if row.marked > row.limit then Result.ok row.marked
      else Result.ok row.limit) = Result.ok held ∧ held.val = max row.marked.val row.limit.val := by
    by_cases hg : row.marked > row.limit
    · refine ⟨row.marked, by simp [hg], ?_⟩
      have : row.limit.val < row.marked.val := hg
      omega
    · refine ⟨row.limit, by simp [hg], ?_⟩
      have : ¬ row.limit.val < row.marked.val := hg
      omega
  rw [hh]
  simp only [bind_ok, lift]
  cases h1 : held.checked_add row.commission with
  | none =>
    have := add64_none h1
    simp only [WP.spec_ok]
    refine ⟨by simp, fun fits => ?_⟩
    simp only [amount] at fits
    omega
  | some w =>
    have vw := plus64 h1
    cases h2 : w.checked_add spread with
    | none =>
      have := add64_none h2
      simp only [WP.spec_ok, h2]
      refine ⟨by simp, fun fits => ?_⟩
      simp only [amount] at fits
      omega
    | some t =>
      have vt := plus64 h2
      simp only [WP.spec_ok, h2]
      refine ⟨fun u hu => ?_, fun _ => ⟨t, rfl⟩⟩
      cases hu
      simp only [amount]
      omega

/-- The commissions and the gross proceeds of the sale rows. -/
def fees (sales : Slice SaleRow) : ℕ := (sales.val.map (·.commission.val)).sum
def proceeds (sales : Slice SaleRow) : ℕ := (sales.val.map (·.gross.val)).sum

private theorem take_sum (l : List ℕ) (i : ℕ) (lt : i < l.length) :
    (l.take (i + 1)).sum = (l.take i).sum + l[i] := by
  rw [List.take_succ_eq_append_getElem lt]
  simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]

private theorem take_le (l : List ℕ) (i : ℕ) : (l.take i).sum ≤ l.sum := by
  have := List.sum_take_add_sum_drop l i
  omega

theorem buying_power_spec (opening prot : U64) (sales : Slice SaleRow) (spread : U64) :
    buying_power opening prot sales spread ⦃ r =>
      (∀ p, r = some p → p.val + prot.val + fees sales + spread.val =
        opening.val + proceeds sales ∧ opening.val + proceeds sales ≤ U64.max) ∧
      ((∃ p, r = some p) ↔ opening.val + proceeds sales ≤ U64.max ∧
        prot.val + fees sales + spread.val ≤ opening.val + proceeds sales) ⦄ := by
  have key : buying_power opening prot sales spread ⦃ r =>
      (∀ p, r = some p → p.val + prot.val + fees sales + spread.val =
        opening.val + proceeds sales ∧ opening.val + proceeds sales ≤ U64.max) ∧
      (r = none → ¬ (opening.val + proceeds sales ≤ U64.max ∧
        prot.val + fees sales + spread.val ≤ opening.val + proceeds sales)) ⦄ := by
    let gl := sales.val.map (·.gross.val)
    let cl := sales.val.map (·.commission.val)
    have gsum : proceeds sales = gl.sum := rfl
    have csum : fees sales = cl.sum := rfl
    unfold buying_power buying_power_loop
    apply loop.spec_decr_nat (measure := fun (_, _, i) => sales.val.length - i.val)
      (inv := fun (income, outgo, i) => i.val ≤ sales.val.length ∧
        income.val = opening.val + (gl.take i.val).sum ∧
        outgo.val = (cl.take i.val).sum)
    · rintro ⟨income, outgo, i⟩ ⟨le, inc, out⟩
      simp only
      simp only [buying_power_loop.body]
      split
      · have lt : i.val < sales.val.length := by scalar_tac
        have lg : i.val < gl.length := by simpa [gl] using lt
        have lc : i.val < cl.length := by simpa [cl] using lt
        step with Slice.index_usize_spec sales i lt as ⟨sr, hsr⟩
        have g1 : gl[i.val] = sr.gross.val := by simp [gl, hsr]
        have c1 : cl[i.val] = sr.commission.val := by simp [cl, hsr]
        have tg := take_sum gl i.val lg
        have tc := take_sum cl i.val lc
        have lg' := take_le gl (i.val + 1)
        have lc' := take_le cl (i.val + 1)
        simp only [lift, bind_ok]
        cases h1 : income.checked_add sr.gross with
        | none =>
          have := add64_none h1
          simp only [WP.spec_ok]
          refine ⟨by simp, fun _ => ?_⟩
          rw [gsum]
          omega
        | some next =>
          have vn := plus64 h1
          cases h2 : outgo.checked_add sr.commission with
          | none =>
            have := add64_none h2
            simp only [WP.spec_ok]
            refine ⟨by simp, fun _ => ?_⟩
            rw [gsum, csum]
            omega
          | some next1 =>
            have vn1 := plus64 h2
            simp only
            step as ⟨j, hj⟩
            refine ⟨by omega, ?_, ?_, by omega⟩
            · rw [hj]; omega
            · rw [hj]; omega
      · have he : i.val = sales.val.length := by scalar_tac
        have eg : (gl.take i.val).sum = gl.sum := by rw [List.take_of_length_le (by simp [gl, he])]
        have ec : (cl.take i.val).sum = cl.sum := by rw [List.take_of_length_le (by simp [cl, he])]
        rw [eg] at inc
        rw [ec] at out
        simp only [lift, bind_ok]
        cases h1 : outgo.checked_add spread with
        | none =>
          have := add64_none h1
          simp only [WP.spec_ok]
          refine ⟨by simp, fun _ => ?_⟩
          rw [gsum, csum]
          omega
        | some o1 =>
          have v1 := plus64 h1
          cases h2 : o1.checked_add prot with
          | none =>
            have := add64_none h2
            simp only [h2, WP.spec_ok]
            refine ⟨by simp, fun _ => ?_⟩
            rw [gsum, csum]
            omega
          | some o2 =>
            have v2 := plus64 h2
            simp only [h2]
            by_cases ge : o2.val ≤ income.val
            · obtain ⟨d, hd, vd⟩ := sub64_some income o2 ge
              simp only [hd, WP.spec_ok]
              refine ⟨fun p hp => ?_, by simp⟩
              cases hp
              rw [gsum, csum]
              have := income.hSize
              scalar_tac
            · have : income.checked_sub o2 = none := by
                cases hq : income.checked_sub o2 with
                | none => rfl
                | some z => have := (U64.checked_sub_bv_spec income o2); rw [hq] at this; omega
              simp only [this, WP.spec_ok]
              refine ⟨by simp, fun _ => ?_⟩
              rw [gsum, csum]
              omega
    · simp
  apply WP.spec_mono key
  intro r ⟨some_eq, none_eq⟩
  refine ⟨some_eq, ⟨fun ⟨p, hp⟩ => ?_, fun ⟨fits, ok⟩ => ?_⟩⟩
  · have := some_eq p hp
    omega
  · cases r with
    | none => exact absurd ⟨fits, ok⟩ (none_eq rfl)
    | some p => exact ⟨p, rfl⟩

private theorem ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ r => p r ⦄) :
    ∃ v, m = .ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => simp at h

/-- What a sized purchase leaves of the power: exactly the power minus the
purchase amount, and only when the amount is within the power. -/
theorem remaining_spec (power : U64) (b : Bought) :
    remaining power b ⦃ r =>
      (∀ p, r = some p ↔ amount b.row b.spread ≤ power.val ∧
        p.val + amount b.row b.spread = power.val) ∧
      (amount b.row b.spread ≤ power.val → ∃ p, r = some p) ⦄ := by
  unfold remaining
  apply WP.spec_bind (cost_spec b.row b.spread)
  rintro (_|t) ⟨ht, hfit⟩
  · simp only [WP.spec_ok]
    have := power.hSize
    have : ¬ amount b.row b.spread ≤ power.val := fun h => by
      obtain ⟨t, ht⟩ := hfit (by scalar_tac)
      cases ht
    refine ⟨fun p => ?_, fun h => absurd h this⟩
    simp [this]
  · have hv := ht t rfl
    simp only
    by_cases h : t.val ≤ power.val
    · obtain ⟨d, hd, vd⟩ := sub64_some power t h
      simp only [hd, WP.spec_ok]
      refine ⟨fun p => ?_, fun _ => ⟨d, rfl⟩⟩
      constructor
      · intro hp
        cases hp
        omega
      · rintro ⟨_, e⟩
        have : p.val = d.val := by omega
        rw [UScalar.eq_of_val_eq this]
    · have : power.checked_sub t = none := by
        cases hq : power.checked_sub t with
        | none => rfl
        | some z => have := (U64.checked_sub_bv_spec power t); rw [hq] at this; omega
      simp only [this, WP.spec_ok]
      refine ⟨fun p => ?_, fun h' => absurd (by omega) h⟩
      simp only [reduceCtorEq, false_iff, not_and]
      intro; omega

private theorem size_loop_spec (power : U64) (i : Usize) (i1 : U128) (i2 : U32) (i3 : U64)
    (n : U64) (c : Charges) (n1 : U64) (le : n1.val ≤ n.val) :
    size_loop power i i1 i2 i3 n c n1 ⦃ r => ∀ b, r = some b →
      b.shares.val ≤ n.val ∧
      ((b.shares.val = 0 ∧ b.spread.val = 0 ∧ b.row.marked.val = 0 ∧ b.row.limit.val = 0 ∧
        b.row.commission.val = 0 ∧ b.row.shares.val = 0) ∨
       (0 < b.shares.val ∧
        price { security := i, mark := i1, mark_scale := i2, limit := i3, most := n } c b.shares
          = .ok (some (b.row, b.spread)) ∧
        amount b.row b.spread ≤ power.val)) ⦄ := by
  unfold size_loop
  apply loop.spec_decr_nat (measure := fun n1 => n1.val)
    (inv := fun n1 => n1.val ≤ n.val)
  · intro n1 le
    simp only [size_loop.body]
    split
    · rename_i pos
      obtain ⟨o, ho, hpo⟩ := ok_of_spec
        (price_spec { security := i, mark := i1, mark_scale := i2, limit := i3, most := n } c n1)
      rw [ho]
      simp only [bind_ok]
      rcases o with _ | ⟨row, spread⟩
      · dsimp only
        simp only [WP.spec_ok]
        intro b hb
        exact absurd hb (by simp)
      · dsimp only
        refine WP.spec_bind (cost_spec row spread) ?_
        rintro (_|total1) hco
        · simp only [WP.spec_ok]
          intro b hb
          exact absurd hb (by simp)
        · have hv := hco.1 total1 rfl
          simp only
          split
          · rename_i fits
            simp only [WP.spec_ok]
            intro b hb
            cases hb
            refine ⟨le, Or.inr ⟨by scalar_tac, ho, ?_⟩⟩
            have : total1.val ≤ power.val := fits
            show amount row spread ≤ power.val
            omega
          · rename_i fits
            have gt : 0 < n1.val := by scalar_tac
            step with U64.sub_spec (x := n1) (y := 1#u64) (by scalar_tac) as ⟨n2, hn2⟩
            refine ⟨by scalar_tac, by scalar_tac⟩
    · simp only [WP.spec_ok]
      intro b hb
      cases hb
      exact ⟨by simp, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact le

/-- A sized purchase wants no more than `most` shares. It is either the empty
row, or the priced row of that many shares, which costs no more than the power. -/
theorem size_spec (power : U64) (q : Quote) (c : Charges) :
    size power q c ⦃ r => ∀ b, r = some b →
      b.shares.val ≤ q.most.val ∧
      ((b.shares.val = 0 ∧ b.spread.val = 0 ∧ b.row.marked.val = 0 ∧ b.row.limit.val = 0 ∧
        b.row.commission.val = 0 ∧ b.row.shares.val = 0) ∨
       (0 < b.shares.val ∧ price q c b.shares = .ok (some (b.row, b.spread)) ∧
        amount b.row b.spread ≤ power.val)) ⦄ := by
  unfold size
  split
  · simp
  · rename_i nz
    have pos : q.limit.val ≠ 0 := fun h => nz (UScalar.eq_of_val_eq (by rw [h]; rfl))
    step with U64.div_spec power pos as ⟨n, hn⟩
    obtain ⟨n1, h1, v1⟩ : ∃ n1 : U64, (if n > q.most then Result.ok q.most else Result.ok n) =
        Result.ok n1 ∧ n1.val ≤ q.most.val := by
      by_cases hg : n > q.most
      · exact ⟨q.most, by simp [hg], le_refl _⟩
      · exact ⟨n, by simp [hg], by have : ¬ q.most.val < n.val := hg; omega⟩
    rw [h1]
    simp only [bind_ok]
    exact size_loop_spec power q.security q.mark q.mark_scale q.limit q.most c n1 v1

/-- Funds sized one after another: each is sized on the power the earlier
ones left, and the power that is left is what `remaining` returns. -/
inductive Chain (c : Charges) : U64 → List Bought → Prop where
  | nil (power : U64) : Chain c power []
  | cons (power : U64) (q : Quote) (b : Bought) (next : U64) (rest : List Bought) :
      size power q c = .ok (some b) → remaining power b = .ok (some next) →
      Chain c next rest → Chain c power (b :: rest)

/-- The purchase row agrees with a sized purchase in the figures the cash
views read. Its security and its Canadian basis are free. -/
def Agrees (p : books.broker_cash.Purchase) (b : Bought) : Prop :=
  p.shares = b.row.shares ∧ p.marked = b.row.marked ∧ p.limit = b.row.limit ∧
    p.commission = b.row.commission

/-- The sized purchases the rule posts: those with at least one share. -/
def posted (bs : List Bought) : List Bought := bs.filter fun b => decide (0 < b.shares.val)

private def cost_of (b : Bought) : ℕ := amount b.row b.spread

private theorem chain_le {c : Charges} {power : U64} {bs : List Bought} (h : Chain c power bs) :
    (bs.map cost_of).sum ≤ power.val := by
  induction h with
  | nil power => simp
  | cons power q b next rest _ hr _ ih =>
    have spec := remaining_spec power b
    rw [hr, WP.spec_ok] at spec
    have := (spec.1 next).mp rfl
    simp only [List.map_cons, List.sum_cons, cost_of]
    omega

private theorem posted_le (bs : List Bought) :
    ((posted bs).map cost_of).sum ≤ (bs.map cost_of).sum := by
  induction bs with
  | nil => simp [posted]
  | cons b rest ih =>
    simp only [posted, List.filter_cons] at ih ⊢
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega

private theorem parts_le (L : List Bought) :
    (L.map (·.row.limit.val)).sum + (L.map (·.row.commission.val)).sum +
      (L.map (·.spread.val)).sum ≤ (L.map cost_of).sum ∧
    (L.map (·.row.marked.val)).sum + (L.map (·.row.commission.val)).sum +
      (L.map (·.spread.val)).sum ≤ (L.map cost_of).sum := by
  induction L with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, List.sum_cons, cost_of, amount]
    omega

private theorem agrees_sums {buys : List books.broker_cash.Purchase} {bs : List Bought}
    (h : List.Forall₂ Agrees buys bs) :
    (buys.map (·.marked.val)).sum = (bs.map (·.row.marked.val)).sum ∧
    (buys.map (·.limit.val)).sum = (bs.map (·.row.limit.val)).sum ∧
    (buys.map (·.commission.val)).sum = (bs.map (·.row.commission.val)).sum := by
  induction h with
  | nil => simp
  | cons ha _ ih =>
    obtain ⟨_, hm, hl, hc⟩ := ha
    simp only [List.map_cons, List.sum_cons, hm, hl, hc]
    omega

/-- The totals of a plan are the sums over its rows. -/
private theorem plan_totals (m l : Usize) (day : U64) (sales : Slice SaleRow)
    (buys : Slice books.broker_cash.Purchase) (spread : U64) (r : Plan)
    (room : 2 * sales.val.length + 2 * buys.val.length + 4 ≤ Usize.max)
    (built : plan m l day sales buys spread = .ok (some r)) :
    r.gross.val = proceeds sales ∧ r.marked.val = (buys.val.map (·.marked.val)).sum ∧
    r.limits.val = (buys.val.map (·.limit.val)).sum ∧
    r.commissions.val = fees sales + (buys.val.map (·.commission.val)).sum := by
  have key := plan_spec 0 (Date.mk 2026 12 31) m l day sales buys spread room
  rw [built, WP.spec_ok] at key
  obtain ⟨_, g, mk, lm, cm⟩ := key
  simp only [basket, List.map_map, Function.comp_def, sale, purchase] at g mk lm cm
  exact ⟨by simpa [proceeds] using g, mk, lm, by simpa [fees] using cm⟩

/-- **The purchases are funded.** Size the funds in a chain from the buying
power. Post the rows with at least one share, and pay the spreads. Then the
limit amounts, the marked amounts, all commissions, all spreads and the
protected cash together come to no more than the opening cash plus the gross
sales. -/
theorem purchases_funded (opening prot : U64) (sales : Slice SaleRow) (s₁ power : U64)
    (c : Charges) (bs : List Bought) (m l : Usize) (day : U64)
    (buys : Slice books.broker_cash.Purchase) (spread : U64) (r : Plan)
    (room : 2 * sales.val.length + 2 * buys.val.length + 4 ≤ Usize.max)
    (hp : buying_power opening prot sales s₁ = .ok (some power))
    (chain : Chain c power bs)
    (agree : List.Forall₂ Agrees buys.val (posted bs))
    (hs : spread.val = s₁.val + ((posted bs).map (·.spread.val)).sum)
    (built : plan m l day sales buys spread = .ok (some r)) :
    r.limits.val + r.commissions.val + spread.val + prot.val ≤ opening.val + r.gross.val ∧
    r.marked.val + r.commissions.val + spread.val + prot.val ≤ opening.val + r.gross.val := by
  have bp := buying_power_spec opening prot sales s₁
  rw [hp, WP.spec_ok] at bp
  have eq := (bp.1 power rfl).1
  have total := chain_le chain
  have chosen := posted_le bs
  have parts := parts_le (posted bs)
  obtain ⟨g, mk, lm, cm⟩ := plan_totals m l day sales buys spread r room built
  obtain ⟨am, al, ac⟩ := agrees_sums agree
  obtain ⟨p1, p2⟩ := parts
  constructor <;> omega

/-- If the books reconcile and the protected cash is the lower of the two
ceilings, the closing balance keeps the reserve. -/
theorem reserve_kept (opening prot : U64) (sales : Slice SaleRow) (s₁ power : U64)
    (c : Charges) (bs : List Bought) (m l : Usize) (day : U64)
    (buys : Slice books.broker_cash.Purchase) (spread : U64) (r : Plan)
    (room : 2 * sales.val.length + 2 * buys.val.length + 4 ≤ Usize.max)
    (hp : buying_power opening prot sales s₁ = .ok (some power))
    (chain : Chain c power bs)
    (agree : List.Forall₂ Agrees buys.val (posted bs))
    (hs : spread.val = s₁.val + ((posted bs).map (·.spread.val)).sum)
    (built : plan m l day sales buys spread = .ok (some r))
    (closing openingCeiling requestedCeiling : U64)
    (balanced : reconciles opening r.gross r.limits r.commissions spread closing = .ok true)
    (protects : prot.val = min openingCeiling.val requestedCeiling.val) :
    keeps_reserve openingCeiling requestedCeiling closing = .ok true := by
  have funded := purchases_funded opening prot sales s₁ power c bs m l day buys spread r room hp
    chain agree hs built
  have spec := BrokerCash.funded_iff opening r.gross r.limits r.commissions spread closing
    openingCeiling requestedCeiling balanced
  obtain ⟨v, hv, iff⟩ := ok_of_spec spec
  rw [hv]
  have : v = true := iff.mpr (by omega)
  rw [this]

private theorem clipped (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  unfold core.num.U64.saturating_sub UScalar.saturating_sub
  simp only [UScalar.val]
  rw [BitVec.toNat_ofNat, Nat.max_eq_right (Nat.zero_le _)]
  apply Nat.mod_eq_of_lt
  exact lt_of_le_of_lt (Nat.sub_le _ _) x.bv.isLt

/-- The sale loop reports a result when the sums of the gross proceeds and
the commissions fit. -/
private theorem sales_fits (m l : Usize) (sales : Slice SaleRow)
    (room : 2 * sales.val.length + 2 ≤ Usize.max)
    (hg : proceeds sales ≤ U64.max) (hf : fees sales ≤ U64.max) :
    sales_at m l sales ⦃ r => ∃ calls gross charges, r = some (calls, gross, charges) ∧
      calls.val.length = 2 * sales.val.length + 2 ∧ gross.val = proceeds sales ∧
      charges.val = fees sales ⦄ := by
  let gl := sales.val.map (·.gross.val)
  let cl := sales.val.map (·.commission.val)
  have gsum : proceeds sales = gl.sum := rfl
  have csum : fees sales = cl.sum := rfl
  unfold sales_at sales_at_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, i) => sales.val.length - i.val)
    (inv := fun (calls, gross, fees, deferred, i) =>
      i.val ≤ sales.val.length ∧ calls.val.length = 2 * i.val ∧
      gross.val = (gl.take i.val).sum ∧ fees.val = (cl.take i.val).sum ∧
      deferred.val ≤ (cl.take i.val).sum)
  · rintro ⟨calls, gross, charges, deferred, i⟩ ⟨bound, len, g, f, d⟩
    simp only
    simp only [sales_at_loop.body]
    split
    · have lt : i.val < sales.val.length := by scalar_tac
      have lg : i.val < gl.length := by simpa [gl] using lt
      have lc : i.val < cl.length := by simpa [cl] using lt
      step with Slice.index_usize_spec sales i lt as ⟨s, eq⟩
      have g1 : gl[i.val] = s.gross.val := by simp [gl, eq]
      have c1 : cl[i.val] = s.commission.val := by simp [cl, eq]
      have tg := take_sum gl i.val lg
      have tc := take_sum cl i.val lc
      have lg' := take_le gl (i.val + 1)
      have lc' := take_le cl (i.val + 1)
      simp only [lift]
      step with alloc.vec.Vec.push_spec calls _ (by omega) as ⟨a, ha⟩
      step with alloc.vec.Vec.push_spec a _ (by simp [ha]; omega) as ⟨b, hb⟩
      obtain ⟨n1, h1, v1⟩ := add64_some gross s.gross (by omega)
      obtain ⟨n2, h2, v2⟩ := add64_some charges s.commission (by omega)
      simp only [h1, h2]
      have sat := clipped s.commission s.gross
      obtain ⟨n3, h3, v3⟩ := add64_some deferred
        (core.num.U64.saturating_sub s.commission s.gross) (by omega)
      simp only [h3]
      step as ⟨k, hk⟩
      refine ⟨by omega, by simp [hb, ha, len]; omega, ?_, ?_, ?_, by omega⟩
      · rw [hk, v1]; omega
      · rw [hk, v2]; omega
      · rw [hk, v3]; omega
    · have he : i.val = sales.val.length := by scalar_tac
      step with alloc.vec.Vec.push_spec calls _ (by omega) as ⟨a, ha⟩
      step with alloc.vec.Vec.push_spec a _ (by simp [ha]; omega) as ⟨b, hb⟩
      refine ⟨b, gross, charges, rfl, by simp [hb, ha, len]; exact he, ?_, ?_⟩
      · rw [g, he, gsum, List.take_of_length_le (by simp [gl])]
      · rw [f, he, csum, List.take_of_length_le (by simp [cl])]
  · simp

private theorem costs_fit (p : books.broker_cash.Purchase) (base : alloc.vec.Vec U64)
    (one : base.val.length = 1) :
    (match p.cad_basis with
     | none => Result.ok base
     | some cad => do
       let a ← base.push cad
       let b ← a.push cad
       b.push cad) ⦃ _ => True ⦄ := by
  split
  · simp
  · next cad h =>
    step with alloc.vec.Vec.push_spec base cad (by scalar_tac) as ⟨a, ha⟩
    step with alloc.vec.Vec.push_spec a cad (by simp [ha, one]; scalar_tac) as ⟨b, hb⟩
    step with alloc.vec.Vec.push_spec b cad (by simp [hb, ha, one]; scalar_tac) as ⟨c, hc⟩

/-- The plan builder reports a plan when every sum it forms fits. -/
private theorem plan_fits (m l : Usize) (day : U64) (sales : Slice SaleRow)
    (buys : Slice books.broker_cash.Purchase) (spread : U64)
    (room : 2 * sales.val.length + 2 * buys.val.length + 4 ≤ Usize.max)
    (hg : proceeds sales ≤ U64.max)
    (hf : fees sales + (buys.val.map (·.commission.val)).sum ≤ U64.max)
    (hm : (buys.val.map (·.marked.val)).sum + (buys.val.map (·.commission.val)).sum ≤ U64.max)
    (hl : (buys.val.map (·.limit.val)).sum + (buys.val.map (·.commission.val)).sum ≤ U64.max) :
    plan m l day sales buys spread ⦃ r => ∃ x, r = some x ⦄ := by
  let ml := buys.val.map (·.marked.val)
  let ll := buys.val.map (·.limit.val)
  let kl := buys.val.map (·.commission.val)
  unfold plan
  step with sales_fits m l sales (by omega) hg (by omega) as ⟨result, start, gross, charges, hr, n, g, f⟩
  subst hr
  simp only
  simp only [plan_loop]
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, j) => buys.val.length - j.val)
    (inv := fun (calls, fees, marked, reserved, j) =>
      j.val ≤ buys.val.length ∧ calls.val.length = start.val.length + 2 * j.val ∧
      fees.val = charges.val + (kl.take j.val).sum ∧
      marked.val = (ml.take j.val).sum ∧ reserved.val = (ll.take j.val).sum)
  · rintro ⟨calls, fees, marked, reserved, j⟩ ⟨bound, len, f1, u, v⟩
    simp only [plan_loop.body]
    split
    · have lt : j.val < buys.val.length := by scalar_tac
      have lm : j.val < ml.length := by simpa [ml] using lt
      have ll' : j.val < ll.length := by simpa [ll] using lt
      have lk : j.val < kl.length := by simpa [kl] using lt
      step with Slice.index_usize_spec buys j lt as ⟨p, eq⟩
      have m1 : ml[j.val] = p.marked.val := by simp [ml, eq]
      have l1 : ll[j.val] = p.limit.val := by simp [ll, eq]
      have k1 : kl[j.val] = p.commission.val := by simp [kl, eq]
      have tm := take_sum ml j.val lm
      have tl := take_sum ll j.val ll'
      have tk := take_sum kl j.val lk
      have lm' := take_le ml (j.val + 1)
      have ll'' := take_le ll (j.val + 1)
      have lk' := take_le kl (j.val + 1)
      simp only [lift]
      obtain ⟨paid, hp, vp⟩ := add64_some p.marked p.commission (by simp only [ml, ll, kl] at *; omega)
      obtain ⟨atLimit, hl', vl⟩ := add64_some p.limit p.commission (by simp only [ml, ll, kl] at *; omega)
      simp only [hp, hl']
      step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new U64) paid (by simp; scalar_tac) as ⟨base, base_eq⟩
      refine WP.spec_bind (costs_fit p base (by simp [base_eq])) ?_
      intro basis _
      step with alloc.vec.Vec.push_spec calls _ (by omega) as ⟨a, ha⟩
      step with alloc.vec.Vec.push_spec a _ (by simp [ha]; omega) as ⟨b, hb⟩
      obtain ⟨n1, h1, v1⟩ := add64_some marked p.marked (by simp only [ml, ll, kl] at *; omega)
      obtain ⟨n2, h2, v2⟩ := add64_some reserved p.limit (by simp only [ml, ll, kl] at *; omega)
      obtain ⟨n3, h3, v3⟩ := add64_some fees p.commission (by simp only [ml, ll, kl] at *; omega)
      simp only [h1, h2, h3]
      step as ⟨k, hk⟩
      refine ⟨by omega, by simp [hb, ha, len]; omega, ?_, ?_, ?_, by omega⟩
      · rw [hk, v3, f1]; omega
      · rw [hk, v1, u]; omega
      · rw [hk, v2, v]; omega
    · step with alloc.vec.Vec.push_spec calls _ (by omega) as ⟨a, ha⟩
      step with alloc.vec.Vec.push_spec a _ (by simp [ha]; omega) as ⟨b, hb⟩
      simp
  · simp

/-- **The plan exists.** Under the hypotheses of `purchases_funded`, apart
from the plan itself, `plan` returns a plan: no total overflows. -/
theorem plan_returns (opening prot : U64) (sales : Slice SaleRow) (s₁ power : U64)
    (c : Charges) (bs : List Bought) (m l : Usize) (day : U64)
    (buys : Slice books.broker_cash.Purchase) (spread : U64)
    (room : 2 * sales.val.length + 2 * buys.val.length + 4 ≤ Usize.max)
    (hp : buying_power opening prot sales s₁ = .ok (some power))
    (chain : Chain c power bs)
    (agree : List.Forall₂ Agrees buys.val (posted bs))
    (hs : spread.val = s₁.val + ((posted bs).map (·.spread.val)).sum) :
    ∃ r, plan m l day sales buys spread = .ok (some r) := by
  have bp := buying_power_spec opening prot sales s₁
  rw [hp, WP.spec_ok] at bp
  obtain ⟨eq, fit⟩ := bp.1 power rfl
  have total := chain_le chain
  have chosen := posted_le bs
  obtain ⟨p1, p2⟩ := parts_le (posted bs)
  obtain ⟨am, al, ac⟩ := agrees_sums agree
  have big := opening.hSize
  have pw := power.hSize
  have := plan_fits m l day sales buys spread room
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v, hv, x, hx⟩ := ok_of_spec this
  exact ⟨x, by rw [hv, hx]⟩

end Merrillfront.BrokerCash.Native
