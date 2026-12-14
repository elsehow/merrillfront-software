module

public import Merrillfront.Law.Engine.Proof.Readers
public import Merrillfront.Law.Engine.Proof.Stages
public import Merrillfront.Law.Engine.Proof.Carryover

/-!
# Whose return claims each person's gifts in Canada

The Rust's reading of whose return claims each person's gifts (`claimant`,
`partner_of`), of what each return may claim and claims (`own_gifts`,
`partner_gifts`, `claimed_gifts`), and its year of two people's gifts used by
one return (`forward_both`), are the specification's (`Returns.claimant`,
`Returns.partnerOf`, `Returns.ownGifts`, `Returns.partnerGifts`,
`Returns.claimedGifts`, `Forward.both`). What each person carries out of their
gifts is proved with Canada's returns (`Year.lean`, `gifts_out_spec`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-! ## Lists -/

@[step]
theorem zeros_spec (n : Usize) : taxes.returns.zeros n ⦃ r => nums r = List.replicate n.val 0 ⦄ := by
  unfold taxes.returns.zeros taxes.returns.zeros_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => n.val - i.val)
    (inv := fun (out, i) => i.val ≤ n.val ∧ nums out = List.replicate i.val 0)
  · rintro ⟨out, i⟩ ⟨le, out_eq⟩
    simp only
    unfold taxes.returns.zeros_loop.body
    split
    · have lt : i.val < n.val := by scalar_tac
      have len : out.val.length = i.val := by simpa [nums] using congrArg List.length out_eq
      have room : out.val.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec _ _ room as ⟨out1, out1_eq⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [nums_push _ _ _ out1_eq, out_eq, i1_eq, List.replicate_succ']
      rfl
    · have all : i.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [out_eq, all]
  · simp [nums]

theorem forward_zeros {v : alloc.vec.Vec U128} (h : nums v = List.replicate 5 0) : forward 5 v = .none 5 := by
  simp only [forward, Forward.none, h, Forward.mk.injEq]
  exact years_eq (by simp)

theorem schedule_tail_spec (l : alloc.vec.Vec U128) :
    taxes.schedule.tail l ⦃ r => nums r = (nums l).tail ⦄ := by
  unfold taxes.schedule.tail taxes.schedule.tail_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => l.length + 1 - i.val)
    (inv := fun (out, i) => 1 ≤ i.val ∧ i.val ≤ l.length + 1 ∧ out.length + 1 = i.val ∧
      nums out = ((nums l).take i.val).drop 1)
  · rintro ⟨out, i⟩ ⟨one, le, len, out_eq⟩
    simp only
    unfold taxes.schedule.tail_loop.body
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
      rw [out_eq, List.take_of_length_le (by simpa using all), List.drop_one]
  · refine ⟨by simp, by simp, by simp, by simp [nums]⟩

/-- **A year of two lists of amounts carried forward is the
specification's** (`Forward.both`), for five years carried on each, the lists
carried out five years long too. -/
theorem forward_both_spec (a b : alloc.vec.Vec U128) (room addedA addedB : U128) (la : a.length = 5)
    (lb : b.length = 5) (sa : (nums a).sum + addedA.val ≤ 2 ^ 60) (sb : (nums b).sum + addedB.val ≤ 2 ^ 60) :
    taxes.schedule.forward_both a b room addedA addedB ⦃ r =>
      (forward 5 r.1.1, forwardMoved r.1.2) =
          ((forward 5 a).both (forward 5 b) room.val addedA.val addedB.val).1 ∧
        (forward 5 r.2.1, forwardMoved r.2.2) =
          ((forward 5 a).both (forward 5 b) room.val addedA.val addedB.val).2 ∧
        r.1.1.length = 5 ∧ r.2.1.length = 5 ⦄ := by
  unfold taxes.schedule.forward_both
  have na : (nums a).length = 5 := by simpa using la
  have nb : (nums b).length = 5 := by simpa using lb
  have fa : (forward 5 a).left = nums a := years_eq na
  have fb : (forward 5 b).left = nums b := years_eq nb
  step with copy_list_spec a as ⟨ca, ca_eq⟩
  have spa : ca.val.length < Usize.max := by rw [ca_eq]; have : a.val.length = 5 := la; rw [this]; scalar_tac
  step with alloc.vec.Vec.push_spec _ _ spa as ⟨a1, a1_eq⟩
  step with copy_list_spec b as ⟨cb, cb_eq⟩
  have spb : cb.val.length < Usize.max := by rw [cb_eq]; have : b.val.length = 5 := lb; rw [this]; scalar_tac
  step with alloc.vec.Vec.push_spec _ _ spb as ⟨b1, b1_eq⟩
  have a1n : nums a1 = nums a ++ [addedA.val] := by rw [nums_push _ _ _ a1_eq]; simp [nums, ca_eq]
  have b1n : nums b1 = nums b ++ [addedB.val] := by rw [nums_push _ _ _ b1_eq]; simp [nums, cb_eq]
  step with absorb_both_spec true (room, 0#u128) a1 b1 as ⟨ra, rb, rooms, r_eq⟩
  rw [a1n, b1n] at r_eq
  have same : (nums a ++ [addedA.val]).length = (nums b ++ [addedB.val]).length := by simp [na, nb]
  have cons := absorbBoth_conserves true (room.val, 0) _ _ same
  have lens := absorbBoth_length true (room.val, 0) _ _ same
  have hra : nums ra = (absorbBoth true (room.val, 0) (nums a ++ [addedA.val]) (nums b ++ [addedB.val])).1.1 := by
    have := congrArg (·.1.1) r_eq; simpa using this
  have hrb : nums rb = (absorbBoth true (room.val, 0) (nums a ++ [addedA.val]) (nums b ++ [addedB.val])).1.2 := by
    have := congrArg (·.1.2) r_eq; simpa using this
  rw [← hra, ← hrb] at cons
  rw [← hra] at lens
  rw [← hrb] at lens
  step with schedule_tail_spec ra as ⟨ta, ta_eq⟩
  step with list_sum_spec a1 (by rw [a1n]; simp; scalar_tac) 0#usize as ⟨sa1, sa1_eq⟩
  step with list_sum_spec ra (by simp only [List.sum_append, List.sum_cons, List.sum_nil] at cons; scalar_tac) 0#usize
    as ⟨sra, sra_eq⟩
  step as ⟨ua, ua_eq⟩
  step as ⟨ea, ea_eq⟩
  step with schedule_tail_spec rb as ⟨tb, tb_eq⟩
  step with list_sum_spec b1 (by rw [b1n]; simp; scalar_tac) 0#usize as ⟨sb1, sb1_eq⟩
  step with list_sum_spec rb (by simp only [List.sum_append, List.sum_cons, List.sum_nil] at cons; scalar_tac) 0#usize
    as ⟨srb, srb_eq⟩
  step as ⟨ub, ub_eq⟩
  step as ⟨eb, eb_eq⟩
  simp only [List.drop_zero] at sa1_eq sra_eq sb1_eq srb_eq
  have lta : (nums ta).length = 5 := by rw [ta_eq]; simp [lens.1, na]
  have ltb : (nums tb).length = 5 := by rw [tb_eq]; simp [lens.2, nb]
  refine ⟨?_, ?_, by simpa using lta, by simpa using ltb⟩
  · simp only [Forward.both, forward, forwardMoved, years_eq na, years_eq nb, years_eq lta, Prod.mk.injEq,
      Forward.mk.injEq, Forward.Moved.mk.injEq, and_true]
    refine ⟨by rw [ta_eq, hra], ?_, by rw [ea_eq, hra]⟩
    rw [ua_eq, sa1_eq, sra_eq, a1n, hra]
    simp
  · simp only [Forward.both, forward, forwardMoved, years_eq na, years_eq nb, years_eq ltb, Prod.mk.injEq,
      Forward.mk.injEq, Forward.Moved.mk.injEq, and_true]
    refine ⟨by rw [tb_eq, hrb], ?_, by rw [eb_eq, hrb]⟩
    rw [ub_eq, sb1_eq, srb_eq, b1n, hrb]
    simp

/-! ## Whose return claims each person's gifts -/

section Setting

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}

theorem caView_eq (hd : (input x).Describes g us ca) (P : Fin x.people.length) :
    ca.view (g.facts P) = legal x.people.length (x.people.val[P.val]'(by simp)).canada_view := by
  rw [hd.facts]; exact hd.canadaView P

theorem claims_eq (hd : (input x).Describes g us ca) (P : Fin x.people.length) :
    g.claims P = giftClaim x.people.length (x.people.val[P.val]'(by simp)).claim := by
  rw [hd.claims]; rfl

theorem member_eq (hd : (input x).Describes g us ca) (P : Fin x.people.length) :
    (g.facts P).member = (x.people.val[P.val]'(by simp)).facts.member := by
  rw [hd.facts]; rfl

/-- Whether a spouse read from the Rust names `p`. -/
theorem names_spec {n : ℕ} (sp : Option Usize) (p : Fin n) (pu : Usize) (hp : pu.val = p.val)
    (valid : ∀ s, sp = some s → s.val < n) :
    taxes.returns.names sp pu ⦃ b => b = (sp.bind (person n) == some p) ⦄ := by
  unfold taxes.returns.names
  cases sp with
  | none => simp
  | some s =>
    have lt := valid s rfl
    simp only [WP.spec_ok, Option.bind_some, person, lt, ↓reduceDIte]
    have e : (s = pu) ↔ ((⟨s.val, lt⟩ : Fin n) = p) := by
      rw [Fin.ext_iff]
      constructor
      · intro h; simp only [h, hp]
      · intro h; simp only at h; scalar_tac
    by_cases h : (⟨s.val, lt⟩ : Fin n) = p
    · rw [h]; simp only [beq_self_eq_true, decide_eq_true_eq]; exact e.mpr h
    · have : (some (⟨s.val, lt⟩ : Fin n) == some p) = false := by simp [h]
      rw [this]; simp only [decide_eq_false_iff_not]; exact fun k => h (e.mp k)

theorem spouse_valid (hv : InputValid x) (P : Fin x.people.length) :
    ∀ s, (x.people.val[P.val]'(by simp)).canada_view.spouse = some s → s.val < x.people.length :=
  (hv.spouses _ (List.getElem_mem _)).2.2

/-- **Whether two people may claim each other's gifts** is the
specification's. -/
theorem gift_spouses_spec (hv : InputValid x) (hd : (input x).Describes g us ca) (p s : Fin x.people.length)
    (pu su : Usize) (hp : pu.val = p.val) (hs : su.val = s.val) :
    taxes.returns.gift_spouses x.people pu su ⦃ b => b = Returns.giftSpouses g ca p s ⦄ := by
  unfold taxes.returns.gift_spouses
  have plt : pu.val < x.people.length := by rw [hp]; exact p.isLt
  have slt : su.val < x.people.length := by rw [hs]; exact s.isLt
  step with alloc.vec.Vec.index_usize_spec x.people pu plt as ⟨a, a_eq⟩
  step with alloc.vec.Vec.index_usize_spec x.people su slt as ⟨b, b_eq⟩
  have ha : a = x.people.val[p.val]'(by simp) := by rw [a_eq]; simp [hp]
  have hb : b = x.people.val[s.val]'(by simp) := by rw [b_eq]; simp [hs]
  subst ha hb
  step with names_spec _ s su hs (spouse_valid hv p) as ⟨b1, b1_eq⟩
  have spec : Returns.giftSpouses g ca p s =
      (b1 && ((x.people.val[s.val]'(by simp)).canada_view.spouse.bind (person x.people.length) == some p) &&
        (x.people.val[p.val]'(by simp)).canada_view.taxes && (x.people.val[s.val]'(by simp)).canada_view.taxes &&
        (x.people.val[p.val]'(by simp)).facts.member && (x.people.val[s.val]'(by simp)).facts.member) := by
    simp only [Returns.giftSpouses, caView_eq hd, member_eq hd, legal, b1_eq]
  rw [spec]
  split
  · step with names_spec _ p pu hp (spouse_valid hv s) as ⟨b2, b2_eq⟩
    rw [← b2_eq]
    repeat' split
    all_goals simp_all
  · simp_all

/-- **Whose return claims a person's gifts** is the specification's. -/
theorem claimant_spec (hv : InputValid x) (hd : (input x).Describes g us ca) (q : Fin x.people.length) (qu : Usize)
    (hq : qu.val = q.val) :
    taxes.returns.claimant x.people qu ⦃ c => c.val = (Returns.claimant g ca q).val ⦄ := by
  unfold taxes.returns.claimant
  have qlt : qu.val < x.people.length := by rw [hq]; exact q.isLt
  step with alloc.vec.Vec.index_usize_spec x.people qu qlt as ⟨a, a_eq⟩
  have ha : a = x.people.val[q.val]'(by simp) := by rw [a_eq]; simp [hq]
  subst ha
  have hc := claims_eq hd q
  cases h : (x.people.val[q.val]'(by simp)).claim.claimed_by with
  | none =>
    simp only [WP.spec_ok, Returns.claimant, hc, giftClaim, h, Option.bind_none]
    exact hq
  | some s =>
    have slt : s.val < x.people.length := hv.claims _ (List.getElem_mem _) s h
    simp only
    step with gift_spouses_spec hv hd q ⟨s.val, slt⟩ qu s hq rfl as ⟨b, b_eq⟩
    have read : (g.claims q).claimedBy = some ⟨s.val, slt⟩ := by
      simp [hc, giftClaim, h, person, slt]
    simp only [Returns.claimant, read, ← b_eq]
    split <;> simp_all

/-- **The spouse whose gifts a return claims** is the specification's. -/
theorem partner_of_spec (hv : InputValid x) (hd : (input x).Describes g us ca) (c : Fin x.people.length) (cu : Usize)
    (hc : cu.val = c.val) :
    taxes.returns.partner_of x.people cu ⦃ o => o.bind (person x.people.length) = Returns.partnerOf g ca c ∧
      ∀ s, o = some s → s.val < x.people.length ⦄ := by
  unfold taxes.returns.partner_of
  have clt : cu.val < x.people.length := by rw [hc]; exact c.isLt
  step with alloc.vec.Vec.index_usize_spec x.people cu clt as ⟨a, a_eq⟩
  have ha : a = x.people.val[c.val]'(by simp) := by rw [a_eq]; simp [hc]
  subst ha
  have view := caView_eq hd c
  cases h : (x.people.val[c.val]'(by simp)).canada_view.spouse with
  | none =>
    simp only [WP.spec_ok, Returns.partnerOf, view, legal, h, Option.bind_none, Option.filter_none]
    simp
  | some s =>
    have slt : s.val < x.people.length := spouse_valid hv c s h
    have sp : (ca.view (g.facts c)).spouse = some ⟨s.val, slt⟩ := by simp [view, legal, h, person, slt]
    simp only
    split
    · rename_i ne
      step with claimant_spec hv hd ⟨s.val, slt⟩ s rfl as ⟨i, i_eq⟩
      have ne' : (⟨s.val, slt⟩ : Fin x.people.length) ≠ c := by
        intro e; rw [Fin.ext_iff] at e; simp only at e
        have : s = cu := by scalar_tac
        simp [this] at ne
      split
      · rename_i same
        have same' : Returns.claimant g ca ⟨s.val, slt⟩ = c := by
          apply Fin.ext; rw [← i_eq, same, hc]
        have nb : (⟨s.val, slt⟩ != c) = true := by simpa using ne'
        simp only [WP.spec_ok, Returns.partnerOf, sp, Option.filter_some, Option.bind_some, person, slt,
          ↓reduceDIte, same', nb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        exact ⟨trivial, fun t ht => by cases ht; exact slt⟩
      · rename_i differ
        have differ' : Returns.claimant g ca ⟨s.val, slt⟩ ≠ c := by
          intro e; rw [Fin.ext_iff] at e
          have : i = cu := by scalar_tac
          exact differ this
        simp [Returns.partnerOf, sp, Option.filter_some, ne', differ']
    · rename_i eq
      have eq' : (⟨s.val, slt⟩ : Fin x.people.length) = c := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at eq
        apply Fin.ext; simp only; rw [← hc, eq]
      simp [Returns.partnerOf, sp, Option.filter_some, eq']

/-! ## What each return may claim, and claims -/

/-- **Each person's list of payments, read**: the places of the payments to
and from each person in the year, among the payments, adding up to at most
2⁵⁰. -/
def PaidRepAt (x : taxes.returns.Input) (payments : alloc.vec.Vec taxes.Payment)
    (view : Fin x.people.length → List (Payment (Fin x.people.length) ℕ Item))
    (paid : alloc.vec.Vec (alloc.vec.Vec Usize)) : Prop :=
  ∀ q : Fin x.people.length, ∃ a, paid.val[q.val]? = some a ∧ (∀ i ∈ a.val, i.val < payments.length) ∧
    placesAs (personOr x.people.length q) payments a = view q ∧ total (view q) (·.amount) ≤ 2 ^ 50

abbrev PaidRep (x : taxes.returns.Input) := PaidRepAt x x.paid (Returns.paidTo (input x).year (input x).paid)

/-- **What each person carries of gifts**: five years, at most 2⁵⁰ added up. -/
def GiftsSmall (x : taxes.returns.Input) : Prop :=
  ∀ q : Fin x.people.length, (x.people.val[q.val]'(by simp)).carried.gifts.length = 5 ∧
    (nums (x.people.val[q.val]'(by simp)).carried.gifts).sum ≤ 2 ^ 50

/-- The Rust's gifts a return may claim of one person, read: what they carry
in, five years, and what they gave, each at most 2⁵⁰. -/
def GiftsRep (r : alloc.vec.Vec U128 × U128) (gq : Forward 5 × ℕ) : Prop :=
  forward 5 r.1 = gq.1 ∧ r.2.val = gq.2 ∧ r.1.length = 5 ∧ (nums r.1).sum ≤ 2 ^ 50 ∧ r.2.val ≤ 2 ^ 50

theorem GiftsRep.sum {r : alloc.vec.Vec U128 × U128} {gq : Forward 5 × ℕ} (h : GiftsRep r gq) :
    gq.1.left.sum = (nums r.1).sum := by
  rw [← h.1]; show (years 5 (nums r.1)).sum = _; rw [years_eq (by simpa using h.2.2.1)]

theorem giftsRep_none {v : alloc.vec.Vec U128} (h : nums v = List.replicate 5 0) :
    GiftsRep (v, 0#u128) (.none 5, 0) :=
  ⟨forward_zeros h, rfl, by simpa using congrArg List.length h, by simp [h], by simp⟩

/-- **The gifts of a person a return may claim** are the specification's. -/
theorem gifts_of_at_spec (payments : alloc.vec.Vec taxes.Payment)
    (view : Fin x.people.length → List (Payment (Fin x.people.length) ℕ Item)) (hgs : GiftsSmall x) {paid : alloc.vec.Vec (alloc.vec.Vec Usize)} (hp : PaidRepAt x payments view paid)
    (q : Fin x.people.length) (qu : Usize) (hq : qu.val = q.val) :
    taxes.returns.gifts_of x.people payments paid qu ⦃ r =>
      GiftsRep r (Returns.giftsOf (input x).carried view q) ⦄ := by
  unfold taxes.returns.gifts_of
  have qlt : qu.val < x.people.length := by rw [hq]; exact q.isLt
  step with alloc.vec.Vec.index_usize_spec x.people qu qlt as ⟨a, a_eq⟩
  have ha : a = x.people.val[q.val]'(by simp) := by rw [a_eq]; simp [hq]
  subst ha
  step with copy_list_spec _ as ⟨v, v_eq⟩
  obtain ⟨ps, hps, range, places, small⟩ := hp q
  obtain ⟨plt, hps⟩ := List.getElem?_eq_some_iff.mp hps
  have plt' : qu.val < paid.length := by rw [hq]; simpa using plt
  step with alloc.vec.Vec.index_usize_spec paid qu plt' as ⟨ps', ps'_eq⟩
  have : ps' = ps := by rw [ps'_eq, ← hps]; simp [hq]
  subst this
  have hb : (2 : ℕ) ^ 50 ≤ big := by simp [big]
  step with given_of_spec (personOr x.people.length q) payments ps' false range
    (by rw [places]; exact le_trans small hb) 0#usize
    as ⟨gv, gv_eq⟩
  have gv' : gv.val = Returns.givenOf (view q) false := by
    rw [gv_eq, List.drop_zero, ← places]; rfl
  have vn : nums v = nums (x.people.val[q.val]'(by simp)).carried.gifts := by simp [nums, v_eq]
  obtain ⟨five, sum⟩ := hgs q
  refine ⟨?_, gv', ?_, ?_, ?_⟩
  · show forward 5 v = forward 5 (x.people.val[q.val]'(by simp)).carried.gifts
    simp only [forward, vn]
  · have : v.val.length = 5 := by rw [v_eq]; exact five
    exact this
  · rw [vn]; exact sum
  · rw [gv']; exact le_trans (givenOf_le _ _) small

/-- **The gifts a return may claim of its own person** are the
specification's. -/
theorem own_gifts_at_spec (payments : alloc.vec.Vec taxes.Payment)
    (view : Fin x.people.length → List (Payment (Fin x.people.length) ℕ Item)) (hv : InputValid x) (hd : (input x).Describes g us ca) (hgs : GiftsSmall x)
    {paid : alloc.vec.Vec (alloc.vec.Vec Usize)} (hp : PaidRepAt x payments view paid) (c : Fin x.people.length) (cu : Usize)
    (hc : cu.val = c.val) :
    taxes.returns.own_gifts x.people payments paid cu ⦃ r =>
      GiftsRep r (Returns.ownGifts g ca (input x).carried view c) ⦄ := by
  unfold taxes.returns.own_gifts
  step with claimant_spec hv hd c cu hc as ⟨i, i_eq⟩
  split
  · rename_i same
    have same' : Returns.claimant g ca c = c := by apply Fin.ext; rw [← i_eq, same, hc]
    step with gifts_of_at_spec payments view hgs hp c cu hc as ⟨r, hr⟩
    have e : Returns.ownGifts g ca (input x).carried view c =
        Returns.giftsOf (input x).carried view c := by
      simp only [Returns.ownGifts, same', ↓reduceIte]; rfl
    rw [e]; exact hr
  · rename_i differ
    have differ' : Returns.claimant g ca c ≠ c := by
      intro e; rw [Fin.ext_iff] at e
      have : i = cu := by scalar_tac
      exact differ this
    step with zeros_spec 5#usize as ⟨v, v_eq⟩
    simp only [Returns.ownGifts, differ', ↓reduceIte]
    exact giftsRep_none v_eq

/-- **The gifts a return may claim of its person's spouse** are the
specification's. -/
theorem partner_gifts_at_spec (payments : alloc.vec.Vec taxes.Payment)
    (view : Fin x.people.length → List (Payment (Fin x.people.length) ℕ Item)) (hv : InputValid x) (hd : (input x).Describes g us ca) (hgs : GiftsSmall x)
    {paid : alloc.vec.Vec (alloc.vec.Vec Usize)} (hp : PaidRepAt x payments view paid) (c : Fin x.people.length) (cu : Usize)
    (hc : cu.val = c.val) :
    taxes.returns.partner_gifts x.people payments paid cu ⦃ r =>
      GiftsRep r (Returns.partnerGifts g ca (input x).carried view c) ⦄ := by
  unfold taxes.returns.partner_gifts
  step with partner_of_spec hv hd c cu hc as ⟨o, o_eq, o_lt⟩
  cases o with
  | none =>
    simp only [Option.bind_none] at o_eq
    step with zeros_spec 5#usize as ⟨v, v_eq⟩
    simp only [Returns.partnerGifts, ← o_eq, Option.elim_none]
    exact giftsRep_none v_eq
  | some s =>
    have slt := o_lt s rfl
    have read : Returns.partnerOf g ca c = some ⟨s.val, slt⟩ := by
      rw [← o_eq]; simp [person, slt]
    simp only
    step with gifts_of_at_spec payments view hgs hp ⟨s.val, slt⟩ s rfl as ⟨r, hr⟩
    have e : Returns.partnerGifts g ca (input x).carried view c =
        Returns.giftsOf (input x).carried view ⟨s.val, slt⟩ := by
      simp only [Returns.partnerGifts, read, Option.elim_some]; rfl
    rw [e]; exact hr

/-- **The gifts a return claims** are the specification's, at most 2⁵³. -/
theorem claimed_gifts_at_spec (payments : alloc.vec.Vec taxes.Payment)
    (view : Fin x.people.length → List (Payment (Fin x.people.length) ℕ Item)) (hv : InputValid x) (hd : (input x).Describes g us ca) (hgs : GiftsSmall x)
    {paid : alloc.vec.Vec (alloc.vec.Vec Usize)} (hp : PaidRepAt x payments view paid) (c : Fin x.people.length) (cu : Usize)
    (hc : cu.val = c.val) :
    taxes.returns.claimed_gifts x.people payments paid cu ⦃ r =>
      r.val = Returns.claimedGifts g ca (input x).carried view c ∧
        r.val ≤ 2 ^ 53 ⦄ := by
  unfold taxes.returns.claimed_gifts
  step with own_gifts_at_spec payments view hv hd hgs hp c cu hc as ⟨own, ho⟩
  step with partner_gifts_at_spec payments view hv hd hgs hp c cu hc as ⟨other, hot⟩
  obtain ⟨v, i⟩ := own
  obtain ⟨v1, i3⟩ := other
  have so := ho.2.2.2.1
  have so2 := ho.2.2.2.2
  have st := hot.2.2.2.1
  have st2 := hot.2.2.2.2
  simp only at so so2 st st2
  step with list_sum_spec v (by scalar_tac) 0#usize as ⟨i1, i1_eq⟩
  simp only [List.drop_zero] at i1_eq
  step as ⟨i2, i2_eq⟩
  step with list_sum_spec v1 (by scalar_tac) 0#usize as ⟨i4, i4_eq⟩
  simp only [List.drop_zero] at i4_eq
  step as ⟨i5, i5_eq⟩
  step as ⟨may, may_eq⟩
  have mayS : may.val = (Returns.ownGifts g ca (input x).carried view c).1.left.sum +
      (Returns.ownGifts g ca (input x).carried view c).2 +
      ((Returns.partnerGifts g ca (input x).carried view c).1.left.sum +
        (Returns.partnerGifts g ca (input x).carried view c).2) := by
    rw [ho.sum, hot.sum, ← ho.2.1, ← hot.2.1]
    simp only at *
    omega
  have clt : cu.val < x.people.length := by rw [hc]; exact c.isLt
  step with alloc.vec.Vec.index_usize_spec x.people cu clt as ⟨a, a_eq⟩
  have ha : a = x.people.val[c.val]'(by simp) := by rw [a_eq]; simp [hc]
  subst ha
  have hcl := claims_eq hd c
  cases h : (x.people.val[c.val]'(by simp)).claim.up_to with
  | none =>
    simp only [WP.spec_ok, Returns.claimedGifts, hcl, giftClaim, h, Option.map_none, Canada.claimedOf,
      Option.elim_none]
    exact ⟨mayS, by scalar_tac⟩
  | some u =>
    simp only
    step as ⟨r, r_eq⟩
    simp only [Returns.claimedGifts, hcl, giftClaim, h, Option.map_some, Canada.claimedOf, Option.elim_some]
    rw [← mayS]
    exact ⟨r_eq, by rw [r_eq]; have := Nat.min_le_right u.val may.val; scalar_tac⟩

theorem gifts_of_spec (hgs : GiftsSmall x) {paid : alloc.vec.Vec (alloc.vec.Vec Usize)} (hp : PaidRep x paid)
    (q : Fin x.people.length) (qu : Usize) (hq : qu.val = q.val) :
    taxes.returns.gifts_of x.people x.paid paid qu ⦃ r =>
      GiftsRep r (Returns.giftsOf (input x).carried (Returns.paidTo (input x).year (input x).paid) q) ⦄ := by
  exact gifts_of_at_spec x.paid (Returns.paidTo (input x).year (input x).paid) hgs hp q qu hq

theorem own_gifts_spec (hv : InputValid x) (hd : (input x).Describes g us ca) (hgs : GiftsSmall x)
    {paid : alloc.vec.Vec (alloc.vec.Vec Usize)} (hp : PaidRep x paid) (c : Fin x.people.length) (cu : Usize)
    (hc : cu.val = c.val) :
    taxes.returns.own_gifts x.people x.paid paid cu ⦃ r =>
      GiftsRep r (Returns.ownGifts g ca (input x).carried (Returns.paidTo (input x).year (input x).paid) c) ⦄ := by
  exact own_gifts_at_spec x.paid (Returns.paidTo (input x).year (input x).paid) hv hd hgs hp c cu hc

theorem partner_gifts_spec (hv : InputValid x) (hd : (input x).Describes g us ca) (hgs : GiftsSmall x)
    {paid : alloc.vec.Vec (alloc.vec.Vec Usize)} (hp : PaidRep x paid) (c : Fin x.people.length) (cu : Usize)
    (hc : cu.val = c.val) :
    taxes.returns.partner_gifts x.people x.paid paid cu ⦃ r =>
      GiftsRep r (Returns.partnerGifts g ca (input x).carried (Returns.paidTo (input x).year (input x).paid) c) ⦄ := by
  exact partner_gifts_at_spec x.paid (Returns.paidTo (input x).year (input x).paid) hv hd hgs hp c cu hc

theorem claimed_gifts_spec (hv : InputValid x) (hd : (input x).Describes g us ca) (hgs : GiftsSmall x)
    {paid : alloc.vec.Vec (alloc.vec.Vec Usize)} (hp : PaidRep x paid) (c : Fin x.people.length) (cu : Usize)
    (hc : cu.val = c.val) :
    taxes.returns.claimed_gifts x.people x.paid paid cu ⦃ r =>
      r.val = Returns.claimedGifts g ca (input x).carried (Returns.paidTo (input x).year (input x).paid) c ∧
        r.val ≤ 2 ^ 53 ⦄ := by
  exact claimed_gifts_at_spec x.paid (Returns.paidTo (input x).year (input x).paid) hv hd hgs hp c cu hc

end Setting

end Merrillfront.Law.RustTaxes
