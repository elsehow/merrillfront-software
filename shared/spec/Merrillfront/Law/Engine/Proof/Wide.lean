module

public import Merrillfront.Law.Engine.Proof.Pieces

/-!
# The pieces of a year's returns, for wider amounts

Some amounts a year's returns pass between the pieces of `US.lean` and
`Pieces.lean` are wider than the `big` those lemmas assume: Canada's tax on
a person's category's income from a source can reach 2⁷⁶, because BC's
minimum tax is not bounded by the figures (`Tables.lean`), so the foreign
tax a return credits, what the year carries back of it, and each Canadian
return's tax can be far over `big`; and the year's sums run over all the
people. Here the lemmas that only add, compare or take a smaller part of
such amounts are restated for amounts up to 2¹²⁶ (sums) or 2¹²⁰ (a tax
multiplied by 110), with the same proofs: the credit on the four baskets and
a return's tax (`credit_on_wide_spec`, `us_owed_wide_spec`), the foreign tax
paid on a member's basket (`paid_on_wide_spec`), the year of the members'
carried tax (`two_wide_spec`, `carried_on_wide_spec`), the foreign tax a
return credits (`paid_in_wide_spec`, `paid_sources_wide_spec`), and what the
returns set for the next year (`refund_wide_spec`, `prior_year_wide_spec`,
`us_base_wide_spec`, `canada_owing_wide_spec`, `canada_base_wide_spec`).
Each result means what the narrower lemma says it means.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-- The bound on the wide amounts: 2¹²⁶. -/
def wide : ℕ := 2 ^ 126

theorem wide_eq : wide = 85070591730234615865843651857942052864 := rfl

/-! ## The credit and a return's tax -/

theorem credit_le_tax (tax whole part paid : ℕ) : credit tax whole part paid ≤ tax :=
  le_trans (Nat.min_le_right _ _) (share_le _ _ _)

theorem creditOn_le_tax (tax whole : ℕ) (foreign paid : taxes.us.PerCategory (taxes.PerSource U128)) :
    US.creditOn tax whole (baskets foreign) (baskets paid) ≤ 4 * tax := by
  rw [us_creditOn_eq]
  have := credit_le_tax tax whole foreign.passive.canada.val (paid.passive.canada.val + paid.passive.us.val)
  have := credit_le_tax tax whole foreign.passive.resourced.val paid.passive.resourced.val
  have := credit_le_tax tax whole foreign.general.canada.val (paid.general.canada.val + paid.general.us.val)
  have := credit_le_tax tax whole foreign.general.resourced.val paid.general.resourced.val
  omega

/-- **The credit on the four baskets is the specification's**, for foreign tax
paid up to `wide` in each basket. -/
theorem credit_on_wide_spec (tax whole : U128) (foreign paid : taxes.us.PerCategory (taxes.PerSource U128))
    (taxSmall : tax.val ≤ 16 * big) (fitsIn : ∀ c s, tax.val * min (baskets foreign c s) whole.val ≤ U128.max)
    (paidSmall : usBasketsWithin wide paid) :
    taxes.us.credit_on tax whole foreign paid ⦃ r => r.val = US.creditOn tax.val whole.val (baskets foreign) (baskets paid) ⦄ := by
  have := us_big_eq
  have := wide_eq
  obtain ⟨⟨p1, p2, p3⟩, ⟨g1, g2, g3⟩⟩ := paidSmall
  have fits : ∀ x ∈ [foreign.passive.canada, foreign.passive.resourced, foreign.general.canada,
      foreign.general.resourced], tax.val * min x.val whole.val ≤ U128.max := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact fitsIn .passive .canada
    · exact fitsIn .passive .resourced
    · exact fitsIn .general .canada
    · exact fitsIn .general .resourced
  unfold taxes.us.credit_on
  step as ⟨a, a_eq⟩
  have := fits foreign.passive.canada (by simp)
  step as ⟨c1, c1_eq⟩
  have := credit_le_tax tax.val whole.val foreign.passive.canada.val a.val
  have := fits foreign.passive.resourced (by simp)
  step as ⟨c2, c2_eq⟩
  have := credit_le_tax tax.val whole.val foreign.passive.resourced.val paid.passive.resourced.val
  step as ⟨s1, s1_eq⟩
  step as ⟨b, b_eq⟩
  have := fits foreign.general.canada (by simp)
  step as ⟨c3, c3_eq⟩
  have := credit_le_tax tax.val whole.val foreign.general.canada.val b.val
  step as ⟨s2, s2_eq⟩
  have := fits foreign.general.resourced (by simp)
  step as ⟨c4, c4_eq⟩
  have := credit_le_tax tax.val whole.val foreign.general.resourced.val paid.general.resourced.val
  step as ⟨r, r_eq⟩
  rw [us_creditOn_eq, ← a_eq, ← b_eq]
  omega

/-- **The Rust regular credit is the specification's** (`us_regular_credit_of`), for foreign tax paid up to
`wide` in each basket. -/
theorem us_regular_credit_wide_of (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (regular : U128) (l : taxes.us.Limit) (paid : taxes.us.PerCategory (taxes.PerSource U128))
    (regular_eq : regular.val = US.regularTax y' (filing f) (totals t))
    (lw : l.whole.val = US.limitWhole y' (filing f) (totals t) (totals t).preferredIn)
    (li : baskets l.income = US.limitIncome y' (filing f) (totals t) (totals t).preferredIn)
    (small : usTotalsWithin big (totals t)) (paidSmall : usBasketsWithin wide paid) :
    taxes.us.regular_credit regular l paid ⦃ r =>
      r.val = US.regularCredit y' (filing f) (totals t) (totals t).preferredIn (baskets paid) ⦄ := by
  have := us_taxableIncome_le y' (filing f) (totals t)
  have := us_agi_le (filing f) small
  have := us_regularTax_le y' (filing f) (totals t)
  have fits : ∀ c s, regular.val * min (baskets l.income c s) l.whole.val ≤ U128.max := fun c s => by
    have := us_limitIncome_le y' (filing f) (totals t) (totals t).preferredIn c s
    have := small.foreignLoss
    exact us_fits (m := 4) (n := 5) (by omega) (le_trans (Nat.min_le_left _ _) (by rw [li]; omega)) (by decide)
  unfold taxes.us.regular_credit
  step with credit_on_wide_spec regular l.whole l.income paid (by omega) fits paidSmall as ⟨c, c_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, c_eq, US.regularCredit, regular_eq, lw, li]

/-- **The Rust minimum tax's credit is the specification's** (`us_amt_credit_of`), for foreign tax paid
up to `wide` in each basket. -/
theorem us_amt_credit_wide_of (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (tentative : U128) (l : taxes.us.Limit) (paid : taxes.us.PerCategory (taxes.PerSource U128))
    (tentative_eq : tentative.val = US.tentativeTax y' (filing f) (totals t))
    (lw : l.whole.val = US.amtLimitWhole y' (filing f) (totals t) (totals t).preferredIn)
    (li : baskets l.income = US.amtLimitIncome y' (filing f) (totals t) (totals t).preferredIn)
    (amount : (y'.exemption (filing f)).amount ≤ big)
    (small : usTotalsWithin big (totals t)) (paidSmall : usBasketsWithin wide paid) :
    taxes.us.amt_credit tentative l paid ⦃ r =>
      r.val = US.amtCredit y' (filing f) (totals t) (totals t).preferredIn (baskets paid) ⦄ := by
  have := us_big_eq
  have := us_amti_le_big y' (filing f) (totals t) small amount
  have := us_tentativeTax_le y' (filing f) (totals t)
  have := us_taxableExcess_le y' (filing f) (totals t)
  have fits : ∀ c s, tentative.val * min (baskets l.income c s) l.whole.val ≤ U128.max := fun c s => by
    have := us_amtLimitIncome_le y' (filing f) (totals t) (totals t).preferredIn c s
    have := small.foreignLoss
    exact us_fits (m := 8) (n := 9) (by omega) (le_trans (Nat.min_le_left _ _) (by rw [li]; omega)) (by decide)
  unfold taxes.us.amt_credit taxes.us.regular_credit
  step with credit_on_wide_spec tentative l.whole l.income paid (by omega) fits paidSmall as ⟨c, c_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, c_eq, US.amtCredit, tentative_eq, lw, li]

/-- **The Rust return's tax is the specification's** (`us_owed_spec`), for
foreign tax paid up to `wide` in each basket. -/
theorem us_owed_on_wide_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals)
    (paid : taxes.us.PerCategory (taxes.PerSource U128)) (treaty : U128) (y' : US.Rates)
    (hy : y'.toFigures = figures y)
    (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t))
    (paidSmall : usBasketsWithin wide paid) :
    taxes.us.owed y f t paid treaty ⦃ r => owed r = US.owedOn y' (filing f) (totals t) (baskets paid) treaty.val ⦄ := by
  have hbig := us_big_eq
  have hamount : (y'.exemption (filing f)).amount ≤ big := by rw [hy, us_figures_exemption]; exact fs.amount _
  have ha := us_amti_le_big y' (filing f) (totals t) small hamount
  have hti := us_taxableIncome_le y' (filing f) (totals t)
  have hagi := us_agi_le (filing f) small
  have hrt := us_regularTax_le y' (filing f) (totals t)
  have htt := us_tentativeTax_le y' (filing f) (totals t)
  have hte := us_taxableExcess_le y' (filing f) (totals t)
  unfold taxes.us.owed
  step with regular_tax_spec y f t y' hy ok fs small as ⟨regular, regular_eq⟩
  step with limit_spec y f t y' hy ok fs small as ⟨l, lw, li⟩
  step with us_regular_credit_wide_of f t y' regular l paid regular_eq lw li small paidSmall as ⟨foreign, foreign_eq⟩
  have := US.regularCredit_le y' (filing f) (totals t) (totals t).preferredIn (baskets paid)
  have : regular.val ≤ 4 * big := by rw [regular_eq]; omega
  step as ⟨i, i_eq⟩
  step as ⟨i1, i1_eq⟩
  step as ⟨credit, credit_eq⟩
  step with tentative_tax_spec y f t y' hy ok fs small as ⟨tentative, tentative_eq⟩
  step with amt_limit_spec y f t y' hy ok fs small as ⟨al, alw, ali⟩
  step with us_amt_credit_wide_of f t y' tentative al paid tentative_eq alw ali hamount small paidSmall
    as ⟨amt, amt_eq⟩
  step as ⟨i2, i2_eq⟩
  step as ⟨i3, i3_eq⟩
  step as ⟨i4, i4_eq⟩
  step with niit_on_spec f t small as ⟨i5, i5_eq⟩
  step with us_additional_spec t small as ⟨i6, i6_eq⟩
  simp only [owed, US.owedOn, US.Owed.mk.injEq]
  refine ⟨regular_eq, ?_, ?_, i5_eq, i6_eq⟩
  · rw [credit_eq, i1_eq, i_eq, foreign_eq, regular_eq]
  · rw [i4_eq, i2_eq, i3_eq, amt_eq, tentative_eq, credit_eq, i1_eq, i_eq, foreign_eq, regular_eq]

theorem us_owed_wide_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals)
    (paid : taxes.us.PerCategory (taxes.PerSource U128)) (treaty : U128) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (members : List US.Received) (hm : US.totals (figures y).limits members = totals t)
    (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t))
    (paidSmall : usBasketsWithin wide paid) :
    taxes.us.owed y f t paid treaty ⦃ r => owed r = US.owed y' (filing f) members (baskets paid) treaty.val ⦄ := by
  have hm' : US.totals y'.limits members = totals t := by rw [hy]; exact hm
  simpa only [US.owed, hm'] using us_owed_on_wide_spec y f t paid treaty y' hy ok fs small paidSmall

/-! ## The foreign tax paid on a member's basket -/

theorem paid_on_wide_spec (x : taxes.us.PerCategory (taxes.PerSource U128)) (c : taxes.us.Category) (s : taxes.Source)
    (small : ∀ c s, baskets x c s ≤ wide) :
    taxes.returns.paid_on x c s ⦃ r => r.val = paidOf (baskets x) (category c) (source s) ⦄ := by
  have := wide_eq
  unfold taxes.returns.paid_on
  step as ⟨b, b_eq⟩
  split
  · rename_i hb
    have hs : source s = .us := us_decide_true b_eq hb
    simp [paidOf, hs]
  · rename_i hb
    have hs : source s ≠ .us := us_decide_false b_eq hb
    have := small (category c) (source s)
    have := small (category c) .us
    step as ⟨i, i_eq⟩
    step as ⟨b1, b1_eq⟩
    split
    · rename_i hb1
      have hc : source s = .canada := us_decide_true b1_eq hb1
      step as ⟨j, j_eq⟩
      step as ⟨r, r_eq⟩
      simp only [source] at j_eq
      simp [paidOf, hc, r_eq, i_eq, j_eq]
    · rename_i hb1
      have hc : source s ≠ .canada := us_decide_false b1_eq hb1
      step as ⟨r, r_eq⟩
      simp [paidOf, hs, hc, r_eq, i_eq]

/-! ## The members' carried tax -/

theorem two_wide_spec (x : taxes.returns.Input) (y : taxes.returns.Year1) (a b : Usize)
    (each : alloc.vec.Vec taxes.us.Totals) (regular : U128) (lim : taxes.us.Limit)
    (c : taxes.us.Category) (s : taxes.Source) (jb : Bool)
    (ha : a.val < x.people.length) (hb : b.val < x.people.length) (hea : a.val < each.length)
    (heb : b.val < each.length) (hya : a.val < y.canada_paid.length) (hyb : b.val < y.canada_paid.length)
    (ta : ∀ k s, (perSource id (perCategory id x.people.val[a.val].carried.foreign k) s).left.length = 10)
    (tb : ∀ k s, (perSource id (perCategory id x.people.val[b.val].carried.foreign k) s).left.length = 10)
    (sa : ∀ k s, (perCategory (perSource carried) x.people.val[a.val].carried.foreign k s).left.sum ≤ big)
    (sb : ∀ k s, (perCategory (perSource carried) x.people.val[b.val].carried.foreign k s).left.sum ≤ big)
    (ia : ∀ k s, baskets each.val[a.val].foreign k s ≤ 16 * big)
    (ib : ∀ k s, baskets each.val[b.val].foreign k s ≤ 16 * big)
    (pa : ∀ k s, baskets y.canada_paid.val[a.val] k s ≤ wide)
    (pb : ∀ k s, baskets y.canada_paid.val[b.val] k s ≤ wide)
    (hr : regular.val ≤ 16 * big) (hlim : ∀ k s, baskets lim.income k s ≤ 16 * big) :
    taxes.returns.two x y a b each regular lim c s jb ⦃ r =>
      ((carried r.1.1, carried r.2.1), (moved r.1.2, moved r.2.2)) =
        coupleYear (perCategory (perSource carried) x.people.val[a.val].carried.foreign (category c) (source s))
          (perCategory (perSource carried) x.people.val[b.val].carried.foreign (category c) (source s))
          (limitOf regular.val lim.whole.val (baskets lim.income) (category c) (source s))
          (baskets each.val[a.val].foreign (category c) (source s))
          (baskets each.val[b.val].foreign (category c) (source s))
          (paidOf (baskets y.canada_paid.val[a.val]) (category c) (source s))
          (paidOf (baskets y.canada_paid.val[b.val]) (category c) (source s)) jb ∧
      r.1.1.left.length = 10 ∧ r.2.1.left.length = 10 ⦄ := by
  have := us_big_eq
  unfold taxes.returns.two
  step with alloc.vec.Vec.index_usize_spec _ _ ha as ⟨p, p_eq⟩
  step as ⟨ps, ps_eq⟩
  step with returns_at_spec ps s as ⟨c1, c1_eq⟩
  step with alloc.vec.Vec.index_usize_spec _ _ hb as ⟨q, q_eq⟩
  step as ⟨qs, qs_eq⟩
  step with returns_at_spec qs s as ⟨c2, c2_eq⟩
  step with limit_on_spec regular lim c s hr hlim as ⟨l, l_eq⟩
  step with alloc.vec.Vec.index_usize_spec _ _ hea as ⟨ea, ea_eq⟩
  step as ⟨i1, i1_eq⟩
  step with alloc.vec.Vec.index_usize_spec _ _ heb as ⟨eb, eb_eq⟩
  step as ⟨i2, i2_eq⟩
  step with alloc.vec.Vec.index_usize_spec _ _ hya as ⟨za, za_eq⟩
  step with paid_on_wide_spec za c s (by rw [za_eq]; exact pa) as ⟨i3, i3_eq⟩
  step with alloc.vec.Vec.index_usize_spec _ _ hyb as ⟨zb, zb_eq⟩
  step with paid_on_wide_spec zb c s (by rw [zb_eq]; exact pb) as ⟨i4, i4_eq⟩
  have hc1 : carried c1 =
      perCategory (perSource carried) x.people.val[a.val].carried.foreign (category c) (source s) := by
    rw [returns_perCategory_perSource, c1_eq, ps_eq, p_eq]
  have hc2 : carried c2 =
      perCategory (perSource carried) x.people.val[b.val].carried.foreign (category c) (source s) := by
    rw [returns_perCategory_perSource, c2_eq, qs_eq, q_eq]
  have tc1 : c1.left.length = 10 := by rw [c1_eq, ps_eq, p_eq]; exact ta _ _
  have tc2 : c2.left.length = 10 := by rw [c2_eq, qs_eq, q_eq]; exact tb _ _
  have sc1 : (carried c1).left.sum ≤ big := by rw [hc1]; exact sa _ _
  have sc2 : (carried c2).left.sum ≤ big := by rw [hc2]; exact sb _ _
  have hl : l.val ≤ 16 * big := by rw [l_eq]; exact le_trans (limitOf_le _ _ _ _ _) hr
  have hi1 : i1.val ≤ 16 * big := by rw [i1_eq, ea_eq]; exact ia _ _
  have hi2 : i2.val ≤ 16 * big := by rw [i2_eq, eb_eq]; exact ib _ _
  step with carried_two_spec c1 c2 l i1 i2 i3 i4 jb tc1 tc2 sc1 sc2 hl hi1 hi2 as ⟨r, h, h5, h6⟩
  refine ⟨?_, h5, h6⟩
  rw [h, hc1, hc2, l_eq, i1_eq, i2_eq, i3_eq, i4_eq, ea_eq, eb_eq, za_eq, zb_eq]

/-- **What the year does with each member's carried tax on a return is the
specification's** (`carried_on_spec`), for Canada's tax on each member's
basket up to `wide`. -/
theorem carried_on_wide_spec (x : taxes.returns.Input) (y : taxes.returns.Year1) (members : alloc.vec.Vec Usize)
    (each : alloc.vec.Vec taxes.us.Totals) (regular : U128) (lim : taxes.us.Limit)
    {n : ℕ} (carriedIn : Fin n → Carry ℕ) (income canadaPaid : Fin n → US.Category → Source → ℕ)
    (hn : n ≤ x.people.length) (he : n ≤ each.length) (hy : n ≤ y.canada_paid.length)
    (hm : ∀ m ∈ members.val, m.val < n)
    (hcarried : ∀ p : Fin n, (carriedIn p).foreign =
      perCategory (perSource carried) (x.people.val[p.val]'(Nat.lt_of_lt_of_le p.isLt hn)).carried.foreign)
    (hten : ∀ (p : Fin n) k s,
      (perSource id (perCategory id (x.people.val[p.val]'(Nat.lt_of_lt_of_le p.isLt hn)).carried.foreign k)
        s).left.length = 10)
    (hincome : ∀ p : Fin n, baskets (each.val[p.val]'(Nat.lt_of_lt_of_le p.isLt he)).foreign = income p)
    (hpaid : ∀ p : Fin n, baskets (y.canada_paid.val[p.val]'(Nat.lt_of_lt_of_le p.isLt hy)) = canadaPaid p)
    (hsum : ∀ p k s, ((carriedIn p).foreign k s).left.sum ≤ big) (hinc : ∀ p k s, income p k s ≤ 16 * big)
    (hcp : ∀ p k s, canadaPaid p k s ≤ wide) (hr : regular.val ≤ 16 * big)
    (hlim : ∀ k s, baskets lim.income k s ≤ 16 * big) :
    taxes.returns.carried_on x y members each regular lim ⦃ r =>
      carriedList n r = Returns.carriedOn carriedIn (members.val.filterMap (person n)) x.joint_before
        (limitOf regular.val lim.whole.val (baskets lim.income)) income (fun m => paidOf (canadaPaid m)) ∧
      ∀ m ∈ r.val, m.1.val < n ∧ ∀ k s, (perSource id (perCategory id m.2 k) s).1.left.length = 10 ⦄ := by
  have := us_big_eq
  unfold taxes.returns.carried_on
  dsimp only
  split
  · rename_i one
    have len : members.val.length = 1 := by scalar_tac
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp len
    have lt0 : (0#usize).val < members.length := by simp [len]
    step with alloc.vec.Vec.index_usize_spec _ _ lt0 as ⟨a', a'_eq⟩
    have : a' = a := by simp [a'_eq, ha]
    subst this
    have an : a'.val < n := hm a' (by simp [ha])
    have hq := hcarried ⟨a'.val, an⟩
    have tq := hten ⟨a'.val, an⟩
    have pq := hpaid ⟨a'.val, an⟩
    have cq := hcp ⟨a'.val, an⟩
    simp only at hq tq pq
    step with alloc.vec.Vec.index_usize_spec _ _ (Nat.lt_of_lt_of_le an hn) as ⟨q, q_eq⟩
    step with alloc.vec.Vec.index_usize_spec _ _ (Nat.lt_of_lt_of_le an hy) as ⟨z, z_eq⟩
    rw [← q_eq] at hq tq
    rw [← z_eq] at pq
    have zs : ∀ k s, baskets z k s ≤ wide := by rw [pq]; exact cq
    have t1 : q.carried.foreign.passive.us.left.length = 10 := tq .passive .us
    have t2 : q.carried.foreign.passive.canada.left.length = 10 := tq .passive .canada
    have t3 : q.carried.foreign.passive.resourced.left.length = 10 := tq .passive .resourced
    have t4 : q.carried.foreign.general.us.left.length = 10 := tq .general .us
    have t5 : q.carried.foreign.general.canada.left.length = 10 := tq .general .canada
    have t6 : q.carried.foreign.general.resourced.left.length = 10 := tq .general .resourced
    step with limit_on_spec regular lim _ _ hr hlim as ⟨l1, l1_eq⟩
    step with paid_on_wide_spec z _ _ zs as ⟨m1, m1_eq⟩
    step with carried_one_spec _ _ _ t1 as ⟨p1, h1a, h1b, h1c⟩
    step with limit_on_spec regular lim _ _ hr hlim as ⟨l2, l2_eq⟩
    step with paid_on_wide_spec z _ _ zs as ⟨m2, m2_eq⟩
    step with carried_one_spec _ _ _ t2 as ⟨p2, h2a, h2b, h2c⟩
    step with limit_on_spec regular lim _ _ hr hlim as ⟨l3, l3_eq⟩
    step with paid_on_wide_spec z _ _ zs as ⟨m3, m3_eq⟩
    step with carried_one_spec _ _ _ t3 as ⟨p3, h3a, h3b, h3c⟩
    step with limit_on_spec regular lim _ _ hr hlim as ⟨l4, l4_eq⟩
    step with paid_on_wide_spec z _ _ zs as ⟨m4, m4_eq⟩
    step with carried_one_spec _ _ _ t4 as ⟨p4, h4a, h4b, h4c⟩
    step with limit_on_spec regular lim _ _ hr hlim as ⟨l5, l5_eq⟩
    step with paid_on_wide_spec z _ _ zs as ⟨m5, m5_eq⟩
    step with carried_one_spec _ _ _ t5 as ⟨p5, h5a, h5b, h5c⟩
    step with limit_on_spec regular lim _ _ hr hlim as ⟨l6, l6_eq⟩
    step with paid_on_wide_spec z _ _ zs as ⟨m6, m6_eq⟩
    step with carried_one_spec _ _ _ t6 as ⟨p6, h6a, h6b, h6c⟩
    step as ⟨v, v_eq⟩
    have hl : members.val.filterMap (person n) = [⟨a'.val, an⟩] := by simp [ha, person, an]
    refine ⟨?_, ?_⟩
    · rw [hl]
      simp only [carriedList, v_eq, Returns.carriedOn, person]
      simp [an]
      rw [hq, ← pq]
      funext k s
      cases k <;> cases s
      · exact returns_year_entry _ _ _ _ _ _ l1_eq m1_eq ⟨h1a, h1b, h1c⟩
      · exact returns_year_entry _ _ _ _ _ _ l2_eq m2_eq ⟨h2a, h2b, h2c⟩
      · exact returns_year_entry _ _ _ _ _ _ l3_eq m3_eq ⟨h3a, h3b, h3c⟩
      · exact returns_year_entry _ _ _ _ _ _ l4_eq m4_eq ⟨h4a, h4b, h4c⟩
      · exact returns_year_entry _ _ _ _ _ _ l5_eq m5_eq ⟨h5a, h5b, h5c⟩
      · exact returns_year_entry _ _ _ _ _ _ l6_eq m6_eq ⟨h6a, h6b, h6c⟩
    · intro m mem
      simp [v_eq] at mem
      subst mem
      refine ⟨an, fun k s => ?_⟩
      cases k <;> cases s
      · exact h1c
      · exact h2c
      · exact h3c
      · exact h4c
      · exact h5c
      · exact h6c
  · rename_i notOne
    split
    · rename_i two
      have len : members.val.length = 2 := by scalar_tac
      obtain ⟨a, b, hab⟩ := List.length_eq_two.mp len
      have lt0 : (0#usize).val < members.length := by simp [len]
      have lt1 : (1#usize).val < members.length := by simp [len]
      step with alloc.vec.Vec.index_usize_spec _ _ lt0 as ⟨a', a'_eq⟩
      step with alloc.vec.Vec.index_usize_spec _ _ lt1 as ⟨b', b'_eq⟩
      have : a' = a := by simp [a'_eq, hab]
      subst this
      have : b' = b := by simp [b'_eq, hab]
      subst this
      have an : a'.val < n := hm a' (by simp [hab])
      have bn : b'.val < n := hm b' (by simp [hab])
      have ha := Nat.lt_of_lt_of_le an hn
      have hb := Nat.lt_of_lt_of_le bn hn
      have hea := Nat.lt_of_lt_of_le an he
      have heb := Nat.lt_of_lt_of_le bn he
      have hya := Nat.lt_of_lt_of_le an hy
      have hyb := Nat.lt_of_lt_of_le bn hy
      have ta : ∀ k s, (perSource id (perCategory id x.people.val[a'.val].carried.foreign k) s).left.length = 10 :=
        hten ⟨a'.val, an⟩
      have tb : ∀ k s, (perSource id (perCategory id x.people.val[b'.val].carried.foreign k) s).left.length = 10 :=
        hten ⟨b'.val, bn⟩
      have sa : ∀ k s, (perCategory (perSource carried) x.people.val[a'.val].carried.foreign k s).left.sum ≤ big := by
        have := hcarried ⟨a'.val, an⟩; simp only at this; rw [← this]; exact hsum _
      have sb : ∀ k s, (perCategory (perSource carried) x.people.val[b'.val].carried.foreign k s).left.sum ≤ big := by
        have := hcarried ⟨b'.val, bn⟩; simp only at this; rw [← this]; exact hsum _
      have ia : ∀ k s, baskets each.val[a'.val].foreign k s ≤ 16 * big := by
        have := hincome ⟨a'.val, an⟩; simp only at this; rw [this]; exact hinc _
      have ib : ∀ k s, baskets each.val[b'.val].foreign k s ≤ 16 * big := by
        have := hincome ⟨b'.val, bn⟩; simp only at this; rw [this]; exact hinc _
      have pa : ∀ k s, baskets y.canada_paid.val[a'.val] k s ≤ wide := by
        have := hpaid ⟨a'.val, an⟩; simp only at this; rw [this]; exact hcp _
      have pb : ∀ k s, baskets y.canada_paid.val[b'.val] k s ≤ wide := by
        have := hpaid ⟨b'.val, bn⟩; simp only at this; rw [this]; exact hcp _
      step with two_wide_spec x y a' b' each regular lim _ _ _ ha hb hea heb hya hyb ta tb sa sb ia ib pa pb
        hr hlim as ⟨pua, pub, hpu, hpu1, hpu2⟩
      step with two_wide_spec x y a' b' each regular lim _ _ _ ha hb hea heb hya hyb ta tb sa sb ia ib pa pb
        hr hlim as ⟨pca, pcb, hpc, hpc1, hpc2⟩
      step with two_wide_spec x y a' b' each regular lim _ _ _ ha hb hea heb hya hyb ta tb sa sb ia ib pa pb
        hr hlim as ⟨pra, prb, hpr, hpr1, hpr2⟩
      step with two_wide_spec x y a' b' each regular lim _ _ _ ha hb hea heb hya hyb ta tb sa sb ia ib pa pb
        hr hlim as ⟨gua, gub, hgu, hgu1, hgu2⟩
      step with two_wide_spec x y a' b' each regular lim _ _ _ ha hb hea heb hya hyb ta tb sa sb ia ib pa pb
        hr hlim as ⟨gca, gcb, hgc, hgc1, hgc2⟩
      step with two_wide_spec x y a' b' each regular lim _ _ _ ha hb hea heb hya hyb ta tb sa sb ia ib pa pb
        hr hlim as ⟨gra, grb, hgr, hgr1, hgr2⟩
      step with alloc.vec.Vec.push_spec as ⟨out, out_eq⟩
      · simp; scalar_tac
      have room : out.val.length < Usize.max := by rw [out_eq]; simp; scalar_tac
      step with alloc.vec.Vec.push_spec _ _ room as ⟨v, v_eq⟩
      have hl : members.val.filterMap (person n) = [⟨a'.val, an⟩, ⟨b'.val, bn⟩] := by simp [hab, person, an, bn]
      refine ⟨?_, ?_⟩
      · rw [hl]
        simp only [carriedList, v_eq, out_eq, Returns.carriedOn, person]
        simp [an, bn]
        simp only [hcarried, ← hincome, ← hpaid]
        refine ⟨?_, ?_⟩
        · funext k s
          cases k <;> cases s
          · exact (returns_couple_entry (pua, pub) _ hpu).1
          · exact (returns_couple_entry (pca, pcb) _ hpc).1
          · exact (returns_couple_entry (pra, prb) _ hpr).1
          · exact (returns_couple_entry (gua, gub) _ hgu).1
          · exact (returns_couple_entry (gca, gcb) _ hgc).1
          · exact (returns_couple_entry (gra, grb) _ hgr).1
        · funext k s
          cases k <;> cases s
          · exact (returns_couple_entry (pua, pub) _ hpu).2
          · exact (returns_couple_entry (pca, pcb) _ hpc).2
          · exact (returns_couple_entry (pra, prb) _ hpr).2
          · exact (returns_couple_entry (gua, gub) _ hgu).2
          · exact (returns_couple_entry (gca, gcb) _ hgc).2
          · exact (returns_couple_entry (gra, grb) _ hgr).2
      · intro m mem
        simp [v_eq, out_eq] at mem
        rcases mem with rfl | rfl
        · refine ⟨an, fun k s => ?_⟩
          cases k <;> cases s
          · exact hpu1
          · exact hpc1
          · exact hpr1
          · exact hgu1
          · exact hgc1
          · exact hgr1
        · refine ⟨bn, fun k s => ?_⟩
          cases k <;> cases s
          · exact hpu2
          · exact hpc2
          · exact hpr2
          · exact hgu2
          · exact hgc2
          · exact hgr2
    · rename_i notTwo
      simp only [WP.spec_ok]
      have len1 : members.val.length ≠ 1 := by intro h; apply notOne; scalar_tac
      have len2 : members.val.length ≠ 2 := by intro h; apply notTwo; scalar_tac
      refine ⟨?_, by simp⟩
      rw [returns_carriedOn_other _ _ _ _ _ _ (by rw [returns_filterMap_person_length _ hm]; exact len1)
        (by rw [returns_filterMap_person_length _ hm]; exact len2)]
      rfl

/-! ## The foreign tax a return credits -/

theorem paid_in_loop0_wide_spec (y : taxes.returns.Year1) (members : alloc.vec.Vec Usize) (c : taxes.us.Category)
    (s : taxes.Source) (G : Usize → ℕ) (inb : ∀ m ∈ members.val, m.val < y.canada_paid.length)
    (hG : ∀ m ∈ members.val, ∀ h : m.val < y.canada_paid.length,
      baskets y.canada_paid.val[m.val] (category c) (source s) = G m)
    (fits : (members.val.map G).sum ≤ wide) :
    taxes.returns.paid_in_loop0 y members c s 0#u128 0#usize ⦃ r => r.val = (members.val.map G).sum ⦄ := by
  have := wide_eq
  unfold taxes.returns.paid_in_loop0
  apply loop.spec_decr_nat (measure := fun (_, i) => members.length - i.val)
    (inv := fun (acc, i) => i.val ≤ members.length ∧ acc.val = ((members.val.take i.val).map G).sum)
  · rintro ⟨acc, i⟩ ⟨le, acc_eq⟩
    simp only
    unfold taxes.returns.paid_in_loop0.body
    dsimp only
    split
    · have lt : i.val < members.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨m, m_eq⟩
      have mem : m ∈ members.val := by rw [m_eq]; exact List.getElem_mem _
      have hm := inb m mem
      step with alloc.vec.Vec.index_usize_spec _ _ hm as ⟨z, z_eq⟩
      step as ⟨b, b_eq⟩
      have bG : b.val = G m := by rw [b_eq, z_eq]; exact hG m mem hm
      have next := returns_sum_take_succ members.val G i.val lt
      rw [← m_eq] at next
      have := returns_sum_take_le members.val G (i.val + 1)
      step as ⟨acc1, acc1_eq⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [acc1_eq, i1_eq, next, acc_eq, bG]
    · have all : i.val = members.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [acc_eq, all]
      simp
  · simp

theorem paid_in_loop1_wide_spec
    (l : alloc.vec.Vec (Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))))
    (c : taxes.us.Category) (s : taxes.Source) (fits : (l.val.map (absorbedOf (category c) (source s))).sum ≤ wide) :
    taxes.returns.paid_in_loop1 l c s 0#u128 0#usize ⦃ r =>
      r.val = (l.val.map (absorbedOf (category c) (source s))).sum ⦄ := by
  have := wide_eq
  unfold taxes.returns.paid_in_loop1
  apply loop.spec_decr_nat (measure := fun (_, i) => l.length - i.val)
    (inv := fun (acc, i) => i.val ≤ l.length ∧
      acc.val = ((l.val.take i.val).map (absorbedOf (category c) (source s))).sum)
  · rintro ⟨acc, i⟩ ⟨le, acc_eq⟩
    simp only
    unfold taxes.returns.paid_in_loop1.body
    dsimp only
    split
    · have lt : i.val < l.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨k, pc, pc_eq⟩
      step as ⟨ps, ps_eq⟩
      step with returns_at_spec ps s as ⟨cm, mm, cm_eq⟩
      have bG : mm.absorbed.val = absorbedOf (category c) (source s) l.val[i.val] := by
        rw [← pc_eq]; simp only [absorbedOf]; rw [← ps_eq, ← cm_eq]
      have next := returns_sum_take_succ l.val (absorbedOf (category c) (source s)) i.val lt
      have := returns_sum_take_le l.val (absorbedOf (category c) (source s)) (i.val + 1)
      step as ⟨acc1, acc1_eq⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [acc1_eq, i1_eq, next, acc_eq, bG]
    · have all : i.val = l.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [acc_eq, all]
      simp
  · simp

theorem paid_in_wide_spec (y : taxes.returns.Year1) (members : alloc.vec.Vec Usize)
    (l : alloc.vec.Vec (Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))))
    (c : taxes.us.Category) (s : taxes.Source) {n : ℕ} (canadaPaid : Fin n → US.Category → Source → ℕ)
    (hy : n ≤ y.canada_paid.length) (hm : ∀ m ∈ members.val, m.val < n) (hl : ∀ m ∈ l.val, m.1.val < n)
    (hpaid : ∀ p : Fin n, baskets (y.canada_paid.val[p.val]'(Nat.lt_of_lt_of_le p.isLt hy)) = canadaPaid p)
    (fitsPaid : total (members.val.filterMap (person n)) (canadaPaid · (category c) (source s)) ≤ wide)
    (fitsAbsorbed : total (carriedList n l) (fun x => (x.2 (category c) (source s)).2.absorbed) ≤ wide) :
    taxes.returns.paid_in y members l c s ⦃ r => r.val =
      total (members.val.filterMap (person n)) (canadaPaid · (category c) (source s)) +
        total (carriedList n l) (fun x => (x.2 (category c) (source s)).2.absorbed) ⦄ := by
  have := wide_eq
  rw [returns_total_members] at fitsPaid ⊢
  rw [returns_total_absorbed l hl] at fitsAbsorbed ⊢
  unfold taxes.returns.paid_in
  step with paid_in_loop0_wide_spec y members c s _ (fun m mem => Nat.lt_of_lt_of_le (hm m mem) hy)
    (fun m mem h => by simp only [person, hm m mem, ↓reduceDIte, Option.elim]; rw [← hpaid]) fitsPaid as ⟨a, a_eq⟩
  step with paid_in_loop1_wide_spec l c s fitsAbsorbed as ⟨b, b_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, a_eq, b_eq]

theorem paid_sources_wide_spec (y : taxes.returns.Year1) (members : alloc.vec.Vec Usize)
    (l : alloc.vec.Vec (Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))))
    (c : taxes.us.Category) {n : ℕ} (canadaPaid : Fin n → US.Category → Source → ℕ)
    (hy : n ≤ y.canada_paid.length) (hm : ∀ m ∈ members.val, m.val < n) (hl : ∀ m ∈ l.val, m.1.val < n)
    (hpaid : ∀ p : Fin n, baskets (y.canada_paid.val[p.val]'(Nat.lt_of_lt_of_le p.isLt hy)) = canadaPaid p)
    (fitsPaid : ∀ s, total (members.val.filterMap (person n)) (canadaPaid · (category c) s) ≤ wide)
    (fitsAbsorbed : ∀ s, total (carriedList n l) (fun x => (x.2 (category c) s).2.absorbed) ≤ wide) :
    taxes.returns.paid_sources y members l c ⦃ r => ∀ s, amounts r s =
      total (members.val.filterMap (person n)) (canadaPaid · (category c) s) +
        total (carriedList n l) (fun x => (x.2 (category c) s).2.absorbed) ⦄ := by
  unfold taxes.returns.paid_sources
  step with paid_in_wide_spec y members l c .Us canadaPaid hy hm hl hpaid (fitsPaid _) (fitsAbsorbed _)
    as ⟨a, a_eq⟩
  step with paid_in_wide_spec y members l c .Canada canadaPaid hy hm hl hpaid (fitsPaid _) (fitsAbsorbed _)
    as ⟨b, b_eq⟩
  step with paid_in_wide_spec y members l c .Resourced canadaPaid hy hm hl hpaid (fitsPaid _) (fitsAbsorbed _)
    as ⟨d, d_eq⟩
  intro s
  cases s
  · exact a_eq
  · exact b_eq
  · exact d_eq

/-! ## What the returns set for the next year -/

theorem refund_inner_wide_spec (sum : U128)
    (l : alloc.vec.Vec (Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))))
    (fits : sum.val + (l.val.map backsOf).sum ≤ wide) :
    taxes.returns.refund_loop0_loop0 sum l 0#usize ⦃ r => r.val = sum.val + (l.val.map backsOf).sum ⦄ := by
  have := wide_eq
  unfold taxes.returns.refund_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (_, j) => l.length - j.val)
    (inv := fun (acc, j) => j.val ≤ l.length ∧ acc.val = sum.val + ((l.val.take j.val).map backsOf).sum)
  · rintro ⟨acc, j⟩ ⟨le, acc_eq⟩
    simp only
    unfold taxes.returns.refund_loop0_loop0.body
    dsimp only
    split
    · have lt : j.val < l.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨k, x, x_eq⟩
      have next := returns_sum_take_succ l.val backsOf j.val lt
      have := returns_sum_take_le l.val backsOf (j.val + 1)
      rw [← x_eq] at next
      rcases x with ⟨⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩, ⟨⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩⟩⟩
      simp only [backsOf] at next
      dsimp only
      step as ⟨i1, i1_eq⟩
      step as ⟨i2, i2_eq⟩
      step as ⟨i3, i3_eq⟩
      step as ⟨i4, i4_eq⟩
      step as ⟨s1, s1_eq⟩
      step as ⟨j1, j1_eq⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [s1_eq, j1_eq, next, acc_eq]
      omega
    · have all : j.val = l.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [acc_eq, all]
      simp
  · simp

theorem refund_rust_wide_spec (r : taxes.returns.Returns)
    (fits : (r.us.val.map fun u => (u.carried.val.map backsOf).sum).sum ≤ wide) :
    taxes.returns.refund r ⦃ v => v.val = (r.us.val.map fun u => (u.carried.val.map backsOf).sum).sum ⦄ := by
  have := wide_eq
  unfold taxes.returns.refund taxes.returns.refund_loop0
  apply loop.spec_decr_nat (measure := fun (_, i) => r.us.length - i.val)
    (inv := fun (acc, i) => i.val ≤ r.us.length ∧
      acc.val = ((r.us.val.take i.val).map fun u => (u.carried.val.map backsOf).sum).sum)
  · rintro ⟨acc, i⟩ ⟨le, acc_eq⟩
    simp only
    unfold taxes.returns.refund_loop0.body
    dsimp only
    split
    · have lt : i.val < r.us.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨ur, ur_eq⟩
      have next := returns_sum_take_succ r.us.val (fun u => (u.carried.val.map backsOf).sum) i.val lt
      have := returns_sum_take_le r.us.val (fun u => (u.carried.val.map backsOf).sum) (i.val + 1)
      rw [← ur_eq] at next
      step with refund_inner_wide_spec acc ur.carried (by omega) as ⟨s1, s1_eq⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [s1_eq, i1_eq, next, acc_eq]
    · have all : i.val = r.us.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [acc_eq, all]
      simp
  · simp

/-- **What the year refunds of the year before's US tax is the
specification's** (`refund_spec`), for a refund up to `wide`. -/
theorem refund_wide_spec (r : taxes.returns.Returns) {n : ℕ} (hc : ∀ u ∈ r.us.val, ∀ m ∈ u.carried.val, m.1.val < n)
    (fits : (r.us.val.map fun u => (u.carried.val.map backsOf).sum).sum ≤ wide) :
    taxes.returns.refund r ⦃ v => v.val = (returns n r).refund ⦄ := by
  rw [returns_refund_eq r hc]
  exact refund_rust_wide_spec r fits

/-- The year before's part of the required annual payment, for a tax up to
2¹²⁰. -/
theorem prior_year_wide_spec (tax agi : U128) (separate : Bool) (fits : tax.val ≤ 2 ^ 120) :
    taxes.us.prior_year tax agi separate ⦃ r => r.val = US.priorYear tax.val agi.val separate ⦄ := by
  unfold taxes.us.prior_year
  have : tax.val * 110 ≤ U128.max := by scalar_tac
  cases separate <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] <;> split
  all_goals first
    | (step as ⟨m, m_eq⟩
       step as ⟨r, r_eq⟩
       simp_all [US.priorYear, US.priorThreshold])
    | (simp only [WP.spec_ok]; simp_all [US.priorYear, US.priorThreshold])

/-- **The base of the next year's US instalments is the specification's**
(`us_base_spec`), for each part of each return's tax at most sixteen times
`big` and the base up to `wide`. -/
theorem us_base_wide_spec (r : taxes.returns.Returns) (n : ℕ)
    (hown : ∀ u ∈ r.us.val, u.owed.regular.val ≤ 16 * big ∧ u.owed.minimum.val ≤ 16 * big ∧
      u.owed.niit.val ≤ 16 * big ∧ u.owed.additional.val ≤ 16 * big)
    (fits : Engine.usBase (returns n r) ≤ wide) :
    taxes.returns.us_base r ⦃ v => v.val = Engine.usBase (returns n r) ⦄ := by
  have := us_big_eq
  have := wide_eq
  rw [returns_usBase_eq] at fits ⊢
  unfold taxes.returns.us_base taxes.returns.us_base_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => r.us.length - i.val)
    (inv := fun (acc, i) => i.val ≤ r.us.length ∧ acc.val = ((r.us.val.take i.val).map priorOf).sum)
  · rintro ⟨acc, i⟩ ⟨le, acc_eq⟩
    simp only
    unfold taxes.returns.us_base_loop.body
    dsimp only
    split
    · have lt : i.val < r.us.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨u, u_eq⟩
      have umem : u ∈ r.us.val := by rw [u_eq]; exact List.getElem_mem _
      have next := returns_sum_take_succ r.us.val priorOf i.val lt
      have := returns_sum_take_le r.us.val priorOf (i.val + 1)
      rw [← u_eq] at next
      obtain ⟨h1, h2, h3, h4⟩ := hown u umem
      step with owed_total_spec u.owed h1 h2 h3 h4 as ⟨tax, tax_eq⟩
      step as ⟨b, b_eq⟩
      have tle : tax.val ≤ 2 ^ 120 := by
        rw [tax_eq]; simp only [US.Owed.total, owed]; omega
      step with prior_year_wide_spec tax u.agi b tle as ⟨py, py_eq⟩
      have : py.val = priorOf u := by rw [py_eq, tax_eq, b_eq]; rfl
      step as ⟨s1, s1_eq⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [s1_eq, i1_eq, next, acc_eq, this]
    · have all : i.val = r.us.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [acc_eq, all]
      simp
  · simp

/-- **What a person owes Canada for the year is the specification's**
(`canada_owing_spec`), each part of the return's tax up to 2¹²⁰. -/
theorem canada_owing_wide_spec (x : taxes.returns.Input) (c : taxes.returns.CanadaReturn)
    (hp : c.person.val < x.people.length) (hf : c.federal.val ≤ 2 ^ 120) (hpr : c.provincial.val ≤ 2 ^ 120)
    (hre : c.recovery.val ≤ 2 ^ 120) :
    taxes.returns.canada_owing x c ⦃ v =>
      v.val = c.federal.val + c.provincial.val + c.recovery.val - (x.people.val[c.person.val]'hp).withheld.val ∧
      ∀ cr ∈ canadaReturnOf x.people.length c, v.val = Engine.canadaOwing (input x).withheld cr ⦄ := by
  unfold taxes.returns.canada_owing
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  step with alloc.vec.Vec.index_usize_spec _ _ hp as ⟨q, q_eq⟩
  step as ⟨v, v_eq⟩
  have hv : v.val = c.federal.val + c.provincial.val + c.recovery.val - (x.people.val[c.person.val]'hp).withheld.val := by
    rw [v_eq, b_eq, a_eq, q_eq]
  refine ⟨hv, fun cr mem => ?_⟩
  simp only [canadaReturnOf, person, hp, ↓reduceDIte, Option.map_some, Option.mem_def, Option.some.injEq] at mem
  subst mem
  rw [hv]
  rfl

/-- **The base of the next year's Canadian instalments is the
specification's** (`canada_base_spec`), each part of each return's tax up to
2¹²⁰ and the base up to `wide`. -/
theorem canada_base_wide_spec (x : taxes.returns.Input) (r : taxes.returns.Returns)
    (hp : ∀ c ∈ r.canada.val, c.person.val < x.people.length)
    (small : ∀ c ∈ r.canada.val, c.federal.val ≤ 2 ^ 120 ∧ c.provincial.val ≤ 2 ^ 120 ∧ c.recovery.val ≤ 2 ^ 120)
    (fits : Engine.canadaBase (input x).canadaRates (returns x.people.length r) (input x).withheld
      (input x).carried ≤ wide) :
    taxes.returns.canada_base x r ⦃ v =>
      v.val = Engine.canadaBase (input x).canadaRates (returns x.people.length r) (input x).withheld
        (input x).carried ⦄ := by
  have := wide_eq
  rw [returns_canadaBase_eq] at fits ⊢
  unfold taxes.returns.canada_base taxes.returns.canada_base_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => r.canada.length - i.val)
    (inv := fun (acc, i) => i.val ≤ r.canada.length ∧
      acc.val = ((r.canada.val.take i.val).map (canadaBaseOf x)).sum)
  · rintro ⟨acc, i⟩ ⟨le, acc_eq⟩
    simp only
    unfold taxes.returns.canada_base_loop.body
    dsimp only
    split
    · have lt : i.val < r.canada.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨c, c_eq⟩
      have cmem : c ∈ r.canada.val := by rw [c_eq]; exact List.getElem_mem _
      have hc := hp c cmem
      obtain ⟨s1, s2, s3⟩ := small c cmem
      have next := returns_sum_take_succ r.canada.val (canadaBaseOf x) i.val lt
      have := returns_sum_take_le r.canada.val (canadaBaseOf x) (i.val + 1)
      rw [← c_eq] at next
      step with canada_owing_wide_spec x c hc s1 s2 s3 as ⟨owing, o1, o2⟩
      have base := returns_canadaBaseOf_eq x c hc owing.val o2
      split
      · rename_i low
        have low' : owing.val ≤ x.canada_rates.instalment_threshold.val := by scalar_tac
        step with alloc.vec.Vec.index_usize_spec _ _ hc as ⟨q, q_eq⟩
        split
        · rename_i ex
          have ex' : q.carried.owing.val ≤ x.canada_rates.instalment_threshold.val := by scalar_tac
          rw [← q_eq] at base
          simp only [low', ex', and_self, ↓reduceIte] at base
          step as ⟨s, s_eq⟩
          step as ⟨i1, i1_eq⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [s_eq, i1_eq, next, acc_eq, base]
        · rename_i ex
          have ex' : ¬ q.carried.owing.val ≤ x.canada_rates.instalment_threshold.val := by scalar_tac
          rw [← q_eq] at base
          simp only [low', ex', and_false, ↓reduceIte] at base
          step as ⟨s, s_eq⟩
          step as ⟨i1, i1_eq⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [s_eq, i1_eq, next, acc_eq, base]
      · rename_i high
        have high' : ¬ owing.val ≤ x.canada_rates.instalment_threshold.val := by scalar_tac
        simp only [high', false_and, ↓reduceIte] at base
        simp only [bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨s, s_eq⟩
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [s_eq, i1_eq, next, acc_eq, base]
    · have all : i.val = r.canada.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [acc_eq, all]
      simp
  · exact ⟨by simp, by simp⟩

end Merrillfront.Law.RustTaxes
