module

public import Merrillfront.Law.Engine.Proof.US
public import Merrillfront.Law.Engine.Proof.Carryover

/-!
# The small pieces of the Rust year's returns

What the small functions of `returns.rs` that the year's assembly calls
compute, each against the specification's counterpart and read through
`Reading.lean`: a return's limit on a category's income from a source and
the foreign tax paid on a member's (`limit_on`, `paid_on`, as `limitOf` and
`paidOf`, the `limit` and `paidOn` of `Stages.usReturn`); a year of one
member's and of two spouses' carried tax (`carried_one`, `carried_two`,
`two`); each member's carried tax on a return (`carried_on`, as
`Returns.carriedOn`, the result read with `carriedList`); the foreign tax a
return credits (`paid_in`, `paid_sources`, `Stages.usReturn`'s
`foreignPaid`); what each person carries out of the US returns
(`entry_of`, `foreign_out`, `carried_out_of`, `copy_foreign`, the `foreign`
of `Stages.carriedOut`); a person's Canadian return (`canada_of`); and what
the returns set for the next year (`refund`, `us_base`, `canada_owing`,
`canada_base`, as `Returns.refund`, `Engine.usBase`, `Engine.canadaOwing`
and `Engine.canadaBase`), with the copies (`copy_members`, `copy_carry`).

**People.** A lemma that reads people does so among `n`, as `usReturn` and
`returns` do, and assumes every person it reads is among them, so the
reading drops nothing. Spec-level values that a caller has as functions of
the person (what each carried in, each member's income and Canada's tax on
it) are parameters, tied to the Rust lists by equations.

**Overflow.** Amounts are assumed at most `big`, or a small multiple of it
where a caller has only that (a return's regular tax and taxable income, at
most sixteen times `big`); every sum a loop adds is assumed at most `big`,
stated as the specification's sum. `returns_limit_shares_spec` restates
`limit_shares` for amounts up to sixteen times `big`, which a return's limit
can reach.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-! ## Helpers -/

theorem returns_at_spec {T : Type} (x : taxes.PerSource T) (s : taxes.Source) :
    taxes.at x s ⦃ r => r = perSource id x (source s) ⦄ := by
  cases s <;> simp [taxes.at, perSource, source]

theorem returns_perCategory_perSource {α β : Type} (f : α → β) (x : taxes.us.PerCategory (taxes.PerSource α))
    (k : US.Category) (s : Source) :
    perCategory (perSource f) x k s = f (perSource id (perCategory id x k) s) := by
  cases k <;> cases s <;> rfl

/-- The limit on a category's income from a source (`Stages.usReturn`'s
`limit`, word for word). -/
def limitOf (regular taxable : ℕ) (f : US.Filing) (t : US.Totals) (c : US.Category) (s : Source) : ℕ :=
  if s = .us then 0 else share regular (US.bears f t taxable c s) taxable

theorem limitOf_le (regular taxable : ℕ) (f : US.Filing) (t : US.Totals) (c : US.Category) (s : Source) :
    limitOf regular taxable f t c s ≤ regular := by
  unfold limitOf; split
  · exact Nat.zero_le _
  · exact share_le _ _ _

/-- The foreign tax paid on a member's category's income from a source, US
tax among Canada's (`Stages.usReturn`'s `paidOn`, for one member). -/
def paidOf (canadaPaid : US.Category → Source → ℕ) (c : US.Category) (s : Source) : ℕ :=
  if s = .us then 0 else canadaPaid c s + if s = .canada then canadaPaid c .us else 0

theorem paidOf_le {n : ℕ} (canadaPaid : US.Category → Source → ℕ) (le : ∀ c s, canadaPaid c s ≤ n)
    (c : US.Category) (s : Source) : paidOf canadaPaid c s ≤ 2 * n := by
  have := le c s
  have := le c .us
  unfold paidOf; split
  · omega
  · split <;> omega

/-! ## A limit and what was paid -/

/-- **The limit on a category's income from a source is the specification's.** -/
@[step]
theorem limit_on_spec (regular taxable : U128) (f : taxes.us.Filing) (t : taxes.us.Totals) (c : taxes.us.Category)
    (s : taxes.Source) (small : usTotalsWithin big (totals t)) (hr : regular.val ≤ 16 * big)
    (ht : taxable.val ≤ 16 * big) :
    taxes.returns.limit_on regular taxable f t c s ⦃ r =>
      r.val = limitOf regular.val taxable.val (filing f) (totals t) (category c) (source s) ⦄ := by
  unfold taxes.returns.limit_on
  step as ⟨b, b_eq⟩
  split
  · rename_i hb
    have hs : source s = .us := us_decide_true b_eq hb
    simp [limitOf, hs]
  · rename_i hb
    have hs : source s ≠ .us := us_decide_false b_eq hb
    step as ⟨i, i_eq⟩
    have : regular.val * min i.val taxable.val ≤ U128.max :=
      us_fits (m := 16) (n := 16) hr (le_trans (Nat.min_le_right _ _) ht) (by decide)
    step as ⟨r, r_eq⟩
    simp [limitOf, hs, r_eq, i_eq]

/-- **The foreign tax paid on a member's category's income from a source is
the specification's.** -/
@[step]
theorem paid_on_spec (x : taxes.us.PerCategory (taxes.PerSource U128)) (c : taxes.us.Category) (s : taxes.Source)
    (small : ∀ c s, baskets x c s ≤ 16 * big) :
    taxes.returns.paid_on x c s ⦃ r => r.val = paidOf (baskets x) (category c) (source s) ⦄ := by
  have := us_big_eq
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

/-! ## One member's and two spouses' carried tax -/

/-- **A year of one member's carried tax in a category from a source is the
specification's.** -/
@[step]
theorem carried_one_spec (c : taxes.us.Carried) (limit paid : U128) (ten : c.left.length = 10) :
    taxes.returns.carried_one c limit paid ⦃ r =>
      carried r.1 = ((carried c).year ⟨limit.val, paid.val, .credit⟩).1 ∧
        moved r.2 = ((carried c).year ⟨limit.val, paid.val, .credit⟩).2 ∧ r.1.left.length = 10 ⦄ := by
  unfold taxes.returns.carried_one
  step with carried_year_spec c _ ten as ⟨r, h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

/-- Two spouses' parts of a limit, for amounts at most sixteen times `big`. -/
theorem returns_limit_shares_spec (limit first second : U128) (hl : limit.val ≤ 16 * big)
    (hf : first.val ≤ 16 * big) (hs : second.val ≤ 16 * big) :
    taxes.us.limit_shares limit first second ⦃ r =>
      (r.1.val, r.2.val) = US.limitShares limit.val first.val second.val ⦄ := by
  have := us_big_eq
  unfold taxes.us.limit_shares
  step as ⟨w, w_eq⟩
  have : limit.val * min first.val w.val ≤ U128.max :=
    us_fits (m := 16) (n := 16) hl (le_trans (Nat.min_le_left _ _) hf) (by decide)
  step as ⟨s, s_eq⟩
  step as ⟨d, d_eq⟩
  simp [d_eq, s_eq, w_eq, US.limitShares]

/-- Two spouses' year in one category from one source (`Returns.carriedOn`'s
`both`): the limit shared by their incomes, then their carried tax. -/
def coupleYear (a b : US.Carried) (limit incomeA incomeB paidA paidB : ℕ) (jointBefore : Bool) :
    (US.Carried × US.Carried) × (US.Moved × US.Moved) :=
  US.Carried.couple a b ⟨(US.limitShares limit incomeA incomeB).1, paidA, .credit⟩
    ⟨(US.limitShares limit incomeA incomeB).2, paidB, .credit⟩ true jointBefore

/-- **A year of two spouses' carried tax in a category from a source is the
specification's.** -/
@[step]
theorem carried_two_spec (a b : taxes.us.Carried) (limit incomeA incomeB paidA paidB : U128) (jb : Bool)
    (ta : a.left.length = 10) (tb : b.left.length = 10) (sa : (carried a).left.sum ≤ big)
    (sb : (carried b).left.sum ≤ big) (hl : limit.val ≤ 16 * big) (hia : incomeA.val ≤ 16 * big)
    (hib : incomeB.val ≤ 16 * big) :
    taxes.returns.carried_two a b limit incomeA incomeB paidA paidB jb ⦃ r =>
      ((carried r.1.1, carried r.2.1), (moved r.1.2, moved r.2.2)) =
        coupleYear (carried a) (carried b) limit.val incomeA.val incomeB.val paidA.val paidB.val jb ∧
      r.1.1.left.length = 10 ∧ r.2.1.left.length = 10 ⦄ := by
  unfold taxes.returns.carried_two
  step with returns_limit_shares_spec limit incomeA incomeB hl hia hib as ⟨s1, s2, s_eq⟩
  step with couple_spec a b _ _ true jb ta tb sa sb as ⟨ca, cb, ma, mb, h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, h5, h6⟩
  simp only [coupleYear, ← s_eq]
  rw [h1, h2, h3, h4]
  rfl

/-- **Two spouses' year in one category from one source is the
specification's**: `coupleYear` on what each carried in, the return's limit,
their incomes and what each paid. -/
@[step]
theorem two_spec (x : taxes.returns.Input) (y : taxes.returns.Year1) (a b : Usize)
    (each : alloc.vec.Vec taxes.us.Totals) (regular taxable : U128) (f : taxes.us.Filing) (t : taxes.us.Totals)
    (c : taxes.us.Category) (s : taxes.Source) (jb : Bool)
    (ha : a.val < x.people.length) (hb : b.val < x.people.length) (hea : a.val < each.length)
    (heb : b.val < each.length) (hya : a.val < y.canada_paid.length) (hyb : b.val < y.canada_paid.length)
    (ta : ∀ k s, (perSource id (perCategory id x.people.val[a.val].carried.foreign k) s).left.length = 10)
    (tb : ∀ k s, (perSource id (perCategory id x.people.val[b.val].carried.foreign k) s).left.length = 10)
    (sa : ∀ k s, (perCategory (perSource carried) x.people.val[a.val].carried.foreign k s).left.sum ≤ big)
    (sb : ∀ k s, (perCategory (perSource carried) x.people.val[b.val].carried.foreign k s).left.sum ≤ big)
    (ia : ∀ k s, baskets each.val[a.val].foreign k s ≤ 16 * big)
    (ib : ∀ k s, baskets each.val[b.val].foreign k s ≤ 16 * big)
    (pa : ∀ k s, baskets y.canada_paid.val[a.val] k s ≤ 16 * big)
    (pb : ∀ k s, baskets y.canada_paid.val[b.val] k s ≤ 16 * big)
    (small : usTotalsWithin big (totals t)) (hr : regular.val ≤ 16 * big) (ht : taxable.val ≤ 16 * big) :
    taxes.returns.two x y a b each regular taxable f t c s jb ⦃ r =>
      ((carried r.1.1, carried r.2.1), (moved r.1.2, moved r.2.2)) =
        coupleYear (perCategory (perSource carried) x.people.val[a.val].carried.foreign (category c) (source s))
          (perCategory (perSource carried) x.people.val[b.val].carried.foreign (category c) (source s))
          (limitOf regular.val taxable.val (filing f) (totals t) (category c) (source s))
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
  step with limit_on_spec regular taxable f t c s small hr ht as ⟨l, l_eq⟩
  step with alloc.vec.Vec.index_usize_spec _ _ hea as ⟨ea, ea_eq⟩
  step as ⟨i1, i1_eq⟩
  step with alloc.vec.Vec.index_usize_spec _ _ heb as ⟨eb, eb_eq⟩
  step as ⟨i2, i2_eq⟩
  step with alloc.vec.Vec.index_usize_spec _ _ hya as ⟨za, za_eq⟩
  step with paid_on_spec za c s (by rw [za_eq]; exact pa) as ⟨i3, i3_eq⟩
  step with alloc.vec.Vec.index_usize_spec _ _ hyb as ⟨zb, zb_eq⟩
  step with paid_on_spec zb c s (by rw [zb_eq]; exact pb) as ⟨i4, i4_eq⟩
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
  have hl : l.val ≤ 16 * big := by rw [l_eq]; exact le_trans (limitOf_le _ _ _ _ _ _) hr
  have hi1 : i1.val ≤ 16 * big := by rw [i1_eq, ea_eq]; exact ia _ _
  have hi2 : i2.val ≤ 16 * big := by rw [i2_eq, eb_eq]; exact ib _ _
  step with carried_two_spec c1 c2 l i1 i2 i3 i4 jb tc1 tc2 sc1 sc2 hl hi1 hi2 as ⟨r, h, h5, h6⟩
  refine ⟨?_, h5, h6⟩
  rw [h, hc1, hc2, l_eq, i1_eq, i2_eq, i3_eq, i4_eq, ea_eq, eb_eq, za_eq, zb_eq]

/-! ## A return's members' carried tax -/

/-- A return's members' carried tax, read: each entry's person among `n`, and
what the year did with their tax in each separate limitation (`usReturn`'s
`carried`). -/
def carriedList (n : ℕ)
    (l : alloc.vec.Vec (Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved)))) :
    List (Fin n × (US.Category → Source → US.Carried × US.Moved)) :=
  l.val.filterMap fun m => (person n m.1).map (·, perCategory (perSource fun x => (carried x.1, moved x.2)) m.2)

theorem usReturn_carried (n : ℕ) (r : taxes.returns.UsReturn) : (usReturn n r).carried = carriedList n r.carried :=
  rfl

theorem returns_carriedOn_other {P A : Type} (carried : P → Carry A) (l : List P) (jb : Bool)
    (limit : US.Category → Source → ℕ) (income paid : P → US.Category → Source → ℕ) (h1 : l.length ≠ 1)
    (h2 : l.length ≠ 2) : Returns.carriedOn carried l jb limit income paid = [] := by
  match l, h1, h2 with
  | [], _, _ => rfl
  | [_], h, _ => simp at h
  | [_, _], _, h => simp at h
  | _ :: _ :: _ :: _, _, _ => rfl

theorem returns_filterMap_person_length {n : ℕ} (l : List Usize) (hm : ∀ m ∈ l, m.val < n) :
    (l.filterMap (person n)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha : a.val < n := hm a (by simp)
    simp [person, ha, ih fun m mem => hm m (by simp [mem])]

theorem returns_year_entry (c : taxes.us.Carried) (r : taxes.us.Carried × taxes.us.Moved) (l p : U128)
    (limit paid : ℕ) (hl : l.val = limit) (hp : p.val = paid)
    (h : carried r.1 = ((carried c).year ⟨l.val, p.val, .credit⟩).1 ∧
      moved r.2 = ((carried c).year ⟨l.val, p.val, .credit⟩).2 ∧ r.1.left.length = 10) :
    (carried r.1, moved r.2) = (carried c).year ⟨limit, paid, .credit⟩ := by
  rw [← hl, ← hp, h.1, h.2.1]

theorem returns_couple_entry (r : (taxes.us.Carried × taxes.us.Moved) × (taxes.us.Carried × taxes.us.Moved))
    (Y : (US.Carried × US.Carried) × (US.Moved × US.Moved))
    (h : ((carried r.1.1, carried r.2.1), (moved r.1.2, moved r.2.2)) = Y) :
    (carried r.1.1, moved r.1.2) = (Y.1.1, Y.2.1) ∧ (carried r.2.1, moved r.2.2) = (Y.1.2, Y.2.2) := by
  subst h; exact ⟨rfl, rfl⟩

/-- **What the year does with each member's carried tax on a return is the
specification's** (`Returns.carriedOn`), for the members' people among `n`:
what each carried in (`carriedIn`, the reading of their `carried.foreign`),
the return's limit (`limitOf`, `Stages.usReturn`'s `limit`), each member's
income (`income`, their totals' `foreign`) and Canada's tax on it
(`canadaPaid`, as `paidOf` reads it). Each entry's person is among `n` and
each carried list is ten years long. -/
@[step]
theorem carried_on_spec (x : taxes.returns.Input) (y : taxes.returns.Year1) (members : alloc.vec.Vec Usize)
    (each : alloc.vec.Vec taxes.us.Totals) (regular taxable : U128) (f : taxes.us.Filing) (t : taxes.us.Totals)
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
    (hcp : ∀ p k s, canadaPaid p k s ≤ 16 * big) (small : usTotalsWithin big (totals t))
    (hr : regular.val ≤ 16 * big) (ht : taxable.val ≤ 16 * big) :
    taxes.returns.carried_on x y members each regular taxable f t ⦃ r =>
      carriedList n r = Returns.carriedOn carriedIn (members.val.filterMap (person n)) x.joint_before
        (limitOf regular.val taxable.val (filing f) (totals t)) income (fun m => paidOf (canadaPaid m)) ∧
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
    have zs : ∀ k s, baskets z k s ≤ 16 * big := by rw [pq]; exact cq
    have t1 : q.carried.foreign.passive.us.left.length = 10 := tq .passive .us
    have t2 : q.carried.foreign.passive.canada.left.length = 10 := tq .passive .canada
    have t3 : q.carried.foreign.passive.resourced.left.length = 10 := tq .passive .resourced
    have t4 : q.carried.foreign.general.us.left.length = 10 := tq .general .us
    have t5 : q.carried.foreign.general.canada.left.length = 10 := tq .general .canada
    have t6 : q.carried.foreign.general.resourced.left.length = 10 := tq .general .resourced
    step with limit_on_spec regular taxable f t _ _ small hr ht as ⟨l1, l1_eq⟩
    step with paid_on_spec z _ _ zs as ⟨m1, m1_eq⟩
    step with carried_one_spec _ _ _ t1 as ⟨p1, h1a, h1b, h1c⟩
    step with limit_on_spec regular taxable f t _ _ small hr ht as ⟨l2, l2_eq⟩
    step with paid_on_spec z _ _ zs as ⟨m2, m2_eq⟩
    step with carried_one_spec _ _ _ t2 as ⟨p2, h2a, h2b, h2c⟩
    step with limit_on_spec regular taxable f t _ _ small hr ht as ⟨l3, l3_eq⟩
    step with paid_on_spec z _ _ zs as ⟨m3, m3_eq⟩
    step with carried_one_spec _ _ _ t3 as ⟨p3, h3a, h3b, h3c⟩
    step with limit_on_spec regular taxable f t _ _ small hr ht as ⟨l4, l4_eq⟩
    step with paid_on_spec z _ _ zs as ⟨m4, m4_eq⟩
    step with carried_one_spec _ _ _ t4 as ⟨p4, h4a, h4b, h4c⟩
    step with limit_on_spec regular taxable f t _ _ small hr ht as ⟨l5, l5_eq⟩
    step with paid_on_spec z _ _ zs as ⟨m5, m5_eq⟩
    step with carried_one_spec _ _ _ t5 as ⟨p5, h5a, h5b, h5c⟩
    step with limit_on_spec regular taxable f t _ _ small hr ht as ⟨l6, l6_eq⟩
    step with paid_on_spec z _ _ zs as ⟨m6, m6_eq⟩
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
      have pa : ∀ k s, baskets y.canada_paid.val[a'.val] k s ≤ 16 * big := by
        have := hpaid ⟨a'.val, an⟩; simp only at this; rw [this]; exact hcp _
      have pb : ∀ k s, baskets y.canada_paid.val[b'.val] k s ≤ 16 * big := by
        have := hpaid ⟨b'.val, bn⟩; simp only at this; rw [this]; exact hcp _
      step with two_spec x y a' b' each regular taxable f t _ _ _ ha hb hea heb hya hyb ta tb sa sb ia ib pa pb
        small hr ht as ⟨pua, pub, hpu, hpu1, hpu2⟩
      step with two_spec x y a' b' each regular taxable f t _ _ _ ha hb hea heb hya hyb ta tb sa sb ia ib pa pb
        small hr ht as ⟨pca, pcb, hpc, hpc1, hpc2⟩
      step with two_spec x y a' b' each regular taxable f t _ _ _ ha hb hea heb hya hyb ta tb sa sb ia ib pa pb
        small hr ht as ⟨pra, prb, hpr, hpr1, hpr2⟩
      step with two_spec x y a' b' each regular taxable f t _ _ _ ha hb hea heb hya hyb ta tb sa sb ia ib pa pb
        small hr ht as ⟨gua, gub, hgu, hgu1, hgu2⟩
      step with two_spec x y a' b' each regular taxable f t _ _ _ ha hb hea heb hya hyb ta tb sa sb ia ib pa pb
        small hr ht as ⟨gca, gcb, hgc, hgc1, hgc2⟩
      step with two_spec x y a' b' each regular taxable f t _ _ _ ha hb hea heb hya hyb ta tb sa sb ia ib pa pb
        small hr ht as ⟨gra, grb, hgr, hgr1, hgr2⟩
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

theorem returns_lossesOn_other {P : Type} (l : List P) (out : US.Losses) (F : P → US.Capital) (h1 : l.length ≠ 1)
    (h2 : l.length ≠ 2) : Returns.lossesOn l out F = [] := by
  match l, h1, h2 with
  | [], _, _ => rfl
  | [_], h, _ => simp at h
  | [_, _], _, h => simp at h
  | _ :: _ :: _ :: _, _, _ => rfl

/-- **What each member carries out of a US return's capital losses is the
specification's** (`Returns.lossesOn`), each member's capital gains and losses
`F` as `each` holds them. -/
@[step]
theorem losses_on_spec (members : alloc.vec.Vec Usize) (out : taxes.us.Losses) (each : alloc.vec.Vec taxes.us.Totals)
    {n : ℕ} (F : Fin n → US.Capital) (he : n ≤ each.length) (hm : ∀ m ∈ members.val, m.val < n)
    (hF : ∀ m ∈ members.val, ∀ h : m.val < n, capital (each.val[m.val]'(Nat.lt_of_lt_of_le h he)).capital = F ⟨m.val, h⟩)
    (hb : ∀ m ∈ members.val, ∀ h : m.val < n, (F ⟨m.val, h⟩).short ≤ big ∧ (F ⟨m.val, h⟩).long ≤ big)
    (ho : out.short.val ≤ big ∧ out.long.val ≤ big) :
    taxes.returns.losses_on members out each ⦃ r =>
      r.val.filterMap (fun m => (person n m.1).map (·, losses m.2)) =
        Returns.lossesOn (members.val.filterMap (person n)) (losses out) F ∧ ∀ m ∈ r.val, m.1.val < n ⦄ := by
  unfold taxes.returns.losses_on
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
    step as ⟨v, v_eq⟩
    have hl : members.val.filterMap (person n) = [⟨a'.val, an⟩] := by simp [ha, person, an]
    refine ⟨?_, ?_⟩
    · rw [hl]
      simp [v_eq, Returns.lossesOn, person, an]
    · intro m mem
      simp [v_eq] at mem
      subst mem
      exact an
  · rename_i notOne
    split
    · rename_i two
      have len : members.val.length = 2 := by scalar_tac
      obtain ⟨a, b, hab⟩ := List.length_eq_two.mp len
      have lt0 : (0#usize).val < members.length := by simp [len]
      have lt1 : (1#usize).val < members.length := by simp [len]
      step with alloc.vec.Vec.index_usize_spec _ _ lt0 as ⟨a', a'_eq⟩
      have : a' = a := by simp [a'_eq, hab]
      subst this
      have an : a'.val < n := hm a' (by simp [hab])
      step with alloc.vec.Vec.index_usize_spec _ _ (Nat.lt_of_lt_of_le an he) as ⟨ta, ta_eq⟩
      step with alloc.vec.Vec.index_usize_spec _ _ lt1 as ⟨b', b'_eq⟩
      have : b' = b := by simp [b'_eq, hab]
      subst this
      have bn : b'.val < n := hm b' (by simp [hab])
      step with alloc.vec.Vec.index_usize_spec _ _ (Nat.lt_of_lt_of_le bn he) as ⟨tb, tb_eq⟩
      have fa := hF a' (by simp [hab]) an
      have fb := hF b' (by simp [hab]) bn
      have ba := hb a' (by simp [hab]) an
      have bb := hb b' (by simp [hab]) bn
      rw [← ta_eq] at fa
      rw [← tb_eq] at fb
      rw [← fa] at ba
      rw [← fb] at bb
      step with split_spec out ta.capital tb.capital ho.1 ho.2 ba.1 ba.2 bb.1 bb.2 as ⟨la, lb, pr_eq⟩
      step as ⟨v, v_eq⟩
      step as ⟨w, w_eq⟩
      have hl : members.val.filterMap (person n) = [⟨a'.val, an⟩, ⟨b'.val, bn⟩] := by
        simp [hab, person, an, bn]
      have p1 := congrArg Prod.fst pr_eq
      have p2 := congrArg Prod.snd pr_eq
      simp only at p1 p2
      refine ⟨?_, ?_⟩
      · rw [hl]
        simp only [Returns.lossesOn]
        rw [← fa, ← fb, ← p1, ← p2]
        simp [w_eq, v_eq, person, an, bn]
      · intro m mem
        simp [w_eq, v_eq] at mem
        rcases mem with rfl | rfl
        · exact an
        · exact bn
    · rename_i notTwo
      simp only [WP.spec_ok]
      have len1 : members.val.length ≠ 1 := by intro h; apply notOne; scalar_tac
      have len2 : members.val.length ≠ 2 := by intro h; apply notTwo; scalar_tac
      refine ⟨?_, by simp⟩
      rw [returns_lossesOn_other _ _ _ (by rw [returns_filterMap_person_length _ hm]; exact len1)
        (by rw [returns_filterMap_person_length _ hm]; exact len2)]
      rfl

/-! ## Copies -/

@[step]
theorem in_category_pair_spec (x : taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved)))
    (c : taxes.us.Category) : taxes.returns.in_category_pair x c ⦃ r => r = perCategory id x (category c) ⦄ := by
  unfold taxes.returns.in_category_pair
  exact in_category_spec x c

@[step]
theorem copy_members_spec (v : alloc.vec.Vec Usize) : taxes.returns.copy_members v ⦃ r => r.val = v.val ⦄ := by
  unfold taxes.returns.copy_members taxes.returns.copy_members_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => v.length - i.val)
    (inv := fun (out, i) => i.val ≤ v.length ∧ out.val = v.val.take i.val)
  · rintro ⟨out, i⟩ ⟨le, out_eq⟩
    simp only
    unfold taxes.returns.copy_members_loop.body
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

/-- **A copy of what is carried in each separate limitation reads as what is
carried**, each list as long. -/
@[step]
theorem copy_foreign_spec (f : taxes.us.PerCategory (taxes.PerSource taxes.us.Carried)) :
    taxes.returns.copy_foreign f ⦃ r => perCategory (perSource carried) r = perCategory (perSource carried) f ∧
      ∀ k s, (perSource id (perCategory id r k) s).left.length = (perSource id (perCategory id f k) s).left.length ⦄ := by
  unfold taxes.returns.copy_foreign
  step as ⟨c0, h0, l0⟩
  step as ⟨c1, h1, l1⟩
  step as ⟨c2, h2, l2⟩
  step as ⟨c3, h3, l3⟩
  step as ⟨c4, h4, l4⟩
  step as ⟨c5, h5, l5⟩
  refine ⟨?_, ?_⟩
  · funext k s
    cases k <;> cases s <;> simp [perCategory, perSource, *]
  · intro k s
    cases k <;> cases s <;> simp [perCategory, perSource, *]

/-- **What a member carries out of a return's entry reads as the entry's
carried tax**, each list as long. -/
@[step]
theorem carried_out_of_spec (f : taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))) :
    taxes.returns.carried_out_of f ⦃ r =>
      perCategory (perSource carried) r = (fun k s => (perCategory (perSource fun x => (carried x.1, moved x.2)) f k s).1) ∧
      ∀ k s, (perSource id (perCategory id r k) s).left.length = (perSource id (perCategory id f k) s).1.left.length ⦄ := by
  rcases f with ⟨⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩, ⟨⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩⟩⟩
  unfold taxes.returns.carried_out_of
  dsimp only
  step as ⟨c0, h0, l0⟩
  step as ⟨c1, h1, l1⟩
  step as ⟨c2, h2, l2⟩
  step as ⟨c3, h3, l3⟩
  step as ⟨c4, h4, l4⟩
  step as ⟨c5, h5, l5⟩
  refine ⟨?_, ?_⟩
  · funext k s
    cases k <;> cases s <;> simp [perCategory, perSource, *]
  · intro k s
    cases k <;> cases s <;> simp [perCategory, perSource, *]

/-- **A copy of what a person carries, with their net tax owing to Canada, reads
as what they carry with it**, and needs no clamping if the original did not. -/
@[step]
theorem copy_carry_spec (c : taxes.returns.Carry) (owing : U128) :
    taxes.returns.copy_carry c owing ⦃ r => carry r = { carry c with owing := owing.val } ∧
      (carryValid c → carryValid r) ⦄ := by
  unfold taxes.returns.copy_carry
  step as ⟨pc, pc_eq, pc_len⟩
  step as ⟨v, v_eq⟩
  step as ⟨v1, v1_eq⟩
  step as ⟨v2, v2_eq⟩
  refine ⟨?_, ?_⟩
  · simp only [carry, pc_eq, nums, v_eq, v1_eq, forward, v2_eq]
  · rintro ⟨ten, seven, five⟩
    refine ⟨fun k s => by rw [pc_len]; exact ten k s, ?_, ?_⟩
    · simp only [alloc.vec.Vec.length] at seven ⊢
      rw [v1_eq]; exact seven
    · simp only [alloc.vec.Vec.length] at five ⊢
      rw [v2_eq]; exact five

/-! ## Sums over lists -/

/-- What `total` adds over a list read with `filterMap`: each entry's part,
nothing for one the reading drops. -/
theorem returns_total_filterMap {α β : Type} (l : List α) (g : α → Option β) (F : β → ℕ) :
    total (l.filterMap g) F = (l.map fun m => (g m).elim 0 F).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases h : g a with
    | none => simpa using ih
    | some b => simp only [total, List.map_cons, List.sum_cons, Option.elim] at ih ⊢; rw [ih]

theorem returns_sum_take_le {α : Type} (l : List α) (G : α → ℕ) (k : ℕ) :
    ((l.take k).map G).sum ≤ (l.map G).sum := by
  have := List.sum_take_add_sum_drop (l.map G) k
  rw [← List.map_take] at this
  omega

theorem returns_sum_take_succ {α : Type} (l : List α) (G : α → ℕ) (k : ℕ) (lt : k < l.length) :
    ((l.take (k + 1)).map G).sum = ((l.take k).map G).sum + G l[k] := by
  rw [List.take_succ_eq_append_getElem lt, List.map_append, List.sum_append]
  simp

/-! ## The foreign tax a return credits -/

theorem returns_paid_in_loop0_spec (y : taxes.returns.Year1) (members : alloc.vec.Vec Usize) (c : taxes.us.Category)
    (s : taxes.Source) (G : Usize → ℕ) (inb : ∀ m ∈ members.val, m.val < y.canada_paid.length)
    (hG : ∀ m ∈ members.val, ∀ h : m.val < y.canada_paid.length,
      baskets y.canada_paid.val[m.val] (category c) (source s) = G m)
    (fits : (members.val.map G).sum ≤ big) :
    taxes.returns.paid_in_loop0 y members c s 0#u128 0#usize ⦃ r => r.val = (members.val.map G).sum ⦄ := by
  have := us_big_eq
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

/-- The absorbed carried tax of an entry in a category from a source. -/
def absorbedOf (c : US.Category) (s : Source)
    (m : Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))) : ℕ :=
  (perSource id (perCategory id m.2 c) s).2.absorbed.val

theorem returns_paid_in_loop1_spec
    (l : alloc.vec.Vec (Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))))
    (c : taxes.us.Category) (s : taxes.Source) (fits : (l.val.map (absorbedOf (category c) (source s))).sum ≤ big) :
    taxes.returns.paid_in_loop1 l c s 0#u128 0#usize ⦃ r =>
      r.val = (l.val.map (absorbedOf (category c) (source s))).sum ⦄ := by
  have := us_big_eq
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

theorem returns_total_members {n : ℕ} (l : List Usize) (F : Fin n → ℕ) :
    total (l.filterMap (person n)) F = (l.map fun m => (person n m).elim 0 F).sum :=
  returns_total_filterMap l (person n) F

theorem returns_total_absorbed {n : ℕ}
    (l : alloc.vec.Vec (Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))))
    (hl : ∀ m ∈ l.val, m.1.val < n) (c : US.Category) (s : Source) :
    total (carriedList n l) (fun x => (x.2 c s).2.absorbed) = (l.val.map (absorbedOf c s)).sum := by
  rw [carriedList, returns_total_filterMap]
  congr 1
  apply List.map_congr_left
  intro m mem
  simp only [person, hl m mem, ↓reduceDIte, Option.map_some, Option.elim, absorbedOf,
    returns_perCategory_perSource]
  rfl

/-- **The foreign tax on a category's income from a source a return credits is
the specification's** (`Stages.usReturn`'s `foreignPaid`): Canada's tax on
each member's, and each member's carried tax absorbed, for members and
entries among `n`, each sum at most `big`. -/
@[step]
theorem paid_in_spec (y : taxes.returns.Year1) (members : alloc.vec.Vec Usize)
    (l : alloc.vec.Vec (Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))))
    (c : taxes.us.Category) (s : taxes.Source) {n : ℕ} (canadaPaid : Fin n → US.Category → Source → ℕ)
    (hy : n ≤ y.canada_paid.length) (hm : ∀ m ∈ members.val, m.val < n) (hl : ∀ m ∈ l.val, m.1.val < n)
    (hpaid : ∀ p : Fin n, baskets (y.canada_paid.val[p.val]'(Nat.lt_of_lt_of_le p.isLt hy)) = canadaPaid p)
    (fitsPaid : total (members.val.filterMap (person n)) (canadaPaid · (category c) (source s)) ≤ big)
    (fitsAbsorbed : total (carriedList n l) (fun x => (x.2 (category c) (source s)).2.absorbed) ≤ big) :
    taxes.returns.paid_in y members l c s ⦃ r => r.val =
      total (members.val.filterMap (person n)) (canadaPaid · (category c) (source s)) +
        total (carriedList n l) (fun x => (x.2 (category c) (source s)).2.absorbed) ⦄ := by
  have := us_big_eq
  rw [returns_total_members] at fitsPaid ⊢
  rw [returns_total_absorbed l hl] at fitsAbsorbed ⊢
  unfold taxes.returns.paid_in
  step with returns_paid_in_loop0_spec y members c s _ (fun m mem => Nat.lt_of_lt_of_le (hm m mem) hy)
    (fun m mem h => by simp only [person, hm m mem, ↓reduceDIte, Option.elim]; rw [← hpaid]) fitsPaid as ⟨a, a_eq⟩
  step with returns_paid_in_loop1_spec l c s fitsAbsorbed as ⟨b, b_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, a_eq, b_eq]

/-- **The foreign tax on a category's income from each source a return credits
is the specification's** (`foreignPaid`, by source). -/
@[step]
theorem paid_sources_spec (y : taxes.returns.Year1) (members : alloc.vec.Vec Usize)
    (l : alloc.vec.Vec (Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))))
    (c : taxes.us.Category) {n : ℕ} (canadaPaid : Fin n → US.Category → Source → ℕ)
    (hy : n ≤ y.canada_paid.length) (hm : ∀ m ∈ members.val, m.val < n) (hl : ∀ m ∈ l.val, m.1.val < n)
    (hpaid : ∀ p : Fin n, baskets (y.canada_paid.val[p.val]'(Nat.lt_of_lt_of_le p.isLt hy)) = canadaPaid p)
    (fitsPaid : ∀ s, total (members.val.filterMap (person n)) (canadaPaid · (category c) s) ≤ big)
    (fitsAbsorbed : ∀ s, total (carriedList n l) (fun x => (x.2 (category c) s).2.absorbed) ≤ big) :
    taxes.returns.paid_sources y members l c ⦃ r => ∀ s, amounts r s =
      total (members.val.filterMap (person n)) (canadaPaid · (category c) s) +
        total (carriedList n l) (fun x => (x.2 (category c) s).2.absorbed) ⦄ := by
  unfold taxes.returns.paid_sources
  step with paid_in_spec y members l c .Us canadaPaid hy hm hl hpaid (fitsPaid _) (fitsAbsorbed _) as ⟨a, a_eq⟩
  step with paid_in_spec y members l c .Canada canadaPaid hy hm hl hpaid (fitsPaid _) (fitsAbsorbed _) as ⟨b, b_eq⟩
  step with paid_in_spec y members l c .Resourced canadaPaid hy hm hl hpaid (fitsPaid _) (fitsAbsorbed _)
    as ⟨d, d_eq⟩
  intro s
  cases s
  · exact a_eq
  · exact b_eq
  · exact d_eq

/-! ## Finding a person's entry and return -/

/-- **The first entry for `p` in a return's members' carried tax**: its place,
or none if there is none. -/
@[step]
theorem entry_of_spec {T : Type} (l : alloc.vec.Vec (Usize × T)) (p : Usize) :
    taxes.returns.entry_of l p ⦃ r => match r with
      | none => l.val.find? (·.1 = p) = none
      | some j => ∃ h : j.val < l.length, l.val.find? (·.1 = p) = some l.val[j.val] ⦄ := by
  unfold taxes.returns.entry_of taxes.returns.entry_of_loop
  apply loop.spec_decr_nat (measure := fun j => l.length - j.val)
    (inv := fun j => j.val ≤ l.length ∧ (l.val.take j.val).find? (·.1 = p) = none)
  · rintro j ⟨le, absent⟩
    unfold taxes.returns.entry_of_loop.body
    dsimp only
    split
    · have lt : j.val < l.length := by scalar_tac
      have lt' : j.val < l.val.length := by simpa using lt
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨k, pc, k_eq⟩
      split
      · rename_i yes
        simp only [WP.spec_ok]
        refine ⟨lt, ?_⟩
        conv_lhs => rw [← List.take_append_drop j.val l.val]
        rw [List.find?_append, absent, Option.none_or, List.drop_eq_getElem_cons lt', List.find?_cons, ← k_eq]
        simp [yes]
      · rename_i no
        step as ⟨j1, j1_eq⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [j1_eq, List.take_succ_eq_append_getElem lt', List.find?_append, absent, Option.none_or, ← k_eq]
        simp [no]
    · have all : j.val = l.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [all] at absent
      simpa using absent
  · exact ⟨by simp, by simp⟩

/-- **The first Canadian return of `p`**: its place, or none if there is
none. -/
@[step]
theorem canada_of_spec (cs : alloc.vec.Vec taxes.returns.CanadaReturn) (p : Usize) :
    taxes.returns.canada_of cs p ⦃ r => match r with
      | none => cs.val.find? (·.person = p) = none
      | some i => ∃ h : i.val < cs.length, cs.val.find? (·.person = p) = some cs.val[i.val] ⦄ := by
  unfold taxes.returns.canada_of taxes.returns.canada_of_loop
  apply loop.spec_decr_nat (measure := fun i => cs.length - i.val)
    (inv := fun i => i.val ≤ cs.length ∧ (cs.val.take i.val).find? (·.person = p) = none)
  · rintro i ⟨le, absent⟩
    unfold taxes.returns.canada_of_loop.body
    dsimp only
    split
    · have lt : i.val < cs.length := by scalar_tac
      have lt' : i.val < cs.val.length := by simpa using lt
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨cr, cr_eq⟩
      split
      · rename_i yes
        simp only [WP.spec_ok]
        refine ⟨lt, ?_⟩
        conv_lhs => rw [← List.take_append_drop i.val cs.val]
        rw [List.find?_append, absent, Option.none_or, List.drop_eq_getElem_cons lt', List.find?_cons, ← cr_eq]
        simp [yes]
      · rename_i no
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [i1_eq, List.take_succ_eq_append_getElem lt', List.find?_append, absent, Option.none_or, ← cr_eq]
        simp [no]
    · have all : i.val = cs.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [all] at absent
      simpa using absent
  · exact ⟨by simp, by simp⟩

/-- Finding a person among entries read with their people among `n` is
finding them among the Rust entries. -/
theorem returns_find_person {α β : Type} {n : ℕ} (l : List (Usize × α)) (R : α → β) (q : Fin n) (p : Usize)
    (hq : q.val = p.val) (lt : ∀ m ∈ l, m.1.val < n) :
    (l.filterMap fun m => (person n m.1).map (·, R m.2)).find? (·.1 = q) =
      (l.find? (·.1 = p)).map fun m => (q, R m.2) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha : a.1.val < n := lt a (by simp)
    have ih := ih fun m mem => lt m (by simp [mem])
    have hpa : person n a.1 = some ⟨a.1.val, ha⟩ := by simp [person, ha]
    by_cases h : a.1 = p
    · have : (⟨a.1.val, ha⟩ : Fin n) = q := Fin.ext (by show a.1.val = q.val; rw [hq, h])
      simp only [List.filterMap_cons, hpa, Option.map_some]
      simp only [List.find?_cons, this, decide_true]
      simp only [h, decide_true, Option.map_some]
    · have : (⟨a.1.val, ha⟩ : Fin n) ≠ q := fun e => h ((UScalar.eq_equiv _ _).mpr (by rw [← hq, ← e]))
      simp only [List.filterMap_cons, hpa, Option.map_some, List.find?_cons, this, h, decide_false]
      exact ih

/-- Finding a person's Canadian return among those read with their people
among `n` is finding it among the Rust returns. -/
theorem returns_find_canada {n : ℕ} (l : List taxes.returns.CanadaReturn) (q : Fin n) (p : Usize)
    (hq : q.val = p.val) (lt : ∀ c ∈ l, c.person.val < n) :
    (l.filterMap (canadaReturnOf n)).find? (·.person = q) = (l.find? (·.person = p)).bind (canadaReturnOf n) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha : a.person.val < n := lt a (by simp)
    have ih := ih fun m mem => lt m (by simp [mem])
    have hpa : person n a.person = some ⟨a.person.val, ha⟩ := by simp [person, ha]
    by_cases h : a.person = p
    · have : (⟨a.person.val, ha⟩ : Fin n) = q := Fin.ext (by show a.person.val = q.val; rw [hq, h])
      simp only [List.filterMap_cons, canadaReturnOf, hpa, Option.map_some]
      simp only [List.find?_cons, this, decide_true]
      simp only [h, decide_true, Option.bind_some]
      simp only [canadaReturnOf, hpa, Option.map_some, this]
    · have : (⟨a.person.val, ha⟩ : Fin n) ≠ q := fun e => h ((UScalar.eq_equiv _ _).mpr (by rw [← hq, ← e]))
      simp only [List.filterMap_cons, canadaReturnOf, hpa, Option.map_some, List.find?_cons, this, h, decide_false]
      exact ih

/-! ## What each person carries out -/

/-- **What a person carries out of the US returns is the specification's**
(`Stages.carriedOut`'s `foreign`): what the first entry for them among the
returns' members' carried tax says, or what they carried in (`cin`), for
entries among `n`; each list ten years long. -/
@[step]
theorem foreign_out_spec (us : alloc.vec.Vec taxes.returns.UsReturn) (p : Usize)
    (cin : taxes.us.PerCategory (taxes.PerSource taxes.us.Carried)) {n : ℕ} (q : Fin n) (hq : q.val = p.val)
    (hc : ∀ u ∈ us.val, ∀ m ∈ u.carried.val, m.1.val < n)
    (tin : ∀ k s, (perSource id (perCategory id cin k) s).left.length = 10)
    (tus : ∀ u ∈ us.val, ∀ m ∈ u.carried.val, ∀ k s, (perSource id (perCategory id m.2 k) s).1.left.length = 10) :
    taxes.returns.foreign_out us p cin ⦃ r =>
      perCategory (perSource carried) r =
        (((us.val.map (usReturn n)).flatMap (·.carried)).find? (·.1 = q)).elim (perCategory (perSource carried) cin)
          (fun x c s => (x.2 c s).1) ∧
      ∀ k s, (perSource id (perCategory id r k) s).left.length = 10 ⦄ := by
  unfold taxes.returns.foreign_out taxes.returns.foreign_out_loop
  apply loop.spec_decr_nat (measure := fun i => us.length - i.val)
    (inv := fun i => i.val ≤ us.length ∧
      (((us.val.take i.val).map (usReturn n)).flatMap (·.carried)).find? (·.1 = q) = none)
  · rintro i ⟨le, absent⟩
    unfold taxes.returns.foreign_out_loop.body
    dsimp only
    split
    · have lt : i.val < us.length := by scalar_tac
      have lt' : i.val < us.val.length := by simpa using lt
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨ur, ur_eq⟩
      have umem : ur ∈ us.val := by rw [ur_eq]; exact List.getElem_mem _
      have found := returns_find_person ur.carried.val (perCategory (perSource fun x => (carried x.1, moved x.2)))
        q p hq (hc ur umem)
      step as ⟨o, o_eq⟩
      cases o with
      | none =>
        simp only at o_eq ⊢
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [i1_eq, List.take_succ_eq_append_getElem lt', List.map_append, List.flatMap_append, List.find?_append,
          absent, Option.none_or, ← ur_eq]
        simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [usReturn_carried, carriedList, found, o_eq]
        rfl
      | some j =>
        simp only at o_eq ⊢
        obtain ⟨hj, hfind⟩ := o_eq
        step with alloc.vec.Vec.index_usize_spec _ _ hj as ⟨k, pc, pc_eq⟩
        step as ⟨pc1, h1, h2⟩
        have mmem : ur.carried.val[j.val] ∈ ur.carried.val := List.getElem_mem _
        refine ⟨?_, ?_⟩
        · rw [h1]
          conv_rhs => rw [← List.take_append_drop i.val us.val, List.drop_eq_getElem_cons lt']
          rw [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons, List.find?_append, absent,
            Option.none_or, List.find?_append, ← ur_eq, usReturn_carried, carriedList, found, hfind]
          simp only [Option.map_some, Option.some_or, Option.elim]
          rw [← pc_eq]
        · intro c s
          rw [h2]
          have := tus ur umem _ mmem c s
          rw [← pc_eq] at this
          exact this
    · have all : i.val = us.length := by scalar_tac
      step as ⟨r, h1, h2⟩
      refine ⟨?_, fun k s => by rw [h2]; exact tin k s⟩
      rw [all] at absent
      simp only [alloc.vec.Vec.length, List.take_length] at absent
      rw [h1, absent]
      rfl
  · exact ⟨by simp, by simp⟩

/-- **What a person carries out of the US returns' capital losses is the
specification's** (`Stages.carriedOut`'s `usLosses`): what the first entry for
them among the returns' members' losses says, or what they carried in (`cin`),
for entries among `n`. -/
@[step]
theorem losses_out_of_spec (us : alloc.vec.Vec taxes.returns.UsReturn) (p : Usize) (cin : taxes.us.Losses) {n : ℕ}
    (q : Fin n) (hq : q.val = p.val) (hc : ∀ u ∈ us.val, ∀ m ∈ u.losses.val, m.1.val < n) :
    taxes.returns.losses_out_of us p cin ⦃ r =>
      losses r = (((us.val.map (usReturn n)).flatMap (·.losses)).find? (·.1 = q)).elim (losses cin) (·.2) ⦄ := by
  unfold taxes.returns.losses_out_of taxes.returns.losses_out_of_loop
  apply loop.spec_decr_nat (measure := fun i => us.length - i.val)
    (inv := fun i => i.val ≤ us.length ∧
      (((us.val.take i.val).map (usReturn n)).flatMap (·.losses)).find? (·.1 = q) = none)
  · rintro i ⟨le, absent⟩
    unfold taxes.returns.losses_out_of_loop.body
    dsimp only
    split
    · have lt : i.val < us.length := by scalar_tac
      have lt' : i.val < us.val.length := by simpa using lt
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨ur, ur_eq⟩
      have umem : ur ∈ us.val := by rw [ur_eq]; exact List.getElem_mem _
      have found := returns_find_person ur.losses.val losses q p hq (hc ur umem)
      step as ⟨o, o_eq⟩
      cases o with
      | none =>
        simp only at o_eq ⊢
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [i1_eq, List.take_succ_eq_append_getElem lt', List.map_append, List.flatMap_append, List.find?_append,
          absent, Option.none_or, ← ur_eq]
        simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        show (ur.losses.val.filterMap fun m => (person n m.1).map (·, losses m.2)).find? _ = none
        rw [found, o_eq]
        rfl
      | some j =>
        simp only at o_eq ⊢
        obtain ⟨hj, hfind⟩ := o_eq
        step with alloc.vec.Vec.index_usize_spec _ _ hj as ⟨k, pc, pc_eq⟩
        conv_rhs => rw [← List.take_append_drop i.val us.val, List.drop_eq_getElem_cons lt']
        rw [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons, List.find?_append, absent,
          Option.none_or, List.find?_append, ← ur_eq]
        show losses pc = (((ur.losses.val.filterMap fun m => (person n m.1).map (·, losses m.2)).find? _).or _).elim _ _
        rw [found, hfind]
        simp only [Option.map_some, Option.some_or, Option.elim]
        rw [← pc_eq]
    · have all : i.val = us.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [all] at absent
      simp only [alloc.vec.Vec.length, List.take_length] at absent
      rw [absent]
      rfl
  · exact ⟨by simp, by simp⟩

/-! ## What the returns set for the next year -/

/-- What an entry of a return's members' carried tax carries back, in the four
separate limitations from abroad. -/
def backsOf (m : Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))) : ℕ :=
  m.2.passive.canada.2.back.val + (m.2.passive.resourced.2.back.val +
    (m.2.general.canada.2.back.val + (m.2.general.resourced.2.back.val + 0)))

theorem returns_refund_inner_spec (sum : U128)
    (l : alloc.vec.Vec (Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))))
    (fits : sum.val + (l.val.map backsOf).sum ≤ big) :
    taxes.returns.refund_loop0_loop0 sum l 0#usize ⦃ r => r.val = sum.val + (l.val.map backsOf).sum ⦄ := by
  have := us_big_eq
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

theorem returns_refund_rust_spec (r : taxes.returns.Returns)
    (fits : (r.us.val.map fun u => (u.carried.val.map backsOf).sum).sum ≤ big) :
    taxes.returns.refund r ⦃ v => v.val = (r.us.val.map fun u => (u.carried.val.map backsOf).sum).sum ⦄ := by
  have := us_big_eq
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
      step with returns_refund_inner_spec acc ur.carried (by omega) as ⟨s1, s1_eq⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [s1_eq, i1_eq, next, acc_eq]
    · have all : i.val = r.us.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [acc_eq, all]
      simp
  · simp

theorem returns_refund_eq (r : taxes.returns.Returns) {n : ℕ}
    (hc : ∀ u ∈ r.us.val, ∀ m ∈ u.carried.val, m.1.val < n) :
    (returns n r).refund = (r.us.val.map fun u => (u.carried.val.map backsOf).sum).sum := by
  unfold Returns.refund returns
  rw [total, List.map_map]
  congr 1
  apply List.map_congr_left
  intro u mem
  simp only [Function.comp, usReturn_carried]
  rw [carriedList, returns_total_filterMap]
  congr 1
  apply List.map_congr_left
  intro m mm
  simp only [person, hc u mem m mm, ↓reduceDIte, Option.map_some, Option.elim]
  rfl

/-- **What the year refunds of the year before's US tax is the
specification's** (`Returns.refund`), for entries among `n` and a refund at
most `big`. -/
@[step]
theorem refund_spec (r : taxes.returns.Returns) {n : ℕ} (hc : ∀ u ∈ r.us.val, ∀ m ∈ u.carried.val, m.1.val < n)
    (fits : (returns n r).refund ≤ big) :
    taxes.returns.refund r ⦃ v => v.val = (returns n r).refund ⦄ := by
  rw [returns_refund_eq r hc] at fits ⊢
  exact returns_refund_rust_spec r fits

/-- What a US return sets for the next year's instalments. -/
def priorOf (u : taxes.returns.UsReturn) : ℕ :=
  US.priorYear (owed u.owed).total u.agi.val (decide (filing u.filing = .separate))

theorem returns_priorYear_ge (tax agi : ℕ) (separate : Bool) : tax ≤ US.priorYear tax agi separate := by
  unfold US.priorYear; split <;> omega

theorem returns_usBase_eq (r : taxes.returns.Returns) (n : ℕ) :
    Engine.usBase (returns n r) = (r.us.val.map priorOf).sum := by
  unfold Engine.usBase returns
  rw [total, List.map_map]
  rfl

/-- **The base of the next year's US instalments is the specification's**
(`Engine.usBase`), for each return's regular tax at most sixteen times `big`
and the base at most `big`. -/
@[step]
theorem us_base_spec (r : taxes.returns.Returns) (n : ℕ) (hreg : ∀ u ∈ r.us.val, u.owed.regular.val ≤ 16 * big)
    (fits : Engine.usBase (returns n r) ≤ big) :
    taxes.returns.us_base r ⦃ v => v.val = Engine.usBase (returns n r) ⦄ := by
  have := us_big_eq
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
      have ge := returns_priorYear_ge (owed u.owed).total u.agi.val (decide (filing u.filing = .separate))
      have hpu : priorOf u ≤ big := by omega
      have hu : (owed u.owed).total ≤ big := le_trans ge hpu
      simp only [US.Owed.total, owed] at hu
      step with owed_total_spec u.owed (hreg u umem) (by omega) (by omega) (by omega) as ⟨tax, tax_eq⟩
      step as ⟨b, b_eq⟩
      step with prior_year_spec tax u.agi b (by rw [tax_eq]; simp only [US.Owed.total, owed]; omega)
        as ⟨py, py_eq⟩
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
(`Engine.canadaOwing`), for a return of one of the input's people, each part
of its tax at most `big`. -/
@[step]
theorem canada_owing_spec (x : taxes.returns.Input) (c : taxes.returns.CanadaReturn)
    (hp : c.person.val < x.people.length) (hf : c.federal.val ≤ big) (hpr : c.provincial.val ≤ big)
    (hre : c.recovery.val ≤ big) :
    taxes.returns.canada_owing x c ⦃ v =>
      v.val = c.federal.val + c.provincial.val + c.recovery.val - (x.people.val[c.person.val]'hp).withheld.val ∧
      ∀ cr ∈ canadaReturnOf x.people.length c, v.val = Engine.canadaOwing (input x).withheld cr ⦄ := by
  have := us_big_eq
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

/-- What a Canadian return adds to the base of the next year's instalments. -/
def canadaBaseOf (x : taxes.returns.Input) (c : taxes.returns.CanadaReturn) : ℕ :=
  (canadaReturnOf x.people.length c).elim 0 fun cr =>
    if Canada.exempt (input x).canadaRates (Engine.canadaOwing (input x).withheld cr)
      ((input x).carried cr.person).owing then 0
    else Engine.canadaOwing (input x).withheld cr

theorem returns_canadaBase_eq (x : taxes.returns.Input) (r : taxes.returns.Returns) :
    Engine.canadaBase (input x).canadaRates (returns x.people.length r) (input x).withheld (input x).carried =
      (r.canada.val.map (canadaBaseOf x)).sum := by
  unfold Engine.canadaBase returns
  rw [returns_total_filterMap]
  rfl

theorem returns_canadaBaseOf_eq (x : taxes.returns.Input) (c : taxes.returns.CanadaReturn)
    (hp : c.person.val < x.people.length) (owing : ℕ)
    (ho : ∀ cr ∈ canadaReturnOf x.people.length c, owing = Engine.canadaOwing (input x).withheld cr) :
    canadaBaseOf x c =
      if owing ≤ x.canada_rates.instalment_threshold.val ∧
        (x.people.val[c.person.val]'hp).carried.owing.val ≤ x.canada_rates.instalment_threshold.val then 0
      else owing := by
  have hread : canadaReturnOf x.people.length c = some ⟨⟨c.person.val, hp⟩, canadaReturn c.filed, c.federal.val,
      c.provincial.val, c.recovery.val, c.contributions.val, (forward 7 c.carried, forwardMoved c.moved),
      (forward 5 c.gifts, forwardMoved c.gifts_moved)⟩ := by
    simp [canadaReturnOf, person, hp]
  have := ho _ (by rw [hread]; rfl)
  rw [canadaBaseOf, hread]
  simp only [Option.elim]
  rw [← this]
  by_cases h1 : owing ≤ x.canada_rates.instalment_threshold.val <;>
    simp [Canada.exempt, input, canadaRates, carry, h1]

/-- **The base of the next year's Canadian instalments is the specification's**
(`Engine.canadaBase`), for returns of the input's people, each part of each
return's tax at most `big` and the base at most `big`. -/
@[step]
theorem canada_base_spec (x : taxes.returns.Input) (r : taxes.returns.Returns)
    (hp : ∀ c ∈ r.canada.val, c.person.val < x.people.length)
    (small : ∀ c ∈ r.canada.val, c.federal.val ≤ big ∧ c.provincial.val ≤ big ∧ c.recovery.val ≤ big)
    (fits : Engine.canadaBase (input x).canadaRates (returns x.people.length r) (input x).withheld
      (input x).carried ≤ big) :
    taxes.returns.canada_base x r ⦃ v =>
      v.val = Engine.canadaBase (input x).canadaRates (returns x.people.length r) (input x).withheld
        (input x).carried ⦄ := by
  have := us_big_eq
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
      step with canada_owing_spec x c hc s1 s2 s3 as ⟨owing, o1, o2⟩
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
