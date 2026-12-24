module

public import Merrillfront.Law.Engine.Proof.US
public import Merrillfront.Law.Engine.Proof.Carryover

/-!
# The small pieces of the Rust year's returns

What the small functions of `returns.rs` that the year's assembly calls
compute, each against the specification's counterpart and read through
`Reading.lean`: a return's limit on a category's income from a source and
the foreign tax paid on a member's (`limit_on`, `paid_on`, as `limitOf` and
`paidOf`, the `limit` and `paidOn` of `Stages.At.usReturnPrepared`); a year of one
member's and of two spouses' carried tax (`carried_one`, `carried_two`,
`two`); each member's carried tax on a return (`carried_on`, as
`Returns.carriedOn`, the result read with `carriedList`); the foreign tax a
return credits (`paid_in`, `paid_sources`, `Stages.At.usReturnPrepared`'s
`foreignPaid`); what each person carries out of the US returns
(`entry_of`, `foreign_out`, `carried_out_of`, `copy_foreign`, the `foreign`
of `Stages.At.carriedOutWith`); a person's Canadian return (`canada_of`); and what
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

/-- The limit on a category's income from a source (`Stages.At.usReturnPrepared`'s
`limit`, `US.basketLimit`): its share of the regular tax in the regular credit's limit, `income` of
`whole`. -/
def limitOf (regular whole : ℕ) (income : US.Category → Source → ℕ) (c : US.Category) (s : Source) : ℕ :=
  if s = .us then 0 else share regular (income c s) whole

theorem limitOf_le (regular whole : ℕ) (income : US.Category → Source → ℕ) (c : US.Category) (s : Source) :
    limitOf regular whole income c s ≤ regular := by
  unfold limitOf; split
  · exact Nat.zero_le _
  · exact share_le _ _ _

/-- The foreign tax paid on a member's category's income from a source, US
tax among Canada's (`Stages.At.usReturnPrepared`'s `paidOn`, for one member). -/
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
theorem limit_on_spec (regular : U128) (lim : taxes.us.Limit) (c : taxes.us.Category) (s : taxes.Source)
    (hr : regular.val ≤ 16 * big) (hlim : ∀ k s, baskets lim.income k s ≤ 16 * big) :
    taxes.returns.limit_on regular lim c s ⦃ r =>
      r.val = limitOf regular.val lim.whole.val (baskets lim.income) (category c) (source s) ⦄ := by
  unfold taxes.returns.limit_on
  step as ⟨b, b_eq⟩
  split
  · rename_i hb
    have hs : source s = .us := us_decide_true b_eq hb
    simp [limitOf, hs]
  · rename_i hb
    have hs : source s ≠ .us := us_decide_false b_eq hb
    step as ⟨i, i_eq⟩
    have : regular.val * min i.val lim.whole.val ≤ U128.max :=
      us_fits (m := 16) (n := 16) hr (le_trans (Nat.min_le_left _ _) (by rw [i_eq]; exact hlim _ _)) (by decide)
    step as ⟨r, r_eq⟩
    simp [limitOf, hs, r_eq, i_eq]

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

/-- The absorbed carried tax of an entry in a category from a source. -/
def absorbedOf (c : US.Category) (s : Source)
    (m : Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))) : ℕ :=
  (perSource id (perCategory id m.2 c) s).2.absorbed.val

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
(`Stages.At.carriedOutWith`'s `foreign`): what the first entry for them among the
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
specification's** (`Stages.At.carriedOutWith`'s `usLosses`): what the first entry for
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

/-- What a US return sets for the next year's instalments. -/
def priorOf (u : taxes.returns.UsReturn) : ℕ :=
  US.priorYear (owed u.owed).total u.agi.val (decide (filing u.filing = .separate))

theorem returns_usBase_eq (r : taxes.returns.Returns) (n : ℕ) :
    Engine.usBase (returns n r) = (r.us.val.map priorOf).sum := by
  unfold Engine.usBase returns
  rw [total, List.map_map]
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

end Merrillfront.Law.RustTaxes
