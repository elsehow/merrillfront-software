module

public import Merrillfront.Simulator.Ledger.Year

/-!
# The year's pay and income figures

What `ledger.record_pay`, `ledger.record_income` and `ledger.distribute` compute: each adds
whole real cents to the figures of the tax year, owner by owner, in a fixed order, and a
refusal leaves what was already added.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Figures

open Merrillfront.Simulator.Ledger

/-- The numbers in a table of figures, row by row. -/
def rowsOf {n m : Usize} (a : Array (Array U64 n) m) : List (List ℕ) :=
  a.val.map fun r => r.val.map (·.val)

theorem im0 {α : Type} (x : Array α 2#usize) {a b : α} (h : x.val = [a, b]) :
    x.index_mut_usize 0#usize = .ok (a, x.set 0#usize) := by
  simp [Array.index_mut_usize, Array.index_usize, h]

theorem im1 {α : Type} (x : Array α 2#usize) {a b : α} (h : x.val = [a, b]) :
    x.index_mut_usize 1#usize = .ok (b, x.set 1#usize) := by
  simp [Array.index_mut_usize, Array.index_usize, h]

theorem ix0 {α : Type} (x : Array α 2#usize) {a b : α} (h : x.val = [a, b]) :
    x.index_usize 0#usize = .ok a := by
  simp [Array.index_usize, h]

theorem ix1 {α : Type} (x : Array α 2#usize) {a b : α} (h : x.val = [a, b]) :
    x.index_usize 1#usize = .ok b := by
  simp [Array.index_usize, h]

theorem set0 {α : Type} (x : Array α 2#usize) {a b : α} (c : α) (h : x.val = [a, b]) :
    (x.set 0#usize c).val = [c, b] := by
  simp [h]

theorem set1 {α : Type} (x : Array α 2#usize) {a b : α} (c : α) (h : x.val = [a, b]) :
    (x.set 1#usize c).val = [a, c] := by
  simp [h]

/-- Pay of two owners, `[US, Canadian]` cents each, into the year's totals: owner 0 first. If
owner 0's pay is refused the totals are as they were; if owner 1's is refused, owner 0's is
posted and owner 1's is what `addPay` leaves of it. Gives whether it succeeded and the totals. -/
def payRun (t00 t01 t10 t11 u0 c0 u1 c1 fx : ℕ) : Bool × List (List ℕ) :=
  let first := Year.addPay t00 t01 u0 c0 fx
  if first.1 then
    let second := Year.addPay t10 t11 u1 c1 fx
    (second.1, [first.2, second.2])
  else (false, [first.2, [t10, t11]])

theorem record_pay_spec (pay : books.ledger.Pay) (cents : Array (Array U64 2#usize) 2#usize)
    (fx : U64) (r0 r1 : Array U64 2#usize) (t00 t01 t10 t11 : U64)
    (hp : pay.total.val = [r0, r1]) (h0 : r0.val = [t00, t01]) (h1 : r1.val = [t10, t11])
    (q0 q1 : Array U64 2#usize) (u0 c0 u1 c1 : U64)
    (hq : cents.val = [q0, q1]) (hq0 : q0.val = [u0, c0]) (hq1 : q1.val = [u1, c1]) :
    books.ledger.record_pay pay cents fx ⦃ p =>
      let run := payRun t00.val t01.val t10.val t11.val u0.val c0.val u1.val c1.val fx.val
      Year.Done p.1 run.1 ∧ p.2.on = pay.on ∧ rowsOf p.2.total = run.2 ⦄ := by
  unfold books.ledger.record_pay
  simp only [im0 _ hp, ix0 _ hq, ix0 _ hq0, ix1 _ hq0, bind_ok]
  apply WP.spec_bind (Year.add_pay_spec r0 t00 t01 h0 u0 c0 fx)
  rintro ⟨r, a2⟩ ⟨hd, ha2⟩
  have hs : (pay.total.set 0#usize a2).val = [a2, r1] := by simp [hp]
  simp only [Year.Done] at hd
  simp only at ha2
  cases hok : (Year.addPay t00.val t01.val u0.val c0.val fx.val).1
  · simp only [hok, Bool.false_eq_true, ite_false] at hd
    subst hd
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, payRun, hok, Year.Done, rowsOf, hs, ha2, h1]
  · simp only [hok, ite_true] at hd
    subst hd
    simp [core.result.Result.Insts.CoreOpsTry.branch, im1 _ hs, ix1 _ hq, ix0 _ hq1, ix1 _ hq1]
    apply WP.spec_bind (Year.add_pay_spec r1 t10 t11 h1 u1 c1 fx)
    rintro ⟨r', a6⟩ ⟨hd', ha6⟩
    have hv : ((pay.total.set 0#usize a2).set 1#usize a6).val = [a2, a6] := by simp [hp]
    simp only [Year.Done] at hd'
    refine (WP.spec_ok _).mpr ?_
    refine ⟨?_, rfl, ?_⟩
    · simpa [payRun, hok, Year.Done] using hd'
    · simp [payRun, hok, rowsOf, hv, ha2, ha6]

/-- One owner's income figures of the year and the tables they sit in: the year's withheld, the
leave rows `[parental, top-up]` and the benefit rows `[CPP, OAS, Social Security, governmental]`,
each by owner. -/
structure Figs where
  w : ℕ
  leave : List (List ℕ)
  ben : List (List ℕ)

/-- Add `more` to entry `k` of row `who`: none when the sum is past the range. -/
def post (t : List (List ℕ)) (who k : Usize) (more : ℕ) : Option (List (List ℕ)) :=
  (sumV ((t[who.val]!)[k.val]!) more).map fun n => t.set who.val (t[who.val]!.set k.val n)

/-- What `record_facts` leaves of the figures, and whether it went through. In its order: the
credit (US withholding plus the Canadian withholding in US cents) into the year's withheld; the
parental amount, then the top-up, into the owner's leave; then, only once both the CPP and OAS
convert, the CPP, OAS, Social Security and governmental amounts into the owner's benefits. A step
that gives out stops the run and keeps what the earlier steps posted. -/
def factsRun (g : Figs) (who : Usize) (wu wc pe tc cp op ss gv fx : ℕ) : Bool × Figs :=
  match Year.credit wu wc fx with
  | none => (false, g)
  | some c =>
  match sumV g.w c with
  | none => (false, g)
  | some w1 =>
  let g1 := { g with w := w1 }
  match partV pe fx with
  | none => (false, g1)
  | some p =>
  match post g1.leave who 0#usize p with
  | none => (false, g1)
  | some l1 =>
  let g2 := { g1 with leave := l1 }
  match partV tc fx with
  | none => (false, g2)
  | some t =>
  match post g2.leave who 1#usize t with
  | none => (false, g2)
  | some l2 =>
  let g3 := { g2 with leave := l2 }
  match partV cp fx, partV op fx with
  | none, _ => (false, g3)
  | _, none => (false, g3)
  | some cpp, some opp =>
  match post g3.ben who 0#usize cpp with
  | none => (false, g3)
  | some b1 =>
  let g4 := { g3 with ben := b1 }
  match post g4.ben who 1#usize opp with
  | none => (false, g4)
  | some b2 =>
  let g5 := { g4 with ben := b2 }
  match post g5.ben who 2#usize ss with
  | none => (false, g5)
  | some b3 =>
  let g6 := { g5 with ben := b3 }
  match post g6.ben who 3#usize gv with
  | none => (false, g6)
  | some b4 => (true, { g6 with ben := b4 })

/-- The credit a `record_facts` hands back: `Ok` of the credit when it went through, else the one
failure `Err Range`. -/
def Credited (r : core.result.Result U64 books.postings.Fault) (ok : Bool) (c : Option ℕ) : Prop :=
  if ok then ∃ v, r = .Ok v ∧ c = some v.val else r = .Err .Range

theorem rowsOf_set {n m : Usize} (A : Array (Array U64 n) m) (i : Usize) (R : Array U64 n) :
    rowsOf (A.set i R) = (rowsOf A).set i.val (R.val.map (·.val)) := by
  simp [rowsOf, List.map_set]

theorem rowsOf_get {n m : Usize} (A : Array (Array U64 n) m) (i : Usize) (h : i.val < m.val) :
    (rowsOf A)[i.val]! = (A.val[i.val]'(by simpa using h)).val.map (·.val) := by
  have : i.val < A.val.length := by simpa using h
  simp [rowsOf, List.getElem?_eq_getElem this]

theorem row_set {n : Usize} (R : Array U64 n) (k : Usize) (x : U64) :
    (R.set k x).val.map (·.val) = (R.val.map (·.val)).set k.val x.val := by
  simp [List.map_set]

theorem rowsOf_length {n m : Usize} (A : Array (Array U64 n) m) :
    (rowsOf A).length = m.val := by
  have := A.property
  simp [rowsOf, this]

theorem post_some {n m : Usize} (A : Array (Array U64 n) m) (who k : Usize) (hw : who.val < m.val)
    (hk : k.val < n.val) (x : ℕ) (i : U64)
    (h : sumV ((A.val[who.val]'(by have := A.property; omega)).val[k.val]'(by
        have := (A.val[who.val]'(by have := A.property; omega)).property; omega)).val x
      = some i.val) :
    post (rowsOf A) who k x = some (rowsOf (A.set who ((A.val[who.val]'(by
      have := A.property; omega)).set k i))) := by
  have h1 : who.val < A.val.length := by have := A.property; omega
  have h2 : k.val < (A.val[who.val]).val.length := by
    have := (A.val[who.val]).property; omega
  simp [post, rowsOf, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, h, List.map_set]

theorem post_none {n m : Usize} (A : Array (Array U64 n) m) (who k : Usize) (hw : who.val < m.val)
    (hk : k.val < n.val) (x : ℕ)
    (h : sumV ((A.val[who.val]'(by have := A.property; omega)).val[k.val]'(by
        have := (A.val[who.val]'(by have := A.property; omega)).property; omega)).val x
      = none) :
    post (rowsOf A) who k x = none := by
  have h1 : who.val < A.val.length := by have := A.property; omega
  have h2 : k.val < (A.val[who.val]).val.length := by
    have := (A.val[who.val]).property; omega
  simp [post, rowsOf, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, h]

@[simp] theorem val_length_eq {α : Type} {n : Usize} (A : Array α n) : A.val.length = n.val :=
  A.property

theorem rowsOf_getElem {n m : Usize} (A : Array (Array U64 n) m) (i : ℕ)
    (h : i < (rowsOf A).length) :
    (rowsOf A)[i] = (A.val[i]'(by simpa [rowsOf] using h)).val.map (·.val) := by
  simp [rowsOf]

theorem set_same {l : List ℕ} {i x : ℕ} (h : l[i]? = some x) : l.set i x = l := by
  apply List.ext_getElem?
  intro j
  by_cases hj : i = j
  · subst hj
    obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
    simp [hi]
    exact hx.symm
  · simp [hj]

theorem rowsOf_set_same {n m : Usize} (A : Array (Array U64 n) m) (i : ℕ) (h : i < m.val) :
    (rowsOf A).set i ((A.val[i]'(by have := A.property; omega)).val.map (·.val)) = rowsOf A := by
  have h' : i < A.val.length := by have := A.property; omega
  simp only [rowsOf, ← List.map_set]
  simp [List.set_getElem_self]

theorem rowsOf_getD {n m : Usize} (A : Array (Array U64 n) m) (i : ℕ) (h : i < m.val) :
    (rowsOf A)[i]?.getD default = (A.val[i]'(by have := A.property; omega)).val.map (·.val) := by
  have h' : i < A.val.length := by have := A.property; omega
  simp [rowsOf, List.getElem?_eq_getElem h']

theorem row_getD {n : Usize} (R : Array U64 n) (k : ℕ) (h : k < n.val) :
    (R.val.map (·.val))[k]?.getD 0 = (R.val[k]'(by have := R.property; omega)).val := by
  have h' : k < R.val.length := by have := R.property; omega
  simp [List.getElem?_eq_getElem h']

theorem row_get {n : Usize} (R : Array U64 n) (k : Usize) (h : k.val < n.val) :
    (R.val.map (·.val))[k.val]! = (R.val[k.val]'(by simpa using h)).val := by
  have : k.val < R.val.length := by simpa using h
  simp [List.getElem?_eq_getElem this]

theorem got_ok' {α β : Type} {f : α → β} {v : α} {o : Option β} :
    Year.Got f (.Ok v) o ↔ o = some (f v) :=
  ⟨Year.got_ok, fun h => by subst h; rfl⟩

theorem got_err' {α β : Type} {f : α → β} {e : books.postings.Fault} {o : Option β} :
    Year.Got f (.Err e) o ↔ e = .Range ∧ o = none :=
  ⟨Year.got_err, fun ⟨h1, h2⟩ => by subst h1 h2; trivial⟩

attribute [local step] Year.credit_spec Year.to_usd_spec Year.accrue_spec

/-- Add `x` to entry `k` of row `who`. -/
def bump (t : List (List ℕ)) (who k : Usize) (x : ℕ) : List (List ℕ) :=
  t.set who.val ((t[who.val]!).set k.val (((t[who.val]!)[k.val]!) + x))

/-- The new entry stays within the range. -/
abbrev Fits (t : List (List ℕ)) (who k : Usize) (x : ℕ) : Prop := ((t[who.val]!)[k.val]!) + x ≤ top

theorem post_eq (t : List (List ℕ)) (who k : Usize) (x : ℕ) :
    post t who k x = if Fits t who k x then some (bump t who k x) else none := by
  by_cases h : Fits t who k x <;> simp_all [post, sumV, bump, Fits]

/-- A run that went through: the amounts it converted, the totals it checked, and the figures it
leaves (the credit added to the withheld total, then the parental amount and the top-up added to
the owner's leave, then the CPP, OAS, Social Security and governmental amounts added to the owner's
benefits). -/
theorem ite_some {α : Type} {P : Prop} [Decidable P] {a l : α}
    (h : (if P then some a else none) = some l) : P ∧ a = l := by
  split at h <;> simp_all

theorem sumV_some {a b s : ℕ} (h : sumV a b = some s) : a + b ≤ top ∧ s = a + b := by
  unfold sumV at h
  split at h <;> simp_all

theorem factsRun_true {g : Figs} {who : Usize} {wu wc pe tc cp op ss gv fx : ℕ}
    (h : (factsRun g who wu wc pe tc cp op ss gv fx).1 = true) :
    ∃ c p t cpp opp, Year.credit wu wc fx = some c ∧ partV pe fx = some p ∧ partV tc fx = some t ∧
      partV cp fx = some cpp ∧ partV op fx = some opp ∧
      g.w + c ≤ top ∧ Fits g.leave who 0#usize p ∧ Fits (bump g.leave who 0#usize p) who 1#usize t ∧
      Fits g.ben who 0#usize cpp ∧ Fits (bump g.ben who 0#usize cpp) who 1#usize opp ∧
      Fits (bump (bump g.ben who 0#usize cpp) who 1#usize opp) who 2#usize ss ∧
      Fits (bump (bump (bump g.ben who 0#usize cpp) who 1#usize opp) who 2#usize ss) who 3#usize gv ∧
      (factsRun g who wu wc pe tc cp op ss gv fx).2 =
        ⟨g.w + c, bump (bump g.leave who 0#usize p) who 1#usize t,
          bump (bump (bump (bump g.ben who 0#usize cpp) who 1#usize opp) who 2#usize ss) who 3#usize gv⟩ := by
  simp only [factsRun, post_eq] at h ⊢
  split at h
  · simp at h
  rename_i c hc
  split at h
  · simp at h
  rename_i w1 hw1
  obtain ⟨hwfit, rfl⟩ := sumV_some hw1
  split at h
  · simp at h
  rename_i p hp
  split at h
  · simp at h
  rename_i l1 hl1
  obtain ⟨hF1, rfl⟩ := ite_some hl1
  split at h
  · simp at h
  rename_i t ht
  split at h
  · simp at h
  rename_i l2 hl2
  obtain ⟨hF2, rfl⟩ := ite_some hl2
  split at h
  · simp at h
  · simp at h
  rename_i cpp opp hcp hop
  split at h
  · simp at h
  rename_i b1 hb1
  obtain ⟨hF3, rfl⟩ := ite_some hb1
  split at h
  · simp at h
  rename_i b2 hb2
  obtain ⟨hF4, rfl⟩ := ite_some hb2
  split at h
  · simp at h
  rename_i b3 hb3
  obtain ⟨hF5, rfl⟩ := ite_some hb3
  split at h
  · simp at h
  rename_i b4 hb4
  obtain ⟨hF6, rfl⟩ := ite_some hb4
  exact ⟨c, p, t, cpp, opp, hc, hp, ht, hcp, hop, hwfit, hF1, hF2, hF3, hF4, hF5, hF6, rfl⟩

theorem accrue_step (total more : U64) :
    books.year.accrue total more ⦃ p =>
      (p.1 = .Ok () ∧ sumV total.val more.val = some p.2.val) ∨
        (p.1 = .Err .Range ∧ sumV total.val more.val = none ∧ p.2 = total) ⦄ := by
  apply WP.spec_mono (Year.accrue_spec total more)
  intro p hp
  cases hs : sumV total.val more.val <;> simp_all

theorem to_usd_step (cad fx : U64) :
    books.year.to_usd cad fx ⦃ r =>
      (∃ v, r = .Ok v ∧ partV cad.val fx.val = some v.val) ∨
        (r = .Err .Range ∧ partV cad.val fx.val = none) ⦄ := by
  apply WP.spec_mono (Year.to_usd_spec cad fx)
  intro r hr
  cases r with
  | Ok v => exact Or.inl ⟨v, rfl, (Year.got_ok hr)⟩
  | Err e => obtain ⟨rfl, h⟩ := Year.got_err hr; exact Or.inr ⟨rfl, h⟩

theorem credit_step (usd cad fx : U64) :
    books.year.credit usd cad fx ⦃ r =>
      (∃ v, r = .Ok v ∧ Year.credit usd.val cad.val fx.val = some v.val) ∨
        (r = .Err .Range ∧ Year.credit usd.val cad.val fx.val = none) ⦄ := by
  apply WP.spec_mono (Year.credit_spec usd cad fx)
  intro r hr
  cases r with
  | Ok v => exact Or.inl ⟨v, rfl, (Year.got_ok hr)⟩
  | Err e => obtain ⟨rfl, h⟩ := Year.got_err hr; exact Or.inr ⟨rfl, h⟩

attribute [local step] accrue_step to_usd_step credit_step

/-- What `record_facts` returns against the run of the model. -/
def FactsOut (annual : books.ledger.Annual) (run : Bool × Figs) (c : Option ℕ)
    (p : core.result.Result U64 books.postings.Fault × books.ledger.Annual) : Prop :=
  Credited p.1 run.1 c ∧ p.2.on = annual.on ∧ p.2.withheld.val = run.2.w ∧
    rowsOf p.2.leave = run.2.leave ∧ rowsOf p.2.benefits = run.2.ben

set_option maxHeartbeats 600000 in
theorem record_facts_spec (annual : books.ledger.Annual) (who : Usize) (hw : who.val < 2)
    (facts : books.ledger.Facts) (fx : U64) :
    books.ledger.record_facts annual who facts fx ⦃ p =>
      FactsOut annual
        (factsRun ⟨annual.withheld.val, rowsOf annual.leave, rowsOf annual.benefits⟩ who
          facts.withheld_usd.val facts.withheld_cad.val facts.parental_ei_cad.val
          facts.top_up_cad.val facts.cpp_cad.val facts.oas_cad.val facts.social_security_usd.val
          facts.governmental_usd.val fx.val)
        (Year.credit facts.withheld_usd.val facts.withheld_cad.val fx.val) p ⦄ := by
  unfold books.ledger.record_facts
  step*
  all_goals subst_vars
  all_goals (rcases r_post with (⟨_, rfl, _⟩ | ⟨rfl, _⟩) <;> simp at cf_post)
  all_goals ((try rcases r1_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf1_post))
  all_goals ((try rcases r2_post with (⟨_, rfl, _⟩ | ⟨rfl, _⟩)) <;> (try simp at cf2_post))
  all_goals ((try rcases r3_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf3_post))
  all_goals ((try rcases r4_post with (⟨_, rfl, _⟩ | ⟨rfl, _⟩)) <;> (try simp at cf4_post))
  all_goals ((try rcases r5_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf5_post))
  all_goals ((try rcases r6_post with (⟨_, rfl, _⟩ | ⟨rfl, _⟩)) <;> (try simp at cf6_post))
  all_goals ((try rcases r7_post with (⟨_, rfl, _⟩ | ⟨rfl, _⟩)) <;> (try simp at cf7_post))
  all_goals ((try rcases r8_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf8_post))
  all_goals ((try rcases r9_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf9_post))
  all_goals ((try rcases r10_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf10_post))
  all_goals ((try rcases r11_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf11_post))
  all_goals (simp_all [FactsOut, factsRun, Credited, post, rowsOf_set, rowsOf_getElem, rowsOf_length, set_same, rowsOf_set_same])

/-- The run of the model for one owner's facts. -/
def runFacts (g : Figs) (who : Usize) (f : books.ledger.Facts) (fx : U64) : Bool × Figs :=
  factsRun g who f.withheld_usd.val f.withheld_cad.val f.parental_ei_cad.val f.top_up_cad.val
    f.cpp_cad.val f.oas_cad.val f.social_security_usd.val f.governmental_usd.val fx.val

/-- What `record_income` leaves: owner 0's facts are posted first; only if they all go through are
owner 1's posted, on what owner 0's left. -/
def incomeRun (g : Figs) (f0 f1 : books.ledger.Facts) (fx : U64) : Bool × Figs :=
  if (runFacts g 0#usize f0 fx).1 then runFacts (runFacts g 0#usize f0 fx).2 1#usize f1 fx
  else runFacts g 0#usize f0 fx

theorem record_income_spec (annual : books.ledger.Annual) (facts : Array books.ledger.Facts 2#usize)
    (f0 f1 : books.ledger.Facts) (hf : facts.val = [f0, f1]) (fx : U64) :
    books.ledger.record_income annual facts fx ⦃ p =>
      let run := incomeRun ⟨annual.withheld.val, rowsOf annual.leave, rowsOf annual.benefits⟩ f0 f1 fx
      (if run.1 then
          ∃ c : Array U64 2#usize, p.1 = .Ok c ∧
            c.val.map (fun x => some x.val) =
              [Year.credit f0.withheld_usd.val f0.withheld_cad.val fx.val,
                Year.credit f1.withheld_usd.val f1.withheld_cad.val fx.val]
        else p.1 = .Err .Range) ∧
        p.2.on = annual.on ∧ p.2.withheld.val = run.2.w ∧ rowsOf p.2.leave = run.2.leave ∧
        rowsOf p.2.benefits = run.2.ben ⦄ := by
  unfold books.ledger.record_income
  simp only [ix0 facts hf, ix1 facts hf, bind_ok]
  apply WP.spec_bind (record_facts_spec annual 0#usize (by simp) f0 fx)
  rintro ⟨r, a1⟩ ⟨hc, hon, hw, hl, hb⟩
  simp only at hon hw hl hb
  have hc' : Credited r (runFacts ⟨annual.withheld.val, rowsOf annual.leave, rowsOf annual.benefits⟩
      0#usize f0 fx).1 (Year.credit f0.withheld_usd.val f0.withheld_cad.val fx.val) := hc
  have hw' : a1.withheld.val = (runFacts ⟨annual.withheld.val, rowsOf annual.leave,
      rowsOf annual.benefits⟩ 0#usize f0 fx).2.w := hw
  have hl' : rowsOf a1.leave = (runFacts ⟨annual.withheld.val, rowsOf annual.leave,
      rowsOf annual.benefits⟩ 0#usize f0 fx).2.leave := hl
  have hb' : rowsOf a1.benefits = (runFacts ⟨annual.withheld.val, rowsOf annual.leave,
      rowsOf annual.benefits⟩ 0#usize f0 fx).2.ben := hb
  clear hc hw hl hb
  rcases hrun : runFacts ⟨annual.withheld.val, rowsOf annual.leave, rowsOf annual.benefits⟩
    0#usize f0 fx with ⟨b0, g1⟩
  rw [hrun] at hc' hw' hl' hb'
  cases b0
  · simp only [Credited, Bool.false_eq_true, ite_false] at hc'
    subst hc'
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, incomeRun, hrun, hon, hw', hl', hb']
  · simp only [Credited, ite_true] at hc'
    obtain ⟨v, rfl, hv⟩ := hc'
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    have hg : (⟨a1.withheld.val, rowsOf a1.leave, rowsOf a1.benefits⟩ : Figs) = g1 := by
      cases g1; simp_all
    apply WP.spec_bind (record_facts_spec a1 1#usize (by simp) f1 fx)
    rintro ⟨r1, a2⟩ ⟨hc2, hon2, hw2, hl2, hb2⟩
    simp only at hon2 hw2 hl2 hb2
    have hc2' : Credited r1 (runFacts g1 1#usize f1 fx).1
        (Year.credit f1.withheld_usd.val f1.withheld_cad.val fx.val) := by
      rw [← hg]; exact hc2
    have hw2' : a2.withheld.val = (runFacts g1 1#usize f1 fx).2.w := by rw [← hg]; exact hw2
    have hl2' : rowsOf a2.leave = (runFacts g1 1#usize f1 fx).2.leave := by rw [← hg]; exact hl2
    have hb2' : rowsOf a2.benefits = (runFacts g1 1#usize f1 fx).2.ben := by rw [← hg]; exact hb2
    clear hc2 hw2 hl2 hb2
    rcases hrun1 : runFacts g1 1#usize f1 fx with ⟨b1, g2⟩
    rw [hrun1] at hc2' hw2' hl2' hb2'
    cases b1
    · simp only [Credited, Bool.false_eq_true, ite_false] at hc2'
      subst hc2'
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, incomeRun, hrun, hrun1, hon, hon2, hw2', hl2', hb2']
    · simp only [Credited, ite_true] at hc2'
      obtain ⟨v1, rfl, hv1⟩ := hc2'
      simp [incomeRun, hrun, hrun1, hon, hon2, hw2', hl2', hb2', hv, hv1]

theorem bump_other (t : List (List ℕ)) (who k : Usize) (x o : ℕ) (h : o ≠ who.val) :
    (bump t who k x)[o]! = t[o]! := by
  simp [bump, List.getElem!_eq_getElem?_getD, Ne.symm h]

/-- A `record_facts` that went through, in plain terms: the credit it returns, added to the year's
withheld; the parental amount and the top-up added to the owner's leave; the CPP, OAS, Social
Security and governmental amounts added to the owner's benefits; every other row, and `on`,
untouched. -/
theorem record_facts_ok (annual : books.ledger.Annual) (who : Usize) (hw : who.val < 2)
    (facts : books.ledger.Facts) (fx : U64) :
    books.ledger.record_facts annual who facts fx ⦃ p => ∀ c, p.1 = .Ok c →
      ∃ pe tc cpp opp,
        Year.credit facts.withheld_usd.val facts.withheld_cad.val fx.val = some c.val ∧
        partV facts.parental_ei_cad.val fx.val = some pe ∧
        partV facts.top_up_cad.val fx.val = some tc ∧
        partV facts.cpp_cad.val fx.val = some cpp ∧ partV facts.oas_cad.val fx.val = some opp ∧
        p.2.on = annual.on ∧ p.2.withheld.val = annual.withheld.val + c.val ∧
        rowsOf p.2.leave = bump (bump (rowsOf annual.leave) who 0#usize pe) who 1#usize tc ∧
        rowsOf p.2.benefits =
          bump (bump (bump (bump (rowsOf annual.benefits) who 0#usize cpp) who 1#usize opp) who 2#usize
            facts.social_security_usd.val) who 3#usize facts.governmental_usd.val ∧
        (∀ o, o ≠ who.val → (rowsOf p.2.leave)[o]! = (rowsOf annual.leave)[o]! ∧
          (rowsOf p.2.benefits)[o]! = (rowsOf annual.benefits)[o]!) ⦄ := by
  apply WP.spec_mono (record_facts_spec annual who hw facts fx)
  rintro ⟨r, a⟩ ⟨hc, hon, hw', hl, hb⟩ c hrc
  simp only at hrc hon hw' hl hb hc
  subst hrc
  have hrun : (factsRun ⟨annual.withheld.val, rowsOf annual.leave, rowsOf annual.benefits⟩ who
      facts.withheld_usd.val facts.withheld_cad.val facts.parental_ei_cad.val facts.top_up_cad.val
      facts.cpp_cad.val facts.oas_cad.val facts.social_security_usd.val facts.governmental_usd.val
      fx.val).1 = true := by
    revert hc
    cases (factsRun ⟨annual.withheld.val, rowsOf annual.leave, rowsOf annual.benefits⟩ who
      facts.withheld_usd.val facts.withheld_cad.val facts.parental_ei_cad.val facts.top_up_cad.val
      facts.cpp_cad.val facts.oas_cad.val facts.social_security_usd.val facts.governmental_usd.val
      fx.val).1 <;> simp [Credited]
  obtain ⟨cr, pe, tc, cpp, opp, hcr, hpe, htc, hcpp, hopp, -, -, -, -, -, -, -, hfin⟩ :=
    factsRun_true hrun
  rw [hfin] at hw' hl hb
  simp only [Credited, hrun, ite_true] at hc
  obtain ⟨v, hv, hcv⟩ := hc
  cases hv
  rw [hcr] at hcv
  have hcc : cr = c.val := (Option.some.inj hcv).symm ▸ rfl
  subst hcc
  refine ⟨pe, tc, cpp, opp, hcr, hpe, htc, hcpp, hopp, hon, hw', hl, hb, ?_⟩
  intro o ho
  rw [hl, hb]
  simp [bump_other _ _ _ _ _ ho]

theorem incomeRun_withheld {g : Figs} {f0 f1 : books.ledger.Facts} {fx : U64}
    (h : (incomeRun g f0 f1 fx).1 = true) :
    ∃ c0 c1, Year.credit f0.withheld_usd.val f0.withheld_cad.val fx.val = some c0 ∧
      Year.credit f1.withheld_usd.val f1.withheld_cad.val fx.val = some c1 ∧
      (incomeRun g f0 f1 fx).2.w = g.w + c0 + c1 := by
  unfold incomeRun at h ⊢
  by_cases h0 : (runFacts g 0#usize f0 fx).1 = true
  · simp only [h0, ite_true] at h ⊢
    obtain ⟨c0, _, _, _, _, hc0, -, -, -, -, -, -, -, -, -, -, -, hr0⟩ := factsRun_true h0
    obtain ⟨c1, _, _, _, _, hc1, -, -, -, -, -, -, -, -, -, -, -, hr1⟩ :=
      factsRun_true (g := (runFacts g 0#usize f0 fx).2) h
    refine ⟨c0, c1, hc0, hc1, ?_⟩
    have e0 : (runFacts g 0#usize f0 fx).2.w = g.w + c0 := congrArg Figs.w hr0
    have e1 : (runFacts (runFacts g 0#usize f0 fx).2 1#usize f1 fx).2.w =
        (runFacts g 0#usize f0 fx).2.w + c1 := congrArg Figs.w hr1
    rw [e1, e0]
  · simp [h0] at h

/-- A `record_income` that went through, in plain terms: the credits it returns, one per owner, and
the year's withheld after it is the old one plus both. -/
theorem record_income_withheld (annual : books.ledger.Annual)
    (facts : Array books.ledger.Facts 2#usize) (f0 f1 : books.ledger.Facts)
    (hf : facts.val = [f0, f1]) (fx : U64) :
    books.ledger.record_income annual facts fx ⦃ p => ∀ c, p.1 = .Ok c →
      ∃ a b, c.val = [a, b] ∧ p.2.withheld.val = annual.withheld.val + a.val + b.val ⦄ := by
  apply WP.spec_mono (record_income_spec annual facts f0 f1 hf fx)
  rintro ⟨r, a⟩ ⟨hc, -, hw, -, -⟩ c hrc
  simp only at hc hrc hw
  subst hrc
  have hrun : (incomeRun ⟨annual.withheld.val, rowsOf annual.leave, rowsOf annual.benefits⟩ f0 f1
      fx).1 = true := by
    by_contra hn
    simp [hn] at hc
  obtain ⟨c0, c1, hc0, hc1, hw0⟩ := incomeRun_withheld hrun
  simp only [hrun, ite_true] at hc
  obtain ⟨c', hcc, hmap⟩ := hc
  cases hcc
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp (by simp : c.val.length = 2)
  rw [hxy, hc0, hc1] at hmap
  simp at hmap
  refine ⟨x, y, hxy, ?_⟩
  rw [hw, hw0, ← hmap.1, ← hmap.2]

theorem deflate_u_step (c level : U64) :
    books.year.deflate_u c level ⦃ r =>
      (∃ v, r = some v ∧ Year.deflateU c.val level.val = some v.val) ∨
        (r = none ∧ Year.deflateU c.val level.val = none) ⦄ := by
  apply WP.spec_mono (Year.deflate_u_spec c level)
  intro r hr
  cases r with
  | none => exact Or.inr ⟨rfl, by simpa [Year.Same] using hr.symm⟩
  | some v => exact Or.inl ⟨v, rfl, by simpa [Year.Same] using hr.symm⟩

attribute [local step] deflate_u_step

/-- What `distribute` leaves: whether it went through, the person's benefit rows and the year's
withheld. It does nothing when the ledger does not record income. Otherwise the deflated gross goes
into the person's governmental benefits, then the deflated withholding into the year's withheld;
it gives out (`Unfit`) when either deflation does not fit, when the account has no person, or when
a sum passes the range, and a gross already posted stays posted when the withholding then fails. -/
def distRun (on : Bool) (g h : Option ℕ) (q : Option Usize) (ben : List (List ℕ)) (w : ℕ) :
    Bool × List (List ℕ) × ℕ :=
  if on then
    match g, h, q with
    | some g, some h, some q =>
      match post ben q 3#usize g with
      | none => (false, ben, w)
      | some ben' =>
        match sumV w h with
        | none => (false, ben', w)
        | some w' => (true, ben', w')
    | _, _, _ => (false, ben, w)
  else (true, ben, w)

theorem distribute_spec (annual : books.ledger.Annual) (people : alloc.vec.Vec (Option Usize))
    (level : U64) (a : Usize) (gross withheld : U64)
    (ha : annual.on = true → a.val < people.val.length)
    (hq : ∀ q, annual.on = true → people.val[a.val]! = some q → q.val < 2) :
    books.ledger.distribute annual people level a gross withheld ⦃ p =>
      let run := distRun annual.on (Year.deflateU gross.val level.val)
        (Year.deflateU withheld.val level.val) (people.val[a.val]!) (rowsOf annual.benefits)
        annual.withheld.val
      (if run.1 then p.1 = .Ok () else p.1 = .Err .Unfit) ∧ p.2.on = annual.on ∧
        rowsOf p.2.benefits = run.2.1 ∧ p.2.withheld.val = run.2.2 ∧
        rowsOf p.2.leave = rowsOf annual.leave ⦄ := by
  unfold books.ledger.distribute
  by_cases hon : annual.on = true
  · have ha' := ha hon
    have hpa : people.val[a.val]! = people.val[a.val]'ha' := by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ha']
    have hq' := hq
    simp only [hpa] at hq' ⊢
    step*
    all_goals subst_vars
    all_goals simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, or_false, false_or] at *
    all_goals (simp_all [distRun, post, rowsOf_set, rowsOf_getElem, rowsOf_length, rowsOf_set_same])
  · simp [hon, distRun]

end Merrillfront.Simulator.Ledger.Figures
