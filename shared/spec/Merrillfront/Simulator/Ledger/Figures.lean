module

public import Merrillfront.Simulator.Ledger.Year

/-!
# The year's pay and income figures

What `ledger.record_pay`, `ledger.record_income` and `ledger.distribute` compute: each adds
whole nominal cents to the figures of the tax year, owner by owner, in a fixed order, and a
refusal leaves what was already added. The year's withholding is a table like the others: each
owner's, toward the US (column 0) and toward Canada (column 1).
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
      Year.Done p.1 run.1 ∧ rowsOf p.2.total = run.2 ⦄ := by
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
    refine ⟨?_, ?_⟩
    · simpa [payRun, hok, Year.Done] using hd'
    · simp [payRun, hok, rowsOf, hv, ha2, ha6]

/-- One owner's income figures of the year and the tables they sit in: the withheld rows
`[toward the US, toward Canada]`, the leave rows `[parental, top-up]` and the benefit rows
`[CPP, OAS, Social Security, governmental]`, each by owner. -/
structure Figs where
  w : List (List ℕ)
  leave : List (List ℕ)
  ben : List (List ℕ)

/-- Add `more` to entry `k` of row `who`: none when the sum is past the range. -/
def post (t : List (List ℕ)) (who k : Usize) (more : ℕ) : Option (List (List ℕ)) :=
  (sumV ((t[who.val]!)[k.val]!) more).map fun n => t.set who.val (t[who.val]!.set k.val n)

/-- What `record_facts` leaves of the figures, and whether it went through. In its order: the
withholding toward the US (`uu` US and `uc` Canadian cents) and toward Canada (`cu`, `cc`), each in
US cents; the first into the owner's withheld toward the US, the second toward Canada; their sum,
which must fit; the parental amount, then the top-up, into the owner's leave; then, only once both
the CPP and OAS convert, the CPP, OAS, Social Security and governmental amounts into the owner's
benefits. A step that gives out stops the run and keeps what the earlier steps posted. -/
def factsRun (g : Figs) (who : Usize) (uu uc cu cc pe tc cp op ss gv fx : ℕ) : Bool × Figs :=
  match Year.credit uu uc fx with
  | none => (false, g)
  | some us =>
  match Year.credit cu cc fx with
  | none => (false, g)
  | some ca =>
  match post g.w who 0#usize us with
  | none => (false, g)
  | some w1 =>
  let g0 := { g with w := w1 }
  match post g0.w who 1#usize ca with
  | none => (false, g0)
  | some w2 =>
  let g1 := { g0 with w := w2 }
  match sumV us ca with
  | none => (false, g1)
  | some _ =>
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

/-- What one owner's withholding comes to in US cents: toward the US and toward Canada, added up. -/
def creditOf (uu uc cu cc fx : ℕ) : Option ℕ :=
  match Year.credit uu uc fx, Year.credit cu cc fx with
  | some us, some ca => sumV us ca
  | _, _ => none

/-- The credit a `record_facts` hands back: `Ok` of the credit when it went through, else the one
failure `Err Range`. -/
def Credited (r : core.result.Result U64 books.postings.Fault) (ok : Bool) (c : Option ℕ) : Prop :=
  if ok then ∃ v, r = .Ok v ∧ c = some v.val else r = .Err .Range

theorem rowsOf_set {n m : Usize} (A : Array (Array U64 n) m) (i : Usize) (R : Array U64 n) :
    rowsOf (A.set i R) = (rowsOf A).set i.val (R.val.map (·.val)) := by
  simp [rowsOf, List.map_set]

theorem rowsOf_length {n m : Usize} (A : Array (Array U64 n) m) :
    (rowsOf A).length = m.val := by
  have := A.property
  simp [rowsOf, this]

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

theorem factsRun_true {g : Figs} {who : Usize} {uu uc cu cc pe tc cp op ss gv fx : ℕ}
    (h : (factsRun g who uu uc cu cc pe tc cp op ss gv fx).1 = true) :
    ∃ us ca p t cpp opp, Year.credit uu uc fx = some us ∧ Year.credit cu cc fx = some ca ∧
      partV pe fx = some p ∧ partV tc fx = some t ∧
      partV cp fx = some cpp ∧ partV op fx = some opp ∧
      Fits g.w who 0#usize us ∧ Fits (bump g.w who 0#usize us) who 1#usize ca ∧ us + ca ≤ top ∧
      Fits g.leave who 0#usize p ∧ Fits (bump g.leave who 0#usize p) who 1#usize t ∧
      Fits g.ben who 0#usize cpp ∧ Fits (bump g.ben who 0#usize cpp) who 1#usize opp ∧
      Fits (bump (bump g.ben who 0#usize cpp) who 1#usize opp) who 2#usize ss ∧
      Fits (bump (bump (bump g.ben who 0#usize cpp) who 1#usize opp) who 2#usize ss) who 3#usize gv ∧
      (factsRun g who uu uc cu cc pe tc cp op ss gv fx).2 =
        ⟨bump (bump g.w who 0#usize us) who 1#usize ca, bump (bump g.leave who 0#usize p) who 1#usize t,
          bump (bump (bump (bump g.ben who 0#usize cpp) who 1#usize opp) who 2#usize ss) who 3#usize gv⟩ := by
  simp only [factsRun, post_eq] at h ⊢
  split at h
  · simp at h
  rename_i us hus
  split at h
  · simp at h
  rename_i ca hca
  split at h
  · simp at h
  rename_i w1 hw1
  obtain ⟨hW1, rfl⟩ := ite_some hw1
  split at h
  · simp at h
  rename_i w2 hw2
  obtain ⟨hW2, rfl⟩ := ite_some hw2
  split at h
  · simp at h
  rename_i sm hsm
  have hsfit := (sumV_some hsm).1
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
  exact ⟨us, ca, p, t, cpp, opp, hus, hca, hp, ht, hcp, hop, hW1, hW2, hsfit, hF1, hF2, hF3, hF4,
    hF5, hF6, rfl⟩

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
def FactsOut (run : Bool × Figs) (c : Option ℕ)
    (p : core.result.Result U64 books.postings.Fault × books.ledger.Annual) : Prop :=
  Credited p.1 run.1 c ∧ rowsOf p.2.withheld = run.2.w ∧
    rowsOf p.2.leave = run.2.leave ∧ rowsOf p.2.benefits = run.2.ben

set_option maxHeartbeats 4000000 in
theorem record_facts_spec (annual : books.ledger.Annual) (who : Usize) (hw : who.val < 2)
    (facts : books.ledger.Facts) (fx : U64) (r0 r1 : Array U64 2#usize) (uu uc cu cc : U64)
    (hf : facts.withheld.val = [r0, r1]) (h0 : r0.val = [uu, uc]) (h1 : r1.val = [cu, cc]) :
    books.ledger.record_facts annual who facts fx ⦃ p =>
      FactsOut
        (factsRun ⟨rowsOf annual.withheld, rowsOf annual.leave, rowsOf annual.benefits⟩ who
          uu.val uc.val cu.val cc.val facts.parental_ei_cad.val
          facts.top_up_cad.val facts.cpp_cad.val facts.oas_cad.val facts.social_security_usd.val
          facts.governmental_usd.val fx.val)
        (creditOf uu.val uc.val cu.val cc.val fx.val) p ⦄ := by
  unfold books.ledger.record_facts
  simp only [show books.taxes.paying.US = 0#usize by unfold books.taxes.paying.US; rfl,
    show books.taxes.paying.CANADA = 1#usize by unfold books.taxes.paying.CANADA; rfl,
    ix0 _ hf, ix1 _ hf, ix0 _ h0, ix1 _ h0, ix0 _ h1, ix1 _ h1, bind_ok]
  step*
  all_goals subst_vars
  all_goals (rcases r_post with (⟨_, rfl, _⟩ | ⟨rfl, _⟩) <;> simp at cf_post)
  all_goals ((try rcases r1_post with (⟨_, rfl, _⟩ | ⟨rfl, _⟩)) <;> (try simp at cf1_post))
  all_goals ((try rcases r2_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf2_post))
  all_goals ((try rcases r3_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf3_post))
  all_goals ((try rcases r4_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf4_post))
  all_goals ((try rcases r5_post with (⟨_, rfl, _⟩ | ⟨rfl, _⟩)) <;> (try simp at cf5_post))
  all_goals ((try rcases r6_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf6_post))
  all_goals ((try rcases r7_post with (⟨_, rfl, _⟩ | ⟨rfl, _⟩)) <;> (try simp at cf7_post))
  all_goals ((try rcases r8_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf8_post))
  all_goals ((try rcases r9_post with (⟨_, rfl, _⟩ | ⟨rfl, _⟩)) <;> (try simp at cf9_post))
  all_goals ((try rcases r10_post with (⟨_, rfl, _⟩ | ⟨rfl, _⟩)) <;> (try simp at cf10_post))
  all_goals ((try rcases r11_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf11_post))
  all_goals ((try rcases r12_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf12_post))
  all_goals ((try rcases r13_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf13_post))
  all_goals ((try rcases r14_post with (⟨rfl, _⟩ | ⟨rfl, _, rfl⟩)) <;> (try simp at cf14_post))
  all_goals (simp_all [FactsOut, factsRun, creditOf, Credited, post, rowsOf_set, rowsOf_getElem,
    rowsOf_length, set_same, rowsOf_set_same])

/-- What one owner's facts had withheld: row `k` the country (US, Canada), column `j` the currency
(US, Canadian), in cents. -/
def wv (f : books.ledger.Facts) (k j : ℕ) : ℕ := ((rowsOf f.withheld)[k]!)[j]!

/-- What one owner's withholding comes to in US cents, toward both countries. -/
def creditF (f : books.ledger.Facts) (fx : U64) : Option ℕ :=
  creditOf (wv f 0 0) (wv f 0 1) (wv f 1 0) (wv f 1 1) fx.val

/-- The run of the model for one owner's facts. -/
def runFacts (g : Figs) (who : Usize) (f : books.ledger.Facts) (fx : U64) : Bool × Figs :=
  factsRun g who (wv f 0 0) (wv f 0 1) (wv f 1 0) (wv f 1 1) f.parental_ei_cad.val f.top_up_cad.val
    f.cpp_cad.val f.oas_cad.val f.social_security_usd.val f.governmental_usd.val fx.val

theorem arr2v {α : Type} (x : Array α 2#usize) : ∃ a b, x.val = [a, b] := by
  obtain ⟨a, b, h⟩ := List.length_eq_two.mp (by simp : x.val.length = 2)
  exact ⟨a, b, h⟩

/-- `record_facts_spec` in the terms of the facts themselves. -/
theorem record_facts_run (annual : books.ledger.Annual) (who : Usize) (hw : who.val < 2)
    (facts : books.ledger.Facts) (fx : U64) :
    books.ledger.record_facts annual who facts fx ⦃ p =>
      FactsOut (runFacts ⟨rowsOf annual.withheld, rowsOf annual.leave, rowsOf annual.benefits⟩ who facts fx)
        (creditF facts fx) p ⦄ := by
  obtain ⟨r0, r1, hf⟩ := arr2v facts.withheld
  obtain ⟨uu, uc, h0⟩ := arr2v r0
  obtain ⟨cu, cc, h1⟩ := arr2v r1
  have e : ∀ k j, wv facts k j = (([[uu.val, uc.val], [cu.val, cc.val]] : List (List ℕ))[k]!)[j]! := by
    intro k j; simp [wv, rowsOf, hf, h0, h1]
  have hrun : runFacts ⟨rowsOf annual.withheld, rowsOf annual.leave, rowsOf annual.benefits⟩ who facts fx =
      factsRun ⟨rowsOf annual.withheld, rowsOf annual.leave, rowsOf annual.benefits⟩ who uu.val uc.val
        cu.val cc.val facts.parental_ei_cad.val facts.top_up_cad.val facts.cpp_cad.val facts.oas_cad.val
        facts.social_security_usd.val facts.governmental_usd.val fx.val := by
    simp [runFacts, e]
  have hc : creditF facts fx = creditOf uu.val uc.val cu.val cc.val fx.val := by simp [creditF, e]
  rw [hrun, hc]
  exact record_facts_spec annual who hw facts fx r0 r1 uu uc cu cc hf h0 h1

/-- What `record_income` leaves: owner 0's facts are posted first; only if they all go through are
owner 1's posted, on what owner 0's left. -/
def incomeRun (g : Figs) (f0 f1 : books.ledger.Facts) (fx : U64) : Bool × Figs :=
  if (runFacts g 0#usize f0 fx).1 then runFacts (runFacts g 0#usize f0 fx).2 1#usize f1 fx
  else runFacts g 0#usize f0 fx

theorem record_income_spec (annual : books.ledger.Annual) (facts : Array books.ledger.Facts 2#usize)
    (f0 f1 : books.ledger.Facts) (hf : facts.val = [f0, f1]) (fx : U64) :
    books.ledger.record_income annual facts fx ⦃ p =>
      let run := incomeRun ⟨rowsOf annual.withheld, rowsOf annual.leave, rowsOf annual.benefits⟩ f0 f1 fx
      (if run.1 then
          ∃ c : Array U64 2#usize, p.1 = .Ok c ∧
            c.val.map (fun x => some x.val) = [creditF f0 fx, creditF f1 fx]
        else p.1 = .Err .Range) ∧
        rowsOf p.2.withheld = run.2.w ∧ rowsOf p.2.leave = run.2.leave ∧
        rowsOf p.2.benefits = run.2.ben ⦄ := by
  unfold books.ledger.record_income
  simp only [ix0 facts hf, ix1 facts hf, bind_ok]
  apply WP.spec_bind (record_facts_run annual 0#usize (by simp) f0 fx)
  rintro ⟨r, a1⟩ ⟨hc, hw, hl, hb⟩
  simp only at hw hl hb
  rcases hrun : runFacts ⟨rowsOf annual.withheld, rowsOf annual.leave, rowsOf annual.benefits⟩
    0#usize f0 fx with ⟨b0, g1⟩
  rw [hrun] at hc hw hl hb
  cases b0
  · simp only [Credited, Bool.false_eq_true, ite_false] at hc
    subst hc
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, incomeRun, hrun, hw, hl, hb]
  · simp only [Credited, ite_true] at hc
    obtain ⟨v, rfl, hv⟩ := hc
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    have hg : (⟨rowsOf a1.withheld, rowsOf a1.leave, rowsOf a1.benefits⟩ : Figs) = g1 := by
      cases g1; simp_all
    apply WP.spec_bind (record_facts_run a1 1#usize (by simp) f1 fx)
    rintro ⟨r1, a2⟩ ⟨hc2, hw2, hl2, hb2⟩
    simp only at hw2 hl2 hb2
    rw [hg] at hc2 hw2 hl2 hb2
    rcases hrun1 : runFacts g1 1#usize f1 fx with ⟨b1, g2⟩
    rw [hrun1] at hc2 hw2 hl2 hb2
    cases b1
    · simp only [Credited, Bool.false_eq_true, ite_false] at hc2
      subst hc2
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, incomeRun, hrun, hrun1, hw2, hl2, hb2]
    · simp only [Credited, ite_true] at hc2
      obtain ⟨v1, rfl, hv1⟩ := hc2
      simp [incomeRun, hrun, hrun1, hw2, hl2, hb2, hv, hv1]

theorem bump_other (t : List (List ℕ)) (who k : Usize) (x o : ℕ) (h : o ≠ who.val) :
    (bump t who k x)[o]! = t[o]! := by
  simp [bump, List.getElem!_eq_getElem?_getD, Ne.symm h]

/-- A `record_facts` that went through, in plain terms: the credit it returns is the withholding
toward the US and toward Canada added up, each added to the owner's withheld toward its country;
the parental amount and the top-up added to the owner's leave; the CPP, OAS, Social Security and
governmental amounts added to the owner's benefits; every other row untouched. -/
theorem record_facts_ok (annual : books.ledger.Annual) (who : Usize) (hw : who.val < 2)
    (facts : books.ledger.Facts) (fx : U64) :
    books.ledger.record_facts annual who facts fx ⦃ p => ∀ c, p.1 = .Ok c →
      ∃ us ca pe tc cpp opp,
        Year.credit (wv facts 0 0) (wv facts 0 1) fx.val = some us ∧
        Year.credit (wv facts 1 0) (wv facts 1 1) fx.val = some ca ∧ c.val = us + ca ∧
        partV facts.parental_ei_cad.val fx.val = some pe ∧
        partV facts.top_up_cad.val fx.val = some tc ∧
        partV facts.cpp_cad.val fx.val = some cpp ∧ partV facts.oas_cad.val fx.val = some opp ∧
        rowsOf p.2.withheld = bump (bump (rowsOf annual.withheld) who 0#usize us) who 1#usize ca ∧
        rowsOf p.2.leave = bump (bump (rowsOf annual.leave) who 0#usize pe) who 1#usize tc ∧
        rowsOf p.2.benefits =
          bump (bump (bump (bump (rowsOf annual.benefits) who 0#usize cpp) who 1#usize opp) who 2#usize
            facts.social_security_usd.val) who 3#usize facts.governmental_usd.val ∧
        (∀ o, o ≠ who.val → (rowsOf p.2.withheld)[o]! = (rowsOf annual.withheld)[o]! ∧
          (rowsOf p.2.leave)[o]! = (rowsOf annual.leave)[o]! ∧
          (rowsOf p.2.benefits)[o]! = (rowsOf annual.benefits)[o]!) ⦄ := by
  apply WP.spec_mono (record_facts_run annual who hw facts fx)
  rintro ⟨r, a⟩ ⟨hc, hw', hl, hb⟩ c hrc
  simp only at hrc hw' hl hb hc
  subst hrc
  have hrun : (runFacts ⟨rowsOf annual.withheld, rowsOf annual.leave, rowsOf annual.benefits⟩ who
      facts fx).1 = true := by
    revert hc
    cases (runFacts ⟨rowsOf annual.withheld, rowsOf annual.leave, rowsOf annual.benefits⟩ who
      facts fx).1 <;> simp [Credited]
  obtain ⟨us, ca, pe, tc, cpp, opp, hus, hca, hpe, htc, hcpp, hopp, -, -, hsum, -, -, -, -, -, -, hfin⟩ :=
    factsRun_true hrun
  unfold runFacts at hw' hl hb hc
  rw [hfin] at hw' hl hb
  unfold runFacts at hrun
  simp only [Credited, hrun, ite_true] at hc
  obtain ⟨v, hv, hcv⟩ := hc
  cases hv
  have hcs : creditF facts fx = some (us + ca) := by
    simp [creditF, creditOf, hus, hca, sumV, hsum]
  rw [hcs] at hcv
  refine ⟨us, ca, pe, tc, cpp, opp, hus, hca, (Option.some.inj hcv).symm, hpe, htc, hcpp, hopp, hw', hl, hb, ?_⟩
  intro o ho
  rw [hw', hl, hb]
  simp [bump_other _ _ _ _ _ ho]

/-- A `record_income` that went through, in plain terms: owner 0's facts were posted, then
owner 1's on what owner 0's left, each as `record_facts_ok` says. -/
theorem incomeRun_true {g : Figs} {f0 f1 : books.ledger.Facts} {fx : U64}
    (h : (incomeRun g f0 f1 fx).1 = true) :
    (runFacts g 0#usize f0 fx).1 = true ∧ (runFacts (runFacts g 0#usize f0 fx).2 1#usize f1 fx).1 = true ∧
      incomeRun g f0 f1 fx = runFacts (runFacts g 0#usize f0 fx).2 1#usize f1 fx := by
  unfold incomeRun at h ⊢
  by_cases h0 : (runFacts g 0#usize f0 fx).1 = true
  · simp only [h0, ite_true] at h ⊢
    simp [h]
  · simp [h0] at h

/-- What `distribute` leaves: whether it went through, the benefit rows and the withheld rows.
The gross goes into the person's governmental benefits, then the withholding into the person's
withheld toward the country `toward`; it gives out (`Unfit`) when `toward` is no country, when the
account has no person, or when a sum passes the range, and a gross already posted stays posted when
the withholding then fails. -/
def distRun (q : Option Usize) (toward : Usize) (gross withheld : ℕ) (ben w : List (List ℕ)) :
    Bool × List (List ℕ) × List (List ℕ) :=
  if toward > 1#usize then (false, ben, w) else
  match q with
  | none => (false, ben, w)
  | some q =>
    match post ben q 3#usize gross with
    | none => (false, ben, w)
    | some ben' =>
      match post w q toward withheld with
      | none => (false, ben', w)
      | some w' => (true, ben', w')

/-- The person a withdrawal from the account `plan` is the income of: the owner of the plan that covers it, or
the survivor once that owner has `died`; none for an account no plan covers. -/
def payeeOf (plans : alloc.vec.Vec (Option Usize)) (died : Array (Option Usize) 2#usize) (plan : ℕ) :
    Option Usize :=
  plans.val[plan]!.map fun owner =>
    if (died.val[owner.val]!).isSome then (if owner.val = 0 then 1#usize else 0#usize) else owner

theorem payeeOf_two {plans : alloc.vec.Vec (Option Usize)} {died : Array (Option Usize) 2#usize} {plan : ℕ}
    (hq : ∀ q, plans.val[plan]! = some q → q.val < 2) : ∀ q, payeeOf plans died plan = some q → q.val < 2 := by
  intro q h
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
  have := hq o ho
  split_ifs <;> simp_all

theorem payee_spec (plans : alloc.vec.Vec (Option Usize)) (died : Array (Option Usize) 2#usize) (plan : Usize)
    (ha : plan.val < plans.val.length) (hq : ∀ q, plans.val[plan.val]! = some q → q.val < 2) :
    books.ledger.payee plans died plan ⦃ r => r = payeeOf plans died plan.val ⦄ := by
  unfold books.ledger.payee payeeOf
  step as ⟨o, ho⟩
  have e : plans.val[plan.val]! = o := by rw [ho, getElem!_pos plans.val plan.val ha]
  rw [e] at hq ⊢
  cases o with
  | none => simp
  | some owner =>
    have two := hq owner rfl
    step as ⟨d, hd⟩
    have ed : died.val[owner.val]! = d := by rw [hd, getElem!_pos died.val owner.val (by simpa using two)]
    simp only [Option.map_some, ed]
    cases d
    · simp
    · simp only [Option.isSome_some, ↓reduceIte]
      step as ⟨r, hr⟩
      split_ifs <;> exact congrArg some (UScalar.eq_of_val_eq (by scalar_tac))

theorem distribute_spec (annual : books.ledger.Annual) (payee : Option Usize)
    (gross withheld : U64) (toward : Usize) (hq : ∀ q, payee = some q → q.val < 2) :
    books.ledger.distribute annual payee gross withheld toward ⦃ p =>
      let run := distRun payee toward gross.val withheld.val (rowsOf annual.benefits) (rowsOf annual.withheld)
      (if run.1 then p.1 = .Ok () else p.1 = .Err .Unfit) ∧
        rowsOf p.2.benefits = run.2.1 ∧ rowsOf p.2.withheld = run.2.2 ∧
        rowsOf p.2.leave = rowsOf annual.leave ⦄ := by
  unfold books.ledger.distribute
  simp only [show books.taxes.paying.CANADA = 1#usize by unfold books.taxes.paying.CANADA; rfl]
  step*
  all_goals subst_vars
  all_goals simp only [reduceCtorEq, false_and, or_false, false_or] at *
  all_goals (try have ht : toward.val < 2 := by scalar_tac)
  all_goals (simp_all [distRun, post, rowsOf_set, rowsOf_getElem, rowsOf_length, rowsOf_set_same])

end Merrillfront.Simulator.Ledger.Figures
