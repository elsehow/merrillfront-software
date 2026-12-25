module

public import Merrillfront.Law.Engine.Returned.Sales

/-!
# Whatever the Rust's US returns are, they are the law's

One lemma for each function of `returns/us_returns.rs`: each return's sales'
losses applied to its members' credit bases (`StockSales.allocate`), and each
return's tax, credits and what it carries (`Returns.Stage.usReturn`). A table
of people is read as a function of the person (`Table`).
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned.USReturns

open taxes.returns.us_returns Returns Filing Reading

attribute [local grind =] UScalar.ofNatCore_val_eq Usize.ofNatCore_val_eq

abbrev Bases := alloc.vec.Vec (taxes.us.PerCategory (taxes.PerSource U128))

variable {n : ℕ} {rows : alloc.vec.Vec taxes.returns.sales.MemberSales} {v : alloc.vec.Vec Usize} {i q : Usize} {P : Fin n} {l : List (Fin n)}
  {R : Fin n → StockSales.Sourced} {b o : Bases} {B : Fin n → StockSales.Basket}

/-! ## Tables -/

/-- `v` holds `read r = f p` for each person `p`. -/
def Table {α β : Type} (v : List α) (read : α → β) (f : Fin n → β) : Prop := List.Forall₂ (fun r p => read r = f p) v (List.finRange n)

theorem table_iff {α β : Type} {v : List α} {read : α → β} {f : Fin n → β} :
    Table v read f ↔ v.length = n ∧ ∀ (p : Fin n) r, v[p.val]? = some r → read r = f p := by
  refine ⟨fun h => ⟨by simpa using h.length_eq, fun p r hr => table_at (R := fun r p => read r = f p) h hr⟩, fun ⟨h, h'⟩ => ?_⟩
  exact List.forall₂_iff_get.mpr ⟨by simp [h], fun i hi hn => by simpa using h' ⟨i, h ▸ hi⟩ _ (by simp [hi])⟩

theorem Table.map {α β γ : Type} {v : List α} {read : α → β} {f : Fin n → β} (h : Table v read f) (k : β → γ) :
    Table v (fun r => k (read r)) (fun p => k (f p)) := h.imp fun _ _ h => congrArg k h

theorem Table.set {α β : Type} {v : alloc.vec.Vec α} {read : α → β} {f : Fin n → β} (h : Table v.val read f) (hq : q.val = P.val) (a : α) :
    Table (v.set q a).val read (Function.update f P (read a)) := by
  rw [table_iff] at h ⊢; refine ⟨by simp [h.1], fun p r hr => ?_⟩
  have := h.2 p; simp only [alloc.vec.Vec.set_val_eq, hq, List.getElem?_set] at hr
  by_cases e : P = p
  · subst e; simp at hr; simp [hr.2]
  · have e' : P.val ≠ p.val := fun h => e (Fin.ext h)
    simp only [e', ite_false] at hr; rw [Function.update_of_ne (Ne.symm e)]; exact this r hr

/-! ## A return's sales -/

theorem capital_weights_ {a b c d : U128} {w} : capital_weights a b c d = .ok w →
    (w.1.val, w.2.1.val, w.2.2.1.val, w.2.2.2.val) = StockSales.capitalWeights a.val b.val c.val d.val := by
  unfold capital_weights taxes.returns.canadian_part taxes.returns.stock_reduction; back
  rintro ⟨s, hs, o, ho, p, hp, t, ht, k, ⟨e, he, hk⟩, a', ha, f, hf, d', hd, c', hc, x, hx, rfl⟩
  have hf := CA.share hf
  simp only [StockSales.capitalWeights, StockSales.split, StockSales.reduction, Prod.mk.injEq]
  have h1 : o.val = a.val - c.val := by omega
  have h2 : k.val = min (a.val + b.val - c.val) d.val := by omega
  rw [← h1, ← h2, ← hp, show p.val - k.val = a'.val by omega, ← hf]; omega

section Sales

variable (hr : Table rows.val (sourced ·.sourced) R)
include hr

theorem gains_from_ {o : taxes.PerSource U128} (hv : Names (v.val.drop i.val) l) : gains_from rows v i = .ok o →
    amounts o = fun s => (l.map fun p => (R p).gainAt s).sum := by
  induction l generalizing i o with
  | nil =>
    rw [gains_from]; back; rw [names_lt hv]; rintro (⟨h, _⟩ | ⟨_, h⟩)
    · simp at h
    · exact USA.nothing h
  | cons P l ih =>
    rw [gains_from]; back; rw [names_lt hv]
    rintro (⟨h, q, hq, r, h', j, hj, w, hw, h⟩ | ⟨h, _⟩)
    · obtain ⟨e, hv⟩ := names_cons hv hq
      rw [USA.add_sources h, ih (by rw [hj]; exact hv) hw]
      funext s; simp only [List.map_cons, List.sum_cons, ← (table_iff.mp hr).2 P r (e ▸ h')]; cases s <;> rfl
    · simp at h

theorem losses_from_ {o : U128 × U128} (hv : Names (v.val.drop i.val) l) : losses_from rows v i = .ok o →
    o.1.val = (l.map fun p => (R p).foreignLoss).sum ∧ o.2.val = (l.map fun p => (R p).domesticLoss).sum := by
  induction l generalizing i o with
  | nil => rw [losses_from]; back; rw [names_lt hv]; rintro (⟨h, _⟩ | ⟨_, rfl⟩) <;> simp at *
  | cons P l ih =>
    rw [losses_from]; back; rw [names_lt hv]
    rintro (⟨h, q, hq, r, h', j, hj, a, b, hw, c, hc, d, hd, rfl⟩ | ⟨h, _⟩)
    · obtain ⟨e, hv⟩ := names_cons hv hq
      have := ih (by rw [hj]; exact hv) hw
      simp only [List.map_cons, List.sum_cons, ← this, ← (table_iff.mp hr).2 P r (e ▸ h')]
      exact ⟨hc, hd⟩
    · simp at h

theorem stripped_ (hb : Table b.val baskets B) (hv : Names v.val l) : stripped rows v b = .ok o →
    Table o.val baskets fun p c s => if c = .passive ∧ p ∈ l then B p c s - (R p).gainAt s else B p c s := by
  intro run
  refine table_loop (List.finRange n) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  have hl := (table_iff.mp hb).1
  rintro ⟨out, p⟩ o; unfold stripped_loop.body; back
  rintro (⟨h, a, ha, m, hm, a', h', out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
  · have h := hl ▸ h
    refine ⟨⟨p.val, h⟩, a', by simp [h], hp, ho, ?_⟩
    have hm := contains_ (P := ⟨p.val, h⟩) hv rfl hm
    rw [← (table_iff.mp hb).2 ⟨p.val, h⟩ a ha]
    rcases h' with ⟨e, r, hr', x, hx, y, hy, z, hz, rfl⟩ | ⟨e, rfl⟩
    · rw [← (table_iff.mp hr).2 ⟨p.val, h⟩ r hr']
      funext c s; cases c <;> cases s <;> simp_all [baskets, perCategory, amounts, perSource, sourced, StockSales.Sourced.gainAt]
    · simp_all
  · exact ⟨by simpa [hl] using h, rfl⟩

theorem restore_ (hb : Table b.val baskets B) (hv : Names (v.val.drop i.val) l) {a : taxes.PerSource U128} : restore rows v i b a = .ok o →
    Table o.val baskets (StockSales.restore R l B (amounts a)) := by
  induction l generalizing i b B a with
  | nil => rw [restore]; back; rw [names_lt hv]; rintro (⟨h, _⟩ | ⟨_, rfl⟩); exacts [by simp at h, hb]
  | cons P l ih =>
    rw [restore]; back; rw [names_lt hv]
    rintro (⟨h, q, hq, r, h', all, hall, x, hx, y, hy, z, hz, c, hc, d, hd, c', f, ⟨_, rfl⟩, x', hx', y', hy', z', hz', j, hj, run⟩ | ⟨h, _⟩)
    · obtain ⟨e, hv'⟩ := names_cons hv hq
      have hall := gains_from_ hr hv hall
      have h' := (table_iff.mp hr).2 P r (e ▸ h'); have hc := (table_iff.mp hb).2 P c (e ▸ hc)
      have hx := CA.share hx; have hy := CA.share hy; have hz := CA.share hz; have hd := USA.add_sources hd
      have := ih (hb.set e _) (by rw [hj]; exact hv') run
      convert this using 1; rw [StockSales.restore]
      have all : amounts all = fun s => (R P).gainAt s + (l.map fun p => (R p).gainAt s).sum := by rw [hall]; rfl
      have admit : ∀ s, amounts ⟨x, y, z⟩ s = share (amounts a s) ((R P).gainAt s) ((R P).gainAt s + (l.map fun p => (R p).gainAt s).sum) := by
        intro s; rw [← congrFun all s, ← h']; cases s; exacts [hx, hy, hz]
      congr 1
      · congr 1; funext c' s; simp only [← admit]; cases c'
        · rw [← hc]; exact (congrFun hd s).symm
        · rw [← hc]; rfl
      · funext s; simp only [← admit]; cases s; exacts [hx'.symm, hy'.symm, hz'.symm]
    · simp at h

end Sales

/-! ## Losses applied against other income -/

/-- The columns of the bases a loss is applied against. -/
def cells : Columns → List (US.Category × Source)
  | .Ordinary => [(.passive, .canada)]
  | .Foreign => [(.passive, .resourced), (.general, .canada), (.general, .resourced)]
  | .Domestic => [(.passive, .us), (.general, .us)]

theorem capacity_ {c : Columns} {b} {y : U128} : capacity c b = .ok y → y.val = StockSales.capacity (cells c) (baskets b) := by
  cases c <;> unfold capacity <;> back <;> simp [StockSales.capacity, cells, baskets, perCategory, amounts, perSource] <;> grind

theorem reduce_ {a left total x l t : U128} {row : StockSales.Basket} {c : US.Category} {z : Source} (ha : a.val = row c z) :
    reduce a left total = .ok (x, l, t) → StockSales.reduceCell (row, left.val, total.val) (c, z) = (row.put (c, z) x.val, l.val, t.val) := by
  unfold reduce; back; rintro ⟨x, hx, y, hy, z, hz, u, hu, w, hw, rfl, rfl, rfl⟩
  have hy := CA.share hy; simp [StockSales.reduceCell, StockSales.reduceBalance, hz, hu, hw, hy, hx, ← ha]

theorem reduce_row_ {c : Columns} {b o} {left total : U128} : reduce_row c b left total = .ok o →
    (baskets o.1, o.2.1.val, o.2.2.val) = StockSales.reduceRow (cells c) (baskets b) left.val total.val := by
  cases c <;> unfold reduce_row <;> back <;> simp only [StockSales.reduceRow, cells, List.foldl_cons, List.foldl_nil]
  · rintro ⟨x, l, t, h, rfl⟩; rw [reduce_ rfl h]
    congr 1; funext c s; cases c <;> cases s <;> rfl
  · rintro ⟨x, l, t, h, y, l', t', h', z, l'', t'', h'', rfl⟩; rw [reduce_ rfl h, reduce_ rfl h', reduce_ rfl h'']
    congr 1; funext c s; cases c <;> cases s <;> rfl
  · rintro ⟨x, l, t, h, y, l', t', h', rfl⟩; rw [reduce_ rfl h, reduce_ rfl h']
    congr 1; funext c s; cases c <;> cases s <;> rfl

theorem sum_filter {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] (f : α → ℕ) :
    ((l.filter (p ·)).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem push_at {α β : Type} {v w : List α} {read : α → β} {f : Fin n → β} (hf : ∀ (q : Fin n) r, v[q.val]? = some r → read r = f q) {a : α}
    (hw : w = v ++ [a]) (hv : v.length = P.val) (q : Fin n) (r : α) (hr : w[q.val]? = some r) : read r = Function.update f P (read a) q := by
  subst hw; rw [List.getElem?_append] at hr
  by_cases e : q = P
  · subst e; simp [hv] at hr; simp [hr]
  · rw [Function.update_of_ne e]
    split at hr
    · exact hf q r hr
    · have : q.val ≠ P.val := fun h => e (Fin.ext h)
      rw [List.getElem?_singleton] at hr; split at hr <;> [omega; simp at hr]

theorem reduce_across_ {c : Columns} {left r : U128} (hb : Table b.val baskets B) (hv : Names v.val l) : reduce_across c v b left = .ok (o, r) →
    let law := StockSales.reduceAcross (FinEnum.toList (Fin n)) l (cells c) B left.val
    Table o.val baskets law.1 ∧ r.val = law.2 := by
  unfold reduce_across; back; rintro ⟨t, ht, run⟩
  obtain ⟨hl, hb⟩ := table_iff.mp hb
  have ht : t.val = _ := sum_loop (List.finRange n) (·.2.val) (·.1.val) (·.val) (fun p => if p ∈ l then StockSales.capacity (cells c) (B p) else 0) (by
    rintro ⟨t, p⟩ o; unfold reduce_across_loop0.body; back
    rintro (⟨h, m, hm, t', ht, p', hp, rfl⟩ | ⟨h, rfl⟩)
    · have h := hl ▸ h; have hm := contains_ (P := ⟨p.val, h⟩) hv rfl hm
      refine ⟨⟨p.val, h⟩, by simp [h], hp, ?_⟩
      rcases ht with ⟨e, a, ha, y, hy, ht⟩ | ⟨e, rfl⟩
      · rw [ht, capacity_ hy, hb ⟨p.val, h⟩ a ha, ite_eq_left (by simpa [hm] using e)]
      · rw [ite_eq_right (by simpa [hm] using e)]; rfl
    · exact ⟨by simpa [hl] using h, rfl⟩) ht
  simp only [StockSales.reduceAcross, sum_filter, finRange_eq]
  simp at ht; rw [← ht]
  have := list_loop (List.finRange n) (·.2.2.2.val) (fun s l' y => ∀ B', (∀ q : Fin n, s.2.2.2.val ≤ q.val → B' q = B q) →
      s.2.1.val.length = s.2.2.2.val → s.2.2.2.val ≤ n → (∀ (q : Fin n) r, s.2.1.val[q.val]? = some r → baskets r = B' q) →
      let r := l'.foldl (fun (st : (Fin n → StockSales.Basket) × ℕ × ℕ) p => if p ∈ l then
        let row := StockSales.reduceRow (cells c) (st.1 p) st.2.1 st.2.2
        (Function.update st.1 p row.1, row.2.1, row.2.2) else st) (B', s.2.2.1.val, s.1.val)
      Table y.1.val baskets r.1 ∧ y.2.val = r.2.1) ?_ run B (fun _ _ => rfl) (by simp) (by simp) (by simp)
  · simpa using this
  · rintro ⟨t, out, a, p⟩ o; unfold reduce_across_loop1.body; back
    rintro (⟨h, m, hm, t', out', a', h', p', hp, rfl⟩ | ⟨h, rfl⟩)
    · have h := hl ▸ h; have hm := contains_ (P := ⟨p.val, h⟩) hv rfl hm
      refine ⟨⟨p.val, h⟩, by simp [h], hp, fun l' y ih B' he ho hn hB => ?_⟩
      have key : ∃ B'', (∀ q : Fin n, p.val + 1 ≤ q.val → B'' q = B q) ∧ out'.val.length = p.val + 1 ∧
          (∀ (q : Fin n) r, out'.val[q.val]? = some r → baskets r = B'' q) ∧
          (if (⟨p.val, h⟩ : Fin n) ∈ l then
            let row := StockSales.reduceRow (cells c) (B' ⟨p.val, h⟩) a.val t.val
            (Function.update B' ⟨p.val, h⟩ row.1, row.2.1, row.2.2) else (B', a.val, t.val)) = (B'', a'.val, t'.val) := by
        have hB' := he ⟨p.val, h⟩ le_rfl
        rcases h' with ⟨e, b', hb', r, l1, t1, hrow, o1, ho1, rfl, rfl, rfl⟩ | ⟨e, b', hb', o1, ho1, rfl, rfl, rfl⟩ <;>
          rw [hB', ← hb _ b' hb']
        · rw [← reduce_row_ hrow]
          refine ⟨_, fun q hq => ?_, by simp [ho1, ho], push_at (P := ⟨p.val, h⟩) hB ho1 ho, by rw [ite_eq_left (by simpa [hm] using e)]⟩
          rw [Function.update_of_ne (by rintro rfl; dsimp only at hq; omega)]; exact he q (by omega)
        · refine ⟨B', fun q hq => he q (by omega), by simp [ho1, ho], fun q r hr => ?_, by rw [ite_eq_right (by simpa [hm] using e)]⟩
          rw [push_at (P := ⟨p.val, h⟩) hB ho1 ho q r hr, hb ⟨p.val, h⟩ b' hb', ← hB', Function.update_eq_self]
      obtain ⟨B'', h1, h2, h3, h4⟩ := key
      rw [List.foldl_cons]; dsimp only; rw [h4]
      exact ih B'' (by rw [hp]; exact h1) (by rw [hp]; exact h2) (by rw [hp]; exact h) h3
    · refine ⟨by simpa [hl] using h, fun B' he ho hn hB => ⟨table_iff.mpr ⟨by dsimp only at *; omega, hB⟩, rfl⟩⟩

/-! ## The allocation -/

theorem allocate_ (hr : Table rows.val (sourced ·.sourced) R) (hb : Table b.val baskets B) {m : alloc.vec.Vec Usize × taxes.us.Filing}
    (hv : Names m.1.val l) : allocate rows m b = .ok o →
    Table o.val baskets (StockSales.allocate (FinEnum.toList (Fin n)) l (filing m.2) R B) := by
  obtain ⟨m, how⟩ := m; unfold allocate; back
  rintro ⟨f, d, hl, c, hc, h⟩
  obtain ⟨h1, h2⟩ := losses_from_ hr (by simpa using hv) hl
  dsimp only at h1 h2
  rcases h with ⟨h, rfl⟩ | ⟨h, a, ha, s1, hs1, s2, hs2, ll, hll, s3, hs3, u, hu, fo, hfo, dom, hdom, nt, hnt, w1, w2, w3, w4, hw, adm, hadm, st, hst, re, hre,
    b1, r1, h1', b2, r2, h2', r3, hr3, b4, r4, h4, rfl⟩
  · rw [StockSales.allocate]; simp only [← h1, ← h2, ← hc, h, ite_true]; exact hb
  have hga := gains_from_ hr (by simpa using hv) ha
  have gains : (l.map fun p => (R p).gains).sum = s2.val := by
    rw [hs2, hs1]; change _ = amounts a .canada + amounts a .resourced + amounts a .us
    simp only [hga, ← List.sum_map_add]; rfl
  have at_ s : (l.map fun p => (R p).gainAt s).sum = amounts a s := (congrFun hga s).symm
  have hll := USA.loss_limit hll; have hfo := CA.share hfo; have hw := capital_weights_ hw
  have hre := restore_ hr (stripped_ hr hb hv hst) (by simpa using hv) hre
  have e : amounts ⟨adm, w1, w2⟩ = (fun | .us => adm.val | .canada => w1.val | .resourced => w2.val) := by funext s; cases s <;> rfl
  rw [e] at hre
  obtain ⟨t1, e1⟩ := reduce_across_ hre hv h1'
  obtain ⟨t2, e2⟩ := reduce_across_ t1 hv h2'
  obtain ⟨t3, -⟩ := reduce_across_ t2 hv h4
  simp only [StockSales.allocate, ← h1, ← h2, ← hc, h, ite_false, gains, at_]
  simp only [show amounts a .us = a.us.val from rfl, show amounts a .canada = a.canada.val from rfl, show amounts a .resourced = a.resourced.val from rfl,
    ← hll, ← hs3, ← hu, ← hfo, ← hdom, ← hnt, ← hw, ← hadm]
  convert t3 using 1; rw [hr3, e2, e1]; rfl

/-! ## Everyone's bases -/

theorem group_at {gs : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing)} {L : List (List (Fin n) × US.Filing)}
    (hg : gs.val.map group = L.map lawGroup) {i : ℕ} {r} (h : gs.val[i]? = some r) :
    ∃ grp, L[i]? = some grp ∧ Names r.1.val grp.1 ∧ filing r.2 = grp.2 := by
  have := congrArg (·[i]?) hg; simp only [List.getElem?_map, h, Option.map_some] at this
  obtain ⟨grp, h, e⟩ := Option.map_eq_some_iff.mp this.symm
  exact ⟨grp, h, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩

section Bases

variable {year : TaxYear} {g : Given (Fin n) ℕ} {us : TaxTreatment year (Fin n) Wrapper Status US.Rates}
  {ca : TaxTreatment year (Fin n) Wrapper Status Canada.Rates} {paid : Fin n → List (Payment (Fin n) ℕ Item)}
  {gu gc : Fin n → ℤ} {sales : Fin n → List StockSales.Disposition} {cs : Fin n → Carry ℕ}
  {gs : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing)} {ms : alloc.vec.Vec taxes.returns.treaty_stage.Member}
  (hr : Table rows.val Sales.row (Sales.stageRow g us ca paid gu gc sales cs))
  (hg : gs.val.map group = (Stage.groups g us paid gu).map lawGroup)
  (hm : List.Forall₂ (Treaty.MemberOf g us ca paid gu gc cs) ms.val (List.finRange n))
include hr hg

theorem weights_ : weights rows gs = .ok b → Table b.val baskets (Stage.weights g us ca paid gu gc sales cs) := by
  have hs := hr.map Prod.fst
  unfold weights; back; rintro ⟨b, hb, run⟩
  have hb : Table b.val baskets (Stage.opening g us ca paid gu gc sales cs) := by
    refine table_loop (List.finRange n) (·.2.val) (·.1.val) (·.val) _ ?_ hb (by simp)
    rintro ⟨out, p⟩ o; unfold weights_loop0.body; back
    rintro (⟨h, r, hr', out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
    · have h := (table_iff.mp hr).1 ▸ h
      exact ⟨⟨p.val, h⟩, _, by simp [h], hp, ho, (table_iff.mp (hr.map (·.2.1))).2 ⟨p.val, h⟩ r hr'⟩
    · exact ⟨by simpa [(table_iff.mp hr).1] using h, rfl⟩
  refine list_loop (Stage.groups g us paid gu) (·.2.val) (fun s l y => ∀ B : Fin n → StockSales.Basket, Table s.1.val baskets B → Table y.val baskets
    (l.foldl (fun b grp => StockSales.allocate (FinEnum.toList (Fin n)) grp.1 grp.2 (Stage.sourced g us ca paid gu gc sales cs) b) B)) ?_ run _ hb
  rintro ⟨b, i⟩ o; unfold weights_loop1.body; back
  rintro (⟨h, v, w, hv, b', hb', i', hi, rfl⟩ | ⟨h, rfl⟩)
  · obtain ⟨⟨m, f⟩, he, h1, h2⟩ := group_at hg hv
    exact ⟨m, f, he, hi, fun l y ih B hB => ih _ (by have := allocate_ hs hB h1 hb'; rwa [h2] at this)⟩
  · exact ⟨by simpa [show gs.val.length = _ by simpa using congrArg List.length hg] using h, fun B hB => hB⟩

include hm
theorem all_totals_ {o : alloc.vec.Vec taxes.us.Totals} : all_totals ms rows gs = .ok o →
    Table o.val totals (Stage.memberTotals g us ca paid gu gc sales cs) := by
  unfold all_totals; back; rintro ⟨w, hw, run⟩
  have hw := (table_iff.mp (weights_ hr hg hw)).2; have hr := (table_iff.mp (hr.map (·.1))).2
  refine table_loop (List.finRange n) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  rintro ⟨out, p⟩ o; unfold all_totals_loop.body member_totals; back
  rintro (⟨h, m, hm', r, hr', b, hb, t, ⟨q, hq, z, hz, rfl⟩, out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
  · have h : p.val < n := by simpa [hm.length_eq] using h
    have m_ := table_at (p := ⟨p.val, h⟩) hm hm'; have r_ := hr ⟨p.val, h⟩ r hr'; have b_ := hw ⟨p.val, h⟩ b hb
    refine ⟨⟨p.val, h⟩, _, by simp [h], hp, ho, ?_⟩
    have pr : baskets ⟨q, z⟩ = Stage.preferred g us ca paid gu gc sales cs ⟨p.val, h⟩ := by
      funext c s; unfold Stage.preferred; cases c
      · have r_ : _ = Stage.sourced g us ca paid gu gc sales cs ⟨p.val, h⟩ := r_
        rw [ite_eq_left rfl, ← m_.received, ← USA.qualified m_.valid, ← r_]
        exact (congrFun (USA.add_sources hq) s).trans (congrArg _ (by cases s <;> rfl))
      · exact congrFun (USA.nothing hz) s
    have r_ : _ = Stage.sourced g us ca paid gu gc sales cs ⟨p.val, h⟩ := r_
    unfold Stage.memberTotals; rw [← m_.totals, ← r_, ← b_, ← pr]; rfl
  · exact ⟨by simpa [hm.length_eq] using h, rfl⟩

end Bases

/-! ## Lists with their people -/

theorem names_at {i : ℕ} (hv : Names v.val l) (h : v.val[i]? = some q) : ∃ P, l[i]? = some P ∧ q.val = P.val := by
  have := congrArg (·[i]?) hv; simp only [List.getElem?_map, h, Option.map_some] at this
  obtain ⟨P, h, e⟩ := Option.map_eq_some_iff.mp this.symm; exact ⟨P, h, e.symm⟩

/-- `v` holds what `l` does of the same people. -/
def Placed {α β : Type} (v : List (Usize × α)) (read : α → β) (l : List (Fin n × β)) : Prop :=
  v.map (fun m => (m.1.val, read m.2)) = l.map fun m => (m.1.val, m.2)

theorem placed_read {α β : Type} {v : List (Usize × α)} {read : α → β} {l : List (Fin n × β)} (h : Placed v read l) :
    v.filterMap (fun m => (person n m.1).map (·, read m.2)) = l := by
  induction v generalizing l with
  | nil => cases l <;> simp_all [Placed]
  | cons a v ih =>
    rcases l with _ | ⟨b, l⟩
    · simp [Placed] at h
    · simp only [Placed, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      have : person n a.1 = some b.1 := by simp [person, h.1.1]
      simp [this, h.1.2, ih h.2]

theorem placed_among {α β : Type} {v : List (Usize × α)} {read : α → β} {l : List (Fin n × β)} (h : Placed v read l) : ∀ m ∈ v, m.1.val < n := by
  intro m hm
  have : (m.1.val, read m.2) ∈ l.map fun m => (m.1.val, m.2) := h ▸ List.mem_map_of_mem hm
  obtain ⟨b, -, e⟩ := List.mem_map.mp this
  exact (Prod.mk.inj e).1 ▸ b.1.isLt

theorem names_read {v : List Usize} (h : Names v l) : v.filterMap (person n) = l := by
  induction v generalizing l with
  | nil => cases l <;> simp_all [Names]
  | cons a v ih =>
    rcases l with _ | ⟨b, l⟩
    · simp [Names] at h
    · simp only [Names, List.map_cons, List.cons.injEq] at h
      have : person n a = some b := by simp [person, h.1]
      simp [this, ih h.2]

/-! ## Carried foreign tax -/

section Return

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}
  {gs : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing)} {ms : alloc.vec.Vec taxes.returns.treaty_stage.Member}
  {each : alloc.vec.Vec taxes.us.Totals} {lim : taxes.us.PerCategory (taxes.PerSource U128)} {p : Usize} {A P : Fin x.people.length}
  {c : taxes.us.Category} {s : taxes.Source} {k : List (Fin x.people.length)}

local notation "Paid" => paidIn x
local notation "Cs" => Engine.Input.carried (input x)
local notation "Sold" => Engine.Input.sales (input x)
local notation "Tax" => Stage.canadaPaid g us ca Paid (usGain g us) (caGain g ca) Sold Cs
local notation "Each" => Stage.memberTotals g us ca Paid (usGain g us) (caGain g ca) Sold Cs

/-- The tax carried on: the US's part of a member's income is Canada's. -/
def paidOn (paid : StockSales.Basket) (c : US.Category) (s : Source) : ℕ :=
  if s = .us then 0 else paid c s + if s = .canada then paid c .us else 0

theorem year_in_ {r : taxes.returns.sales.MemberSales} {a : U128} {y : taxes.us.Year} : year_in r c s a = .ok y →
    year y = ⟨a.val, paidOn (baskets r.canada_paid) (category c) (source s), .credit⟩ := by
  cases s <;> unfold year_in <;> back
  · rintro rfl; rfl
  · rintro ⟨u, hu, w, hw, t, ht, rfl⟩; simp [year, relief, paidOn, source, ht, USA.basket hu, USA.basket hw]
  · rintro ⟨u, hu, rfl⟩; simp [year, relief, paidOn, source, USA.basket hu]

theorem in_category_ {α : Type} {t : taxes.us.PerCategory α} {r : α} : taxes.us.in_category t c = .ok r → r = perCategory id t (category c) := by
  cases c <;> simp [taxes.us.in_category, perCategory, category, eq_comm]

theorem carried_in_ (hn : Named x) {y : taxes.us.Carried} (hp : p.val = P.val) : carried_in x p c s = .ok y →
    Carry.ten y ∧ carried y = (Cs P).foreign (category c) (source s) := by
  unfold carried_in; back; rintro ⟨w, hw, t, ht, h⟩; rw [hp] at hw
  have ok := (hn w (List.mem_of_getElem? hw)).foreign (category c) (source s)
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  have h := USA.at_ h; have ht := in_category_ ht; rw [← ht, ← h] at ok
  refine ⟨ok, ?_⟩; rw [h, ht]; cases c <;> cases s <;> rfl

theorem moved_one (hn : Named x) (hr : Table rows.val (baskets ·.canada_paid) Tax) {first : Bool} {o : taxes.us.Carried × taxes.us.Moved}
    {L : StockSales.Basket} (hl : baskets lim = L) (hv : Names v.val [A]) : moved_in x rows each v lim first c s = .ok o →
    (carried o.1, moved o.2) = ((Cs A).foreign (category c) (source s)).year ⟨L (category c) (source s), paidOn (Tax A) (category c) (source s), .credit⟩ := by
  have one : v.val.length = 1 := by simpa using congrArg List.length hv
  unfold moved_in; back; simp only [UScalar.eq_equiv]
  rintro ⟨a, ha, li, hli, ⟨_, c1, hc, r, hr', y, hy, h⟩ | ⟨h, _⟩⟩
  · obtain ⟨e, -⟩ := names_cons (i := 0) hv ha
    obtain ⟨t, hc⟩ := carried_in_ hn e hc
    rw [Carry.carried_year t h, hc, year_in_ hy, (table_iff.mp hr).2 A r (e ▸ hr'), USA.basket hli, hl]
  · exact absurd one (by simpa using h)

/-- A year of two spouses' carried tax on their joint return (`Returns.carriedOn`). -/
def both (L : StockSales.Basket) (income tax : Fin x.people.length → StockSales.Basket) (A A' : Fin x.people.length)
    (c : US.Category) (s : Source) : (US.Carried × US.Carried) × (US.Moved × US.Moved) :=
  let shares := US.limitShares (L c s) (income A c s) (income A' c s)
  US.Carried.couple ((Cs A).foreign c s) ((Cs A').foreign c s) ⟨shares.1, paidOn (tax A) c s, .credit⟩ ⟨shares.2, paidOn (tax A') c s, .credit⟩
    true x.joint_before

theorem moved_two (hn : Named x) (hr : Table rows.val (baskets ·.canada_paid) Tax) {first : Bool} {o : taxes.us.Carried × taxes.us.Moved}
    {L : StockSales.Basket} (hl : baskets lim = L) {A' : Fin x.people.length} (hv : Names v.val [A, A']) (he : Table each.val totals Each) :
    moved_in x rows each v lim first c s = .ok o → let r := both L (fun m => (Each m).foreign) Tax A A' (category c) (source s)
      (carried o.1, moved o.2) = if first then (r.1.1, r.2.1) else (r.1.2, r.2.2) := by
  have two : v.val.length = 2 := by simpa using congrArg List.length hv
  unfold moved_in; back; simp only [UScalar.eq_equiv]
  rintro ⟨a, ha, li, hli, ⟨h, _⟩ | ⟨_, b, hb, h⟩⟩
  · simp [two] at h
  obtain ⟨ta, ht, fa, hfa, tb, ht', fb, hfb, s1, s2, hs, c1, hc1, c2, hc2, r1, hr1, y1, hy1, r2, hr2, y2, hy2, la, lb, ma, mb, hcouple, h⟩ := h
  obtain ⟨e, hv⟩ := names_cons (i := 0) hv ha; obtain ⟨e', -⟩ := names_cons (i := 1) hv hb
  obtain ⟨t1, hc1⟩ := carried_in_ hn e hc1; obtain ⟨t2, hc2⟩ := carried_in_ hn e' hc2
  have he := (table_iff.mp he).2; have hr := (table_iff.mp hr).2
  have hs : (s1.val, s2.val) = US.limitShares (L (category c) (source s)) ((Each A).foreign (category c) (source s)) ((Each A').foreign (category c) (source s)) := by
    rw [← he A ta (e ▸ ht), ← he A' tb (e' ▸ ht'), ← hl]; revert hs; unfold taxes.us.limit_shares; back
    rintro ⟨i, hi, j, hj, k, hk, rfl, rfl⟩; have := CA.share hj; simp [US.limitShares, hk, this, hi, USA.basket hli, USA.basket hfa, USA.basket hfb, totals]
  have h2 := Carry.couple t1 t2 hcouple
  rw [hc1, hc2, year_in_ hy1, year_in_ hy2, hr A r1 (e ▸ hr1), hr A' r2 (e' ▸ hr2)] at h2
  simp only [both, ← hs, ← h2]; rcases h with ⟨rfl, rfl⟩ | ⟨f, rfl⟩ <;> simp_all

/-- A Rust record of what the year does with a member's carried tax, and what it means. -/
abbrev MovedAll := taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))

def readMoved (m : MovedAll) : US.Category → Source → US.Carried × US.Moved := perCategory (perSource fun m => (carried m.1, moved m.2)) m

theorem moved_all_ {first : Bool} {m : MovedAll} {f : US.Category → Source → US.Carried × US.Moved}
    (h : ∀ c s o, moved_in x rows each v lim first c s = .ok o → (carried o.1, moved o.2) = f (category c) (source s)) :
    moved_all x rows each v lim first = .ok m → readMoved m = f := by
  unfold moved_all; back
  rintro ⟨_, _, h1, _, _, h2, _, _, h3, _, _, h4, _, _, h5, _, _, h6, rfl⟩
  funext c s; cases c <;> cases s
  exacts [h _ _ _ h1, h _ _ _ h2, h _ _ _ h3, h _ _ _ h4, h _ _ _ h5, h _ _ _ h6]

theorem carried_on_ (hn : Named x) (hr : Table rows.val (baskets ·.canada_paid) Tax) (he : Table each.val totals Each)
    {L : StockSales.Basket} (hl : baskets lim = L) (hv : Names v.val k) (h1 : 1 ≤ v.val.length) (h2 : v.val.length ≤ 2)
    {o : alloc.vec.Vec (Usize × MovedAll)} : carried_on x rows each v lim = .ok o →
    Placed o.val readMoved (carriedOn Cs k x.joint_before L (fun m => (Each m).foreign) (fun m => paidOn (Tax m))) := by
  have len : v.val.length = k.length := by simpa using congrArg List.length hv
  unfold carried_on; back; simp only [UScalar.eq_equiv]
  rcases k with _ | ⟨A, _ | ⟨A', _ | _⟩⟩
  · exact absurd h1 (by rw [len]; simp)
  · rintro ⟨a, ha, m, hm, o1, ho, ⟨h, _⟩ | ⟨_, rfl⟩⟩
    · simp [len] at h
    · obtain ⟨e, -⟩ := names_cons (i := 0) hv ha
      have := moved_all_ (f := fun c s => ((Cs A).foreign c s).year ⟨L c s, paidOn (Tax A) c s, .credit⟩) (fun c s o h => moved_one hn hr hl hv h) hm
      simp [Placed, ho, e, this, carriedOn]
  · rintro ⟨a, ha, m, hm, o1, ho, ⟨_, b, hb, m', hm', ho'⟩ | ⟨h, _⟩⟩
    · obtain ⟨e, hv'⟩ := names_cons (i := 0) hv ha; obtain ⟨e', -⟩ := names_cons (i := 1) hv' hb
      let r := both L (fun m => (Each m).foreign) Tax A A'
      have h1 := moved_all_ (f := fun c s => ((r c s).1.1, (r c s).2.1)) (fun c s o h => moved_two (first := true) hn hr hl hv he h) hm
      have h2 := moved_all_ (f := fun c s => ((r c s).1.2, (r c s).2.2)) (fun c s o h => moved_two (first := false) hn hr hl hv he h) hm'
      simp only [Placed, ho', ho, List.map_append, List.map_cons, h1, h2, e, e']; rfl
    · simp [len] at h
  · exact absurd h2 (by rw [len]; simp)

/-! ## One return -/

theorem paid_in_ (hr : Table rows.val (baskets ·.canada_paid) Tax) (hv : Names v.val k) {ms : alloc.vec.Vec (Usize × MovedAll)}
    {M : List (Fin x.people.length × (US.Category → Source → US.Carried × US.Moved))} (hm : Placed ms.val readMoved M) {y : U128} :
    paid_in rows v ms c s = .ok y → y.val = total k (Tax · (category c) (source s)) + total M fun m => (m.2 (category c) (source s)).2.absorbed := by
  unfold paid_in; back; rintro ⟨t, h1, h2⟩
  have h1 : t.val = _ := sum_loop k (·.2.val) (·.1.val) (·.val) (Tax · (category c) (source s)) (by
    rintro ⟨t, i⟩ o; unfold paid_in_loop0.body; back
    rintro (⟨h, q, hq, r, hr', w, hw, t', ht, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · obtain ⟨P, hP, e⟩ := names_at hv hq
      exact ⟨P, hP, hi, by rw [ht, USA.basket hw, ← (table_iff.mp hr).2 P r (e ▸ hr')]⟩
    · exact ⟨by simpa [show v.val.length = _ by simpa using congrArg List.length hv] using h, rfl⟩) h1
  have h2 : y.val = _ := sum_loop ms.val (·.2.val) (·.1.val) (·.val) (fun m => (readMoved m.2 (category c) (source s)).2.absorbed) (by
    rintro ⟨t, i⟩ o; unfold paid_in_loop1.body; back
    rintro (⟨h, q, m, hq, p, hp, d, e, hd, t', ht, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · have hp := in_category_ hp; have hd := USA.at_ hd
      refine ⟨q, m, hq, hi, ?_⟩; rw [ht]; 
      rw [show e = _ from congrArg Prod.snd hd, hp]; cases c <;> cases s <;> rfl
    · exact ⟨by simpa using h, rfl⟩) h2
  have := congrArg (List.map fun m => (m.2 (category c) (source s)).2.absorbed) hm
  simp only [List.map_map, Function.comp_def] at this
  rw [h2, h1]; simp [total, this]

theorem paid_ (hr : Table rows.val (baskets ·.canada_paid) Tax) (hv : Names v.val k) {ms : alloc.vec.Vec (Usize × MovedAll)}
    {M : List (Fin x.people.length × (US.Category → Source → US.Carried × US.Moved))} (hm : Placed ms.val readMoved M) {a b : taxes.PerSource U128}
    (ha : paid_sources rows v ms .Passive = .ok a) (hb : paid_sources rows v ms .General = .ok b) :
    baskets ⟨a, b⟩ = fun c s => total k (Tax · c s) + total M fun m => (m.2 c s).2.absorbed := by
  revert ha hb; unfold paid_sources; back; rintro ⟨a, ha, b, hb, d, hd, rfl⟩ ⟨a', ha', b', hb', d', hd', rfl⟩
  funext c s; cases c <;> cases s
  exacts [paid_in_ hr hv hm ha, paid_in_ hr hv hm hb, paid_in_ hr hv hm hd, paid_in_ hr hv hm ha', paid_in_ hr hv hm hb', paid_in_ hr hv hm hd']

theorem treaty_credit_ {T : Fin x.people.length → Kind → ℕ} (hr : Table rows.val (fun r => fromUS.map (Treaty.onKind r.treaty)) fun p => fromUS.map (T p))
    (hv : Names v.val k) {y : U128} : treaty_credit rows v = .ok y → y.val = total k fun p => total fromUS (T p) := by
  intro h
  have h1 : y.val = _ := sum_loop k (·.2.val) (·.1.val) (·.val) (fun p => total fromUS (T p)) (by
    rintro ⟨t, i⟩ o; unfold treaty_credit_loop.body; back
    rintro (⟨h, q, hq, r, hr', w, hw, t', ht, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · obtain ⟨P, hP, e⟩ := names_at hv hq
      exact ⟨P, hP, hi, by rw [ht, Treaty.from_us_total hw, total, total, (table_iff.mp hr).2 P r (e ▸ hr')]⟩
    · exact ⟨by simpa [show v.val.length = _ by simpa using congrArg List.length hv] using h, rfl⟩) h
  simpa [total] using h1

theorem losses_on_ (he : Table each.val totals Each) (hv : Names v.val k) (h1 : 1 ≤ v.val.length) (h2 : v.val.length ≤ 2) {l : taxes.us.Losses}
    {o : alloc.vec.Vec (Usize × taxes.us.Losses)} : losses_on v l each = .ok o →
    Placed o.val losses (lossesOn k (losses l) fun m => (Each m).capital) := by
  have len : v.val.length = k.length := by simpa using congrArg List.length hv
  unfold losses_on; back; simp only [UScalar.eq_equiv]
  rcases k with _ | ⟨A, _ | ⟨A', _ | _⟩⟩
  · exact absurd h1 (by rw [len]; simp)
  · rintro (⟨_, a, ha, ho⟩ | ⟨h, _⟩)
    · simp [Placed, ho, (names_cons (i := 0) hv ha).1, lossesOn]
    · simp [len] at h
  · rintro (⟨h, _⟩ | ⟨_, a, ha, t, ht, b, hb, t', ht', la, lb, hs, o1, ho1, ho⟩)
    · simp [len] at h
    · obtain ⟨e, hv'⟩ := names_cons (i := 0) hv ha; obtain ⟨e', -⟩ := names_cons (i := 1) hv' hb
      have := USA.split hs; have he := (table_iff.mp he).2
      simp [Placed, ho, ho1, e, e', lossesOn, ← he A t (e ▸ ht), ← he A' t' (e' ▸ ht'), totals, ← this]
  · exact absurd h2 (by rw [len]; simp)

theorem copy_received_ {m o : taxes.us.Received} : copy_received m = .ok o → o = m := by
  unfold copy_received; back; rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, rfl⟩
  have := list_loop m.distributions.val (·.2.val) (fun s l y => ∃ d : alloc.vec.Vec _, d.val = s.1.val ++ l ∧ y =
    (m.income, m.qualified, m.deferred_elective, m.deferred_governmental, m.sponsor_wages, m.benefits, m.exempt_interest, m.contribution, m.age,
      m.loss, m.carried, m.cash, m.currency_loss, m.currency_gain, m.currency_abroad, m.short_gain, m.short_loss, m.gain_at, d)) ?_ h
  · obtain ⟨d, hd, e⟩ := this
    obtain rfl : d = m.distributions := alloc.vec.Vec.ext _ _ (by simpa using hd)
    simp only [Prod.mk.injEq] at e; simp [e]
  · rintro ⟨out, i⟩ o; unfold copy_received_loop.body; back
    rintro (⟨h, a, ha, b, hb, j, hj, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨a, ha, hj, fun l y ⟨d, hd, e⟩ => ⟨d, by simp [hd, hb], e⟩⟩
    · exact ⟨by simpa using h, out, by simp, rfl⟩

theorem years_ {gu gc : Fin x.people.length → ℤ} (hm : List.Forall₂ (Treaty.MemberOf g us ca Paid gu gc Cs) ms.val (List.finRange x.people.length))
    (hv : Names v.val k) {o : alloc.vec.Vec (Usize × taxes.us.Received) × alloc.vec.Vec Usize} (run : taxes.returns.us_returns.years ms v = .ok o) :
    Placed o.1.val received (k.map fun m => (m, Stage.received g us Paid gu Cs m)) ∧ Names o.2.val k := by
  have len : v.val.length = k.length := by simpa using congrArg List.length hv
  have key {τ} (out : alloc.vec.Vec (Usize × taxes.us.Received) → alloc.vec.Vec Usize → List τ) (f : Fin x.people.length → τ)
      (h : ∀ a b (q : Usize) (P : Fin x.people.length) m a' b', q.val = P.val → received m = Stage.received g us Paid gu Cs P →
        a'.val = a.val ++ [(q, m)] → b'.val = b.val ++ [q] → out a' b' = out a b ++ [f P]) : out o.1 o.2 = _ :=
    push_loop k (·.2.2.val) (fun s : _ × _ × Usize => out s.1 s.2.1) (fun y => out y.1 y.2) f (by
      rintro ⟨a, b, i⟩ o; unfold years_loop.body; back
      rintro (⟨h', q, hq, w, hw, r, hr, a', ha, b', hb, i', hi, rfl⟩ | ⟨h', rfl⟩)
      · obtain ⟨P, hP, e⟩ := names_at hv hq
        exact ⟨P, hP, hi, h a b q P r a' b' e (by rw [copy_received_ hr]; exact (table_at hm (e ▸ hw)).received) ha hb⟩
      · exact ⟨by simpa [len] using h', rfl⟩) run
  constructor
  · simpa [Placed, Function.comp_def] using key (fun a _ => a.val.map fun m => (m.1.val, received m.2)) (fun P => (P.val, Stage.received g us Paid gu Cs P))
      (by intros; simp [*])
  · simpa [Names] using key (fun _ b => b.val.map (·.val)) (·.val) (by intros; simp [*])

theorem basket_limits_ {f : US.Filing} {t : US.Totals} {a : U128} {l : taxes.us.Limit} {o : taxes.PerSource U128} (ha : a.val = US.regularTax us.rates f t)
    (hw : l.whole.val = US.limitWhole us.rates f t t.preferredIn) (hi : baskets l.income = US.limitIncome us.rates f t t.preferredIn) :
    basket_limits a l c = .ok o → amounts o = US.basketLimit us.rates f t (category c) := by
  unfold basket_limits; back; rintro ⟨u, hu, w, hw', u', hu', w', hw'', rfl⟩
  have hw' := CA.share hw'; have hw'' := CA.share hw''
  funext s; cases s <;> simp [amounts, perSource, US.basketLimit, hw', hw'', ha, hw, USA.basket hu, USA.basket hu', hi, source]

variable (hd : (input x).Describes g us ca) (hn : Named x) (hf : USA.FiguresOf us.rates x.us_figures)
  (hr : Table rows.val Sales.row (Sales.stageRow g us ca (paidIn x) (usGain g us) (caGain g ca) (Engine.Input.sales (input x)) (Engine.Input.carried (input x))))
  (hm : List.Forall₂ (Treaty.MemberOf g us ca (paidIn x) (usGain g us) (caGain g ca) (Engine.Input.carried (input x))) ms.val (List.finRange x.people.length))
include hd hn hf hr hm

/-- **One US return.** -/
theorem us_return_ (he : Table each.val totals Each) {m : alloc.vec.Vec Usize × taxes.us.Filing} {grp : List (Fin x.people.length) × US.Filing}
    (hv : Names m.1.val grp.1) (how : filing m.2 = grp.2) {o : taxes.returns.UsReturn} : us_return x ms rows each m = .ok o →
    usReturn x.people.length o = Stage.usReturn g us ca Paid (usGain g us) (caGain g ca) Sold Cs grp ∧ ∀ m ∈ o.carried.val, m.1.val < x.people.length := by
  obtain ⟨v, f⟩ := m; unfold us_return; back
  rintro ⟨_, h1, _, h2, t, ht, reg, hreg, l, hl, lp, hlp, lg, hlg, moved, hmoved, pp, hpp, pg, hpg, years, names, hy, tc, htc, ow, how', a, ha, lo, hlo,
    ls, hls, rfl⟩
  have hl := USA.limit hf hl; have hreg := USA.regular_tax hf hreg; have how' := USA.owed hf how'; have ha := USA.agi ha; have hlo := USA.losses_out hf hlo
  have ht := Treaty.totals_of_ (table_iff.mp he).2 (l := grp.1) (by simpa using hv) ht
  dsimp only at how; rw [how, ht] at hl hreg how' ha hlo
  have lim : baskets ⟨lp, lg⟩ = US.basketLimit us.rates grp.2 ((grp.1.map Each).foldr US.Totals.add US.Totals.zero) := by
    funext c; cases c
    exacts [basket_limits_ (c := .Passive) hreg hl.1 hl.2 hlp, basket_limits_ (c := .General) hreg hl.1 hl.2 hlg]
  have hc : Table rows.val (baskets ·.canada_paid) Tax := hr.map (·.2.2.2)
  have hmoved := carried_on_ hn hc he lim hv (by simpa using h1) (by simpa using h2) hmoved
  have jb : x.joint_before = g.joint ⟨(input x).year.year - 1⟩ := hd.jointBefore.symm
  rw [jb] at hmoved
  have paid := paid_ hc hv hmoved hpp hpg
  obtain ⟨hy, hnames⟩ := years_ hm hv hy
  have htc := treaty_credit_ (hr.map (·.2.2.1)) hv htc
  have hls := losses_on_ he hv (by simpa using h1) (by simpa using h2) hls
  rw [paid, htc] at how'; rw [hlo] at hls
  exact ⟨(USReturn.mk.injEq ..).mpr ⟨names_read hnames, how, placed_read hy, how', ha, placed_read hmoved, placed_read hls⟩, placed_among hmoved⟩

/-- **The US's returns**, whose carried tax is of people among them. -/
theorem us_returns_ (hg : gs.val.map group = (Stage.groups g us Paid (usGain g us)).map lawGroup) {o : alloc.vec.Vec taxes.returns.UsReturn} :
    us_returns x ms rows gs = .ok o → List.Forall₂ (fun r grp => usReturn x.people.length r = Stage.usReturn g us ca Paid (usGain g us) (caGain g ca) Sold Cs grp ∧
      ∀ m ∈ r.carried.val, m.1.val < x.people.length) o.val (Stage.groups g us Paid (usGain g us)) := by
  unfold us_returns; back; rintro ⟨each, he, run⟩
  have he := all_totals_ hr hg hm he
  refine table_loop (Stage.groups g us Paid (usGain g us)) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  rintro ⟨out, i⟩ o; unfold us_returns_loop.body; back
  rintro (⟨h, v, w, hv, r, h', out', ho, i', hi, rfl⟩ | ⟨h, rfl⟩)
  · obtain ⟨⟨m, f⟩, hgrp, h1, h2⟩ := group_at hg hv
    exact ⟨m, f, r, hgrp, hi, ho, us_return_ hd hn hf hr hm he h1 h2 h'⟩
  · exact ⟨by simpa [show gs.val.length = _ by simpa using congrArg List.length hg] using h, rfl⟩

end Return


end Merrillfront.Law.RustTaxes.Returned.USReturns
