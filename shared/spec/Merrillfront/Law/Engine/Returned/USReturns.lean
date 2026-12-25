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

/-- A member's sales and credit basis, as the law's allocation reads them. -/
def mine (r : taxes.returns.sales.MemberSales) : StockSales.Sourced × StockSales.Basket := (sourced r.sourced, baskets r.opening)

theorem gains_ {r : taxes.returns.sales.Sources} {o : taxes.PerSource U128} : gains r = .ok o → amounts o = (sourced r).gainAt := by
  unfold gains; back; rintro rfl; funext s; cases s <;> rfl

theorem gains_from_ {o : taxes.PerSource U128} : gains_from rows i = .ok o →
    amounts o = fun s => (((rows.val.drop i.val).map mine).map (·.1.gainAt s)).sum := by
  generalize h : rows.val.drop i.val = l
  induction l generalizing i o with
  | nil => rw [gains_from]; back; have := List.drop_eq_nil_iff.mp h; rintro (⟨h, _⟩ | ⟨_, h⟩); exacts [by omega, USA.nothing h]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := drop_cons h
    rw [gains_from]; back; rintro (⟨_, b, hb, m, hm, j, hj, w, hw, h⟩ | ⟨h, _⟩)
    · obtain rfl : a = b := by simp_all
      rw [USA.add_sources h, ih (hj ▸ hl) hw, gains_ hm]; rfl
    · exact absurd (List.getElem?_eq_some_iff.mp ha).1 h

theorem losses_from_ {o : U128 × U128} : losses_from rows i = .ok o →
    let l := (rows.val.drop i.val).map mine
    o.1.val = (l.map (·.1.foreignLoss)).sum ∧ o.2.val = (l.map (·.1.domesticLoss)).sum := by
  generalize h : rows.val.drop i.val = l
  induction l generalizing i o with
  | nil => rw [losses_from]; back; have := List.drop_eq_nil_iff.mp h; rintro (⟨h, _⟩ | ⟨_, rfl⟩); exacts [by omega, ⟨rfl, rfl⟩]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := drop_cons h
    rw [losses_from]; back; rintro (⟨_, b, hb, j, hj, c, d, hw, e, he, f, hf, rfl⟩ | ⟨h, _⟩)
    · obtain rfl : a = b := by simp_all
      obtain ⟨h1, h2⟩ := ih (hj ▸ hl) hw
      exact ⟨he.trans (by rw [h1]; rfl), hf.trans (by rw [h2]; rfl)⟩
    · exact absurd (List.getElem?_eq_some_iff.mp ha).1 h

theorem restore_ {a : taxes.PerSource U128} (run : restore rows a = .ok o) : o.val.map baskets = StockSales.restore (rows.val.map mine) (amounts a) := by
  have := list_loop rows.val (·.2.2.val) (fun s l y => rows.val.drop s.2.2.val = l →
    y.val.map baskets = s.2.1.val.map baskets ++ StockSales.restore (l.map mine) (amounts s.1)) ?_ run rfl
  · simpa using this
  · rintro ⟨a, out, i⟩ o; unfold restore_loop.body; back
    rintro (⟨h, m, hm, g, hg, all, hall, x, hx, y, hy, z, hz, x1, hx1, x2, hx2, y1, hy1, y2, hy2, z1, hz1, z2, hz2, out', ho, x3, hx3, y3, hy3, z3, hz3,
      j, hj, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨m, hm, hj, fun l v ih hl => ?_⟩
      rw [ih (hj ▸ (drop_cons hl).2), ho, List.map_append, List.append_assoc]; congr 1
      have hall := gains_from_ hall; rw [hl] at hall; have hg := gains_ hg
      simp only [List.map_cons, List.map_nil, List.singleton_append, mine, StockSales.restore, ← hg] at hall ⊢
      have admit : ∀ s, amounts ⟨x, y, z⟩ s = share (amounts a s) (amounts g s) (amounts all s) := by
        intro s; cases s; exacts [CA.share hx, CA.share hy, CA.share hz]
      simp only [← congrFun hall, ← admit]
      refine congrArg₂ _ ?_ (congrArg _ ?_)
      · funext c s; cases c <;> cases s <;> simp [baskets, perCategory, amounts, perSource, *]
      · funext s; cases s; exacts [hx3, hy3, hz3]
    · exact ⟨by simpa using h, by simp [StockSales.restore]⟩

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

theorem capacity_from_ {c : Columns} {y : U128} : capacity_from c b i = .ok y →
    y.val = (((b.val.drop i.val).map baskets).map (StockSales.capacity (cells c))).sum := by
  generalize h : b.val.drop i.val = l
  induction l generalizing i y with
  | nil => rw [capacity_from]; back; have := List.drop_eq_nil_iff.mp h; rintro (⟨h, _⟩ | ⟨_, rfl⟩); exacts [by omega, rfl]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := drop_cons h
    rw [capacity_from]; back; rintro (⟨_, a', ha', m, hm, j, hj, w, hw, h⟩ | ⟨h, _⟩)
    · obtain rfl : a = a' := by simp_all
      rw [h, ih (hj ▸ hl) hw, capacity_ hm]; rfl
    · exact absurd (List.getElem?_eq_some_iff.mp ha).1 h

theorem reduce_across_ {c : Columns} {left r : U128} (run : reduce_across c b left = .ok (o, r)) :
    let law := StockSales.reduceAcross (cells c) (b.val.map baskets) left.val
    o.val.map baskets = law.1 ∧ r.val = law.2 := by
  have := list_loop b.val (·.2.2.val) (fun s l (y : Bases × U128) => b.val.drop s.2.2.val = l →
    let law := StockSales.reduceAcross (cells c) (l.map baskets) s.1.val
    y.1.val.map baskets = s.2.1.val.map baskets ++ law.1 ∧ y.2.val = law.2) ?_ run rfl
  · simpa using this
  · rintro ⟨a, out, i⟩ o; unfold reduce_across_loop.body; back
    rintro (⟨h, t, ht, m, hm, m', a', t', hrow, out', ho, j, hj, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨m, hm, hj, fun l v ih hl => ?_⟩
      have ht := capacity_from_ ht; rw [hl] at ht
      have hrow := reduce_row_ hrow
      obtain ⟨h1, h2⟩ := ih (hj ▸ (drop_cons hl).2)
      rw [h1, h2, ho]; simp only [List.map_cons, StockSales.reduceAcross] at ht ⊢
      simp only [← ht, ← hrow]; simp
    · exact ⟨by simpa using h, by simp [StockSales.reduceAcross]⟩

/-! ## The allocation -/

theorem allocate_ {f : taxes.us.Filing} : allocate f rows = .ok o → o.val.map baskets = StockSales.allocate (filing f) (rows.val.map mine) := by
  unfold allocate; back
  rintro ⟨f, d, hl, c, hc, a, ha, s1, hs1, s2, hs2, ll, hll, s3, hs3, u, hu, fo, hfo, dom, hdom, nt, hnt, w1, w2, w3, w4, hw, adm, hadm, re, hre,
    b1, r1, h1', b2, r2, h2', r3, hr3, b4, r4, h4, rfl⟩
  obtain ⟨h1, h2⟩ := losses_from_ hl; have hga := gains_from_ ha
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at h1 h2 hga
  have gains : ((rows.val.map mine).map (·.1.gains)).sum = s2.val := by
    rw [hs2, hs1]; change _ = amounts a .canada + amounts a .resourced + amounts a .us
    simp only [hga, ← List.sum_map_add]; rfl
  have at_ s : ((rows.val.map mine).map (·.1.gainAt s)).sum = amounts a s := (congrFun hga s).symm
  have hll := USA.loss_limit hll; have hfo := CA.share hfo; have hw := capital_weights_ hw
  have hre := restore_ hre
  obtain ⟨e1, e1'⟩ := reduce_across_ h1'; obtain ⟨e2, e2'⟩ := reduce_across_ h2'; obtain ⟨e3, -⟩ := reduce_across_ h4
  simp only [StockSales.allocate, ← h1, ← h2, ← hc, gains, at_]
  simp only [show amounts a .us = a.us.val from rfl, show amounts a .canada = a.canada.val from rfl, show amounts a .resourced = a.resourced.val from rfl,
    ← hll, ← hs3, ← hu, ← hfo, ← hdom, ← hnt, ← hw, ← hadm]
  rw [e3, hr3, e2, e2', e1, e1', hre]; rfl

/-! ## The returns and their members -/

theorem group_at {gs : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing)} {L : List (List (Fin n) × US.Filing)}
    (hg : gs.val.map group = L.map lawGroup) {i : ℕ} {r} (h : gs.val[i]? = some r) :
    ∃ grp, L[i]? = some grp ∧ Names r.1.val grp.1 ∧ filing r.2 = grp.2 := by
  have := congrArg (·[i]?) hg; simp only [List.getElem?_map, h, Option.map_some] at this
  obtain ⟨grp, h, e⟩ := Option.map_eq_some_iff.mp this.symm
  exact ⟨grp, h, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩

/-- An entry of a list read as another is the other's. -/
theorem read_at {α β γ : Type} {v : List α} {l : List β} {f : α → γ} {h : β → γ} (e : v.map f = l.map h) {j : ℕ} {r : α} (hr : v[j]? = some r) :
    ∃ x, l[j]? = some x ∧ f r = h x := by
  have := congrArg (·[j]?) e; simp only [List.getElem?_map, hr, Option.map_some] at this
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp this.symm; exact ⟨x, hx, e.symm⟩

section Each

variable {year : TaxYear} {g : Given (Fin n) ℕ} {us : TaxTreatment year (Fin n) Wrapper Status US.Rates}
  {ca : TaxTreatment year (Fin n) Wrapper Status Canada.Rates} {paid : Fin n → List (Payment (Fin n) ℕ Item × Option US.Distribution)}
  {gu gc : Fin n → ℤ} {sales : Fin n → List StockSales.Disposition} {cs : Fin n → Carry} {ms : alloc.vec.Vec taxes.returns.treaty_stage.Member}

/-- **What a return reads of each of its members**, and that it reads them all. -/
theorem each_ (hm : List.Forall₂ (Treaty.MemberOf g us ca paid gu gc cs) ms.val (List.finRange n)) (hv : Names v.val l)
    (hr : rows.val.map Sales.row = l.map (Sales.stageRow g us ca paid gu gc sales cs)) {f : taxes.us.Filing} {o : alloc.vec.Vec taxes.us.Totals}
    (run : each ms v rows f = .ok o) : let law := Stage.each g us ca paid gu gc sales cs (l, filing f)
      o.val.map totals = law.map (·.2) ∧ law.map (·.1) = l := by
  revert run; unfold each; back; rintro ⟨b, hb, run⟩
  have hb := allocate_ hb
  have : rows.val.map mine = l.map fun p => (Stage.sourced g us ca paid gu gc sales cs p, Stage.opening g us ca paid gu gc sales cs p) := by
    have := congrArg (List.map fun r => (r.1, r.2.1)) hr; rw [List.map_map, List.map_map] at this; exact this
  rw [this] at hb; unfold Stage.each; dsimp only; rw [← hb]
  have := list_loop l (·.2.val) (fun s l' y => l.drop s.2.val = l' → let law := l'.zip ((b.val.drop s.2.val).map baskets)
    y.val.map totals = s.1.val.map totals ++ law.map (fun x => { (Stage.received g us paid gu cs x.1).totals with
      foreign := x.2, preferredIn := Stage.preferred g us ca paid gu gc sales cs x.1, foreignLoss := (Stage.sourced g us ca paid gu gc sales cs x.1).foreignLoss,
      ownGain := (Stage.sourced g us ca paid gu gc sales cs x.1).canadianGain }) ∧ law.map (·.1) = l') ?_ run rfl
  · simpa [Function.comp_def] using this
  · rintro ⟨out, i⟩ o; unfold each_loop.body member_totals; back
    rintro (⟨h, q, hq, m, hm', r, hr', d, hd, t, ⟨a, ha, z, hz, rfl⟩, out', ho, j, hj, rfl⟩ | ⟨h, rfl⟩)
    · obtain ⟨P, hP, e⟩ := names_at hv hq
      refine ⟨P, hP, hj, fun l' y ih hl => ?_⟩
      have m_ := table_at (p := P) hm (e ▸ hm')
      obtain ⟨Q, hQ, r_⟩ := read_at hr hr'; obtain rfl : P = Q := by simp_all
      have hs : sourced r.sourced = Stage.sourced g us ca paid gu gc sales cs P := congrArg (·.1) r_
      obtain ⟨h1, h2⟩ := ih (hj ▸ (drop_cons hl).2); dsimp only at h1 h2
      have pr : baskets ⟨a, z⟩ = Stage.preferred g us ca paid gu gc sales cs P := by
        funext c s; unfold Stage.preferred; cases c
        · rw [ite_eq_left rfl, ← m_.received, ← USA.qualified m_.valid, ← hs]
          exact (congrFun (USA.add_sources ha) s).trans (congrArg _ (by cases s <;> rfl))
        · exact congrFun (USA.nothing hz) s
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hd
      rw [h1, List.drop_eq_getElem_cons hi, ← hj, ho]
      refine ⟨?_, congrArg (P :: ·) h2⟩
      simp only [List.map_append, List.append_assoc, List.map_cons, List.zip_cons_cons, List.map_nil, List.singleton_append, ← m_.totals, ← hs, ← pr]; rfl
    · have len : v.val.length = l.length := by simpa using congrArg List.length hv
      exact ⟨by simpa [len] using h, by simp⟩

end Each

/-! ## Lists with their people -/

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

local notation "Paid" => paidIn x g
local notation "Cs" => Engine.Input.carried (input x)
local notation "Sold" => Engine.Input.sales (input x)
local notation "Tax" => Stage.canadaPaid g us ca Paid (usGain g us) (caGain g ca) Sold Cs
/-- The tax carried on: the US's part of a member's income is Canada's. -/
def paidOn (paid : StockSales.Basket) (c : US.Category) (s : Source) : ℕ :=
  if s = .us then 0 else paid c s + if s = .canada then paid c .us else 0

theorem year_in_ {r : taxes.returns.sales.MemberSales} {a : U128} {y : taxes.us.Year} : year_in r c s a = .ok y →
    year y = ⟨a.val, paidOn (baskets r.canada_paid) (category c) (source s)⟩ := by
  cases s <;> unfold year_in <;> back
  · rintro rfl; rfl
  · rintro ⟨u, hu, w, hw, t, ht, rfl⟩; simp [year, paidOn, source, ht, USA.basket hu, USA.basket hw]
  · rintro ⟨u, hu, rfl⟩; simp [year, paidOn, source, USA.basket hu]

theorem in_category_ {α : Type} {t : taxes.us.PerCategory α} {r : α} : taxes.us.in_category t c = .ok r → r = perCategory id t (category c) := by
  cases c <;> simp [taxes.us.in_category, perCategory, category, eq_comm]

theorem carried_in_ (hn : Named x) {y : taxes.us.Carried} (hp : p.val = P.val) : carried_in x p c s = .ok y →
    Carry.ten y ∧ carried y = (Cs P).us.foreign (category c) (source s) := by
  unfold carried_in; back; rintro ⟨w, hw, t, ht, h⟩; rw [hp] at hw
  have ok := (hn w (List.mem_of_getElem? hw)).foreign (category c) (source s)
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  have h := USA.at_ h; have ht := in_category_ ht; rw [← ht, ← h] at ok
  refine ⟨ok, ?_⟩; rw [h, ht]; cases c <;> cases s <;> rfl

/-- What the first or second of a return's members paid Canada. -/
theorem year_at (hr : rows.val.map (baskets ·.canada_paid) = k.map Tax) {j : ℕ} {r : taxes.returns.sales.MemberSales} (h : rows.val[j]? = some r)
    (hP : k[j]? = some P) {a : U128} {y : taxes.us.Year} (hy : year_in r c s a = .ok y) :
    year y = ⟨a.val, paidOn (Tax P) (category c) (source s)⟩ := by
  obtain ⟨Q, hQ, e⟩ := read_at hr h; obtain rfl : P = Q := by simp_all
  rw [year_in_ hy, e]

theorem moved_one (hn : Named x) (hv : Names v.val [A]) (hr : rows.val.map (baskets ·.canada_paid) = [A].map Tax) {first : Bool}
    {o : taxes.us.Carried × taxes.us.Moved} {L : StockSales.Basket} (hl : baskets lim = L) : moved_in x rows each v lim first c s = .ok o →
    (carried o.1, moved o.2) = ((Cs A).us.foreign (category c) (source s)).year ⟨L (category c) (source s), paidOn (Tax A) (category c) (source s)⟩ := by
  have one : v.val.length = 1 := by simpa using congrArg List.length hv
  unfold moved_in; back; simp only [UScalar.eq_equiv]
  rintro ⟨a, ha, c1, hc, li, hli, ⟨_, r, hr', y, hy, h⟩ | ⟨h, _⟩⟩
  · obtain ⟨t, hc⟩ := carried_in_ hn (names_cons (i := 0) hv ha).1 hc
    rw [Carry.carried_year t h, hc, year_at hr hr' rfl hy, USA.basket hli, hl]
  · exact absurd one (by simpa using h)

/-- A year of two spouses' carried tax on their joint return (`Returns.carriedOn`). -/
def both (L : StockSales.Basket) (T U : US.Totals) (tax : Fin x.people.length → StockSales.Basket) (A A' : Fin x.people.length)
    (c : US.Category) (s : Source) : (US.Carried × US.Carried) × (US.Moved × US.Moved) :=
  let shares := US.limitShares (L c s) (T.foreign c s) (U.foreign c s)
  US.Carried.couple ((Cs A).us.foreign c s) ((Cs A').us.foreign c s) ⟨shares.1, paidOn (tax A) c s⟩ ⟨shares.2, paidOn (tax A') c s⟩

theorem pair_at {T U : US.Totals} (he : each.val.map totals = [T, U]) {t u : taxes.us.Totals} (ht : each.val[(0#usize).val]? = some t)
    (hu : each.val[(1#usize).val]? = some u) : totals t = T ∧ totals u = U := by
  generalize each.val = w at *; rcases w with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> simp_all

theorem moved_two (hn : Named x) {A' : Fin x.people.length} (hv : Names v.val [A, A']) (hr : rows.val.map (baskets ·.canada_paid) = [A, A'].map Tax)
    {T U : US.Totals} (he : each.val.map totals = [T, U]) {first : Bool} {o : taxes.us.Carried × taxes.us.Moved} {L : StockSales.Basket} (hl : baskets lim = L) :
    moved_in x rows each v lim first c s = .ok o → let r := both L T U Tax A A' (category c) (source s)
      (carried o.1, moved o.2) = if first then (r.1.1, r.2.1) else (r.1.2, r.2.2) := by
  have two : v.val.length = 2 := by simpa using congrArg List.length hv
  unfold moved_in; back; simp only [UScalar.eq_equiv]
  rintro ⟨a, ha, c1, hc1, li, hli, ⟨h, _⟩ | ⟨_, h⟩⟩
  · simp [two] at h
  obtain ⟨ta, ht, fa, hfa, tb, ht', fb, hfb, s1, s2, hs, b, hb, c2, hc2, r1, hr1, y1, hy1, r2, hr2, y2, hy2, la, lb, ma, mb, hcouple, h⟩ := h
  obtain ⟨e, hv⟩ := names_cons (i := 0) hv ha; obtain ⟨e', -⟩ := names_cons (i := 1) hv hb
  obtain ⟨t1, hc1⟩ := carried_in_ hn e hc1; obtain ⟨t2, hc2⟩ := carried_in_ hn e' hc2
  obtain ⟨hT, hU⟩ := pair_at he ht ht'
  have hs : (s1.val, s2.val) = US.limitShares (L (category c) (source s)) (T.foreign (category c) (source s)) (U.foreign (category c) (source s)) := by
    rw [← hT, ← hU, ← hl]; revert hs; unfold taxes.us.limit_shares; back
    rintro ⟨i, hi, j, hj, k, hk, rfl, rfl⟩; have := CA.share hj; simp [US.limitShares, hk, this, hi, USA.basket hli, USA.basket hfa, USA.basket hfb, totals]
  have h2 := Carry.couple t1 t2 hcouple
  rw [hc1, hc2, year_at hr hr1 rfl hy1, year_at hr hr2 rfl hy2] at h2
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

/-- A return of one member or two, by its members' names. -/
theorem one_or_two {α : Type} {E : List (Fin x.people.length × α)} (hE : E.map (·.1) = k) (hv : Names v.val k) (h1 : 1 ≤ v.val.length)
    (h2 : v.val.length ≤ 2) : (∃ A t, E = [(A, t)]) ∨ ∃ A t A' u, E = [(A, t), (A', u)] := by
  have : v.val.length = E.length := by simpa [← hE] using congrArg List.length hv
  rcases E with _ | ⟨⟨A, t⟩, _ | ⟨⟨A', u⟩, _ | _⟩⟩
  exacts [by rw [List.length_nil] at this; omega, .inl ⟨A, t, rfl⟩, .inr ⟨A, t, A', u, rfl⟩, by simp only [List.length_cons] at this; omega]

variable {E : List (Fin x.people.length × US.Totals)} (hE : E.map (·.1) = k) (he : each.val.map totals = E.map (·.2)) (hv : Names v.val k)
  (h1 : 1 ≤ v.val.length) (h2 : v.val.length ≤ 2)
include hE he hv h1 h2

theorem carried_on_ (hn : Named x) (hr : rows.val.map (baskets ·.canada_paid) = k.map Tax)
    {L : StockSales.Basket} (hl : baskets lim = L) {o : alloc.vec.Vec (Usize × MovedAll)} : carried_on x rows each v lim = .ok o →
    Placed o.val readMoved (carriedOn Cs E L (fun m => paidOn (Tax m))) := by
  have len : v.val.length = k.length := by simpa using congrArg List.length hv
  unfold carried_on; back; simp only [UScalar.eq_equiv]
  rcases one_or_two hE hv h1 h2 with ⟨A, t, rfl⟩ | ⟨A, t, A', u, rfl⟩ <;> subst hE
  · rintro ⟨a, ha, m, hm, o1, ho, ⟨h, _⟩ | ⟨_, rfl⟩⟩
    · simp [len] at h
    · obtain ⟨e, -⟩ := names_cons (i := 0) hv ha
      have := moved_all_ (f := fun c s => ((Cs A).us.foreign c s).year ⟨L c s, paidOn (Tax A) c s⟩) (fun c s o h => moved_one hn hv hr hl h) hm
      simp [Placed, ho, e, this, carriedOn]
  · rintro ⟨a, ha, m, hm, o1, ho, ⟨_, b, hb, m', hm', ho'⟩ | ⟨h, _⟩⟩
    · obtain ⟨e, hv'⟩ := names_cons (i := 0) hv ha; obtain ⟨e', -⟩ := names_cons (i := 1) hv' hb
      let r := both L t u Tax A A'
      have h1 := moved_all_ (f := fun c s => ((r c s).1.1, (r c s).2.1)) (fun c s o h => moved_two (first := true) hn hv hr he hl h) hm
      have h2 := moved_all_ (f := fun c s => ((r c s).1.2, (r c s).2.2)) (fun c s o h => moved_two (first := false) hn hv hr he hl h) hm'
      simp only [Placed, ho', ho, List.map_append, List.map_cons, h1, h2, e, e']; rfl
    · simp [len] at h

theorem losses_on_ {l : taxes.us.Losses} {o : alloc.vec.Vec (Usize × taxes.us.Losses)} : losses_on v l each = .ok o →
    Placed o.val losses (lossesOn E (losses l)) := by
  have len : v.val.length = k.length := by simpa using congrArg List.length hv
  unfold losses_on; back; simp only [UScalar.eq_equiv]
  rcases one_or_two hE hv h1 h2 with ⟨A, t, rfl⟩ | ⟨A, t, A', u, rfl⟩ <;> subst hE
  · rintro (⟨_, a, ha, ho⟩ | ⟨h, _⟩)
    · simp [Placed, ho, (names_cons (i := 0) hv ha).1, lossesOn]
    · simp [len] at h
  · rintro (⟨h, _⟩ | ⟨_, t', ht, u', hu, la, lb, hs, a, ha, o1, ho1, b, hb, ho⟩)
    · simp [len] at h
    · obtain ⟨e, hv'⟩ := names_cons (i := 0) hv ha; obtain ⟨e', -⟩ := names_cons (i := 1) hv' hb
      have := USA.split hs
      obtain ⟨hT, hU⟩ := pair_at he ht hu
      rw [show capital _ = _ from congrArg (·.capital) hT, show capital _ = _ from congrArg (·.capital) hU] at this
      simp [Placed, ho, ho1, e, e', lossesOn, ← this]

omit hE he hv h1 h2

/-! ## One return -/

theorem paid_in_ (hr : rows.val.map (baskets ·.canada_paid) = k.map Tax) {ms : alloc.vec.Vec (Usize × MovedAll)}
    {M : List (Fin x.people.length × (US.Category → Source → US.Carried × US.Moved))} (hm : Placed ms.val readMoved M) {y : U128} :
    paid_in rows ms c s = .ok y → y.val = total k (Tax · (category c) (source s)) + total M fun m => (m.2 (category c) (source s)).2.absorbed := by
  unfold paid_in; back; rintro ⟨t, h1, h2⟩
  have h1 : t.val = _ := sum_loop rows.val (·.2.val) (·.1.val) (·.val) (fun r => baskets r.canada_paid (category c) (source s)) (by
    rintro ⟨t, i⟩ o; unfold paid_in_loop0.body; back
    rintro (⟨h, r, hr', w, hw, t', ht, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨r, hr', hi, by rw [ht, USA.basket hw]⟩
    · exact ⟨by simpa using h, rfl⟩) h1
  have h2 : y.val = _ := sum_loop ms.val (·.2.val) (·.1.val) (·.val) (fun m => (readMoved m.2 (category c) (source s)).2.absorbed) (by
    rintro ⟨t, i⟩ o; unfold paid_in_loop1.body; back
    rintro (⟨h, q, m, hq, p, hp, d, e, hd, t', ht, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · have hp := in_category_ hp; have hd := USA.at_ hd
      refine ⟨q, m, hq, hi, ?_⟩; rw [ht]
      rw [show e = _ from congrArg Prod.snd hd, hp]; cases c <;> cases s <;> rfl
    · exact ⟨by simpa using h, rfl⟩) h2
  have := congrArg (List.map fun m => (m.2 (category c) (source s)).2.absorbed) hm
  have hr := congrArg (List.map fun b => b (category c) (source s)) hr
  simp only [List.map_map, Function.comp_def] at this hr
  rw [h2, h1]; simp [total, this, hr]

theorem paid_ (hr : rows.val.map (baskets ·.canada_paid) = k.map Tax) {ms : alloc.vec.Vec (Usize × MovedAll)}
    {M : List (Fin x.people.length × (US.Category → Source → US.Carried × US.Moved))} (hm : Placed ms.val readMoved M) {a b : taxes.PerSource U128}
    (ha : paid_sources rows ms .Passive = .ok a) (hb : paid_sources rows ms .General = .ok b) :
    baskets ⟨a, b⟩ = fun c s => total k (Tax · c s) + total M fun m => (m.2 c s).2.absorbed := by
  revert ha hb; unfold paid_sources; back; rintro ⟨a, ha, b, hb, d, hd, rfl⟩ ⟨a', ha', b', hb', d', hd', rfl⟩
  funext c s; cases c <;> cases s
  exacts [paid_in_ hr hm ha, paid_in_ hr hm hb, paid_in_ hr hm hd, paid_in_ hr hm ha', paid_in_ hr hm hb', paid_in_ hr hm hd']

theorem treaty_credit_ {T : Fin x.people.length → Kind → ℕ} (hr : rows.val.map (fun r => fromUS.map (Treaty.onKind r.treaty)) = k.map fun p => fromUS.map (T p))
    {y : U128} (run : treaty_credit rows = .ok y) : y.val = total k fun p => total fromUS (T p) := by
  have h : y.val = _ := sum_loop rows.val (·.2.val) (·.1.val) (·.val) (fun r => total fromUS (Treaty.onKind r.treaty)) (by
    rintro ⟨t, i⟩ o; unfold treaty_credit_loop.body; back
    rintro (⟨h, r, hr', w, hw, t', ht, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨r, hr', hi, by rw [ht, Treaty.from_us_total hw]⟩
    · exact ⟨by simpa using h, rfl⟩) run
  have := congrArg (List.map List.sum) hr
  simp only [List.map_map, Function.comp_def] at this
  rw [h]; simp [total, this]

theorem names_ {o : alloc.vec.Vec Usize} (run : names v = .ok o) : o.val = v.val := by
  rw [push_loop v.val (·.2.val) (·.1.val) (·.val) id ?_ run]
  · simp
  · rintro ⟨_, _⟩ o; runs names_loop.body

theorem basket_limits_ {f : US.Filing} {t : US.Totals} {a : U128} {l : taxes.us.Limit} {o : taxes.PerSource U128} (ha : a.val = US.regularTax us.rates f t)
    (hw : l.whole.val = US.limitWhole us.rates f t t.preferredIn) (hi : baskets l.income = US.limitIncome us.rates f t t.preferredIn) :
    basket_limits a l c = .ok o → amounts o = US.basketLimit us.rates f t (category c) := by
  unfold basket_limits; back; rintro ⟨u, hu, w, hw', u', hu', w', hw'', rfl⟩
  have hw' := CA.share hw'; have hw'' := CA.share hw''
  funext s; cases s <;> simp [amounts, perSource, US.basketLimit, hw', hw'', ha, hw, USA.basket hu, USA.basket hu', hi, source]

variable (hn : Named x) (hf : USA.FiguresOf us.rates x.us_figures)
  (hr : Table rows.val Sales.row (Sales.stageRow g us ca (paidIn x g) (usGain g us) (caGain g ca) (Engine.Input.sales (input x)) (Engine.Input.carried (input x))))
  (hm : List.Forall₂ (Treaty.MemberOf g us ca (paidIn x g) (usGain g us) (caGain g ca) (Engine.Input.carried (input x))) ms.val (List.finRange x.people.length))
include hn hf hr hm

/-- **One US return.** -/
theorem us_return_ {m : alloc.vec.Vec Usize × taxes.us.Filing} {grp : List (Fin x.people.length) × US.Filing}
    (hv : Names m.1.val grp.1) (how : filing m.2 = grp.2) {o : taxes.returns.UsReturn} : us_return x ms rows m = .ok o →
    usReturn x.people.length o = Stage.usReturn g us ca Paid (usGain g us) (caGain g ca) Sold Cs grp ∧ ∀ m ∈ o.carried.val, m.1.val < x.people.length := by
  obtain ⟨v, f⟩ := m; obtain ⟨k, f'⟩ := grp; unfold us_return; back
  dsimp only at hv how; subst how
  rintro ⟨_, h1, _, h2, mine, hpick, each, heach, t, ht, reg, hreg, l, hl, lp, hlp, lg, hlg, moved, hmoved, pp, hpp, pg, hpg, ns, hy, tc, htc, ow, how', a, ha, lo, hlo,
    ls, hls, rfl⟩
  have hr := pick_ (table_iff.mp hr).2 hv hpick
  obtain ⟨he, hE⟩ := each_ hm hv hr heach
  have hl := USA.limit hf hl; have hreg := USA.regular_tax hf hreg; have how' := USA.owed hf how'; have ha := USA.agi ha; have hlo := USA.losses_out hf hlo
  have ht := (USA.total ht).trans (congrArg (List.foldr US.Totals.add US.Totals.zero) he)
  rw [ht] at hl hreg how' ha hlo
  have lim : baskets ⟨lp, lg⟩ = US.basketLimit us.rates (filing f) (((Stage.each g us ca Paid (usGain g us) (caGain g ca) Sold Cs (k, filing f)).map (·.2)).foldr US.Totals.add US.Totals.zero) := by
    funext c; cases c
    exacts [basket_limits_ (c := .Passive) hreg hl.1 hl.2 hlp, basket_limits_ (c := .General) hreg hl.1 hl.2 hlg]
  have col {β : Type} (h : _ → β) := congrArg (List.map h) hr
  simp only [List.map_map, Function.comp_def] at col
  have hc := col (·.2.2.2); have h1 : 1 ≤ v.val.length := by simpa using h1
  have h2 : v.val.length ≤ 2 := by simpa using h2
  have hmoved := carried_on_ hE he hv h1 h2 hn hc lim hmoved
  have paid := paid_ hc hmoved hpp hpg
  have htc := treaty_credit_ (col (·.2.2.1)) htc
  have hls := losses_on_ hE he hv h1 h2 hls
  rw [paid, htc] at how'; rw [hlo] at hls
  exact ⟨(USReturn.mk.injEq ..).mpr ⟨names_read ((congrArg _ (names_ hy)).trans hv), rfl, how', ha, placed_read hmoved, placed_read hls⟩, placed_among hmoved⟩

/-- **The US's returns**, whose carried tax is of people among them. -/
theorem us_returns_ (hg : gs.val.map group = (Stage.groups g us).map lawGroup) {o : alloc.vec.Vec taxes.returns.UsReturn} (run : us_returns x ms rows gs = .ok o) :
    List.Forall₂ (fun r grp => usReturn x.people.length r = Stage.usReturn g us ca Paid (usGain g us) (caGain g ca) Sold Cs grp ∧
      ∀ m ∈ r.carried.val, m.1.val < x.people.length) o.val (Stage.groups g us) := by
  refine table_loop (Stage.groups g us) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  rintro ⟨out, i⟩ o; unfold us_returns_loop.body; back
  rintro (⟨h, v, w, hv, r, h', out', ho, i', hi, rfl⟩ | ⟨h, rfl⟩)
  · obtain ⟨⟨m, f⟩, hgrp, h1, h2⟩ := group_at hg hv
    exact ⟨m, f, r, hgrp, hi, ho, us_return_ hn hf hr hm h1 h2 h'⟩
  · exact ⟨by simpa [show gs.val.length = _ by simpa using congrArg List.length hg] using h, rfl⟩

end Return

end Merrillfront.Law.RustTaxes.Returned.USReturns
