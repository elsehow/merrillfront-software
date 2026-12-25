module

public import Merrillfront.Law.Engine.Returned.Carry
public import Merrillfront.Law.Engine.Returned.People

/-!
# Whatever the Rust's US return is, it is the law's

One lemma for each function of `us_year.rs`: `home_tax_` for the tax before
any credit, `assess_` for the return, and `carries_` for what someone carries
out of the year.
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned.USYear

open taxes.us_year People

attribute [local grind =] UScalar.ofNatCore_val_eq Usize.ofNatCore_val_eq

abbrev Bases := alloc.vec.Vec (taxes.us.PerCategory (taxes.PerSource U128))

/-- `r` is `M`'s year, with qualified dividends among its dividends and ten years of each carried tax. -/
structure MemberOf (r : taxes.us_year.Member) (M : US.Member) : Prop where
  valid : receivedValid r.received
  ten : ∀ c s, Carry.ten (perSource id (perCategory id r.foreign c) s)
  eq : usMember r = M

/-! ## Before any credit -/

theorem in_us_ {m : taxes.us.Received} {f : taxes.PerKind U128} : in_us m = .ok f → USA.kinds f = fun k => if k = .gains then 0 else (received m).inUS k := by
  unfold in_us; back; rintro ⟨a, ha, b, hb, rfl⟩
  have ha := USA.count (fun d => if d.source = .us then d.taxable else 0) (by each) ha
  have : US.sumOf ((received m).distributions.filter (·.source = .us)) US.Distribution.taxable = a.val := by
    rw [ha]; show US.sumOf (List.filter _ (m.distributions.val.map distribution)) _ = _
    generalize m.distributions.val.map distribution = l
    induction l with
    | nil => rfl
    | cons d l ih => by_cases h : d.source = .us <;> simp_all [US.sumOf]
  funext k; cases k <;> simp [US.Received.inUS, this, perKind, hb] <;> rfl

theorem home_tax_ {y : taxes.us.Figures} {Y : US.Rates} (hf : USA.FiguresOf Y y) {f : taxes.us.Filing} {each : alloc.vec.Vec taxes.us.Totals}
    {ms : List US.Received} (he : each.val.map totals = ms.map US.Received.totals) {m : taxes.us.Received} {o : taxes.PerKind U128} :
    home_tax y f each m = .ok o → USA.kinds o = US.homeTax Y (filing f) ms (received m) := by
  unfold home_tax; back; rintro ⟨t, ht, a, ha, b, hb, c, hc, r, hr, i, hi, h⟩
  have ht : totals t = US.totals ms := by rw [USA.total ht, US.totals]; exact congrArg (List.foldr US.Totals.add US.Totals.zero) he
  have hb : b.val = (totals t).capital.absorbed := USA.absorbed hb
  rw [USA.by_kind h, in_us_ hi, USA.regular_tax hf hr, hc, USA.gross ha, hb, ht]
  funext k; unfold US.homeTax; dsimp only; split <;> simp [_root_.Merrillfront.share]

/-! ## Where a person's gains and losses arise -/

theorem gains_arise_ {ab : Bool} {a b : U128} {o : taxes.Source} : gains_arise ab a b = .ok o →
    source o = if US.saleAtHome true ab a.val b.val then (if ab then .resourced else .us) else .canada := by
  unfold gains_arise taxes.us.sale_at_home; back; cases ab <;> grind [US.saleAtHome, source]

theorem foreign_sources_ {i : taxes.Income} {c : taxes.us.Category} {o : taxes.PerSource U128} : foreign_sources i c = .ok o →
    amounts o = US.foreignIn (income i) (category c) := by
  unfold foreign_sources; back; rintro ⟨a, ha, b, hb, d, hd, rfl⟩
  funext s; cases s; exacts [USA.foreign_in ha, USA.foreign_in hb, USA.foreign_in hd]

/-- A member's row, and the law's. -/
def placedRow (o : Placed) := (sourced o.sourced, baskets o.opening, baskets o.taxed)
def lawRow (M : US.Member) (paid : US.Foreign) := (M.sourced paid, M.opening paid, M.taxed paid)

theorem placed_ {r : Member} {M : US.Member} (hm : MemberOf r M) {i : taxes.Income} {o : Placed} : placed r.received i = .ok o →
    placedRow o = lawRow M (usForeign i) := by
  obtain ⟨hv, -, rfl⟩ := hm
  unfold placed; back; rintro ⟨g, hg, z, hz, s, hs, t, ht, op, hop, tx, htx, rfl⟩
  have hz : source z = (usMember r).gainsArise (usForeign i) := by
    rw [gains_arise_ hz, hg]; rfl
  have hg : g.val = (usMember r).gains := hg
  have hs : sourced s = (usMember r).sourced (usForeign i) := by
    revert hs; unfold taxes.us_year.sourced; back
    rintro ⟨a, ha, b, hb, c, hc, p, hp, q, hq, e, he, h⟩
    have hp := USA.all_at hp; have hq := USA.all_at hq
    have tl : c.val = (received r.received).loss + (received r.received).shortLoss + (received r.received).carried.short + (received r.received).carried.long := by
      rw [hc, hb, ha]; rfl
    simp only [US.Member.sourced, ← hz, ← hg]
    show _ = StockSales.Sourced.mk _ _ (if r.received.abroad then _ else _) (if r.received.abroad then _ else _)
    have he : e.val = if r.received.abroad then c.val else 0 := by rcases he with ⟨h, he⟩ | ⟨h, he⟩ <;> simp [h, ← he]
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> refine (StockSales.Sourced.mk.injEq ..).mpr ⟨hp, hq, he.trans ?_, ?_⟩ <;> simp only [h, tl] <;> rfl
  have hf : baskets t.foreign = (received r.received).totals.foreign := congrArg (·.foreign) (USA.member_totals hv ht)
  refine Prod.ext hs (Prod.ext ?_ ?_)
  · revert hop; unfold opening; back; rintro ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩
    show baskets _ = (usMember r).opening (usForeign i)
    have e : ∀ s', ((usMember r).sourced (usForeign i)).gain s' = amounts s.gain s' := fun s' => by rw [← hs]; rfl
    funext c' s'
    simp only [US.Member.opening, e, show (usMember r).received = received r.received from rfl, ← hf, ← hg]
    cases c' <;> cases s' <;> simp [baskets, perCategory, amounts, perSource, *]
  · revert htx; unfold taxes.us_year.taxed; back; rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    have ha := USA.all_at ha; have hb := foreign_sources_ hb; have hc := foreign_sources_ hc
    show baskets _ = (usMember r).taxed (usForeign i)
    funext c' s'
    rw [show baskets ⟨b, c⟩ c' s' = US.foreignIn (income { i with gains := a }) c' s' by cases c'; exacts [congrFun hb s', congrFun hc s']]
    unfold US.Member.taxed US.foreignIn; rw [← hz]
    have ha := congrFun ha s'
    cases c' <;> cases s' <;> simp [Income.sum, Kind.all, Source.all, US.category, US.sumOf, income, usForeign, amounts, perSource] at ha ⊢ <;> simp [ha]

variable {n : ℕ} {rows : alloc.vec.Vec Placed} {v : alloc.vec.Vec Usize} {i q : Usize} {l : List (Fin n)} {b o : Bases}

/-! ## A return's sales -/

theorem capital_weights_ {a b c d : U128} {w} : capital_weights a b c d = .ok w →
    (w.1.val, w.2.1.val, w.2.2.1.val, w.2.2.2.val) = StockSales.capitalWeights a.val b.val c.val d.val := by
  unfold capital_weights stock_reduction; back
  rintro ⟨s, hs, o, ho, p, hp, t, ht, k, ⟨e, he, hk⟩, a', ha, f, hf, d', hd, c', hc, x, hx, rfl⟩
  have hf := CA.share hf
  simp only [StockSales.capitalWeights, StockSales.split, StockSales.reduction, Prod.mk.injEq]
  have h1 : o.val = a.val - c.val := by omega
  have h2 : k.val = min (a.val + b.val - c.val) d.val := by omega
  rw [← h1, ← h2, ← hp, show p.val - k.val = a'.val by omega, ← hf]; omega

/-- A member's sales and credit basis, as the law's allocation reads them. -/
def mine (r : Placed) : StockSales.Sourced × StockSales.Basket := (sourced r.sourced, baskets r.opening)

theorem gains_from_ {o : taxes.PerSource U128} : gains_from rows i = .ok o →
    amounts o = fun s => (((rows.val.drop i.val).map mine).map (·.1.gain s)).sum := by
  generalize h : rows.val.drop i.val = l
  induction l generalizing i o with
  | nil => rw [gains_from]; back; have := List.drop_eq_nil_iff.mp h; rintro (⟨h, _⟩ | ⟨_, h⟩); exacts [by omega, USA.nothing h]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := drop_cons h
    rw [gains_from]; back; rintro (⟨_, b, hb, j, hj, w, hw, h⟩ | ⟨h, _⟩)
    · obtain rfl : a = b := by simp_all
      rw [USA.add_sources h, ih (hj ▸ hl) hw]; rfl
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
    rintro (⟨h, m, hm, all, hall, x, hx, y, hy, z, hz, x1, hx1, x2, hx2, y1, hy1, y2, hy2, z1, hz1, z2, hz2, out', ho, x3, hx3, y3, hy3, z3, hz3,
      j, hj, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨m, hm, hj, fun l v ih hl => ?_⟩
      rw [ih (hj ▸ (drop_cons hl).2), ho, List.map_append, List.append_assoc]; congr 1
      have hall := gains_from_ hall; rw [hl] at hall
      simp only [List.map_cons, List.map_nil, List.singleton_append, mine, StockSales.restore, show (sourced m.sourced).gain = amounts m.sourced.gain from rfl] at hall ⊢
      have admit : ∀ s, amounts ⟨x, y, z⟩ s = share (amounts a s) (amounts m.sourced.gain s) (amounts all s) := by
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
  have at_ s : ((rows.val.map mine).map (·.1.gain s)).sum = amounts a s := (congrFun hga s).symm
  have hll := USA.loss_limit hll; have hfo := CA.share hfo; have hw := capital_weights_ hw
  have hre := restore_ hre
  obtain ⟨e1, e1'⟩ := reduce_across_ h1'; obtain ⟨e2, e2'⟩ := reduce_across_ h2'; obtain ⟨e3, -⟩ := reduce_across_ h4
  simp only [StockSales.allocate, ← h1, ← h2, ← hc, at_]
  simp only [show amounts a .us = a.us.val from rfl, show amounts a .canada = a.canada.val from rfl, show amounts a .resourced = a.resourced.val from rfl,
    ← hll, ← hs1, ← hs2, ← hs3, ← hu, ← hfo, ← hdom, ← hnt, ← hw, ← hadm]
  rw [e3, hr3, e2, e2', e1, e1', hre]; rfl

/-! ## A return's members -/

section Return

variable {O : Fin n → US.Member} {F : Fin n → US.Foreign} {T : Fin n → ℕ} {of : alloc.vec.Vec Member} {paid : alloc.vec.Vec taxes.Income}
  {treaty : alloc.vec.Vec U128}
  (hO : List.Forall₂ (fun r p => MemberOf r (O p)) of.val (List.finRange n)) (hF : Table paid.val usForeign F) (hT : Table treaty.val (·.val) T)

section
include hO

include hF in
theorem all_placed_ (hv : Names v.val l) : all_placed of v paid = .ok rows → rows.val.map placedRow = l.map fun p => lawRow (O p) (F p) := by
  intro run
  rw [push_loop l (·.2.val) (·.1.val.map placedRow) (·.val.map placedRow) (fun p => lawRow (O p) (F p)) ?_ run]
  · simp
  · rintro ⟨out, i⟩ o; unfold all_placed_loop.body; back
    rintro (⟨h, q, hq, r, hr, f, hf, m, hm, out', ho, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · obtain ⟨P, hP, e⟩ := names_at hv hq
      refine ⟨P, hP, hi, ?_⟩
      rw [ho, List.map_append, List.map_singleton, placed_ (table_at (p := P) hO (e ▸ hr)) hm, show usForeign f = F P from table_at hF (e ▸ hf)]
    · exact ⟨by simpa [show v.val.length = _ by simpa using congrArg List.length hv] using h, rfl⟩

omit hO in
/-- What a return reads of a member. -/
theorem totals_ {r : Member} {M : US.Member} {f : US.Foreign} (hm : MemberOf r M) {z : Sourced} (hz : RustTaxes.sourced z = M.sourced f)
    {b : taxes.us.PerCategory (taxes.PerSource U128)} {o : taxes.us.Totals} : taxes.us_year.totals r.received z b = .ok o → RustTaxes.totals o = M.totals f (baskets b) := by
  obtain ⟨hv, -, rfl⟩ := hm
  unfold taxes.us_year.totals; back; rintro ⟨a, ha, c, hc, t, ht, rfl⟩
  have ht := USA.member_totals hv ht; have ha := USA.add_sources ha; have hc := USA.nothing hc
  have pr : baskets ⟨a, c⟩ = fun c s => if c = .passive then (received r.received).qualified s + (RustTaxes.sourced z).long s else 0 := by
    funext c' s'; cases c'
    · exact (congrFun ha s').trans (by rw [USA.qualified hv]; rfl)
    · exact congrFun hc s'
  unfold US.Member.totals; rw [← hz]; dsimp only
  rw [show (usMember r).received = received r.received from rfl, ← ht, ← pr]; rfl

/-- **What a return reads of each of its members**, and that it reads them all. -/
theorem each_ (hv : Names v.val l) (hr : rows.val.map placedRow = l.map fun p => lawRow (O p) (F p)) {f : taxes.us.Filing} {o : alloc.vec.Vec taxes.us.Totals}
    (run : each of v rows f = .ok o) : let law := US.Assessed.each (filing f) l O F
      o.val.map RustTaxes.totals = law.map (·.2) ∧ law.map (·.1) = l := by
  revert run; unfold each; back; rintro ⟨b, hb, run⟩
  have hb := allocate_ hb
  have : rows.val.map mine = l.map fun p => ((O p).sourced (F p), (O p).opening (F p)) := by
    have := congrArg (List.map fun r => (r.1, r.2.1)) hr; rw [List.map_map, List.map_map] at this; exact this
  rw [this] at hb; unfold US.Assessed.each; dsimp only; rw [← hb]
  have := list_loop l (·.2.val) (fun s l' y => l.drop s.2.val = l' → let law := l'.zip ((b.val.drop s.2.val).map baskets)
    y.val.map RustTaxes.totals = s.1.val.map RustTaxes.totals ++ law.map (fun x => (O x.1).totals (F x.1) x.2) ∧ law.map (·.1) = l') ?_ run rfl
  · simpa [Function.comp_def] using this
  · rintro ⟨out, i⟩ o; unfold each_loop.body; back
    rintro (⟨h, q, hq, m, hm', r, hr', d, hd, t, ht, out', ho, j, hj, rfl⟩ | ⟨h, rfl⟩)
    · obtain ⟨P, hP, e⟩ := names_at hv hq
      refine ⟨P, hP, hj, fun l' y ih hl => ?_⟩
      obtain ⟨Q, hQ, r_⟩ := read_at hr hr'; obtain rfl : P = Q := by simp_all
      have ht := totals_ (table_at (p := P) hO (e ▸ hm')) (congrArg (·.1) r_) ht
      obtain ⟨h1, h2⟩ := ih (hj ▸ (drop_cons hl).2); dsimp only at h1 h2
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hd
      rw [h1, List.drop_eq_getElem_cons hi, ← hj, ho]
      exact ⟨by simp [ht], congrArg (P :: ·) h2⟩
    · have len : v.val.length = l.length := by simpa using congrArg List.length hv
      exact ⟨by simpa [len] using h, by simp⟩

end

/-! ## Carried foreign tax -/

variable {each : alloc.vec.Vec taxes.us.Totals} {lim : taxes.us.PerCategory (taxes.PerSource U128)} {p : Usize} {A P : Fin n}
  {c : taxes.us.Category} {s : taxes.Source} {k : List (Fin n)}

local notation "Tax" => fun p => US.Member.taxed (O p) (F p)

/-- The tax carried on: the US's part of a member's income is Canada's. -/
def paidOn (paid : StockSales.Basket) (c : US.Category) (s : Source) : ℕ :=
  if s = .us then 0 else paid c s + if s = .canada then paid c .us else 0

theorem year_in_ {r : Placed} {a : U128} {y : taxes.us.Year} : year_in r c s a = .ok y →
    year y = ⟨a.val, paidOn (baskets r.taxed) (category c) (source s)⟩ := by
  cases s <;> unfold year_in <;> back
  · rintro rfl; rfl
  · rintro ⟨u, hu, w, hw, t, ht, rfl⟩; simp [year, paidOn, source, ht, USA.basket hu, USA.basket hw]
  · rintro ⟨u, hu, rfl⟩; simp [year, paidOn, source, USA.basket hu]

theorem carried_in_ (hO : List.Forall₂ (fun r p => MemberOf r (O p)) of.val (List.finRange n)) {y : taxes.us.Carried} (hp : p.val = P.val) :
    carried_in of p c s = .ok y → Carry.ten y ∧ carried y = (O P).foreign (category c) (source s) := by
  unfold carried_in; back; rintro ⟨w, hw, t, ht, h⟩; rw [hp] at hw
  obtain ⟨-, ok, e⟩ := table_at (p := P) hO hw
  have ok := ok (category c) (source s)
  have h := USA.at_ h; have ht := USA.in_category ht; rw [← ht, ← h] at ok
  refine ⟨ok, ?_⟩; rw [← e, h, ht]; cases c <;> cases s <;> rfl

/-- What the first or second of a return's members paid Canada. -/
theorem year_at (hr : rows.val.map (baskets ·.taxed) = k.map Tax) {j : ℕ} {r : Placed} (h : rows.val[j]? = some r)
    (hP : k[j]? = some P) {a : U128} {y : taxes.us.Year} (hy : year_in r c s a = .ok y) :
    year y = ⟨a.val, paidOn (Tax P) (category c) (source s)⟩ := by
  obtain ⟨Q, hQ, e⟩ := read_at hr h; obtain rfl : P = Q := by simp_all
  rw [year_in_ hy, e]

theorem moved_one (hO : List.Forall₂ (fun r p => MemberOf r (O p)) of.val (List.finRange n)) (hv : Names v.val [A]) (hr : rows.val.map (baskets ·.taxed) = [A].map Tax) {first : Bool}
    {o : taxes.us.Carried × taxes.us.Moved} {L : StockSales.Basket} (hl : baskets lim = L) : moved_in of rows each v lim first c s = .ok o →
    (carried o.1, moved o.2) = ((O A).foreign (category c) (source s)).year ⟨L (category c) (source s), paidOn (Tax A) (category c) (source s)⟩ := by
  have one : v.val.length = 1 := by simpa using congrArg List.length hv
  unfold moved_in; back; simp only [UScalar.eq_equiv]
  rintro ⟨a, ha, c1, hc, li, hli, ⟨_, r, hr', y, hy, h⟩ | ⟨h, _⟩⟩
  · obtain ⟨t, hc⟩ := carried_in_ hO (names_cons (i := 0) hv ha).1 hc
    rw [Carry.carried_year t h, hc, year_at hr hr' rfl hy, USA.basket hli, hl]
  · exact absurd one (by simpa using h)

/-- A year of two spouses' carried tax on their joint return (`US.Assessed.carriedOn`). -/
def both (L : StockSales.Basket) (T U : US.Totals) (tax : Fin n → StockSales.Basket) (A A' : Fin n)
    (c : US.Category) (s : Source) : (US.Carried × US.Carried) × (US.Moved × US.Moved) :=
  let shares := US.limitShares (L c s) (T.foreign c s) (U.foreign c s)
  US.Carried.couple ((O A).foreign c s) ((O A').foreign c s) ⟨shares.1, paidOn (tax A) c s⟩ ⟨shares.2, paidOn (tax A') c s⟩

theorem pair_at {T U : US.Totals} (he : each.val.map totals = [T, U]) {t u : taxes.us.Totals} (ht : each.val[(0#usize).val]? = some t)
    (hu : each.val[(1#usize).val]? = some u) : totals t = T ∧ totals u = U := by
  generalize each.val = w at *; rcases w with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> simp_all

theorem moved_two (hO : List.Forall₂ (fun r p => MemberOf r (O p)) of.val (List.finRange n)) {A' : Fin n} (hv : Names v.val [A, A']) (hr : rows.val.map (baskets ·.taxed) = [A, A'].map Tax)
    {T U : US.Totals} (he : each.val.map totals = [T, U]) {first : Bool} {o : taxes.us.Carried × taxes.us.Moved} {L : StockSales.Basket} (hl : baskets lim = L) :
    moved_in of rows each v lim first c s = .ok o → let r := both (O := O) L T U Tax A A' (category c) (source s)
      (carried o.1, moved o.2) = if first then (r.1.1, r.2.1) else (r.1.2, r.2.2) := by
  have two : v.val.length = 2 := by simpa using congrArg List.length hv
  unfold moved_in; back; simp only [UScalar.eq_equiv]
  rintro ⟨a, ha, c1, hc1, li, hli, ⟨h, _⟩ | ⟨_, h⟩⟩
  · simp [two] at h
  obtain ⟨ta, ht, fa, hfa, tb, ht', fb, hfb, s1, s2, hs, b, hb, c2, hc2, r1, hr1, y1, hy1, r2, hr2, y2, hy2, la, lb, ma, mb, hcouple, h⟩ := h
  obtain ⟨e, hv⟩ := names_cons (i := 0) hv ha; obtain ⟨e', -⟩ := names_cons (i := 1) hv hb
  obtain ⟨t1, hc1⟩ := carried_in_ hO e hc1; obtain ⟨t2, hc2⟩ := carried_in_ hO e' hc2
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
    (h : ∀ c s o, moved_in of rows each v lim first c s = .ok o → (carried o.1, moved o.2) = f (category c) (source s)) :
    moved_all of rows each v lim first = .ok m → readMoved m = f := by
  unfold moved_all; back
  rintro ⟨_, _, h1, _, _, h2, _, _, h3, _, _, h4, _, _, h5, _, _, h6, rfl⟩
  funext c s; cases c <;> cases s
  exacts [h _ _ _ h1, h _ _ _ h2, h _ _ _ h3, h _ _ _ h4, h _ _ _ h5, h _ _ _ h6]

/-- A return of one member or two, by its members' names. -/
theorem one_or_two {α : Type} {E : List (Fin n × α)} (hE : E.map (·.1) = k) (hv : Names v.val k) (h1 : 1 ≤ v.val.length)
    (h2 : v.val.length ≤ 2) : (∃ A t, E = [(A, t)]) ∨ ∃ A t A' u, E = [(A, t), (A', u)] := by
  have : v.val.length = E.length := by simpa [← hE] using congrArg List.length hv
  rcases E with _ | ⟨⟨A, t⟩, _ | ⟨⟨A', u⟩, _ | _⟩⟩
  exacts [by rw [List.length_nil] at this; omega, .inl ⟨A, t, rfl⟩, .inr ⟨A, t, A', u, rfl⟩, by simp only [List.length_cons] at this; omega]

variable {E : List (Fin n × US.Totals)} (hE : E.map (·.1) = k) (he : each.val.map totals = E.map (·.2)) (hv : Names v.val k)
  (h1 : 1 ≤ v.val.length) (h2 : v.val.length ≤ 2)
include hE he hv h1 h2

theorem carried_on_ (hO : List.Forall₂ (fun r p => MemberOf r (O p)) of.val (List.finRange n)) (hr : rows.val.map (baskets ·.taxed) = k.map Tax)
    {L : StockSales.Basket} (hl : baskets lim = L) {o : alloc.vec.Vec (Usize × MovedAll)} : carried_on of rows each v lim = .ok o →
    ByName o.val readMoved (US.Assessed.carriedOn (fun p => (O p).foreign) E L (fun m => paidOn (Tax m))) := by
  have len : v.val.length = k.length := by simpa using congrArg List.length hv
  unfold carried_on; back; simp only [UScalar.eq_equiv]
  rcases one_or_two hE hv h1 h2 with ⟨A, t, rfl⟩ | ⟨A, t, A', u, rfl⟩ <;> subst hE
  · rintro ⟨a, ha, m, hm, o1, ho, ⟨h, _⟩ | ⟨_, rfl⟩⟩
    · simp [len] at h
    · obtain ⟨e, -⟩ := names_cons (i := 0) hv ha
      have := moved_all_ (f := fun c s => ((O A).foreign c s).year ⟨L c s, paidOn (Tax A) c s⟩) (fun c s o h => moved_one hO hv hr hl h) hm
      simp [ByName, ho, e, this, US.Assessed.carriedOn]
  · rintro ⟨a, ha, m, hm, o1, ho, ⟨_, b, hb, m', hm', ho'⟩ | ⟨h, _⟩⟩
    · obtain ⟨e, hv'⟩ := names_cons (i := 0) hv ha; obtain ⟨e', -⟩ := names_cons (i := 1) hv' hb
      let r := both (O := O) L t u Tax A A'
      have h1 := moved_all_ (f := fun c s => ((r c s).1.1, (r c s).2.1)) (fun c s o h => moved_two (first := true) hO hv hr he hl h) hm
      have h2 := moved_all_ (f := fun c s => ((r c s).1.2, (r c s).2.2)) (fun c s o h => moved_two (first := false) hO hv hr he hl h) hm'
      simp only [ByName, ho', ho, List.map_append, List.map_cons, h1, h2, e, e']; rfl
    · simp [len] at h

theorem losses_on_ {l : taxes.us.Losses} {o : alloc.vec.Vec (Usize × taxes.us.Losses)} : losses_on v l each = .ok o →
    ByName o.val losses (US.Assessed.lossesOn E (losses l)) := by
  have len : v.val.length = k.length := by simpa using congrArg List.length hv
  unfold losses_on; back; simp only [UScalar.eq_equiv]
  rcases one_or_two hE hv h1 h2 with ⟨A, t, rfl⟩ | ⟨A, t, A', u, rfl⟩ <;> subst hE
  · rintro (⟨_, a, ha, ho⟩ | ⟨h, _⟩)
    · simp [ByName, ho, (names_cons (i := 0) hv ha).1, US.Assessed.lossesOn]
    · simp [len] at h
  · rintro (⟨h, _⟩ | ⟨_, t', ht, u', hu, la, lb, hs, a, ha, o1, ho1, b, hb, ho⟩)
    · simp [len] at h
    · obtain ⟨e, hv'⟩ := names_cons (i := 0) hv ha; obtain ⟨e', -⟩ := names_cons (i := 1) hv' hb
      have := USA.split hs
      obtain ⟨hT, hU⟩ := pair_at he ht hu
      rw [show capital _ = _ from congrArg (·.capital) hT, show capital _ = _ from congrArg (·.capital) hU] at this
      simp [ByName, ho, ho1, e, e', US.Assessed.lossesOn, ← this]

omit hE he hv h1 h2

/-! ## One return -/

theorem paid_in_ (hr : rows.val.map (baskets ·.taxed) = k.map Tax) {ms : alloc.vec.Vec (Usize × MovedAll)}
    {M : List (Fin n × (US.Category → Source → US.Carried × US.Moved))} (hm : ByName ms.val readMoved M) {y : U128} :
    paid_in rows ms c s = .ok y → y.val = total k (Tax · (category c) (source s)) + total M fun m => (m.2 (category c) (source s)).2.absorbed := by
  unfold paid_in; back; rintro ⟨t, h1, h2⟩
  have h1 : t.val = _ := sum_loop rows.val (·.2.val) (·.1.val) (·.val) (fun r => baskets r.taxed (category c) (source s)) (by
    rintro ⟨t, i⟩ o; unfold paid_in_loop0.body; back
    rintro (⟨h, r, hr', w, hw, t', ht, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨r, hr', hi, by rw [ht, USA.basket hw]⟩
    · exact ⟨by simpa using h, rfl⟩) h1
  have h2 : y.val = _ := sum_loop ms.val (·.2.val) (·.1.val) (·.val) (fun m => (readMoved m.2 (category c) (source s)).2.absorbed) (by
    rintro ⟨t, i⟩ o; unfold paid_in_loop1.body; back
    rintro (⟨h, q, m, hq, p, hp, d, e, hd, t', ht, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · have hp := USA.in_category hp; have hd := USA.at_ hd
      refine ⟨q, m, hq, hi, ?_⟩; rw [ht]
      rw [show e = _ from congrArg Prod.snd hd, hp]; cases c <;> cases s <;> rfl
    · exact ⟨by simpa using h, rfl⟩) h2
  have := congrArg (List.map fun m => (m.2 (category c) (source s)).2.absorbed) hm
  have hr := congrArg (List.map fun b => b (category c) (source s)) hr
  simp only [List.map_map, Function.comp_def] at this hr
  rw [h2, h1]; simp [total, this, hr]

theorem paid_ (hr : rows.val.map (baskets ·.taxed) = k.map Tax) {ms : alloc.vec.Vec (Usize × MovedAll)}
    {M : List (Fin n × (US.Category → Source → US.Carried × US.Moved))} (hm : ByName ms.val readMoved M) {a b : taxes.PerSource U128}
    (ha : paid_sources rows ms .Passive = .ok a) (hb : paid_sources rows ms .General = .ok b) :
    baskets ⟨a, b⟩ = fun c s => total k (Tax · c s) + total M fun m => (m.2 c s).2.absorbed := by
  revert ha hb; unfold paid_sources; back; rintro ⟨a, ha, b, hb, d, hd, rfl⟩ ⟨a', ha', b', hb', d', hd', rfl⟩
  funext c s; cases c <;> cases s
  exacts [paid_in_ hr hm ha, paid_in_ hr hm hb, paid_in_ hr hm hd, paid_in_ hr hm ha', paid_in_ hr hm hb', paid_in_ hr hm hd']

theorem names_ {o : alloc.vec.Vec Usize} (run : names v = .ok o) : o.val = v.val := by
  rw [push_loop v.val (·.2.val) (·.1.val) (·.val) id ?_ run]
  · simp
  · rintro ⟨_, _⟩ o; runs names_loop.body

theorem basket_limits_ {Y : US.Rates} {f : US.Filing} {t : US.Totals} {a : U128} {l : taxes.us.Limit} {o : taxes.PerSource U128} (ha : a.val = US.regularTax Y f t)
    (hw : l.whole.val = US.limitWhole Y f t t.preferredIn) (hi : baskets l.income = US.limitIncome Y f t t.preferredIn) :
    basket_limits a l c = .ok o → amounts o = US.basketLimit Y f t (category c) := by
  unfold basket_limits; back; rintro ⟨u, hu, w, hw', u', hu', w', hw'', rfl⟩
  have hw' := CA.share hw'; have hw'' := CA.share hw''
  funext s; cases s <;> simp [amounts, perSource, US.basketLimit, hw', hw'', ha, hw, USA.basket hu, USA.basket hu', hi, source]

include hO hF hT in
/-- **Whatever `assess` returns is the law's**, and what it carries is its members'. -/
theorem assess_ {y : taxes.us.Figures} {Y : US.Rates} (hf : USA.FiguresOf Y y) (hv : Names v.val k) {f : taxes.us.Filing} {o : Assessed} :
    assess y f v of paid treaty = .ok o → usAssessed n o = US.assess Y (filing f) k O F T ∧ ∀ m ∈ o.carried.val, m.1.val < n := by
  unfold assess; back
  rintro ⟨_, h1, _, h2, rows, hrows, each, heach, t, ht, reg, hreg, l, hl, lp, hlp, lg, hlg, moved, hmoved, pp, hpp, pg, hpg, tr, htr, tc, htc, ns, hy, ow, how',
    a, ha, lo, hlo, ls, hls, rfl⟩
  have hr := all_placed_ hO hF hv hrows
  obtain ⟨he, hE⟩ := each_ hO hv hr heach
  have hl := USA.limit hf hl; have hreg := USA.regular_tax hf hreg; have how' := USA.owed hf how'; have ha := USA.agi ha; have hlo := USA.losses_out hf hlo
  have ht := (USA.total ht).trans (congrArg (List.foldr US.Totals.add US.Totals.zero) he)
  rw [ht] at hl hreg how' ha hlo
  have lim : baskets ⟨lp, lg⟩ = US.basketLimit Y (filing f) (((US.Assessed.each (filing f) k O F).map (·.2)).foldr US.Totals.add US.Totals.zero) := by
    funext c; cases c
    exacts [basket_limits_ (c := .Passive) hreg hl.1 hl.2 hlp, basket_limits_ (c := .General) hreg hl.1 hl.2 hlg]
  have hc : rows.val.map (baskets ·.taxed) = k.map Tax := by
    have := congrArg (List.map (·.2.2)) hr; rw [List.map_map, List.map_map] at this; exact this
  have h1 : 1 ≤ v.val.length := by simpa using h1
  have h2 : v.val.length ≤ 2 := by simpa using h2
  have hmoved := carried_on_ hE he hv h1 h2 hO hc lim hmoved
  have paid := paid_ hc hmoved hpp hpg
  have htc : tc.val = US.sumOf k T := by
    rw [Carry.list_sum htc]; exact congrArg List.sum (show nums tr = _ from pick_ (read := fun a : U128 => a.val) (f := T) (table_iff.mp hT).2 hv htr)
  have hls := losses_on_ hE he hv h1 h2 hls
  rw [paid, htc] at how'; rw [hlo] at hls
  exact ⟨(US.Assessed.mk.injEq ..).mpr ⟨names_read ((congrArg _ (names_ hy)).trans hv), rfl, how', ha, by_name_read hmoved, by_name_read hls⟩, by_name_among hmoved⟩

end Return

/-! ## What someone carries out of the year -/

theorem entry_of_ {T β : Type} {v : alloc.vec.Vec (Usize × T)} (read : T → β) {p : Usize} {P : Fin n} (hp : p.val = P.val) {o : Option T} (run : entry_of v p = .ok o) :
    o.map read = ((v.val.filterMap fun m => (person n m.1).map (·, read m.2)).find? (·.1 = P)).map (·.2) := by
  rw [find_loop v.val (·.val) (·.map read) (fun m => if m.1.val = p.val then some (read m.2) else none) ?_ run]
  · rw [UScalar.ofNatCore_val_eq, List.drop_zero]
    induction v.val with
    | nil => rfl
    | cons m l ih =>
      rw [List.findSome?_cons, List.filterMap_cons, ih]
      by_cases h : m.1.val < n
      · rw [show person n m.1 = some ⟨m.1.val, h⟩ from dite_eq_left h, Option.map_some, List.find?_cons]
        by_cases e : m.1.val = P.val <;> simp [hp, e, Fin.ext_iff]
      · rw [show person n m.1 = none from dite_eq_right h, ite_eq_right (by omega)]; rfl
  · rintro i o; unfold entry_of_loop.body; back; simp only [UScalar.eq_equiv]
    rintro (⟨h, a, b, hab, ⟨e, rfl⟩ | ⟨e, i', hi, rfl⟩⟩ | ⟨h, rfl⟩)
    · exact .inr ⟨a, b, hab, by simp [e]⟩
    · exact ⟨a, b, hab, hi, by simp [e]⟩
    · exact .inl ⟨by simpa using h, rfl⟩

variable {p : Usize} {ur : alloc.vec.Vec Assessed}

theorem find_entry {α β : Type} (l : List α) (f : α → List (Fin n × β)) (P : Fin n) :
    ((l.flatMap f).find? (·.1 = P)).map (·.2) = l.findSome? fun a => ((f a).find? (·.1 = P)).map (·.2) := by
  rw [List.find?_flatMap]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.findSome?_cons, List.findSome?_cons, ← ih]; cases (f a).find? (·.1 = P) <;> rfl

theorem elim_snd {α β γ : Type} (o : Option (α × β)) (d : γ) (f : β → γ) : (o.map (·.2)).elim d f = o.elim d fun x => f x.2 := by
  cases o <;> rfl

theorem moved_of_ {P : Fin n} (hp : p.val = P.val) {o : Option MovedAll} (run : moved_of ur p = .ok o) :
    o.map readMoved = (((ur.val.map (usAssessed n)).flatMap (·.carried)).find? (·.1 = P)).map (·.2) := by
  rw [find_entry, List.findSome?_map]
  refine find_loop ur.val (·.val) (·.map readMoved) _ ?_ run
  rintro i o; unfold moved_of_loop.body; back
  rintro (⟨h, r, hr, o1, ho, h'⟩ | ⟨h, rfl⟩)
  · have ho := entry_of_ readMoved hp ho
    cases o1 with
    | none => revert h'; back; rintro ⟨i', hi, rfl⟩; exact ⟨r, hr, hi, ho.symm⟩
    | some m => revert h'; back; rintro rfl; exact .inr ⟨r, hr, ho, (congrArg Option.isSome ho).symm⟩
  · exact .inl ⟨by simpa using h, rfl⟩

theorem losses_of_ {P : Fin n} (hp : p.val = P.val) {o : Option taxes.us.Losses} (run : losses_of ur p = .ok o) :
    o.map losses = (((ur.val.map (usAssessed n)).flatMap (·.losses)).find? (·.1 = P)).map (·.2) := by
  rw [find_entry, List.findSome?_map]
  refine find_loop ur.val (·.val) (·.map losses) _ ?_ run
  rintro i o; unfold losses_of_loop.body; back
  rintro (⟨h, r, hr, o1, ho, h'⟩ | ⟨h, rfl⟩)
  · have ho := entry_of_ losses hp ho
    cases o1 with
    | none => revert h'; back; rintro ⟨i', hi, rfl⟩; exact ⟨r, hr, hi, ho.symm⟩
    | some m => revert h'; back; rintro rfl; exact .inr ⟨r, hr, ho, (congrArg Option.isSome ho).symm⟩
  · exact .inl ⟨by simpa using h, rfl⟩

theorem left_ {m : Option MovedAll} {c o : taxes.us.PerCategory (taxes.PerSource taxes.us.Carried)} : left m c = .ok o →
    perCategory (perSource carried) o = (m.map readMoved).elim (perCategory (perSource carried) c) fun x k s => (x k s).1 := by
  have one {k s r} : left_in m c k s = .ok r → carried r = (m.map readMoved).elim (perCategory (perSource carried) c) (fun x k s => (x k s).1) (category k) (source s) := by
    unfold left_in; cases m <;> back
    · rintro ⟨a, ha, b, hb, h⟩; rw [Carry.copy_carried h, USA.at_ hb, USA.in_category ha]; cases k <;> cases s <;> rfl
    · rintro ⟨a, ha, b, b', hb, h⟩; have hb := congrArg Prod.fst (USA.at_ hb); dsimp only at hb
      rw [Carry.copy_carried h, hb, USA.in_category ha]; cases k <;> cases s <;> rfl
  unfold left; back; rintro ⟨a, ha, b, hb, d, hd, a', ha', b', hb', d', hd', rfl⟩
  funext k s; cases k <;> cases s
  exacts [one ha, one hb, one hd, one ha', one hb', one hd']

/-- **What someone carries out of the year.** -/
theorem carries_ {P : Fin n} (hp : p.val = P.val) {c o : taxes.us_year.Carry} : carries ur p c = .ok o →
    usCarry o = US.carries (ur.val.map (usAssessed n)) P (usCarry c) := by
  unfold carries; back; rintro ⟨m, hm, f, hf, l, hl, lo, hlo, rfl⟩
  have hm := moved_of_ hp hm; have hl := losses_of_ hp hl
  have hf := left_ hf; rw [hm, elim_snd] at hf
  have hlo : losses lo = (l.map losses).elim (losses c.losses) id := by
    cases l <;> (revert hlo; unfold losses_out; back; rintro rfl; rfl)
  rw [hl, elim_snd] at hlo
  exact (US.Carry.mk.injEq ..).mpr ⟨hf, hlo⟩

/-! ## What the return owes and refunds -/

theorem due_ {r : Assessed} {o : U128} (run : due r = .ok o) : o.val = (usAssessed n r).due := USA.owed_total run

theorem refund_ {r : Assessed} (h : ∀ m ∈ r.carried.val, m.1.val < n) {o : U128} (run : refund r = .ok o) : o.val = (usAssessed n r).refund := by
  have := sum_loop r.carried.val (·.2.val) (·.1.val) (·.val) (fun m => US.sumOf US.baskets fun b => (readMoved m.2 b.1 b.2).2.back) ?_ run
  · rw [this]; show 0 + _ = US.sumOf (r.carried.val.filterMap fun m => (person n m.1).map (·, readMoved m.2)) _
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.zero_add]
    generalize r.carried.val = l at h
    induction l with
    | nil => rfl
    | cons m l ih =>
      rw [List.map_cons, List.sum_cons, ih fun m hm => h m (by simp [hm]), List.filterMap_cons, show person n m.1 = some ⟨m.1.val, h m (by simp)⟩ from dite_eq_left _]; rfl
  · rintro ⟨s, i⟩ o; unfold refund_loop.body; back
    rintro (⟨h, p, m, hm, run⟩ | ⟨h, rfl⟩)
    · obtain ⟨⟨_, ⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩⟩ := m
      revert run; back; rintro ⟨a, ha, b, hb, d, hd, e, he, s', hs, i', hi, rfl⟩
      exact ⟨p, _, hm, hi, by simp [hs, he, hd, hb, ha, US.sumOf, US.baskets, readMoved, perCategory, perSource, moved]⟩
    · exact ⟨by simpa using h, rfl⟩

end Merrillfront.Law.RustTaxes.Returned.USYear
