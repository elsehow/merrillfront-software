module

public import Merrillfront.Law.Engine.Returned.US

/-!
# Whatever the Rust makes of a return's sales is the law's

One lemma for each function of `us/stock_sales.rs`: `allocate_` for the
members' income after the losses of all of them.
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow taxes.us taxes.us.stock_sales

namespace Merrillfront.Law.RustTaxes.Returned.USA

attribute [local grind =] UScalar.ofNatCore_val_eq Usize.ofNatCore_val_eq

abbrev Bases := alloc.vec.Vec (foreign_tax_credit.PerCategory (taxes.PerSource U128))

variable {rows : alloc.vec.Vec Placed} {i : Usize} {b o : Bases}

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
  | nil => rw [gains_from]; back; have := List.drop_eq_nil_iff.mp h; rintro (⟨h, _⟩ | ⟨_, h⟩); exacts [by omega, nothing h]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := drop_cons h
    rw [gains_from]; back; rintro (⟨_, b, hb, j, hj, w, hw, h⟩ | ⟨h, _⟩)
    · obtain rfl : a = b := by simp_all
      rw [add_sources h, ih (hj ▸ hl) hw]; rfl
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

theorem allocate_ {f : rates.Filing} : allocate f rows = .ok o → o.val.map baskets = StockSales.allocate (filing f) (rows.val.map mine) := by
  unfold allocate; back
  rintro ⟨f, d, hl, c, hc, a, ha, s1, hs1, s2, hs2, ll, hll, s3, hs3, u, hu, fo, hfo, dom, hdom, nt, hnt, w1, w2, w3, w4, hw, adm, hadm, re, hre,
    b1, r1, h1', b2, r2, h2', r3, hr3, b4, r4, h4, rfl⟩
  obtain ⟨h1, h2⟩ := losses_from_ hl; have hga := gains_from_ ha
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at h1 h2 hga
  have at_ s : ((rows.val.map mine).map (·.1.gain s)).sum = amounts a s := (congrFun hga s).symm
  have hll := loss_limit hll; have hfo := CA.share hfo; have hw := capital_weights_ hw
  have hre := restore_ hre
  obtain ⟨e1, e1'⟩ := reduce_across_ h1'; obtain ⟨e2, e2'⟩ := reduce_across_ h2'; obtain ⟨e3, -⟩ := reduce_across_ h4
  simp only [StockSales.allocate, ← h1, ← h2, ← hc, at_]
  simp only [show amounts a .us = a.us.val from rfl, show amounts a .canada = a.canada.val from rfl, show amounts a .resourced = a.resourced.val from rfl,
    ← hll, ← hs1, ← hs2, ← hs3, ← hu, ← hfo, ← hdom, ← hnt, ← hw, ← hadm]
  rw [e3, hr3, e2, e2', e1, e1', hre]; rfl

end Merrillfront.Law.RustTaxes.Returned.USA
