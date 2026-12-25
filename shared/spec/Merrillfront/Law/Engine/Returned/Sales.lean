module

public import Merrillfront.Law.Engine.Returned.Stage

/-!
# Whatever the Rust sales pass returns is the law's

One lemma for each function of `returns/sales.rs`, up to a person's
row (`member_stage`) and everyone's (`members_stages`): their sales by source,
their opening credit basis, the treaty's credits and Canada's tax by basket,
as `Returns.Stage` has them from `pool` to `opening`. What the stages before
the sales give of a person is `Treaty.MemberOf`. Nothing is assumed of any amount.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes.Returned.Sales

open taxes.returns.sales Returns Treaty

variable {ab : Bool} {pool w pos a b c d e y : U128} {s : taxes.returns.sales.Sale} {l : alloc.vec.Vec taxes.returns.sales.Sale}
  {rest : Option taxes.returns.sales.Sale} {m : taxes.returns.treaty_stage.Member} {i : taxes.Income}

attribute [local grind =] UScalar.ofNatCore_val_eq Usize.ofNatCore_val_eq

/-! ## One disposition -/

def classification (c : Classification) : StockSales.Classification :=
  ⟨c.canadian_gain.val, c.treaty_gain.val, c.domestic_gain.val, c.foreign_loss.val, c.domestic_loss.val, c.canadian_weight.val,
    c.estimated.val, c.canadian_long.val, c.treaty_long.val, c.domestic_long.val⟩

@[grind →] theorem add_classification {u v o : Classification} :
    add u v = .ok o → classification o = (classification u).add (classification v) := by
  runs add classification, StockSales.Classification.add

@[grind →] theorem gain_source {paid : Option U128} {o : taxes.Source} :
    taxes.returns.sales.gain_source ab a paid pool w pos = .ok o →
    source o = StockSales.gainSource ab a.val ((paid.map (·.val)).getD (_root_.Merrillfront.share pool.val w.val pos.val)) := by
  cases paid <;> unfold taxes.returns.sales.gain_source taxes.treaty.source taxes.treaty.us_may_tax taxes.treaty.at_home <;>
    runs taxes.us.sale_at_home StockSales.gainSource, CanadaUS.source, CanadaUS.usMayTax, CanadaUS.atHome, US.saleAtHome, source

@[grind →] theorem foreign_stock_loss {q o : Bool} {hi : U32} : taxes.returns.foreign_stock_loss ab q hi = .ok o →
    o = StockSales.foreignLoss ab q hi.val := by
  runs taxes.returns.foreign_stock_loss StockSales.foreignLoss

@[grind →] theorem classify_one {o : Classification} : classify ab pool pos s = .ok o →
    classification o = StockSales.classify ab pool.val pos.val (disposition s) := by
  cases h : s.paid_us <;> runs classify NONE, StockSales.classify, disposition, classification, source, core.option.Option.is_none

/-! ## A person's dispositions -/

/-- **The loop**: each sale classified and added. -/
@[grind →] theorem classify_all_sales {o : Classification} {z : Usize} (hz : z.val = 0)
    (run : classify_all_loop ab pool pos l NONE z = .ok o) :
    classification o = StockSales.classifyAll ab pool.val pos.val (l.val.map disposition) := by
  rw [fold_loop l.val (·.2.val) (classification ·.1) classification
    (fun c s => c.add (StockSales.classify ab pool.val pos.val (disposition s))) ?_ run]
  · simp [StockSales.classifyAll, List.foldl_map, classification, NONE, hz]
  · rintro ⟨_, _⟩ o; runs classify_all_loop.body

@[grind →] theorem together_sales {t : Together} (run : together l = .ok t) :
    let ds := l.val.map disposition
    t.us.val = (ds.map (·.us)).sum ∧ t.canada.val = (ds.map (·.canada)).sum ∧ t.long.val = (ds.map (·.long)).sum ∧
      t.positive.val = (ds.map (·.canada.toNat)).sum := by
  revert run; unfold together; back; rintro ⟨us, ca, long, pos, run, rfl⟩
  have each {τ} [AddMonoid τ] (read : I128 × I128 × I128 × U128 → τ) (g step) :=
    sum_loop l.val (·.2.2.2.2.val) (fun s => read (s.1, s.2.1, s.2.2.1, s.2.2.2.1)) read g step run
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Function.comp_def, disposition] using each (·.1.val) (·.us.val) (by
      rintro ⟨_, _, _, _, _⟩ o; runs together_loop.body)
  · simpa [Function.comp_def, disposition] using each (·.2.1.val) (·.canada.val) (by
      rintro ⟨_, _, _, _, _⟩ o; runs together_loop.body)
  · simpa [Function.comp_def, disposition] using each (·.2.2.1.val) (·.long.val) (by
      rintro ⟨_, _, _, _, _⟩ o; runs together_loop.body)
  · simpa [Function.comp_def, disposition] using each (·.2.2.2.val) (·.canada.val.toNat) (by
      rintro ⟨_, _, _, _, _⟩ o; runs together_loop.body)

@[grind →] theorem residual_sale {u v w : I128} : residual u v w = .ok rest →
    (rest.map disposition).toList = StockSales.residual u.val v.val w.val := by
  runs residual taxes.returns.sales.Sale.projection, StockSales.residual, disposition

/-! ## The credits -/

@[grind →] theorem treaty_credit : taxes.treaty.us_credit a b c d = .ok y →
    y.val = CanadaUS.usCredit a.val b.val c.val d.val := by
  runs taxes.treaty.us_credit CanadaUS.usCredit

@[grind →] theorem treaty_leftover : taxes.treaty.leftover a b c d = .ok y →
    y.val = CanadaUS.leftover a.val b.val c.val d.val := by
  runs taxes.treaty.leftover CanadaUS.leftover

/-! ## The stages -/

section Stages

variable {n : ℕ} {year : TaxYear} (g : Given (Fin n) ℕ) (us : TaxTreatment year (Fin n) Wrapper Status US.Rates)
  (ca : TaxTreatment year (Fin n) Wrapper Status Canada.Rates) (paid : Fin n → List (Payment (Fin n) ℕ Item × Option US.Distribution))
  (gu gc : Fin n → ℤ) (sales : Fin n → List StockSales.Disposition) (cs : Fin n → Carry)

/-- A person's row, and the law's. -/
def row (o : MemberSales) := (sourced o.sourced, baskets o.opening, o.treaty.val, baskets o.canada_paid)
def stageRow (p : Fin n) := (Stage.sourced g us ca paid gu gc sales cs p, Stage.opening g us ca paid gu gc sales cs p,
  total Kind.all (Stage.treaty g us ca paid gu gc cs p), Stage.canadaPaid g us ca paid gu gc sales cs p)

variable {g us ca paid gu gc sales cs} {P : Fin n} {k : Option taxes.canada_year.Assessed} {a' : taxes.canada_year.Assessed}
  (hc : k.map canadaAssessed = Stage.canada g us ca paid gu gc cs P) (h : MemberOf g us paid gu gc cs m P)

include hc in
theorem pool_stage : taxes.returns.sales.pool k = .ok y → y.val = Stage.pool g us ca paid gu gc cs P := by
  rw [Stage.pool, ← hc]
  cases k <;> unfold taxes.returns.sales.pool <;> back
  · rintro rfl; rfl
  · rintro ⟨i, hi, rfl⟩; exact congrFun (congrFun (CanadaYear.bears_ hi) .gains) .canada

theorem base_stage {o : taxes.Income} (hw : w.val = (Stage.classified g us ca paid gu gc sales cs P).canadianWeight)
    (hp : pos.val = Stage.positive (year := year) g gu gc sales P) :
    base a' w pos = .ok o → income o = Stage.base g us ca paid gu gc sales cs P (canadaAssessed a') := by
  unfold base; back; rintro ⟨a, ha, b, hs, rfl⟩
  have ha := CA.share ha
  simp only [Stage.base, ← hw, ← hp, Income.withGains, income, Income.mk.injEq]
  funext k z
  cases k <;> cases z <;> simp [canadaAssessed, income, RustTaxes.amounts, perSource, ha, hs]

/-- What Canada's tax left on income arising in the US, by kind. -/
theorem canada_paid_stage {k : taxes.us.Category} {o : taxes.PerSource U128}
    (run : canada_paid_sources f a i k = .ok o) (z : Source) : RustTaxes.amounts o z =
      if z = .us then f.val else US.taxOn a.val (income i) (category k) z := by
  revert run; unfold canada_paid_sources; back; rintro ⟨b, hb, c, hc, rfl⟩
  have hb := USA.tax_on hb; have hc := USA.tax_on hc
  cases z <;> simp [RustTaxes.amounts, perSource, hb, hc, source]

include h in
theorem credits_on_stage {o : U128 × taxes.us.PerCategory (taxes.PerSource U128)} (hi : income i = Stage.base g us ca paid gu gc sales cs P (canadaAssessed a'))
    (hc : some (canadaAssessed a') = Stage.canada g us ca paid gu gc cs P) : credits_on m a' i = .ok o →
      o.1.val = total Kind.all (Stage.treaty g us ca paid gu gc cs P) ∧ baskets o.2 = Stage.canadaPaid g us ca paid gu gc sales cs P := by
  have one {k : Kind} {a b c d : U128} {o : U128 × U128} (ha : a.val = CanadaYear.kinds m.us_tax k) (hb : b.val = CanadaYear.kinds m.at_source k)
      (hc' : c.val = (canadaAssessed a').bears k .us) (hd : d.val = (canadaAssessed a').credited k) : us_credit a b c d = .ok o →
      o.1.val = Stage.treaty g us ca paid gu gc cs P k ∧ o.2.val = Stage.left g us ca paid gu gc cs P k := by
    unfold us_credit; back; rintro ⟨t, ht, u, hu, rfl⟩
    simp only [Stage.treaty, Stage.left, ← hc, Option.elim, ← h.usTax, ← h.atSource, treaty_credit ht, treaty_leftover hu, ha, hb, hc', hd, and_self]
  unfold credits_on; back
  rintro ⟨on, hon, w, w', hw, i', i'', hi', d, d', hd, g', g'', hg, n, n', hn, b, b', hb, s1, h1, s2, h2, s3, h3, s4, h4, t1, k1, t2, k2, t3, k3, t4, k4, t5, k5,
    p1, hp1, p2, hp2, rfl⟩
  have hon := fun k => congrFun (congrFun (CanadaYear.bears_ hon) k) .us
  have hw := one (k := .wages) rfl rfl (hon .wages) rfl hw
  have hi' := one (k := .interest) rfl rfl (hon .interest) rfl hi'
  have hd := one (k := .dividends) rfl rfl (hon .dividends) rfl hd
  have hg := one (k := .gains) rfl rfl (hon .gains) rfl hg
  have hn := one (k := .pensions) rfl rfl (hon .pensions) rfl hn
  have hb := one (k := .benefits) rfl rfl (hon .benefits) rfl hb
  dsimp only at *
  refine ⟨by simp only [total, Kind.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega, ?_⟩
  funext c z
  have hp1 := canada_paid_stage hp1 z; have hp2 := canada_paid_stage hp2 z
  cases c <;> simp [baskets, perCategory, hp1, hp2, Stage.canadaPaid, ← hc, hi, category, Kind.all, US.category, total, canadaAssessed] <;> grind

include hc h in
theorem credits_stage {o : U128 × taxes.us.PerCategory (taxes.PerSource U128)}
    (hw : w.val = (Stage.classified g us ca paid gu gc sales cs P).canadianWeight) (hp : pos.val = Stage.positive (year := year) g gu gc sales P) :
    credits m k w pos = .ok o →
      o.1.val = total Kind.all (Stage.treaty g us ca paid gu gc cs P) ∧ baskets o.2 = Stage.canadaPaid g us ca paid gu gc sales cs P := by
  cases k <;> unfold credits <;> back
  · rintro ⟨z, hz, rfl⟩
    have hz : baskets z.foreign = fun _ _ => 0 := congrArg (·.foreign) (USA.zero hz)
    have hc : Stage.canada g us ca paid gu gc cs P = none := hc.symm
    have ht : Stage.treaty g us ca paid gu gc cs P = fun _ => 0 := by funext k; simp [Stage.treaty, hc]
    have hl : Stage.left g us ca paid gu gc cs P = fun _ => 0 := by funext k; simp [Stage.left, hc]
    refine ⟨by simp [total, ht], ?_⟩
    funext c z; simp [Stage.canadaPaid, hl, hc, hz, total]
  · rintro ⟨i, hi, run⟩; exact credits_on_stage h (base_stage hw hp hi) hc run

include h
variable (hl : l.val.map disposition = sales P)
include hl

theorem positive_stage {t : Together} {u v z : I128} (ht : together l = .ok t) (hr : residual u v z = .ok rest)
    (hu : u.val = m.short.val + m.us_gain.val - t.us.val) (hv : v.val = m.ca_gain.val - t.canada.val)
    (hz : z.val = m.us_gain.val - t.long.val) : positive t rest = .ok y →
    y.val = Stage.positive (year := year) g gu gc sales P ∧
      l.val.map disposition ++ (rest.map disposition).toList = Stage.dispositions (year := year) g gu gc sales P := by
  have ht := together_sales ht; have hr := residual_sale hr
  have : l.val.map disposition ++ (rest.map disposition).toList = Stage.dispositions (year := year) g gu gc sales P := by
    rw [hr, hu, hv, hz, Stage.dispositions, ← hl, h.short, h.usGain, h.caGain, ht.1, ht.2.1, ht.2.2.1]
  rw [Stage.positive, ← this]
  cases rest <;> runs positive disposition

omit hl in
include hc in
theorem classified_stage {o : Classification}
    (hd : l.val.map disposition ++ (rest.map disposition).toList = Stage.dispositions (year := year) g gu gc sales P)
    (hp : pos.val = Stage.positive (year := year) g gu gc sales P) {t : U128} (ht : taxes.returns.sales.pool k = .ok t) :
    classified m.abroad t pos l rest = .ok o → classification o = Stage.classified g us ca paid gu gc sales cs P := by
  have := h.abroad
  rw [Stage.classified, ← hd, ← hp, ← pool_stage hc ht, ← this, StockSales.classifyAll, List.foldl_append]
  cases rest <;> runs classified StockSales.classifyAll

omit hl in
theorem opening_stage {t : taxes.returns.sales.Sources} {o : taxes.us.PerCategory (taxes.PerSource U128)}
    (ht : sourced t = Stage.sourced g us ca paid gu gc sales cs P) : opening m t = .ok o →
    baskets o = Stage.opening g us ca paid gu gc sales cs P := by
  have hg := h.usGain; have hs := h.short
  have hf : baskets m.totals.foreign = _ := congrArg (·.foreign) h.totals
  unfold opening; back
  rintro ⟨a, ha, b, hb, c, hc, d, hd, e, he, f, hf', k, hk, rfl⟩
  funext c' z
  simp only [Stage.opening, ← ht, ← hf]
  cases c' <;> cases z <;> simp [baskets, perCategory, RustTaxes.amounts, perSource, sourced, StockSales.Sourced.gainAt] <;> omega

include hc in
/-- **One person's stages**: whatever the Rust returns is the law's. -/
theorem member_stage {o : MemberSales} (run : member_sales m k l = .ok o) : row o = stageRow g us ca paid gu gc sales cs P := by
  revert run; unfold member_sales; back
  rintro ⟨t, ht, a, ha, b, hb, c, hc', d, hd, rest, hr, pos, hpos, pl, hpl, cl, hcl, e, he, src, hsrc, f, q, hcr, op, hop, rfl⟩
  obtain ⟨hp, hds⟩ := positive_stage h hl ht hr (by omega) hc' hd hpos
  have hcl := classified_stage hc h hds hp hpl hcl
  have hsrc : sourced src = Stage.sourced g us ca paid gu gc sales cs P := by
    have := h.abroad; have := h.carried
    rw [Stage.sourced, ← hcl]
    revert hsrc; runs with_carried StockSales.Classification.withCarried, sourced, classification, losses
  obtain ⟨h1, h2⟩ := credits_stage hc h (by rw [← hcl]; rfl) hp hcr
  simp only [row, stageRow, hsrc, opening_stage h hsrc hop, h1, h2]

omit h hl in
/-- **Everyone's rows**: the loop over the people gives each one's stages. -/
theorem members_stages {ms : alloc.vec.Vec taxes.returns.treaty_stage.Member} {ks : alloc.vec.Vec (Option taxes.canada_year.Assessed)} {ls : alloc.vec.Vec (alloc.vec.Vec taxes.returns.sales.Sale)}
    {o : alloc.vec.Vec MemberSales} (h : List.Forall₂ (MemberOf g us paid gu gc cs) ms.val (List.finRange n))
    (hk : Table ks.val (Option.map canadaAssessed) (Stage.canada g us ca paid gu gc cs)) (hl : ∀ p : Fin n, sales p = ((ls.val[p.val]?).map fun v => v.val.map disposition).getD [])
    (run : members_sales ms ks ls = .ok o) :
    List.Forall₂ (fun r p => row r = stageRow g us ca paid gu gc sales cs p) o.val (List.finRange n) := by
  have people : ms.val.length = n := by simpa using h.length_eq
  unfold members_sales at run
  refine table_loop (List.finRange n) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  rintro ⟨out, p⟩ o; unfold members_sales_loop.body; back
  rintro (⟨hp, m, hm, k, hk', ⟨hq, v, hv, r, hr, out', ho, p', hp', rfl⟩ | ⟨hq, r, hr, out', ho, p', hp', rfl⟩⟩ | ⟨hp, rfl⟩)
  · have hp := people ▸ hp
    exact ⟨⟨p.val, hp⟩, r, by simp [hp], hp', ho, member_stage (table_at (p := ⟨p.val, hp⟩) hk hk') (table_at (p := ⟨p.val, hp⟩) h hm) (by simp [hl, hv]) hr⟩
  · have hp := people ▸ hp
    exact ⟨⟨p.val, hp⟩, r, by simp [hp], hp', ho,
      member_stage (table_at (p := ⟨p.val, hp⟩) hk hk') (table_at (p := ⟨p.val, hp⟩) h hm) (by rw [hl, List.getElem?_eq_none (by simpa using hq)]; rfl) hr⟩
  · exact ⟨by simpa [people] using hp, rfl⟩

end Stages

end Merrillfront.Law.RustTaxes.Returned.Sales
