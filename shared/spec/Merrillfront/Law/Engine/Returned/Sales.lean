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
def row (o : MemberSales) := (sourced o.sourced, baskets o.opening, fromUS.map (onKind o.treaty), baskets o.canada_paid)
def stageRow (p : Fin n) := (Stage.sourced g us ca paid gu gc sales cs p, Stage.opening g us ca paid gu gc sales cs p,
  fromUS.map (Stage.treaty g us ca paid gu gc sales cs p), Stage.canadaPaid g us ca paid gu gc sales cs p)

variable {g us ca paid gu gc sales cs} {P : Fin n} (h : MemberOf g us ca paid gu gc cs m P)
include h

@[grind →] theorem pool_stage : taxes.returns.sales.pool m = .ok y → y.val = Stage.pool g us ca paid gu gc cs P := by
  have := h.taxes; have := h.before; have := h.netGain; have := h.base
  runs taxes.returns.sales.pool Stage.pool

theorem base_stage {o : taxes.Income} (hw : w.val = (Stage.classified g us ca paid gu gc sales cs P).canadianWeight)
    (hp : pos.val = Stage.positive (year := year) g gu gc sales P) :
    base m w pos = .ok o → income o = Stage.base g us ca paid gu gc sales cs P := by
  unfold base; back; rintro ⟨a, ha, b, hs, rfl⟩
  have ha := CA.share ha
  simp only [Stage.base, ← h.base]
  simp only [← h.netGain, ← hw, ← hp, Income.withGains, income, Income.mk.injEq]
  funext k z
  cases k <;> cases z <;> simp [RustTaxes.amounts, perSource, ha, hs]

theorem us_credit_stage {k : Kind} {o : U128 × U128} (hi : income i = Stage.base g us ca paid gu gc sales cs P) (hk : k ∈ fromUS)
    (ha : a.val = onKind m.us_tax k) (hb : b.val = onKind m.at_source k) (hc : c.val = (income i).amount k .us)
    (hd : d.val = (income i).total) (he : e.val = onKind m.creditable k) : us_credit m a b c d e = .ok o →
    (o.1.val, o.2.val) = Stage.usCredit g us ca paid gu gc sales cs P k := by
  have all : total fromUS (Stage.creditable g us ca paid gu cs P) = total fromUS (onKind m.creditable) :=
    congrArg List.sum (List.map_congr_left fun k hk => (h.creditable k hk).symm)
  rw [Stage.usCredit, ← hi, ← h.usTax k hk, ← h.atSource k hk, ← h.creditable k hk, ← h.before, ← h.after, all,
    ← ha, ← hb, ← hc, ← hd, ← he]
  have := @from_us_total
  runs us_credit usTreatyCredit

omit h in
/-- What Canada's tax left on income arising in the US, by kind. -/
theorem canada_paid_stage {f : taxes.returns.FromUs} {k : taxes.us.Category} {o : taxes.PerSource U128}
    (run : canada_paid_sources f a i k = .ok o) (z : Source) : RustTaxes.amounts o z =
      if z = .us then (if category k = .passive then f.dividends.val + f.pensions.val else f.wages.val)
      else US.taxOn a.val (income i) (category k) z := by
  revert run; unfold canada_paid_sources canada_paid_on
  simp only [USA.same_source, RustTaxes.amounts]
  cases z <;> cases k <;> back <;> simp only [perSource, category, source] <;> grind [category, source]

theorem credits_stage {o : taxes.returns.FromUs × taxes.us.PerCategory (taxes.PerSource U128)}
    (hi : income i = Stage.base g us ca paid gu gc sales cs P) : credits m i = .ok o →
      fromUS.map (onKind o.1) = fromUS.map (Stage.treaty g us ca paid gu gc sales cs P) ∧
        baskets o.2 = Stage.canadaPaid g us ca paid gu gc sales cs P := by
  obtain ⟨o, q⟩ := o
  have ht := h.taxes; have hb := h.before
  unfold credits; back
  rintro (⟨c, t, ht', w, w', hw, d, d', hd, n, n', hn, r, hr, r', hr', rfl, rfl⟩ | ⟨c, z, hz, rfl, rfl⟩)
  · have ht' := USA.income_total ht'
    have hw := us_credit_stage h hi (k := .wages) (by simp [fromUS]) rfl rfl rfl ht' rfl hw
    have hd := us_credit_stage h hi (k := .dividends) (by simp [fromUS]) rfl rfl rfl ht' rfl hd
    have hn := us_credit_stage h hi (k := .pensions) (by simp [fromUS]) rfl rfl rfl ht' rfl hn
    refine ⟨by simp [fromUS, onKind, Stage.treaty, ← ht, c, ← hw, ← hd, ← hn], ?_⟩
    funext c' z
    cases c' <;> simp [Stage.canadaPaid, ← ht, c, ← hi, ← hb, baskets, perCategory, canada_paid_stage hr,
      canada_paid_stage hr', category, fromUS, US.category, total, ← hw, ← hd, ← hn]
  · have hz : baskets z.foreign = fun _ _ => 0 := congrArg (·.foreign) (USA.zero hz)
    refine ⟨by simp [fromUS, onKind, Stage.treaty, ← ht, c], ?_⟩
    funext c' z; simp [Stage.canadaPaid, ← ht, c, hz]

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
theorem classified_stage {o : Classification}
    (hd : l.val.map disposition ++ (rest.map disposition).toList = Stage.dispositions (year := year) g gu gc sales P)
    (hp : pos.val = Stage.positive (year := year) g gu gc sales P) : classified m pos l rest = .ok o →
    classification o = Stage.classified g us ca paid gu gc sales cs P := by
  have := h.abroad
  rw [Stage.classified, ← hd, ← hp, StockSales.classifyAll, List.foldl_append]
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

/-- **One person's stages**: whatever the Rust returns is the law's. -/
theorem member_stage {o : MemberSales} (run : member_sales m l = .ok o) : row o = stageRow g us ca paid gu gc sales cs P := by
  revert run; unfold member_sales; back
  rintro ⟨t, ht, a, ha, b, hb, c, hc, d, hd, rest, hr, pos, hpos, cl, hcl, e, he, src, hsrc, i, hi, f, q, hcr, op, hop, rfl⟩
  obtain ⟨hp, hds⟩ := positive_stage h hl ht hr (by omega) hc hd hpos
  have hcl := classified_stage h hds hp hcl
  have hsrc : sourced src = Stage.sourced g us ca paid gu gc sales cs P := by
    have := h.abroad; have := h.carried
    rw [Stage.sourced, ← hcl]
    revert hsrc; runs with_carried StockSales.Classification.withCarried, sourced, classification, losses
  have hi := base_stage h (by rw [← hcl]; rfl) hp hi
  obtain ⟨h1, h2⟩ := credits_stage h hi hcr
  simp only [row, stageRow, hsrc, opening_stage h hsrc hop, h1, h2]

omit h hl in
/-- **Everyone's rows**: the loop over the people gives each one's stages. -/
theorem members_stages {ms : alloc.vec.Vec taxes.returns.treaty_stage.Member} {ls : alloc.vec.Vec (alloc.vec.Vec taxes.returns.sales.Sale)}
    {o : alloc.vec.Vec MemberSales} (h : List.Forall₂ (MemberOf g us ca paid gu gc cs) ms.val (List.finRange n))
    (hl : ∀ p : Fin n, sales p = ((ls.val[p.val]?).map fun v => v.val.map disposition).getD [])
    (run : members_sales ms ls = .ok o) :
    List.Forall₂ (fun r p => row r = stageRow g us ca paid gu gc sales cs p) o.val (List.finRange n) := by
  have people : ms.val.length = n := by simpa using h.length_eq
  unfold members_sales at run
  refine table_loop (List.finRange n) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  rintro ⟨out, p⟩ o; unfold members_sales_loop.body; back
  rintro (⟨hp, m, hm, ⟨hq, v, hv, r, hr, out', ho, p', hp', rfl⟩ | ⟨hq, r, hr, out', ho, p', hp', rfl⟩⟩ | ⟨hp, rfl⟩)
  · have hp := people ▸ hp
    exact ⟨⟨p.val, hp⟩, r, by simp [hp], hp', ho, member_stage (table_at (p := ⟨p.val, hp⟩) h hm) (by simp [hl, hv]) hr⟩
  · have hp := people ▸ hp
    exact ⟨⟨p.val, hp⟩, r, by simp [hp], hp', ho,
      member_stage (table_at (p := ⟨p.val, hp⟩) h hm) (by rw [hl, List.getElem?_eq_none (by simpa using hq)]; rfl) hr⟩
  · exact ⟨by simpa [people] using hp, rfl⟩

end Stages

end Merrillfront.Law.RustTaxes.Returned.Sales
