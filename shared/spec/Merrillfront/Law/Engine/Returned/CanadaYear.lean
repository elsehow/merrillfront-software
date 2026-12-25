module

public import Merrillfront.Law.Engine.Returned.Canada
public import Merrillfront.Law.Engine.Returned.Carry
public import Merrillfront.Law.Engine.Returned.US

/-!
# Whatever the Rust's Canadian return is, it is the law's

One lemma for each function of `canada_year.rs`, and `assess_` for the return.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes.Returned.CanadaYear

open taxes.canada_year

/-- An amount on each kind of income. -/
abbrev kinds (x : taxes.PerKind U128) : Kind → ℕ := perKind (·.val) x

theorem kinds_total {x : taxes.PerKind U128} {t : U128} : taxes.kinds_total x = .ok t → t.val = (Kind.all.map (kinds x)).sum := by
  unfold taxes.kinds_total; back; rintro ⟨a, ha, b, hb, c, hc, d, hd, h⟩; simp [Kind.all, perKind]; omega

theorem from_abroad_ {i : taxes.Income} {o : taxes.PerKind U128} : from_abroad i = .ok o → kinds o = fun k => (income i).amount k .us := by
  unfold from_abroad; back; rintro rfl; funext k; cases k <;> rfl

theorem by_kind_ {a w : U128} {f o : taxes.PerKind U128} : by_kind a f w = .ok o → kinds o = fun k => share a.val (kinds f k) w.val := by
  unfold by_kind; back; rintro ⟨a, ha, b, hb, c, hc, d, hd, e, he, f, hf, rfl⟩
  funext k; cases k; exacts [CA.share ha, CA.share hb, CA.share hc, CA.share hd, CA.share he, CA.share hf]

theorem bears_ {a : Assessed} {o : taxes.Income} : bears a = .ok o → (income o).amount = (canadaAssessed a).bears := by
  have one {t w : U128} {x o : taxes.PerSource U128} : shares t x w = .ok o → amounts o = fun s => share t.val (amounts x s) w.val := by
    unfold shares; back; rintro ⟨a, ha, b, hb, c, hc, rfl⟩; funext s; cases s; exacts [CA.share ha, CA.share hb, CA.share hc]
  unfold bears; back; rintro ⟨t, ht, a, ha, b, hb, c, hc, d, hd, e, he, f, hf, rfl⟩
  have ht := USA.income_total ht
  funext k s; cases k <;> simp only [Canada.Assessed.bears, canadaAssessed, income, one ha, one hb, one hc, one hd, one he, one hf, ht]

variable {x : Member} {foreign : Foreign} {d : U128} {from' : taxes.PerKind U128}

theorem deducted_ (hf : kinds from' = fun k => (income x.arising).amount k .us) : deducted from' foreign.paid = .ok d →
    d.val = (canadaMember x).deducted (canadaForeign foreign) := by
  unfold deducted; back; rintro ⟨a, ha, b, hb, c, hc, e, he, f, hf', g, hg, h⟩
  have hf := congrFun hf
  simp only [kinds_total h, Canada.Member.deducted, show ∀ k, (canadaMember x).arising.amount k .us = kinds from' k from fun k => (hf k).symm]
  simp [Kind.all, perKind, CA.over_fifteen ha, CA.over_fifteen hb, CA.over_fifteen hc, CA.over_fifteen he, CA.over_fifteen hf', CA.over_fifteen hg,
    kind, canadaForeign]

theorem creditable_ (hf : kinds from' = fun k => (income x.arising).amount k .us) {o : taxes.PerKind U128} : creditable from' foreign = .ok o →
    kinds o = (canadaMember x).creditable (canadaForeign foreign) := by
  have one {k a b c o} : creditable_on k a b c = .ok o → o.val = min (Canada.nonBusinessIncomeTax (kind k) a.val b.val) c.val := by
    unfold creditable_on; back; rintro ⟨t, ht, h⟩; rw [h, CA.non_business_income_tax ht]
  unfold creditable; back; rintro ⟨a, ha, b, hb, c, hc, e, he, f, hf', g, hg, rfl⟩
  funext k; rw [Canada.Member.creditable, show (canadaMember x).arising.amount k .us = kinds from' k from (congrFun hf k).symm]
  cases k; exacts [one ha, one hb, one hc, one he, one hf', one hg]

theorem base_ {f : taxes.canada.Return} {o : taxes.Income} (hf : canadaReturn f = (canadaMember x).filed (canadaForeign foreign))
    (hd : d.val = (canadaMember x).deducted (canadaForeign foreign)) : base x f d = .ok o → income o = (canadaMember x).base (canadaForeign foreign) := by
  unfold base; back; rintro ⟨a, ha, b, hb, c, hc, n, hn, e, he, rfl⟩
  have hn := USA.nothing hn
  have ha := CA.capital ha; have hb := CA.loss_deduction hb
  simp only [Canada.Member.base, ← hf, ← hd, income, Income.mk.injEq]
  clear hf hd; funext k s; have := congrFun hn s
  cases k <;> cases s <;> simp_all [amounts, perSource, canadaMember, income, canadaReturn]

theorem filed_ (h7 : x.carried.minimum.val.length = 7) (h5 : x.carried.gifts.val.length = 5) {a t : U128} {o : taxes.canada.Return} : filed x a d t = .ok o →
    canadaReturn o =
    let m := canadaMember x
    { income := { m.income with interest := m.income.interest - d.val }, aged := m.aged, deathYear := m.deathYear
      carried := m.carried.minimum.left.sum, netCapitalLosses := m.carried.losses, gifts := m.carried.gifts.left.sum + m.given
      rrspDeduction := Canada.deduction m.premiums m.premiums m.carried.rrspRoom, foreign := a.val, foreignTax := t.val } := by
  unfold filed; back; rintro ⟨i, hi, r, hr, m, hm, g, hg, g', hg', rfl⟩
  simp [canadaReturn, canadaIncome, canadaMember, canadaCarry, hi, CA.deduction hr, Carry.list_sum hm, Carry.list_sum hg, hg', Carry.forward_eq h7, Carry.forward_eq h5]

theorem due_ {a : Assessed} {o : U128} : due a = .ok o → o.val = (canadaAssessed a).due := by
  unfold due; back; rintro ⟨b, hb, c, hc, h⟩; rw [h, hc, hb]; rfl

/-- **Whatever `assess` returns is the law's.** -/
theorem assess_ {r : taxes.canada.Rates} (ok : canadaRatesOk r) (h7 : x.carried.minimum.val.length = 7) (h5 : x.carried.gifts.val.length = 5)
    {o : Assessed} : assess r x foreign = .ok o → canadaAssessed o = Canada.assess (canadaRates r) (canadaMember x) (canadaForeign foreign) := by
  unfold assess; back
  rintro ⟨fr, hfr, d, hd, cr, hcr, t, ht, u, hu, t', ht', f, hf, bf, hbf, fe, hfe, pr, hpr, re, hre, s, hs, af, haf,
    room, hroom, ad, had, ml, mm, hmin, tg, htg, gl, gm, hgif, co, hco, ba, hba, df, hdf, by_, hby, rr, hrr, nr, hnr, rm, hrm, lo, hlo, ow, how, rfl⟩
  have hfr := from_abroad_ hfr; have hd := deducted_ hfr hd; have hcr := creditable_ hfr hcr
  have hF : canadaReturn f = (canadaMember x).filed (canadaForeign foreign) := by
    rw [filed_ h7 h5 hf, hu, kinds_total ht, kinds_total ht', hcr, hfr, hd]; rfl
  have hba := base_ hF hd hba
  have hbf : bf.val = Canada.Return.tax (canadaRates r) { canadaReturn f with foreignTax := 0 } := by
    rw [CA.return_tax ok hbf]; simp [canadaReturn]
  have hfe := CA.federal ok hfe; have hpr := CA.provincial ok hpr; have hre := CA.recovery ok hre
  have haf : af.val = Canada.Return.tax (canadaRates r) (canadaReturn f) := by rw [haf, hs, hfe, hpr, hre]; rfl
  have hmin := Carry.forward_year h7 hmin; have hgif := Carry.forward_year h5 hgif
  rw [CA.carry_room ok hroom, CA.additional_tax ok had] at hmin; rw [CA.total_gifts ok htg] at hgif
  have hco := CA.contributions ok.2.2 hco
  have hnr := CA.new_room hnr; have hlo := CA.losses_out hlo
  have he : f.income.employment.val = (canadaReturn f).income.employment := rfl
  simp only [Canada.assess, ← hF, show (canadaMember x).carried.minimum = forward 7 x.carried.minimum from rfl,
    show (canadaMember x).carried.gifts = forward 5 x.carried.gifts from rfl, show (canadaMember x).given = x.given.val from rfl, ← hmin, ← hgif]
  refine (Canada.Assessed.mk.injEq ..).mpr ⟨rfl, hfe, hpr, hre, hco, hbf, hba, ?_, rfl, rfl, ?_⟩
  · refine (by_kind_ hby).trans ?_; rw [hcr, hdf, hbf, haf]; rfl
  · refine (Canada.Carry.mk.injEq ..).mpr ⟨rfl, ?_, hlo, rfl, ?_⟩
    · exact hrm.trans (by rw [hrr, hnr]; rfl)
    · exact how.trans (by rw [haf]; rfl)

end Merrillfront.Law.RustTaxes.Returned.CanadaYear
