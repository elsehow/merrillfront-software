module

public import Merrillfront.Law.Engine.Returned.USReturns

/-!
# Whatever the Rust's Canadian returns and carries are, they are the law's

One lemma for each function of `returns/carrying.rs`: Canada's return of each
person who files (`Returns.Stage.caReturn`), and what each person carries out
of the year (`Returns.Stage.carriedOut`).
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned.Carrying

open taxes.returns.carrying taxes.returns.reading Returns Filing Reading USReturns

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}
  {q p : Usize} {P Q : Fin x.people.length} {rs : alloc.vec.Vec Reported} {ms : alloc.vec.Vec taxes.returns.treaty_stage.Member}
  {fs : alloc.vec.Vec taxes.canada.Return} {v : alloc.vec.Vec Usize} {n : ℕ}

local notation "Paid" => paidIn x
local notation "Cs" => Engine.Input.carried (input x)

/-! ## What a list by person says of one -/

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

variable {ur : alloc.vec.Vec taxes.returns.UsReturn} {cr : alloc.vec.Vec taxes.returns.CanadaReturn}

theorem find_entry {α β : Type} (l : List α) (f : α → List (Fin n × β)) (P : Fin n) :
    ((l.flatMap f).find? (·.1 = P)).map (·.2) = l.findSome? fun a => ((f a).find? (·.1 = P)).map (·.2) := by
  rw [List.find?_flatMap]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.findSome?_cons, List.findSome?_cons, ← ih]; cases (f a).find? (·.1 = P) <;> rfl

theorem elim_snd {α β γ : Type} (o : Option (α × β)) (d : γ) (f : β → γ) : (o.map (·.2)).elim d f = o.elim d fun x => f x.2 := by
  cases o <;> rfl

theorem moved_of_ {P : Fin n} (hp : p.val = P.val) {o : Option MovedAll} (run : moved_of ur p = .ok o) :
    o.map readMoved = (((ur.val.map (usReturn n)).flatMap (·.carried)).find? (·.1 = P)).map (·.2) := by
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
    o.map losses = (((ur.val.map (usReturn n)).flatMap (·.losses)).find? (·.1 = P)).map (·.2) := by
  rw [find_entry, List.findSome?_map]
  refine find_loop ur.val (·.val) (·.map losses) _ ?_ run
  rintro i o; unfold losses_of_loop.body; back
  rintro (⟨h, r, hr, o1, ho, h'⟩ | ⟨h, rfl⟩)
  · have ho := entry_of_ losses hp ho
    cases o1 with
    | none => revert h'; back; rintro ⟨i', hi, rfl⟩; exact ⟨r, hr, hi, ho.symm⟩
    | some m => revert h'; back; rintro rfl; exact .inr ⟨r, hr, ho, (congrArg Option.isSome ho).symm⟩
  · exact .inl ⟨by simpa using h, rfl⟩

theorem canada_of_ {P : Fin n} (hp : p.val = P.val) {o : Option taxes.returns.CanadaReturn} (run : canada_of cr p = .ok o) :
    o.map (canadaReturnOf n) = ((cr.val.filterMap (canadaReturnOf n)).find? (·.person = P)).map some := by
  have of r (e : r.person.val = P.val) : ∃ r', canadaReturnOf n r = some r' ∧ r'.person = P := by simp [canadaReturnOf, person, e]
  have ne r r' (e : r.person.val ≠ P.val) (h : canadaReturnOf n r = some r') : r'.person ≠ P := by
    rintro rfl; revert h; by_cases h : r.person.val < n <;> simp [canadaReturnOf, person, h]
    rintro rfl; exact e rfl
  rw [find_loop cr.val (·.val) (·.map (canadaReturnOf n)) (fun r => if r.person.val = P.val then some (canadaReturnOf n r) else none) ?_ run]
  · rw [UScalar.ofNatCore_val_eq, List.drop_zero]
    induction cr.val with
    | nil => rfl
    | cons r l ih =>
      rw [List.findSome?_cons, List.filterMap_cons, ih]
      by_cases e : r.person.val = P.val
      · obtain ⟨r', h, h'⟩ := of r e; simp [h, h', e]
      · cases h : canadaReturnOf n r with
        | none => simp only [ite_eq_right e]
        | some r' => simp only [ite_eq_right e, List.find?_cons, ne r r' e h, decide_false]
  · rintro i o; unfold canada_of_loop.body; back; simp only [UScalar.eq_equiv, hp]
    rintro (⟨h, r, hr, ⟨e, rfl⟩ | ⟨e, i', hi, rfl⟩⟩ | ⟨h, rfl⟩)
    · exact .inr ⟨r, hr, by simp [e]⟩
    · exact ⟨r, hr, hi, ite_eq_right e⟩
    · exact .inl ⟨by simpa using h, rfl⟩

/-! ## What is left of what was carried -/

theorem copy_carried_ {c d : taxes.us.Carried} : taxes.us.copy_carried c = .ok d → carried d = carried c := by
  unfold taxes.us.copy_carried; back; rintro ⟨l, hl, rfl⟩; simp [carried, nums, Carry.copy_list hl]

theorem left_ {m : Option MovedAll} {c o : taxes.us.PerCategory (taxes.PerSource taxes.us.Carried)} : left m c = .ok o →
    perCategory (perSource carried) o = (m.map readMoved).elim (perCategory (perSource carried) c) fun x k s => (x k s).1 := by
  have one {k s r} : left_in m c k s = .ok r → carried r = (m.map readMoved).elim (perCategory (perSource carried) c) (fun x k s => (x k s).1) (category k) (source s) := by
    unfold left_in; cases m <;> back
    · rintro ⟨a, ha, b, hb, h⟩; rw [copy_carried_ h, USA.at_ hb, in_category_ ha]; cases k <;> cases s <;> rfl
    · rintro ⟨a, ha, b, b', hb, h⟩; have hb := congrArg Prod.fst (USA.at_ hb); dsimp only at hb
      rw [copy_carried_ h, hb, in_category_ ha]; cases k <;> cases s <;> rfl
  unfold left; back; rintro ⟨a, ha, b, hb, d, hd, a', ha', b', hb', d', hd', rfl⟩
  funext k s; cases k <;> cases s
  exacts [one ha, one hb, one hd, one ha', one hb', one hd']

theorem canada_out_ {r : Option taxes.returns.CanadaReturn} {D : Option (CanadaReturn (Fin n))} (hr : r.map (canadaReturnOf n) = D.map some)
    {c : taxes.returns.Carry} {mi gi : alloc.vec.Vec U128} {rr cl : U128} : canada_out x r c = .ok (mi, rr, cl, gi) →
    forward 7 mi = (D.map (·.carried.1)).getD (forward 7 c.minimum) ∧
      rr.val = (D.map fun r => c.rrsp_room.val - r.filed.rrspDeduction +
        Canada.newRoom (canadaRates x.canada_rates).rrspLimit r.filed.income.employment 0).getD c.rrsp_room.val ∧
      cl.val = (D.map (·.filed.lossesOut)).getD c.canada_losses.val ∧ forward 5 gi = (D.map (·.gifts.1)).getD (forward 5 c.gifts) := by
  unfold canada_out
  cases r <;> cases D <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hr <;> back
  · rintro ⟨a, ha, b, hb, rfl, rfl, rfl, rfl⟩; simp [forward, nums, Carry.copy_list ha, Carry.copy_list hb]
  · rintro ⟨nw, hnw, a, ha, s, hs, t, ht, l, hl, b, hb, rfl, rfl, rfl, rfl⟩
    obtain ⟨P, -, rfl⟩ := Option.map_eq_some_iff.mp hr
    have := CA.new_room hnw; have := CA.losses_out hl
    simp [forward, nums, Carry.copy_list ha, Carry.copy_list hb, *]
    rfl

/-! ## Canada's returns -/

variable (hd : (input x).Describes g us ca) (hn : Named x) (ok : canadaRatesOk x.canada_rates)
  (hr : List.Forall₂ (ReportOf g us ca) rs.val (List.finRange x.people.length))
include hd hn ok hr

local notation "Filed" => Stage.filed g us ca (paidIn x) (usGain g us) (caGain g ca) (Engine.Input.carried (input x))
local notation "Return" => Stage.caReturn g us ca (paidIn x) (usGain g us) (caGain g ca) (Engine.Input.carried (input x))

theorem canada_return_ (hf : Table fs.val canadaReturn Filed) (hq : q.val = Q.val) {o : taxes.returns.CanadaReturn} :
    canada_return x rs fs q = .ok o → canadaReturnOf x.people.length o = some (Return Q) := by
  unfold canada_return; back
  rintro ⟨f, hf', w, hw, r, hr', a, ha, c, m, hc, gs, gm, hg, fe, hfe, pr, hpr, rc, hrc, co, hco, rfl⟩
  have hR : canadaRates x.canada_rates = ca.rates := hd.canadaRates.symm
  have hf := (table_iff.mp hf).2
  have hg := gifts_out_ hd hn hr ok (T := fun p => (Filed p).totalGifts ca.rates) (fun p y h => by rw [hf p y h, hR]) hq hg
  rw [hq] at hf' hw
  have hf := hf Q f hf'; have ok7 := (hn w (List.mem_of_getElem? hw)).minimum
  have hc := Carry.forward_year ok7 hc
  have hw := congrArg (·.minimum) (of_person hd hw).2.2.2.2
  rw [CA.carry_room ok hr', CA.additional_tax ok ha, hf, hR, ← show _ = forward 7 w.carried.minimum from hw] at hc
  have hco := CA.contributions ok.2.2 hco
  rw [canadaReturnOf, show person _ q = some Q by simp [person, hq], Option.map_some, Option.some.injEq]
  have hp : payroll x.canada_rates.payroll = ca.rates.payroll := congrArg (·.payroll) hR
  have he : f.income.employment.val = (Filed Q).income.employment := by rw [← hf]; rfl
  have ht : f.income.top_up.val = (Filed Q).income.topUp := by rw [← hf]; rfl
  simp only [hf, hc, hg, CA.federal ok hfe, CA.provincial ok hpr, CA.recovery ok hrc, hco, hR, hp, he, ht]; rfl

theorem canada_returns_ (hm : List.Forall₂ (Treaty.MemberOf g us ca (paidIn x) (usGain g us) (caGain g ca) (Engine.Input.carried (input x))) ms.val (List.finRange x.people.length))
    {o : alloc.vec.Vec taxes.returns.CanadaReturn} (hv : Names v.val (Returns.filers g ca Paid (caGain g ca))) : canada_returns x rs ms v = .ok o →
    o.val.filterMap (canadaReturnOf x.people.length) = Stage.caReturns g us ca Paid (usGain g us) (caGain g ca) Cs := by
  unfold canada_returns; back; rintro ⟨fs, hf, run⟩
  have hf : Table fs.val canadaReturn Filed := by
    refine table_loop (List.finRange x.people.length) (·.2.val) (·.1.val) (·.val) _ ?_ hf (by simp)
    rintro ⟨out, p⟩ o; unfold canada_returns_loop0.body; back
    rintro (⟨h, m, hm', out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
    · have h : p.val < x.people.length := by simpa [hm.length_eq] using h
      exact ⟨⟨p.val, h⟩, _, by simp [h], hp, ho, (table_at (p := ⟨p.val, h⟩) hm hm').filed⟩
    · exact ⟨by simpa [hm.length_eq] using h, rfl⟩
  have := push_loop (Returns.filers g ca Paid (caGain g ca)) (·.2.val) (·.1.val.filterMap (canadaReturnOf x.people.length))
    (·.val.filterMap (canadaReturnOf x.people.length)) Return ?_ run
  · simpa [Stage.caReturns] using this
  · rintro ⟨out, i⟩ o; unfold canada_returns_loop1.body; back
    rintro (⟨h, q, hq, r, h', out', ho, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · obtain ⟨P, hP, e⟩ := names_at hv hq
      exact ⟨P, hP, hi, by simp [ho, canada_return_ hd hn ok hr hf e h']⟩
    · exact ⟨by simpa [show v.val.length = _ by simpa using congrArg List.length hv] using h, rfl⟩

/-! ## What each person carries out -/

variable {sales : Fin x.people.length → List StockSales.Disposition}
  (hu : ur.val.map (usReturn x.people.length) = Stage.usReturns g us ca (paidIn x) (usGain g us) (caGain g ca) sales (Engine.Input.carried (input x)))
  (hc : cr.val.filterMap (canadaReturnOf x.people.length) = Stage.caReturns g us ca (paidIn x) (usGain g us) (caGain g ca) (Engine.Input.carried (input x)))
include hu hc

omit ok hn in
theorem carried_out_ (hq : q.val = Q.val) {o : taxes.returns.Carry} : carried_out x rs ur cr q = .ok o →
    carry o = Stage.carriedOut g us ca Paid (usGain g us) (caGain g ca) sales Cs Q := by
  unfold carried_out; back
  rintro ⟨w, hw, y, hy, r, hr', mi, rr, cl, gi, ho, m, hm, f, hf, ds, inv, hi, s, hs, l, hl, lo, hlo, rfl⟩
  have hr' := canada_of_ hq hr'; have hm := moved_of_ hq hm; have hl := losses_of_ hq hl
  rw [hu] at hm hl; rw [hc] at hr'
  rw [hq] at hw hy
  have hy := table_at hr hy; have hcs := (of_person hd hw).2.2.2.2
  have hf := left_ hf; rw [hm] at hf
  have hs := sponsored_wages Q hd.wrapper hs; rw [hy.paid] at hs
  have hR : canadaRates x.canada_rates = ca.rates := hd.canadaRates.symm
  have hlo : losses lo = (l.map losses).elim (losses w.carried.us_losses) id := by
    cases l <;> (revert hlo; unfold losses_out; back; rintro rfl; rfl)
  rw [elim_snd] at hf; rw [hl, elim_snd] at hlo
  have born : g.born Q = date w.born := by obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw; exact congrFun hd.born Q
  have ab : g.abroad Q = w.facts.status.resident_in_canada := by
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw; exact congrArg (·.status.residentInCanada) (congrFun hd.facts Q)
  have hi := congrArg Prod.snd (distributions_of Q hd.wrapper born ab hi)
  rw [hy.rowsUS, List.map_map] at hi
  have hi := hi.trans (congrArg (fun l => (Returns.distributionsOf g Q (invested w.carried.investment) l).2) (List.map_id (Stage.xsUS g us Paid Q)))
  obtain ⟨h1, h2, h3, h4⟩ := canada_out_ hr' ho
  rw [hR] at h2
  unfold Stage.carriedOut; rw [hcs]
  exact (Carry.mk.injEq ..).mpr ⟨hf, hi, h1, h2, hs, rfl, hlo, h3, h4⟩

omit ok hn in
theorem all_carried_out_ {o : alloc.vec.Vec taxes.returns.Carry} (run : all_carried_out x rs ur cr = .ok o) :
    Table o.val carry (Stage.carriedOut g us ca Paid (usGain g us) (caGain g ca) sales Cs) := by
  refine table_loop (List.finRange x.people.length) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  rintro ⟨out, p⟩ o; unfold all_carried_out_loop.body; back
  rintro (⟨h, c, hc', out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
  · exact ⟨⟨p.val, h⟩, c, by simp [h], hp, ho, carried_out_ hd hr hu hc rfl hc'⟩
  · exact ⟨by simpa using h, rfl⟩

end Merrillfront.Law.RustTaxes.Returned.Carrying
