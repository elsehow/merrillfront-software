module

public import Merrillfront.Law.Engine.Proof.Basis
public import Merrillfront.Law.Engine.Proof.Tables
public import Merrillfront.Law.Engine.Proof.Wide

/-!
# The Rust's year, assessed

What `returns.rs` computes of a year once it has its tables (`Tables.lean`):
each US return (`us_return`), the US returns of every group, Canada's return
of every person Canada files for, what each person carries out
(`assemble`), and the year assessed (`assess`). Each is proved to be the
specification's (`Stages`, `Returns.of`, `Engine.Input.assess`), for an
input that means something (`InputValid`), is small enough
(`Engine.Input.Small`) and describes the household and law it is read with
(`Engine.Input.Describes`).

The original assessment uses the annual source estimates. The prepared
assembly theorem also accepts assigned foreign tax credit weights and
prepared receipt and treaty rows. `SalesAnnual.lean` connects it to the
sales projection entry points under their preparation contract.

**Bounds.** A member's year is at most 2⁵⁰ in each amount, so a return of
one or two reads at most `big`; Canada's tax on a person's category's income
from a source reaches 2⁷⁶, so what a US return credits, carries back and
absorbs is bounded by 2⁷⁸ and uses the wide pieces (`Wide.lean`); and the
year's sums run over at most 2³² people, so what the year refunds and the
bases of the next year's instalments stay under 2¹²⁶.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-! ## Lists and carried tax -/

theorem sum_map_le_length_mul {α : Type} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ a ∈ l, f a ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a List.mem_cons_self
    have := ih fun b m => h b (List.mem_cons_of_mem _ m)
    rw [Nat.succ_mul]
    omega

theorem total_le_length_mul {α : Type} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ a ∈ l, f a ≤ B) :
    total l f ≤ l.length * B :=
  sum_map_le_length_mul l f B h

/-- What the year does with the members' carried tax reads each member's
income only. -/
theorem carriedOn_congr_income {P A : Type} (carried : P → Carry A) (l : List P) (jb : Bool)
    (limit : US.Category → Source → ℕ) (income income' paid : P → US.Category → Source → ℕ)
    (h : ∀ m ∈ l, income m = income' m) :
    Returns.carriedOn carried l jb limit income paid = Returns.carriedOn carried l jb limit income' paid := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [a, b], h => simp only [Returns.carriedOn, h a (by simp), h b (by simp)]
  | _ :: _ :: _ :: _, _ => rfl

/-- **What the year does with a return's members' carried tax is bounded**:
at most two entries, each absorbing at most the limit or what was carried
in, and carrying back at most what was paid. -/
theorem carriedOn_bounds {P A : Type} (carried : P → Carry A) (l : List P) (jb : Bool)
    (limit : US.Category → Source → ℕ) (income paid : P → US.Category → Source → ℕ) {B : ℕ}
    (hl : ∀ c s, limit c s ≤ B) (hc : ∀ m c s, ((carried m).foreign c s).left.sum ≤ B)
    (hp : ∀ m c s, paid m c s ≤ B) :
    (Returns.carriedOn carried l jb limit income paid).length ≤ 2 ∧
      ∀ e ∈ Returns.carriedOn carried l jb limit income paid, ∀ c s,
        (e.2 c s).2.absorbed ≤ B ∧ (e.2 c s).2.back ≤ B := by
  match l with
  | [] => simp [Returns.carriedOn]
  | [a] =>
    refine ⟨by simp [Returns.carriedOn], ?_⟩
    intro e he c s
    simp only [Returns.carriedOn, List.mem_singleton] at he
    subst he
    have := US.Carried.year_bounds ((carried a).foreign c s) ⟨limit c s, paid a c s, .credit⟩
    exact ⟨le_trans this.2.2.1 (hl c s), le_trans this.2.2.2.1 (hp a c s)⟩
  | [a, b] =>
    refine ⟨by simp [Returns.carriedOn], ?_⟩
    intro e he c s
    simp only [Returns.carriedOn, List.mem_cons, List.not_mem_nil, or_false] at he
    have := US.Carried.couple_bounds ((carried a).foreign c s) ((carried b).foreign c s)
      ⟨(US.limitShares (limit c s) (income a c s) (income b c s)).1, paid a c s, .credit⟩
      ⟨(US.limitShares (limit c s) (income a c s) (income b c s)).2, paid b c s, .credit⟩ true jb
    simp only at this
    rcases he with rfl | rfl
    · exact ⟨le_trans this.2.1.2.1 (hc a c s), le_trans this.2.1.2.2.1 (hp a c s)⟩
    · exact ⟨le_trans this.2.2.2.1 (hc b c s), le_trans this.2.2.2.2.1 (hp b c s)⟩
  | _ :: _ :: _ :: _ => simp [Returns.carriedOn]

theorem mem_carriedList {n : ℕ}
    (l : alloc.vec.Vec (Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))))
    {m : Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))} (hm : m ∈ l.val)
    (lt : m.1.val < n) :
    ((⟨m.1.val, lt⟩ : Fin n), perCategory (perSource fun x => (carried x.1, moved x.2)) m.2) ∈ carriedList n l := by
  unfold carriedList
  exact List.mem_filterMap.mpr ⟨m, hm, by simp [person, lt]⟩

theorem length_carriedList {n : ℕ}
    (l : alloc.vec.Vec (Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))))
    (hl : ∀ m ∈ l.val, m.1.val < n) : (carriedList n l).length = l.length := by
  unfold carriedList
  simp only [alloc.vec.Vec.length]
  generalize l.val = L at hl
  induction L with
  | nil => rfl
  | cons a rest ih =>
    have ha : a.1.val < n := hl a (by simp)
    have ih' := ih fun m mem => hl m (List.mem_cons_of_mem _ mem)
    rw [List.filterMap_cons, show person n a.1 = some ⟨a.1.val, ha⟩ by simp [person, ha]]
    simp only [Option.map_some, List.length_cons, ih']

theorem backsOf_le (m : Usize × taxes.us.PerCategory (taxes.PerSource (taxes.us.Carried × taxes.us.Moved))) {B : ℕ}
    (h : ∀ c s, (perSource id (perCategory id m.2 c) s).2.back.val ≤ B) : backsOf m ≤ 4 * B := by
  have h1 := h .passive .canada
  have h2 := h .passive .resourced
  have h3 := h .general .canada
  have h4 := h .general .resourced
  simp only [perCategory, perSource, id] at h1 h2 h3 h4
  unfold backsOf
  omega

/-! ## The setting -/

section Setting

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}

/-- The data the two returns read after the treaty tables have been formed. -/
structure AssemblyView (x : taxes.returns.Input) (g : Given (Fin x.people.length) ℕ)
    (ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates) where
  cad : alloc.vec.Vec taxes.Payment
  views : Stages.Views x.people.length
  caGain : Fin x.people.length → ℤ
  usd : views.us = paidS x
  samePresence : ∀ p, (views.canada p).isEmpty = (paidS x p).isEmpty
  gainLaw : ∀ p, caGain p = ca.taxed g.wrapper ((input x).canadaGains p) - Returns.donated (views.canada p) true

variable {ctx : AssemblyView x g ca}

/-- Each row of the tables, as options. -/
theorem TablesRepAt.row {cad view caGain} {y : taxes.returns.Year1} (ht : TablesRepAt x g us ca cad view caGain y) (p : Fin x.people.length) :
    ∃ a u c ug cg f ga t cp, y.paid.val[p.val]? = some a ∧ y.xs_us.val[p.val]? = some u ∧
      y.us_gain.val[p.val]? = some ug ∧ y.ca_gain.val[p.val]? = some cg ∧ y.filed.val[p.val]? = some f ∧
      y.gain_at.val[p.val]? = some ga ∧ y.treaty.val[p.val]? = some t ∧ y.canada_paid.val[p.val]? = some cp ∧
      Rep0At x g us ca cad view.canada p a u c ug cg ∧ Rep1At x g us ca view caGain p f ga t cp := by
  obtain ⟨c, r0⟩ := ht.first p
  exact ⟨_, _, c, _, _, _, _, _, _, List.getElem?_eq_getElem _, List.getElem?_eq_getElem _,
    List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, List.getElem?_eq_getElem _,
    List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, r0, ht.second p⟩

/-- Each separate limitation's tax a person carries in, added up, is at most
2⁵⁰. -/
theorem small_foreign_sum (hs : (input x).Small) (p : Fin x.people.length) (k : US.Category) (s : Source) :
    (((input x).carried p).foreign k s).left.sum ≤ 2 ^ 50 := by
  have h := small_carry hs p
  have mem : (k, s) ∈ US.groupings := by cases k <;> cases s <;> simp [US.groupings]
  have := total_le_of_mem (fun b : US.Category × Source => (((input x).carried p).foreign b.1 b.2).left.sum +
    (((input x).carried p).foreign b.1 b.2).room) mem
  simp only [Engine.Input.carrySize] at h
  simp only at this
  omega

/-- The sales adjustments leave the payment selection, realized gains and
filed Canadian returns in the preliminary tables. -/
structure FilingTablesUnchanged (base y : taxes.returns.Year1) : Prop where
  paid : y.paid = base.paid
  xsUS : y.xs_us = base.xs_us
  usGain : y.us_gain = base.us_gain
  caGain : y.ca_gain = base.ca_gain
  filed : y.filed = base.filed

/-! ## A member's year on their return -/

/-- A member's receipts with the capital gain read in the selected source. -/
def receiveWithGain (p : Fin x.people.length) (gain : Source) : US.Received :=
  Returns.usReceived g (year := (input x).year) p (Stages.xsUS g us (paidS x) p) (usGainS x g us p) gain
    ((input x).carried p).investment (Returns.contributedTo g.wrapper (paidS x p) .ira)
    ((input x).carried p).sponsorWages ((input x).carried p).usLosses (Returns.givenOf (paidS x p) true)

theorem received_of_with_gain_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {base y : taxes.returns.Year1} (ht : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain base)
    (same : FilingTablesUnchanged base y) (p : Usize) (lt : p.val < x.people.length)
    (gainLength : y.gain_at.length = x.people.length) :
    taxes.returns.received_of x y p ⦃ r =>
      receivedValid r ∧ usReceivedWithin big r ∧ usReceivedWithin (2 ^ 50) r ∧
      received r = receiveWithGain (g := g) (us := us) ⟨p.val, lt⟩
        (source (y.gain_at.val[p.val]'(by change p.val < y.gain_at.length; rw [gainLength]; exact lt))) ⦄ := by
  have hb : (2 : ℕ) ^ 50 ≤ big := by simp [big]
  have gw : g.wrapper = wrappers x.wrappers := hd.wrapper
  let P : Fin x.people.length := ⟨p.val, lt⟩
  obtain ⟨a, u, c, ug, cg, f, ga, t, cp, ha, hu, hug, -, -, -, -, -, rep, -⟩ := ht.row P
  rw [← same.paid] at ha
  rw [← same.xsUS] at hu
  rw [← same.usGain] at hug
  obtain ⟨alt, ha⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨ult, hu⟩ := List.getElem?_eq_some_iff.mp hu
  obtain ⟨glt, hug⟩ := List.getElem?_eq_some_iff.mp hug
  have galt : p.val < y.gain_at.length := by rw [gainLength]; exact lt
  unfold taxes.returns.received_of
  step with alloc.vec.Vec.index_usize_spec y.paid p alt as ⟨a', a'_eq⟩
  rw [ha] at a'_eq
  subst a'_eq
  step with contributed_to_spec (personOr x.people.length P) x.paid x.wrappers a' .Ira rep.range
    (le_trans (Rep0.paidTotal rep hs) hb) 0#usize as ⟨contributed, contributed_eq⟩
  have contributed_eq' : contributed.val = Returns.contributedTo g.wrapper (paidS x P) .ira := by
    rw [contributed_eq, List.drop_zero, gw, ← rep.paid]; rfl
  step with given_of_spec (personOr x.people.length P) x.paid a' true rep.range
    (le_trans (Rep0.paidTotal rep hs) hb) 0#usize as ⟨cash, cash_eq⟩
  have cash_eq' : cash.val = Returns.givenOf (paidS x P) true := by
    rw [cash_eq, List.drop_zero, ← rep.paid]; rfl
  step with alloc.vec.Vec.index_usize_spec y.xs_us p ult as ⟨u', u'_eq⟩
  rw [hu] at u'_eq
  subst u'_eq
  step with alloc.vec.Vec.index_usize_spec y.us_gain p glt as ⟨ug', ug'_eq⟩
  rw [hug] at ug'_eq
  subst ug'_eq
  step with alloc.vec.Vec.index_usize_spec y.gain_at p galt as ⟨ga', ga'_eq⟩
  subst ga'_eq
  have plt : P.val < x.people.val.length := by simp
  have mem : x.people.val[P.val]'plt ∈ x.people.val := List.getElem_mem _
  have hperson : x.people.val[p.val]? = some (x.people.val[P.val]'plt) := List.getElem?_eq_getElem plt
  have small := small_born hv hs P
  have inv := small_investment hs P
  have gle : ug'.val.natAbs ≤ 2 ^ 50 := by
    have := usGainS_le (g := g) (us := us) hs P; rw [rep.usGain]; omega
  have gmin : I128.min < ug'.val := by
    have : -(2 ^ 50 : ℤ) ≤ ug'.val := by omega
    scalar_tac
  have cle : contributed.val ≤ 2 ^ 50 := by
    rw [contributed_eq']; exact le_trans (contributedTo_le _ _ _) (small_paidS hs P)
  have lle := small_losses hs P
  have fits := Rep0.usFits rep hs
  have cashle : cash.val ≤ 2 ^ 50 := by
    rw [cash_eq']; exact le_trans (givenOf_le _ _) (small_paidS hs P)
  have fx := small_currency hs P
  have st := small_short hs P
  step with us_received_spec (personOr x.people.length P) g P x p (x.people.val[P.val]'plt) hperson
    (hd.currencyLoss P) (hd.currencyGain P) ⟨by omega, by omega⟩
    (hd.shortGain P) (hd.shortLoss P) ⟨by omega, by omega⟩
    (by show (g.facts P).status.residentInCanada = _; rw [hd.facts]; rfl)
    gw (by rw [hd.born]; rfl) (hv.born _ mem) small inv u' rep.usPlaced (by omega)
    (small_paymentOk hv hs) ug' (y.gain_at.val[p.val]'galt) contributed gmin (by omega) (by omega)
    ⟨by omega, by omega⟩ cash (by omega)
    as ⟨r, valid, within, r_eq⟩
  refine ⟨valid, within, ?_, ?_⟩
  · refine received_within g P r _ _ _ _ _ _ _ _ within r_eq ?_ gle cle ⟨lle.1, lle.2.1⟩ cashle
      ⟨(hd.currencyLoss P).trans_le fx.1, (hd.currencyGain P).trans_le fx.2⟩
      ⟨(hd.shortGain P).trans_le st.1, (hd.shortLoss P).trans_le st.2⟩
    show total (itemsAs (personOr x.people.length P) x.paid u') (fun e => e.1.amount) ≤ _
    rw [itemsAs, total_itemsOf (personOr x.people.length P) x.paid u'.val (·.1)]
    exact fits
  · rw [r_eq, rep.xsUS, rep.usGain, contributed_eq', cash_eq']
    rfl

theorem received_of_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1} (ht : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain y) (p : Usize) (lt : p.val < x.people.length) :
    taxes.returns.received_of x y p ⦃ r =>
      receivedValid r ∧ usReceivedWithin big r ∧ usReceivedWithin (2 ^ 50) r ∧
      received r = Stages.At.received g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried
        ⟨p.val, lt⟩ ⦄ := by
  apply WP.spec_mono (received_of_with_gain_spec hv hs hd ht ⟨rfl, rfl, rfl, rfl, rfl⟩ p lt ht.gain_at_len)
  rintro r ⟨valid, within, small, eq⟩
  refine ⟨valid, within, small, ?_⟩
  let person : Fin x.people.length := ⟨p.val, lt⟩
  have fromTable := (ht.second person).gainAt
  rw [eq, fromTable]
  simp only [receiveWithGain, Stages.At.received, ctx.usd]
  rfl

/-! ## One group's US return -/

theorem us_return_loop0_spec (n : Usize) :
    taxes.returns.us_return_loop0 (alloc.vec.Vec.new _) n 0#usize ⦃ each =>
      each.length = n.val ∧ ∀ t ∈ each.val, totals t = US.Totals.zero ⦄ := by
  unfold taxes.returns.us_return_loop0
  apply loop.spec_decr_nat (measure := fun (_, i) => n.val - i.val)
    (inv := fun (each, i) => i.val ≤ n.val ∧ each.length = i.val ∧ ∀ t ∈ each.val, totals t = US.Totals.zero)
  · rintro ⟨each, i⟩ ⟨le, len, zero⟩
    simp only
    unfold taxes.returns.us_return_loop0.body
    split
    · have lt : i.val < n.val := by scalar_tac
      step with us_zero_spec as ⟨t, t_eq⟩
      have room : each.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec each t room as ⟨each1, each1_eq⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · simp only [alloc.vec.Vec.length, each1_eq, List.length_append, List.length_singleton] at len ⊢; omega
      · intro t' mem
        rw [each1_eq] at mem
        rcases List.mem_append.mp mem with m | m
        · exact zero t' m
        · simp only [List.mem_singleton] at m; rw [m]; exact t_eq
    · have all : i.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨by omega, zero⟩
  · simp

/-- **Each member's year, and what it adds to the return**, in the table of
every person's totals, which is nothing for one not on the return. -/
theorem us_return_loop1_with_spec (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1}
    (receipt : Fin x.people.length → US.Received)
    (ready : ∀ p : Usize, ∀ h : p.val < x.people.length, taxes.returns.received_of x y p ⦃ r =>
      receivedValid r ∧ usReceivedWithin big r ∧ usReceivedWithin (2 ^ 50) r ∧ received r = receipt ⟨p.val, h⟩ ⦄) (members : alloc.vec.Vec Usize)
    (hm : ∀ m ∈ members.val, m.val < x.people.length) (each : alloc.vec.Vec taxes.us.Totals)
    (elen : each.length = x.people.length) (ezero : ∀ t ∈ each.val, totals t = US.Totals.zero) :
    taxes.returns.us_return_loop1 x.year x.people x.wrappers x.joint x.joint_before x.us_shelters
      x.canada_shelters x.us_figures x.canada_rates x.paid y members (alloc.vec.Vec.new _) each 0#usize ⦃ r =>
      r.1 = x.us_figures ∧ r.2.2.length = x.people.length ∧
      (∀ q : Fin x.people.length, ∃ t, r.2.2.val[q.val]? = some t ∧ usTotalsWithin memberBound (totals t) ∧
        (∀ m ∈ members.val, m.val = q.val → totals t = US.Received.totals us.rates.limits
          (receipt q))) ∧
      r.2.1.val.filterMap (fun m => (person x.people.length m.1).map (·, received m.2)) =
        (members.val.filterMap (person x.people.length)).map
          (fun m => (m, receipt m)) ∧
      (∀ m ∈ r.2.1.val, m.1.val < x.people.length ∧ receivedValid m.2) ⦄ := by
  unfold taxes.returns.us_return_loop1
  apply loop.spec_decr_nat (measure := fun (_, _, i) => members.length - i.val)
    (inv := fun (years, each1, i) => i.val ≤ members.length ∧ years.length = i.val ∧
      each1.length = x.people.length ∧
      (∀ q : Fin x.people.length, ∃ t, each1.val[q.val]? = some t ∧ usTotalsWithin memberBound (totals t) ∧
        (∀ m ∈ members.val.take i.val, m.val = q.val → totals t = US.Received.totals us.rates.limits
          (receipt q))) ∧
      years.val.filterMap (fun m => (person x.people.length m.1).map (·, received m.2)) =
        ((members.val.take i.val).filterMap (person x.people.length)).map
          (fun m => (m, receipt m)) ∧
      (∀ m ∈ years.val, m.1.val < x.people.length ∧ receivedValid m.2))
  · rintro ⟨years, each1, i⟩ ⟨le, ylen, elen1, rows, yeq, yok⟩
    simp only
    unfold taxes.returns.us_return_loop1.body
    dsimp only
    split
    · have lt : i.val < members.length := by scalar_tac
      have lt' : i.val < members.val.length := by simpa using lt
      step with alloc.vec.Vec.index_usize_spec members i lt as ⟨m, m_eq⟩
      have mmem : m ∈ members.val := by rw [m_eq]; exact List.getElem_mem _
      have mlt := hm m mmem
      step with ready m mlt as ⟨r1, valid, within, within50, r1_eq⟩
      step with member_totals_spec x.us_figures.limits r1 valid (small_usFigures hs).limits within as ⟨t, t_eq⟩
      have mlt' : m.val < each1.length := by rw [elen1]; exact mlt
      step with alloc.vec.Vec.index_mut_usize_spec each1 m mlt' as ⟨c0, back, c0_eq, back_eq⟩
      subst back_eq
      have room : years.length < Usize.max := by have := members.property; scalar_tac
      step with alloc.vec.Vec.push_spec years (m, r1) room as ⟨years1, years1_eq⟩
      step as ⟨i1, i1_eq⟩
      have take_eq : members.val.take i1.val = members.val.take i.val ++ [m] := by
        rw [i1_eq, List.take_succ_eq_append_getElem lt', ← m_eq]
      have tot : totals t = US.Received.totals us.rates.limits
          (receipt ⟨m.val, mlt⟩) := by
        rw [t_eq, limits_eq hd, r1_eq]
      have tw : usTotalsWithin memberBound (totals t) := by
        rw [t_eq]; exact us_received_totals_within _ r1 valid within50
      refine ⟨by omega, ?_, by rw [length_vec_set]; exact elen1, fun q => ?_, ?_, ?_, by omega⟩
      · simp only [alloc.vec.Vec.length, years1_eq, List.length_append, List.length_singleton] at ylen ⊢; omega
      · by_cases h : m.val = q.val
        · refine ⟨t, by rw [getElem?_vec_set _ _ _ _ mlt']; simp [h], tw, fun _ _ _ => ?_⟩
          have : q = ⟨m.val, mlt⟩ := Fin.ext h.symm
          rw [this]; exact tot
        · obtain ⟨t0, h0, w0, i0⟩ := rows q
          refine ⟨t0, by rw [getElem?_vec_set _ _ _ _ mlt']; simp [h]; exact h0, w0, fun m' mem' eq' => ?_⟩
          rw [take_eq] at mem'
          rcases List.mem_append.mp mem' with old | new
          · exact i0 m' old eq'
          · simp only [List.mem_singleton] at new
            subst new
            exact absurd eq' h
      · rw [years1_eq, take_eq, List.filterMap_append, List.filterMap_append, List.map_append, yeq]
        simp [person, mlt, r1_eq]
      · intro e emem
        rw [years1_eq] at emem
        rcases List.mem_append.mp emem with old | new
        · exact yok e old
        · simp only [List.mem_singleton] at new
          subst new
          exact ⟨mlt, valid⟩
    · have all : i.val = members.length := by scalar_tac
      have tk : members.val.take i.val = members.val := by rw [all]; simp
      simp only [WP.spec_ok]
      rw [tk] at rows yeq
      exact ⟨trivial, elen1, rows, yeq, yok⟩
  · refine ⟨by simp, by simp, elen, fun q => ?_, by simp, by simp⟩
    have qlt : q.val < each.val.length := by
      have := q.isLt; have e : each.val.length = x.people.length := elen; omega
    refine ⟨each.val[q.val], List.getElem?_eq_getElem qlt, ?_, fun m mem _ => by simp at mem⟩
    rw [ezero _ (List.getElem_mem qlt)]
    exact usTotalsWithin_zero.mono (Nat.zero_le _)

theorem us_return_loop1_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1} (ht : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain y) (members : alloc.vec.Vec Usize)
    (hm : ∀ m ∈ members.val, m.val < x.people.length) (each : alloc.vec.Vec taxes.us.Totals)
    (elen : each.length = x.people.length) (ezero : ∀ t ∈ each.val, totals t = US.Totals.zero) :
    taxes.returns.us_return_loop1 x.year x.people x.wrappers x.joint x.joint_before x.us_shelters
      x.canada_shelters x.us_figures x.canada_rates x.paid y members (alloc.vec.Vec.new _) each 0#usize ⦃ r =>
      r.1 = x.us_figures ∧ r.2.2.length = x.people.length ∧
      (∀ q : Fin x.people.length, ∃ t, r.2.2.val[q.val]? = some t ∧ usTotalsWithin memberBound (totals t) ∧
        (∀ m ∈ members.val, m.val = q.val → totals t = US.Received.totals us.rates.limits
          (Stages.At.received g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried q))) ∧
      r.2.1.val.filterMap (fun m => (person x.people.length m.1).map (·, received m.2)) =
        (members.val.filterMap (person x.people.length)).map
          (fun m => (m, Stages.At.received g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried m)) ∧
      (∀ m ∈ r.2.1.val, m.1.val < x.people.length ∧ receivedValid m.2) ⦄ :=
  us_return_loop1_with_spec hs hd _ (received_of_spec hv hs hd ht) members hm each elen ezero

/-- **The treaty's credits of a return's members**, added up. -/
theorem us_return_loop2_with_spec {y : taxes.returns.Year1}
    (creditOf : Fin x.people.length → Kind → ℕ)
    (treatyLen : y.treaty.length = x.people.length)
    (creditRead : ∀ p : Fin x.people.length, let row := y.treaty.val[p.val]'(by change p.val < y.treaty.length; rw [treatyLen]; exact p.isLt)
      row.wages.val = creditOf p .wages ∧ row.dividends.val = creditOf p .dividends ∧ row.pensions.val = creditOf p .pensions)
    (creditSmall : ∀ p, creditOf p .wages ≤ 4 * big ∧
      creditOf p .dividends ≤ 4 * big ∧ creditOf p .pensions ≤ 4 * big)
    (members : alloc.vec.Vec Usize)
    (hm : ∀ m ∈ members.val, m.val < x.people.length) (hlen : members.length ≤ 2) :
    taxes.returns.us_return_loop2 y members 0#u128 0#usize ⦃ credit =>
      credit.val = total (members.val.filterMap (person x.people.length))
        (fun m => total Returns.fromUS (creditOf m)) ⦄ := by
  have hbig := us_big_eq
  rw [returns_total_members]
  generalize hG : (fun m : Usize => (person x.people.length m).elim 0 (fun q => total Returns.fromUS
    (creditOf q))) = G
  have Gv : ∀ m (mlt : m.val < x.people.length), G m = total Returns.fromUS
      (creditOf ⟨m.val, mlt⟩) := by
    intro m mlt; rw [← hG]; simp [person, mlt]
  have Gle : ∀ m ∈ members.val, G m ≤ 12 * big := by
    intro m mem
    have mlt := hm m mem
    rw [Gv m mlt]
    have ⟨_, _, _⟩ := creditSmall ⟨m.val, mlt⟩
    simp only [total, Returns.fromUS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have sumle : (members.val.map G).sum ≤ 24 * big := by
    have := sum_map_le_length_mul members.val G _ Gle
    have : members.val.length ≤ 2 := by simpa using hlen
    nlinarith
  unfold taxes.returns.us_return_loop2
  apply loop.spec_decr_nat (measure := fun (_, i) => members.length - i.val)
    (inv := fun (acc, i) => i.val ≤ members.length ∧ acc.val = ((members.val.take i.val).map G).sum)
  · rintro ⟨acc, i⟩ ⟨le, acc_eq⟩
    simp only
    unfold taxes.returns.us_return_loop2.body
    dsimp only
    split
    · have lt : i.val < members.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨m, m_eq⟩
      have mem : m ∈ members.val := by rw [m_eq]; exact List.getElem_mem _
      have mlt := hm m mem
      have tlt : m.val < y.treaty.length := by rw [treatyLen]; exact mlt
      step with alloc.vec.Vec.index_usize_spec _ _ tlt as ⟨fu, fu_eq⟩
      obtain ⟨fw, fd, fp⟩ := creditRead ⟨m.val, mlt⟩
      rw [← fu_eq] at fw fd fp
      have fle := creditSmall ⟨m.val, mlt⟩
      rw [← fw, ← fd, ← fp] at fle
      step with from_us_total_spec fu (by scalar_tac) as ⟨i3, i3_eq⟩
      have hGm : i3.val = G m := by
        rw [i3_eq, Gv m mlt, fw, fd, fp]
        simp [total, Returns.fromUS]
      have next := returns_sum_take_succ members.val G i.val lt
      rw [← m_eq] at next
      have := returns_sum_take_le members.val G (i.val + 1)
      step as ⟨acc1, acc1_eq⟩
      step as ⟨i4, i4_eq⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [acc1_eq, i4_eq, next, acc_eq, hGm]
    · have all : i.val = members.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [acc_eq, all]
      simp
  · simp

theorem us_return_loop2_spec {y : taxes.returns.Year1} (ht : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain y) (members : alloc.vec.Vec Usize)
    (hm : ∀ m ∈ members.val, m.val < x.people.length) (hlen : members.length ≤ 2) :
    taxes.returns.us_return_loop2 y members 0#u128 0#usize ⦃ credit =>
      credit.val = total (members.val.filterMap (person x.people.length))
        (fun m => total Returns.fromUS (Stages.At.treaty g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried m)) ⦄ := by
  refine us_return_loop2_with_spec _ ht.treaty_len (fun p => ?_) (fun p => ?_) members hm hlen
  · have row := ht.second p
    exact ⟨row.wages, row.dividends, row.pensions⟩
  · have row := ht.second p
    obtain ⟨w, d, p'⟩ := row.treatyLe
    rw [row.wages] at w
    rw [row.dividends] at d
    rw [row.pensions] at p'
    exact ⟨w, d, p'⟩

theorem totalsAt_members {n : ℕ} (each : alloc.vec.Vec taxes.us.Totals) (F : Fin n → US.Totals) :
    ∀ l : List Usize, (hl : ∀ m ∈ l, m.val < n) →
      (∀ m (mem : m ∈ l), ∃ t, each.val[m.val]? = some t ∧ totals t = F ⟨m.val, hl m mem⟩) →
      totalsAt each l = (l.filterMap (person n)).map F
  | [], _, _ => rfl
  | m :: rest, hl, h => by
    have hm := hl m List.mem_cons_self
    obtain ⟨t, ht, tF⟩ := h m List.mem_cons_self
    have ih := totalsAt_members each F rest (fun m' mem => hl m' (List.mem_cons_of_mem _ mem))
      (fun m' mem => h m' (List.mem_cons_of_mem _ mem))
    have : totalsAt each (m :: rest) = totals t :: totalsAt each rest := by
      simp [totalsAt, ht]
    rw [this, ih, List.filterMap_cons, show person n m = some ⟨m.val, hm⟩ by simp [person, hm]]
    simp [tF]

/-- What the Rust's US return satisfies beyond what it means: every person
it names among the `n` people, every member's year needing no clamping, each
entry of the members' carried tax ten years long, at most two entries, what
they carry back at most 2⁸⁰, and each part of its tax at most sixteen times
`big`. -/
structure UsReturnOk (n : ℕ) (u : taxes.returns.UsReturn) : Prop where
  members : ∀ m ∈ u.members.val, m.val < n
  years : ∀ m ∈ u.years.val, m.1.val < n ∧ receivedValid m.2
  carried : ∀ m ∈ u.carried.val, m.1.val < n ∧ ∀ k s, (perSource id (perCategory id m.2 k) s).1.left.length = 10
  carriedLen : u.carried.length ≤ 2
  backs : ∀ m ∈ u.carried.val, backsOf m ≤ 2 ^ 80
  losses : ∀ m ∈ u.losses.val, m.1.val < n
  owed : u.owed.regular.val ≤ 16 * big ∧ u.owed.minimum.val ≤ 16 * big ∧ u.owed.niit.val ≤ 16 * big ∧
    u.owed.additional.val ≤ 16 * big

/-! ## US returns with prepared sales weights -/

/-- The US-facing rows the annual preparation supplies. The receipts and
credit amounts may differ from the preliminary annual estimate. -/
structure USRows (x : taxes.returns.Input) (y : taxes.returns.Year1)
    (receipt : Fin x.people.length → US.Received)
    (paid : Fin x.people.length → US.Category → Source → ℕ)
    (treaty : Fin x.people.length → Kind → ℕ) : Prop where
  received : ∀ p : Usize, ∀ h : p.val < x.people.length, taxes.returns.received_of x y p ⦃ r =>
    receivedValid r ∧ usReceivedWithin big r ∧ usReceivedWithin (2 ^ 50) r ∧ received r = receipt ⟨p.val, h⟩ ⦄
  paidLength : y.canada_paid.length = x.people.length
  paidRead : ∀ p : Fin x.people.length, baskets (y.canada_paid.val[p.val]'(by change p.val < y.canada_paid.length; rw [paidLength]; exact p.isLt)) = paid p
  paidBound : ∀ p c s, paid p c s ≤ 2 ^ 76
  treatyLength : y.treaty.length = x.people.length
  treatyRead : ∀ p : Fin x.people.length, let row := y.treaty.val[p.val]'(by change p.val < y.treaty.length; rw [treatyLength]; exact p.isLt)
    row.wages.val = treaty p .wages ∧ row.dividends.val = treaty p .dividends ∧ row.pensions.val = treaty p .pensions
  treatyBound : ∀ p, treaty p .wages ≤ 4 * big ∧ treaty p .dividends ≤ 4 * big ∧ treaty p .pensions ≤ 4 * big

/-- The source weights supplied to the assembler. Only the foreign
credit basis changes when an assignment is supplied. -/
def memberTotalsWith {n : ℕ} (receipt : Fin n → US.Received) (limits : US.Limits)
    (weights : Option ((Fin n → US.Category → Source → ℕ) × (Fin n → US.Category → Source → ℕ))) (p : Fin n) :
    US.Totals :=
  let t := (receipt p).totals limits
  match weights with
  | none => t
  | some w => { t with foreign := w.1 p, preferredIn := w.2 p }

/-- The Rust source weights and preferential cells, read: the foreign credit basis and the gross income
§1(h) taxes, by person, category and source. -/
structure WeightsRep (n : ℕ) (rust : Option (alloc.vec.Vec Weights × alloc.vec.Vec Weights))
    (weights : Option ((Fin n → US.Category → Source → ℕ) × (Fin n → US.Category → Source → ℕ))) : Prop where
  read : match rust, weights with
    | none, none => True
    | some v, some w => ∃ len : v.1.length = n, ∃ plen : v.2.length = n,
        ∀ p : Fin n, baskets (v.1.val[p.val]'(by change p.val < v.1.length; rw [len]; exact p.isLt)) = w.1 p ∧
          baskets (v.2.val[p.val]'(by change p.val < v.2.length; rw [plen]; exact p.isLt)) = w.2 p
    | _, _ => False
  bound : ∀ w, weights = some w → ∀ p c s, w.1 p c s ≤ memberBound ∧ w.2 p c s ≤ memberBound

/-- Rewrite just the credit bases for the members of the filing group.
Rows outside the group retain the smallness bound used by the carry code. -/
private theorem assigned_totals_spec {receipt : Fin x.people.length → US.Received}
    (members : alloc.vec.Vec Usize) (hm : ∀ m ∈ members.val, m.val < x.people.length)
    (each : alloc.vec.Vec taxes.us.Totals) (len : each.length = x.people.length)
    (rows : ∀ q : Fin x.people.length, ∃ t, each.val[q.val]? = some t ∧ usTotalsWithin memberBound (totals t) ∧
      (∀ m ∈ members.val, m.val = q.val → totals t = (receipt q).totals us.rates.limits))
    (assigned : Option (alloc.vec.Vec Weights × alloc.vec.Vec Weights))
    (weights : Option ((Fin x.people.length → US.Category → Source → ℕ) × (Fin x.people.length → US.Category → Source → ℕ)))
    (rep : WeightsRep x.people.length assigned weights) :
    (match assigned with
      | none => .ok each
      | some v =>
        let (b, q) := v
        taxes.returns.assign_basis each members b q) ⦃ r =>
      r.length = x.people.length ∧
      ∀ q : Fin x.people.length, ∃ t, r.val[q.val]? = some t ∧ usTotalsWithin memberBound (totals t) ∧
        (∀ m ∈ members.val, m.val = q.val → totals t = memberTotalsWith receipt us.rates.limits weights q) ⦄ := by
  cases assigned <;> cases weights
  · simpa only [WP.spec_ok, memberTotalsWith] using And.intro len rows
  · exact rep.read.elim
  · exact rep.read.elim
  rename_i v w
  obtain ⟨wlen, plen, wread⟩ := rep.read
  obtain ⟨vb, vq⟩ := v
  simp only
  step with assign_basis_spec each members vb vq (len.trans wlen.symm) (len.trans plen.symm) (by rwa [len])
    as ⟨result, rlen, rread⟩
  refine ⟨rlen.trans len, fun q => ?_⟩
  obtain ⟨t, ht, tSmall, tRead⟩ := rows q
  have qlt : q.val < each.length := by rw [len]; exact q.isLt
  have wlt : q.val < vb.length := by rw [wlen]; exact q.isLt
  have plt : q.val < vq.length := by rw [plen]; exact q.isLt
  have index := rread q.val qlt wlt plt
  have tAt : each.val[q.val] = t := by simpa [List.getElem?_eq_getElem qlt] using ht
  rw [tAt] at index
  by_cases used : q.val ∈ members.val.map (·.val)
  · simp only [updated, used, ↓reduceIte] at index
    refine ⟨_, index, ?_, ?_⟩
    · have bounded : ∀ c s, baskets vb.val[q.val] c s ≤ memberBound := by
        intro c s
        rw [(wread q).1]
        exact (rep.bound w rfl q c s).1
      have boundedP : ∀ c s, baskets vq.val[q.val] c s ≤ memberBound := by
        intro c s
        rw [(wread q).2]
        exact (rep.bound w rfl q c s).2
      exact ⟨tSmall.wages, tSmall.ordinary, tSmall.preferred, tSmall.benefits, tSmall.exempt,
        tSmall.contributions, tSmall.investment, tSmall.early, tSmall.aged, bounded, tSmall.short,
        tSmall.long, tSmall.cash, tSmall.currencyLoss, boundedP⟩
    · intro m mem h
      have old := tRead m mem h
      change { (totals t) with foreign := baskets vb.val[q.val], preferredIn := baskets vq.val[q.val] } = _
      rw [old, (wread q).1, (wread q).2]
      rfl
  · simp only [updated, used, ↓reduceIte] at index
    exact ⟨t, index, tSmall, fun m mem h => (used (by rw [← h]; exact List.mem_map_of_mem mem)).elim⟩

/-- Starting from prepared receipts, treaty amounts and source weights,
file the adjusted US return and carry the applicable credits and losses. -/
theorem us_return_prepared_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1} (members : alloc.vec.Vec Usize) (fl : taxes.us.Filing)
    (hm : ∀ m ∈ members.val, m.val < x.people.length) (hlen : members.length ≤ 2)
    (receipt : Fin x.people.length → US.Received)
    (paid : Fin x.people.length → US.Category → Source → ℕ) (treaty : Fin x.people.length → Kind → ℕ)
    (rowsRead : USRows x y receipt paid treaty)
    (assigned : Option (alloc.vec.Vec Weights × alloc.vec.Vec Weights))
    (weights : Option ((Fin x.people.length → US.Category → Source → ℕ) × (Fin x.people.length → US.Category → Source → ℕ)))
    (weightsRep : WeightsRep x.people.length assigned weights) :
    taxes.returns.us_return x y members fl assigned ⦃ u =>
      usReturn x.people.length u = Stages.At.usReturnPrepared g us (input x).carried receipt
        (memberTotalsWith receipt us.rates.limits weights) paid treaty (groupAs x.people.length (members, fl)) ∧
        UsReturnOk x.people.length u ⦄ := by
  have hbig := us_big_eq
  have hw := wide_eq
  unfold taxes.returns.us_return
  step with us_return_loop0_spec (alloc.vec.Vec.len x.people) as ⟨each, elen, ezero⟩
  step with us_return_loop1_with_spec hs hd receipt rowsRead.received members hm each elen ezero
    as ⟨f, years, baseRows, f_eq, baseLen, baseRead, yeq, yok⟩
  subst f_eq
  refine WP.spec_bind (assigned_totals_spec (us := us) members hm baseRows baseLen baseRead
    assigned weights weightsRep) ?_
  rintro each1 ⟨e1len, rows⟩
  let memberTotals := memberTotalsWith receipt us.rates.limits weights
  have e1len' : each1.val.length = x.people.length := e1len
  have F : ∀ m (mem : m ∈ members.val), ∃ t, each1.val[m.val]? = some t ∧ totals t =
      memberTotals ⟨m.val, hm m mem⟩ := by
    intro m mem
    obtain ⟨t, h1, -, h3⟩ := rows ⟨m.val, hm m mem⟩
    exact ⟨t, h1, h3 m mem rfl⟩
  have hT := totalsAt_members each1 memberTotals members.val hm F
  have within : usTotalsWithin big ((totalsAt each1 members.val).foldr US.Totals.add US.Totals.zero) := by
    rw [hT]
    refine groupTotals_within _ ?_ fun t tmem => ?_
    · simp only [List.length_map]
      exact le_trans (List.length_filterMap_le _ _) (by simpa using hlen)
    · obtain ⟨q, qmem, rfl⟩ := List.mem_map.mp tmem
      obtain ⟨t', h1, h2, h3⟩ := rows q
      obtain ⟨m, mem, hmq⟩ : ∃ m ∈ members.val, m.val = q.val :=
        (mem_filterMap_person members.val q.val q.isLt).mp qmem
      show usTotalsWithin memberBound (memberTotalsWith receipt us.rates.limits weights q)
      rw [← h3 m mem hmq]; exact h2
  step with totals_of_spec each1 members (fun m mem => by rw [e1len]; exact hm m mem) within 0#usize as ⟨t, t_eq⟩
  rw [List.drop_zero] at t_eq
  have small : usTotalsWithin big (totals t) := by rw [t_eq]; exact within
  have hT' : ((members.val.filterMap (person x.people.length)).map memberTotals).foldr US.Totals.add US.Totals.zero = totals t := by
    rw [t_eq, hT]
  step with regular_tax_spec x.us_figures fl t us.rates hd.usFigures hv.figures (small_usFigures hs) small
    as ⟨regular, regular_eq⟩
  step with limit_spec x.us_figures fl t us.rates hd.usFigures hv.figures (small_usFigures hs) small
    as ⟨lim, lw, li⟩
  have hlimB : ∀ k s, baskets lim.income k s ≤ 16 * big := fun k s => by
    rw [li]
    exact le_trans (us_limitIncome_le _ _ _ _ k s)
      (le_trans (us_taxableIncome_le _ _ _) (le_trans (us_agi_le _ small) (by omega)))
  have hr : regular.val ≤ 4 * big := by
    rw [regular_eq]; exact le_trans (us_regularTax_le _ _ _) (le_trans (us_taxableIncome_le _ _ _) (us_agi_le _ small))
  have hinc : ∀ (p : Fin x.people.length) k s,
      baskets (each1.val[p.val]'(by rw [e1len']; exact p.isLt)).foreign k s ≤ 16 * big := by
    intro p k s
    obtain ⟨t0, h0, w0, -⟩ := rows p
    obtain ⟨_, h0⟩ := List.getElem?_eq_some_iff.mp h0
    rw [h0]
    have := w0.foreign k s
    simp only [memberBound, totals] at this
    omega
  have hcp := rowsRead.paidBound
  step with carried_on_wide_spec x y members each1 regular lim (n := x.people.length) (input x).carried
    (fun p => baskets (each1.val[p.val]'(by rw [e1len']; exact p.isLt)).foreign)
    (paid)
    le_rfl (by rw [e1len]) rowsRead.paidLength.symm.le hm (fun p => rfl)
    (fun p k s => (hv.carried _ (List.getElem_mem _)).1 k s) (fun p => rfl) rowsRead.paidRead
    (fun p k s => le_trans (small_foreign_sum hs p k s) (by simp [big]))
    hinc (fun p k s => le_trans (hcp p k s) (by simp [wide])) (by omega) hlimB
    as ⟨carried, c_eq, c_ok⟩
  -- What the year does with the members' carried tax is bounded.
  have bounds : (carriedList x.people.length carried).length ≤ 2 ∧
      ∀ e ∈ carriedList x.people.length carried, ∀ c s, (e.2 c s).2.absorbed ≤ 2 ^ 78 ∧ (e.2 c s).2.back ≤ 2 ^ 78 := by
    rw [c_eq]
    exact carriedOn_bounds _ _ _ _ _ _ (B := 2 ^ 78) (fun c s => le_trans (limitOf_le _ _ _ _ _) (by omega))
      (fun m c s => le_trans (small_foreign_sum hs m c s) (by norm_num))
      (fun m c s => le_trans (paidOf_le _ (hcp m) c s) (by norm_num))
  have fitsPaid : ∀ c s, total (members.val.filterMap (person x.people.length))
      (paid · c s) ≤ 2 ^ 77 := by
    intro c s
    refine le_trans (total_le_length_mul _ _ (2 ^ 76) fun p _ => hcp p c s) ?_
    have := le_trans (List.length_filterMap_le (person x.people.length) members.val) (by simpa using hlen)
    have : (members.val.filterMap (person x.people.length)).length * 2 ^ 76 ≤ 2 * 2 ^ 76 :=
      Nat.mul_le_mul_right _ this
    omega
  have fitsAbsorbed : ∀ c s, total (carriedList x.people.length carried) (fun e => (e.2 c s).2.absorbed) ≤ 2 ^ 79 := by
    intro c s
    refine le_trans (total_le_length_mul _ _ (2 ^ 78) fun e me => (bounds.2 e me c s).1) ?_
    have : (carriedList x.people.length carried).length * 2 ^ 78 ≤ 2 * 2 ^ 78 := Nat.mul_le_mul_right _ bounds.1
    omega
  step with paid_sources_wide_spec y members carried .Passive
    (paid)
    rowsRead.paidLength.symm.le hm (fun m mem => (c_ok m mem).1)
    rowsRead.paidRead (fun s => le_trans (fitsPaid _ s) (by simp [wide]))
    (fun s => le_trans (fitsAbsorbed _ s) (by simp [wide])) as ⟨ps, ps_eq⟩
  step with paid_sources_wide_spec y members carried .General
    (paid)
    rowsRead.paidLength.symm.le hm (fun m mem => (c_ok m mem).1)
    rowsRead.paidRead (fun s => le_trans (fitsPaid _ s) (by simp [wide]))
    (fun s => le_trans (fitsAbsorbed _ s) (by simp [wide])) as ⟨ps1, ps1_eq⟩
  step with us_return_loop2_with_spec treaty rowsRead.treatyLength rowsRead.treatyRead rowsRead.treatyBound members hm hlen as ⟨credit, credit_eq⟩
  step with copy_members_spec members as ⟨v, v_eq⟩
  have paidSmall : usBasketsWithin wide { passive := ps, general := ps1 } := by
    have h1 := fun s => ps_eq s
    have h2 := fun s => ps1_eq s
    have b1 := fun s => fitsPaid .passive s
    have b2 := fun s => fitsPaid .general s
    have b3 := fun s => fitsAbsorbed .passive s
    have b4 := fun s => fitsAbsorbed .general s
    simp only [category] at h1 h2
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · have := h1 .us; have := b1 .us; have := b3 .us; simp only [amounts, perSource] at *; omega
    · have := h1 .canada; have := b1 .canada; have := b3 .canada; simp only [amounts, perSource] at *; omega
    · have := h1 .resourced; have := b1 .resourced; have := b3 .resourced; simp only [amounts, perSource] at *; omega
    · have := h2 .us; have := b2 .us; have := b4 .us; simp only [amounts, perSource] at *; omega
    · have := h2 .canada; have := b2 .canada; have := b4 .canada; simp only [amounts, perSource] at *; omega
    · have := h2 .resourced; have := b2 .resourced; have := b4 .resourced; simp only [amounts, perSource] at *; omega
  step with us_owed_on_wide_spec x.us_figures fl t { passive := ps, general := ps1 } credit us.rates hd.usFigures
    hv.figures (small_usFigures hs) small paidSmall as ⟨o, o_eq⟩
  step with us_agi_spec fl t small as ⟨i, i_eq⟩
  step with losses_out_spec x.us_figures fl t us.rates hd.usFigures (small_usFigures hs) small as ⟨l, l_eq, ls, ll⟩
  have hF : ∀ m ∈ members.val, ∀ h : m.val < x.people.length,
      capital (each1.val[m.val]'(by rw [e1len']; exact h)).capital = (memberTotals ⟨m.val, h⟩).capital := by
    intro m mem h
    obtain ⟨t0, h0, -, h3⟩ := rows ⟨m.val, h⟩
    obtain ⟨_, h0⟩ := List.getElem?_eq_some_iff.mp h0
    rw [h0]
    exact congrArg US.Totals.capital (h3 m mem rfl)
  have hFb : ∀ m ∈ members.val, ∀ h : m.val < x.people.length,
      (memberTotals ⟨m.val, h⟩).capital.short ≤ big ∧ (memberTotals ⟨m.val, h⟩).capital.long ≤ big := by
    intro m mem h
    obtain ⟨t0, -, w0, h3⟩ := rows ⟨m.val, h⟩
    rw [show memberTotals ⟨m.val, h⟩ = totals t0 from (h3 m mem rfl).symm]
    have := w0.short; have := w0.long
    simp only [memberBound, big] at *
    omega
  step with losses_on_spec members l each1 (fun q => (memberTotals q).capital)
    (by simp only [alloc.vec.Vec.length] at e1len ⊢; omega) hm hF hFb ⟨ls, ll⟩ as ⟨v1, v1_eq, v1_ok⟩
  let placed := members.val.filterMap (person x.people.length)
  let modeled := (placed.map memberTotals).foldr US.Totals.add US.Totals.zero
  have hjb : x.joint_before = g.joint ⟨(input x).year.year - 1⟩ := hd.jointBefore.symm
  have hlim : limitOf regular.val lim.whole.val (baskets lim.income) = US.basketLimit us.rates (filing fl) modeled := by
    change modeled = totals t at hT'
    funext c s
    simp only [limitOf, US.basketLimit, li, lw, regular_eq, hT']
  have hincome : ∀ m ∈ placed,
      baskets (each1.val[m.val]'(by rw [e1len']; exact m.isLt)).foreign = (memberTotals m).foreign := by
    intro q qmem
    obtain ⟨m, mem, hmq⟩ := (mem_filterMap_person members.val q.val q.isLt).mp qmem
    obtain ⟨t0, h0, -, h3⟩ := rows q
    obtain ⟨_, h0⟩ := List.getElem?_eq_some_iff.mp h0
    rw [h0]
    exact congrArg US.Totals.foreign (h3 m mem hmq)
  let modelMoved := Returns.carriedOn (input x).carried placed (g.joint ⟨(input x).year.year - 1⟩)
      (US.basketLimit us.rates (filing fl) modeled)
      (fun m => (memberTotals m).foreign)
      (fun m c s => if s = .us then 0 else paid m c s + if s = .canada then paid m c .us else 0)
  have hmoved : carriedList x.people.length carried = modelMoved := by
    unfold modelMoved
    rw [c_eq, hjb, hlim]
    exact carriedOn_congr_income _ _ _ _ _ _ _ hincome
  have hpaid : baskets { passive := ps, general := ps1 } = fun c s =>
      total (members.val.filterMap (person x.people.length)) (paid · c s) +
        total (carriedList x.people.length carried) fun e => (e.2 c s).2.absorbed := by
    funext c s
    cases c
    · have := ps_eq s; simp only [category] at this; exact this
    · have := ps1_eq s; simp only [category] at this; exact this
  rw [hmoved] at hpaid
  refine ⟨?_, ?_⟩
  · simp only [usReturn, Stages.At.usReturnPrepared, groupAs]
    rw [USReturn.mk.injEq]
    refine ⟨by rw [v_eq], rfl, yeq, ?_, by rw [i_eq, hT'], hmoved, ?_⟩
    · rw [o_eq, ← hT', credit_eq, hpaid]
      rfl
    · rw [v1_eq, l_eq, ← hT']
  · have backs : ∀ m ∈ carried.val, backsOf m ≤ 2 ^ 80 := by
      intro m mem
      have mlt := (c_ok m mem).1
      have e := bounds.2 _ (mem_carriedList carried mem mlt)
      have : backsOf m ≤ 4 * 2 ^ 78 := backsOf_le m fun c s => by
        have := (e c s).2
        simp only [returns_perCategory_perSource, moved] at this
        exact this
      omega
    have hamount : (us.rates.exemption (filing fl)).amount ≤ big := by
      have e : us.rates.exemption (filing fl) = (figures x.us_figures).exemption (filing fl) := by
        rw [show us.rates.exemption = us.rates.toFigures.exemption from rfl, hd.usFigures]; rfl
      rw [e, us_figures_exemption]
      exact (small_usFigures hs).amount _
    have ow := us_owed_on_within us.rates (filing fl) (totals t)
      (baskets { passive := ps, general := ps1 }) credit.val small hamount
    rw [← o_eq] at ow
    obtain ⟨r1, -, r3, r4, r5⟩ := ow
    have q1 : o.regular.val ≤ 4 * big := r1
    have q3 : o.minimum.val ≤ 5 * big := r3
    have q4 : o.niit.val ≤ big := r4
    have q5 : o.additional.val ≤ big := r5
    have h1 := length_carriedList carried fun m mem => (c_ok m mem).1
    have h2 := bounds.1
    rw [h1] at h2
    have o1 : o.regular.val ≤ 16 * big := by omega
    have o3 : o.minimum.val ≤ 16 * big := by omega
    have o4 : o.niit.val ≤ 16 * big := by omega
    have o5 : o.additional.val ≤ 16 * big := by omega
    exact ⟨fun m mem => hm m (by rw [← v_eq]; exact mem), yok, c_ok, h2, backs, v1_ok, o1, o3, o4, o5⟩

/-- The preliminary annual estimate supplies the same return rows when
there is no transaction-level assignment. -/
theorem usRows_ofTables (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1} (ht : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain y) :
    USRows x y (Stages.At.received g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried)
      (Stages.At.canadaPaid g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried)
      (Stages.At.treaty g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried) := by
  refine ⟨received_of_spec hv hs hd ht, ht.canada_paid_len, ?_, ?_, ht.treaty_len, ?_, ?_⟩
  · intro p
    exact (ht.second p).canadaPaid
  · intro p c s
    have row := ht.second p
    rw [← row.canadaPaid]
    exact row.canadaPaidLe c s
  · intro p
    have row := ht.second p
    exact ⟨row.wages, row.dividends, row.pensions⟩
  · intro p
    have row := ht.second p
    obtain ⟨w, d, p'⟩ := row.treatyLe
    rw [row.wages] at w
    rw [row.dividends] at d
    rw [row.pensions] at p'
    exact ⟨w, d, p'⟩

private theorem noAssignedWeights (n : ℕ) : WeightsRep n none none :=
  ⟨trivial, fun _ h => by cases h⟩

/-- **One group's US return is the specification's** (`Stages.usReturn`),
for a group of at most two of the people. -/
theorem us_return_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1} (ht : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain y) (members : alloc.vec.Vec Usize) (fl : taxes.us.Filing)
    (hm : ∀ m ∈ members.val, m.val < x.people.length) (hlen : members.length ≤ 2) :
    taxes.returns.us_return x y members fl none ⦃ u =>
      usReturn x.people.length u = Stages.At.usReturn g us ca ctx.views (usGainS x g us) ctx.caGain
        (input x).carried (groupAs x.people.length (members, fl)) ∧ UsReturnOk x.people.length u ⦄ := by
  apply WP.spec_mono (us_return_prepared_spec hv hs hd members fl hm hlen _ _ _
    (usRows_ofTables hv hs hd ht) none none (noAssignedWeights x.people.length))
  rintro r ⟨eq, ok⟩
  exact ⟨eq.trans (Stages.At.usReturnPrepared_unassigned g us ca ctx.views (usGainS x g us) ctx.caGain
    (input x).carried _), ok⟩

/-! ## Whom each country files for -/

theorem spouse_isSome_ca (hv : InputValid x) (P : Fin x.people.length) :
    ((x.people.val[P.val]'(by simp)).canada_view.spouse.bind (person x.people.length)).isSome =
      (x.people.val[P.val]'(by simp)).canada_view.spouse.isSome := by
  have mem : x.people.val[P.val]'(by simp) ∈ x.people.val := List.getElem_mem _
  have := (hv.spouses _ mem).2.2
  cases h : (x.people.val[P.val]'(by simp)).canada_view.spouse with
  | none => rfl
  | some q => simp [person, this q h]

/-- Whom the US files for, as the Rust tests each person, from the tables. -/
theorem filesAt_us (hv : InputValid x) (hd : (input x).Describes g us ca) {y : taxes.returns.Year1}
    (ht : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain y) (vs : alloc.vec.Vec taxes.Legal)
    (vs_eq : vs.val = x.people.val.map fun q => if true then q.us_view else q.canada_view) (p : Fin x.people.length) :
    filesAt x.people vs y.paid y.us_gain true p.val = ((us.view (g.facts p)).taxes &&
      (!(paidS x p).isEmpty || usGainS x g us p != 0 || ((g.facts p).member && (us.view (g.facts p)).spouse.isSome ||
        true && (g.usCurrency (input x).year p != 0 || g.usShort (input x).year p != 0)))) := by
  obtain ⟨a, u, c, ug, cg, f, ga, t, cp, ha, hu, hug, hcg, hf, hga, htr, hcp, rep, rep1⟩ := ht.row p
  have plt : p.val < x.people.val.length := by simp
  have hp : x.people.val[p.val]? = some (x.people.val[p.val]'plt) := List.getElem?_eq_getElem plt
  have hvs : vs.val[p.val]? = some (x.people.val[p.val]'plt).us_view := by
    rw [vs_eq, List.getElem?_map, hp]; rfl
  unfold filesAt
  rw [hp, hvs, ha, hug]
  simp only
  rw [usView_eq hd p, ← rep.paid, ← rep.usGain, additionalGains_reported hd p]
  have len := placesOf_length (personOr x.people.length p) x.paid a.val rep.range
  have sp := spouse_isSome hv p
  have mem : (g.facts p).member = (x.people.val[p.val]'plt).facts.member := by rw [hd.facts]; rfl
  rw [mem]
  simp only [legal, sp, placesAs]
  cases h : (placesOf (personOr x.people.length p) x.paid a.val) with
  | nil => rw [h] at len; by_cases hz : ug.val = 0 <;> simp [← len, hz]
  | cons e l => rw [h] at len; by_cases hz : ug.val = 0 <;> simp [← len, hz]

/-- Whom Canada files for, as the Rust tests each person, from the tables. -/
theorem filesAt_ca (hv : InputValid x) (hd : (input x).Describes g us ca) {y : taxes.returns.Year1}
    (ht : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain y) (vs : alloc.vec.Vec taxes.Legal)
    (vs_eq : vs.val = x.people.val.map fun q => if false then q.us_view else q.canada_view) (p : Fin x.people.length) :
    filesAt x.people vs y.paid y.ca_gain false p.val = ((ca.view (g.facts p)).taxes &&
      (!(ctx.views.canada p).isEmpty || ctx.caGain p != 0 || ((g.facts p).member && (ca.view (g.facts p)).spouse.isSome ||
        false && (g.usCurrency (input x).year p != 0 || g.usShort (input x).year p != 0)))) := by
  obtain ⟨a, u, c, ug, cg, f, ga, t, cp, ha, hu, hug, hcg, hf, hga, htr, hcp, rep, rep1⟩ := ht.row p
  have plt : p.val < x.people.val.length := by simp
  have hp : x.people.val[p.val]? = some (x.people.val[p.val]'plt) := List.getElem?_eq_getElem plt
  have hvs : vs.val[p.val]? = some (x.people.val[p.val]'plt).canada_view := by
    rw [vs_eq, List.getElem?_map, hp]; rfl
  unfold filesAt
  rw [hp, hvs, ha, hcg]
  simp only
  rw [caView_eq hd p, ctx.samePresence p, ← rep.paid, ctx.gainLaw p, ← rep.caGain]
  have len := placesOf_length (personOr x.people.length p) x.paid a.val rep.range
  have sp := spouse_isSome_ca hv p
  have mem : (g.facts p).member = (x.people.val[p.val]'plt).facts.member := by rw [hd.facts]; rfl
  rw [mem]
  simp only [legal, sp, placesAs]
  cases h : (placesOf (personOr x.people.length p) x.paid a.val) with
  | nil => rw [h] at len; by_cases hz : cg.val = 0 <;> simp [← len, hz]
  | cons e l => rw [h] at len; by_cases hz : cg.val = 0 <;> simp [← len, hz]

/-! ## The US returns -/

theorem assemble_loop0_prepared_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1}
    (receipt : Fin x.people.length → US.Received)
    (paid : Fin x.people.length → US.Category → Source → ℕ) (treaty : Fin x.people.length → Kind → ℕ)
    (rows : USRows x y receipt paid treaty)
    (assigned : Option (alloc.vec.Vec Weights × alloc.vec.Vec Weights))
    (weights : Option ((Fin x.people.length → US.Category → Source → ℕ) × (Fin x.people.length → US.Category → Source → ℕ)))
    (weightsRep : WeightsRep x.people.length assigned weights)
    (groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing))
    (hm : ∀ grp ∈ groups.val, (∀ m ∈ grp.1.val, m.val < x.people.length) ∧ grp.1.length ≤ 2) :
    taxes.returns.assemble_from_loop0 x.year x.people x.wrappers x.joint x.joint_before x.us_shelters x.canada_shelters
      x.us_figures x.canada_rates x.paid y.xs_us y.paid y.us_gain y.ca_gain y.filed y.gain_at y.treaty y.canada_paid
      assigned groups (alloc.vec.Vec.new _) 0#usize ⦃ out =>
      out.val.map (usReturn x.people.length) = groups.val.map (fun grp =>
        Stages.At.usReturnPrepared g us (input x).carried receipt
          (memberTotalsWith receipt us.rates.limits weights) paid treaty (groupAs x.people.length grp)) ∧
      out.length = groups.length ∧ ∀ u ∈ out.val, UsReturnOk x.people.length u ⦄ := by
  unfold taxes.returns.assemble_from_loop0
  apply loop.spec_decr_nat (measure := fun (_, i) => groups.length - i.val)
    (inv := fun (out, i) => i.val ≤ groups.length ∧ out.length = i.val ∧
      out.val.map (usReturn x.people.length) = (groups.val.take i.val).map (fun grp =>
        Stages.At.usReturnPrepared g us (input x).carried receipt
          (memberTotalsWith receipt us.rates.limits weights) paid treaty (groupAs x.people.length grp)) ∧
      ∀ u ∈ out.val, UsReturnOk x.people.length u)
  · rintro ⟨out, i⟩ ⟨le, olen, oeq, ook⟩
    simp only
    unfold taxes.returns.assemble_from_loop0.body
    dsimp only
    split
    · have lt : i.val < groups.length := by scalar_tac
      have lt' : i.val < groups.val.length := by simpa using lt
      step with alloc.vec.Vec.index_usize_spec groups i lt as ⟨v, fl, v_eq⟩
      have vmem : (v, fl) ∈ groups.val := by rw [v_eq]; exact List.getElem_mem _
      obtain ⟨vrange, vlen⟩ := hm _ vmem
      step with us_return_prepared_spec hv hs hd v fl vrange vlen receipt paid treaty rows assigned weights weightsRep as ⟨u, u_eq, u_ok⟩
      have room : out.length < Usize.max := by have := groups.property; scalar_tac
      step with alloc.vec.Vec.push_spec out u room as ⟨out1, out1_eq⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, ?_, ?_, ?_, by omega⟩
      · simp only [alloc.vec.Vec.length, out1_eq, List.length_append, List.length_singleton] at olen ⊢; omega
      · rw [out1_eq, i1_eq, List.take_succ_eq_append_getElem lt', List.map_append, List.map_append, oeq, ← v_eq]
        simp [u_eq]
      · intro u' mem
        rw [out1_eq] at mem
        rcases List.mem_append.mp mem with m | m
        · exact ook u' m
        · simp only [List.mem_singleton] at m
          rw [m]; exact u_ok
    · have all : i.val = groups.length := by scalar_tac
      have tk : groups.val.take i.val = groups.val := by rw [all]; simp
      simp only [WP.spec_ok]
      rw [tk] at oeq
      exact ⟨oeq, by rw [olen, all], ook⟩
  · simp

/-- **Every group's US return is the specification's.** -/
theorem assemble_loop0_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1} (ht : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain y)
    (groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing))
    (hm : ∀ grp ∈ groups.val, (∀ m ∈ grp.1.val, m.val < x.people.length) ∧ grp.1.length ≤ 2) :
    taxes.returns.assemble_from_loop0 x.year x.people x.wrappers x.joint x.joint_before x.us_shelters x.canada_shelters
      x.us_figures x.canada_rates x.paid y.xs_us y.paid y.us_gain y.ca_gain y.filed y.gain_at y.treaty y.canada_paid
      none groups (alloc.vec.Vec.new _) 0#usize ⦃ out =>
      out.val.map (usReturn x.people.length) = groups.val.map (fun grp =>
        Stages.At.usReturn g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried
          (groupAs x.people.length grp)) ∧
      out.length = groups.length ∧ ∀ u ∈ out.val, UsReturnOk x.people.length u ⦄ := by
  apply WP.spec_mono (assemble_loop0_prepared_spec hv hs hd _ _ _ (usRows_ofTables hv hs hd ht)
    none none (noAssignedWeights x.people.length) groups hm)
  rintro r ⟨eq, ok⟩
  refine ⟨eq.trans (List.map_congr_left ?_), ok⟩
  intro grp _
  exact Stages.At.usReturnPrepared_unassigned g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried _

/-! ## Canada's returns -/

/-- **Each part of a Canadian return's tax is at most 2⁹²**, for a return
whose amounts are at most `big`. -/
theorem canada_parts_le {r : taxes.canada.Rates} {c : taxes.canada.Return} (h : ReturnSmall r c) :
    Canada.Return.federal (canadaRates r) (canadaReturn c) ≤ 2 ^ 92 ∧
      Canada.Return.provincial (canadaRates r) (canadaReturn c) ≤ 2 ^ 92 ∧
      Canada.Return.recovery (canadaRates r) (canadaReturn c) ≤ 2 ^ 92 := by
  have hfr : Canada.Return.federalRegular (canadaRates r) (canadaReturn c) ≤ 14 * big := by
    unfold Canada.Return.federalRegular Canada.Return.regular
    exact le_trans (Nat.sub_le _ _) (le_trans (beforeForeign_le _ _ _) (taxable_small h))
  have hmt : Canada.Return.minimumTax (canadaRates r) (canadaReturn c) ≤ 13 * big :=
    le_trans (Canada.Return.minimumTax_le _ _) (minimumAmount_small h)
  have hfed : Canada.Return.federal (canadaRates r) (canadaReturn c) ≤ 14 * big := by
    simp only [Canada.Return.federal]
    omega
  have hpr : Canada.Return.regular (canadaRates r) (canadaReturn c) (canadaRates r).province
      ((canadaReturn c).foreignTax - Canada.Return.federalCredit (canadaRates r) (canadaReturn c)) ≤ 14 * big :=
    le_trans (Nat.sub_le _ _) (le_trans (beforeForeign_le _ _ _) (taxable_small h))
  have hpm : Canada.Return.provincialMinimum (canadaRates r) (canadaReturn c) ≤ 13 * big * 2001000000 :=
    le_trans (provincialMinimum_le _ _) (Nat.mul_le_mul_right _ (additionalTax_small h))
  have hprov : Canada.Return.provincial (canadaRates r) (canadaReturn c) ≤ 14 * big + 13 * big * 2001000000 := by
    simp only [Canada.Return.provincial]
    omega
  have hrec : Canada.Return.recovery (canadaRates r) (canadaReturn c) ≤ c.income.oas.val := Nat.min_le_left _ _
  have hb : 26013000014 * big ≤ 2 ^ 92 := by simp only [big]; norm_num
  have hb1 : big ≤ 2 ^ 92 := by simp only [big]; norm_num
  have hp' : 14 * big + 13 * big * 2001000000 = 26013000014 * big := by ring
  refine ⟨le_trans hfed (le_trans (Nat.mul_le_mul_right big (by norm_num)) hb), le_trans hprov (hp' ▸ hb),
    le_trans hrec (le_trans h.income.oas hb1)⟩

/-- What a Canadian return the Rust writes satisfies beyond what it means:
its person among the people, its amounts at most `big`, each part of its tax
at most 2⁹², the minimum tax it carries seven years long and the gifts five. -/
structure CaReturnOk (x : taxes.returns.Input) (c : taxes.returns.CanadaReturn) : Prop where
  person : c.person.val < x.people.length
  filed : ReturnSmall x.canada_rates c.filed
  parts : c.federal.val ≤ 2 ^ 92 ∧ c.provincial.val ≤ 2 ^ 92 ∧ c.recovery.val ≤ 2 ^ 92
  carried : c.carried.length = 7
  gifts : c.gifts.length = 5

theorem paidRep_ofTables (hs : (input x).Small) {y : taxes.returns.Year1} (ht : TablesRep x g us ca y) :
    PaidRep x y.paid := by
  intro q
  obtain ⟨a, u, c, ug, cg, f, ga, t, cp, ha, -, -, -, -, -, -, -, rep, -⟩ := ht.row q
  exact ⟨a, ha, rep.range, rep.paid, small_paidS hs q⟩

/-- **What a person carries out of their gifts, and what the year did with
them, are the specification's**: their claimant's return's total gifts use
its person's and its spouse's gifts (`Forward.both`). -/
theorem gifts_out_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1} (ht : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain y) (hp : PaidRepAt x ctx.cad ctx.views.canada y.paid) (q : Fin x.people.length) (qu : Usize)
    (hq : qu.val = q.val) :
    taxes.returns.gifts_out x.people ctx.cad y.paid x.canada_rates y.filed qu ⦃ r =>
      (forward 5 r.1, forwardMoved r.2) = Returns.giftsOut g ca (input x).carried ctx.views.canada
        (fun c => (Stages.At.filed g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried c).totalGifts
          ca.rates) q ∧ r.1.length = 5 ⦄ := by
  unfold taxes.returns.gifts_out
  have hgs := giftsSmall_of hv hs
  step with claimant_spec hv hd q qu hq as ⟨c, c_eq⟩
  step with own_gifts_at_spec ctx.cad ctx.views.canada hv hd hgs hp (Returns.claimant g ca q) c c_eq as ⟨own, ho⟩
  step with partner_gifts_at_spec ctx.cad ctx.views.canada hv hd hgs hp (Returns.claimant g ca q) c c_eq as ⟨other, hot⟩
  obtain ⟨v, i⟩ := own
  obtain ⟨v1, i1⟩ := other
  have ho' : GiftsRep (v, i) (Returns.ownGifts g ca (input x).carried ctx.views.canada (Returns.claimant g ca q)) := ho
  have hot' : GiftsRep (v1, i1) (Returns.partnerGifts g ca (input x).carried ctx.views.canada (Returns.claimant g ca q)) :=
    hot
  obtain ⟨a, u, cc, ug, cg, f, ga, t, cp, ha, hu, hug, hcg, hf, hga, htr, hcp, rep, rep1⟩ :=
    ht.row (Returns.claimant g ca q)
  obtain ⟨flt, hf⟩ := List.getElem?_eq_some_iff.mp hf
  have flt' : c.val < y.filed.length := by rw [c_eq]; simpa using flt
  step with alloc.vec.Vec.index_usize_spec y.filed c flt' as ⟨f', f'_eq⟩
  have : f' = f := by rw [f'_eq, ← hf]; simp [c_eq]
  subst this
  step with canada_total_gifts_spec x.canada_rates f' rep1.filedSmall as ⟨tg, tg_eq⟩
  have b1 := ho'.2.2.2.1
  have b2 := ho'.2.2.2.2
  have b3 := hot'.2.2.2.1
  have b4 := hot'.2.2.2.2
  simp only at b1 b2 b3 b4
  step with forward_both_spec v v1 tg i i1 ho'.2.2.1 hot'.2.2.1 (by omega) (by omega) as
    ⟨mine, theirs, hm, hth, lm, lth⟩
  have tgS : tg.val = Canada.Return.totalGifts ca.rates
      (Stages.At.filed g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried (Returns.claimant g ca q)) := by
    rw [tg_eq, ← rep1.filed, hd.canadaRates]
    rfl
  have hi : i.val = (Returns.ownGifts g ca (input x).carried ctx.views.canada (Returns.claimant g ca q)).2 := ho'.2.1
  have hi1 : i1.val = (Returns.partnerGifts g ca (input x).carried ctx.views.canada (Returns.claimant g ca q)).2 := hot'.2.1
  have hv : forward 5 v = (Returns.ownGifts g ca (input x).carried ctx.views.canada (Returns.claimant g ca q)).1 := ho'.1
  have hv1 : forward 5 v1 = (Returns.partnerGifts g ca (input x).carried ctx.views.canada (Returns.claimant g ca q)).1 :=
    hot'.1
  rw [hv, hv1, hi, hi1, tgS] at hm hth
  split
  · rename_i same
    have qC : q = Returns.claimant g ca q := Fin.ext (by rw [← hq, same, c_eq])
    simp only [WP.spec_ok]
    refine ⟨?_, lm⟩
    rw [hm]
    unfold Returns.giftsOut
    rw [ite_eq_left_of_eq_true _ _ (eq_true qC)]
  · rename_i differ
    have qC : q ≠ Returns.claimant g ca q := fun e => by
      apply differ
      apply UScalar.eq_of_val_eq
      rw [hq, c_eq, ← e]
    simp only [WP.spec_ok]
    refine ⟨?_, lth⟩
    rw [hth]
    unfold Returns.giftsOut
    rw [ite_eq_right_of_eq_false _ _ (eq_false qC)]

/-- **A year of amounts carried forward is the specification's**
(`Forward.year`), for `n` years carried, the list carried out `n` years long
too: the minimum tax's seven and the gifts' five. -/
theorem forward_year_spec {n : ℕ} (left : alloc.vec.Vec U128) (room added : U128) (len : left.length = n)
    (few : n ≤ 10) :
    taxes.schedule.forward_year left room added ⦃ r =>
      forward n r.1 = ((forward n left).year room.val added.val).1 ∧
        forwardMoved r.2 = ((forward n left).year room.val added.val).2 ∧ r.1.length = n ⦄ := by
  unfold taxes.schedule.forward_year
  step with copy_list_spec left as ⟨all, all_eq⟩
  have space : all.val.length < Usize.max := by
    rw [all_eq]; have : left.val.length = n := len; rw [this]; scalar_tac
  step with alloc.vec.Vec.push_spec _ _ space as ⟨all1, all1_eq⟩
  step with absorb_spec room all1 as ⟨rest, unused, rest_eq, unused_eq⟩
  step with schedule_tail_spec rest as ⟨v, v_eq⟩
  step as ⟨d, d_eq⟩
  step as ⟨e, e_eq⟩
  have long : (nums left).length = n := by simpa using len
  have left_eq : (forward n left).left = nums left := years_eq long
  have all1_nums : nums all1 = nums left ++ [added.val] := by
    rw [nums_push _ _ _ all1_eq]; simp [nums, all_eq]
  have v_long : (nums v).length = n := by
    rw [v_eq, rest_eq, all1_nums]
    simp [absorb_length, long]
  refine ⟨?_, ?_, by simpa using v_long⟩
  · have hv : nums v = (absorb room.val (nums left ++ [added.val])).1.tail := by rw [v_eq, rest_eq, all1_nums]
    simp only [forward, Forward.year, Forward.mk.injEq]
    rw [years_eq v_long, hv, years_eq long]
  · have h1 : d.val = room.val - (absorb room.val (nums left ++ [added.val])).2 := by
      rw [d_eq, unused_eq, all1_nums]
    have h2 : e.val = (absorb room.val (nums left ++ [added.val])).1.headD 0 := by
      rw [e_eq, rest_eq, all1_nums]
    simp only [forwardMoved, Forward.year, left_eq, h1, h2]

/-- **Canada's return of each person it files for is the specification's.** -/
theorem assemble_loop1_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1} (ht : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain y) (hp : PaidRepAt x ctx.cad ctx.views.canada y.paid) (cfl : alloc.vec.Vec Usize)
    (hfl : ∀ q ∈ cfl.val, q.val < x.people.length) :
    taxes.returns.assemble_from_loop1 x.people x.canada_rates ctx.cad y.paid y.filed cfl (alloc.vec.Vec.new _) 0#usize ⦃ r =>
      r.1 = x.canada_rates ∧
      r.2.val.filterMap (canadaReturnOf x.people.length) = (cfl.val.filterMap (person x.people.length)).map
        (Stages.At.caReturn g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried) ∧
      r.2.length = cfl.length ∧ ∀ c ∈ r.2.val, CaReturnOk x c ⦄ := by
  have hbig := big_eq
  have rs := small_canadaRates hv hs
  unfold taxes.returns.assemble_from_loop1
  apply loop.spec_decr_nat (measure := fun (_, i) => cfl.length - i.val)
    (inv := fun (out, i) => i.val ≤ cfl.length ∧ out.length = i.val ∧
      out.val.filterMap (canadaReturnOf x.people.length) = ((cfl.val.take i.val).filterMap (person x.people.length)).map
        (Stages.At.caReturn g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried) ∧
      ∀ c ∈ out.val, CaReturnOk x c)
  · rintro ⟨out, i⟩ ⟨le, olen, oeq, ook⟩
    simp only
    unfold taxes.returns.assemble_from_loop1.body
    dsimp only
    split
    · have lt : i.val < cfl.length := by scalar_tac
      have lt' : i.val < cfl.val.length := by simpa using lt
      step with alloc.vec.Vec.index_usize_spec cfl i lt as ⟨p, p_eq⟩
      have pmem : p ∈ cfl.val := by rw [p_eq]; exact List.getElem_mem _
      have plt := hfl p pmem
      obtain ⟨a, u, c, ug, cg, f, ga, t, cp, ha, hu, hug, hcg, hf, hga, htr, hcp, rep, rep1⟩ := ht.row ⟨p.val, plt⟩
      obtain ⟨flt, hf⟩ := List.getElem?_eq_some_iff.mp hf
      step with alloc.vec.Vec.index_usize_spec y.filed p flt as ⟨f', f'_eq⟩
      rw [hf] at f'_eq
      subst f'_eq
      have pplt : p.val < x.people.length := plt
      step with alloc.vec.Vec.index_usize_spec x.people p pplt as ⟨q, q_eq⟩
      subst q_eq
      have small := rep1.filedSmall
      step with canada_carry_room_spec x.canada_rates f' small as ⟨i2, i2_eq⟩
      step with canada_additional_tax_spec x.canada_rates f' small as ⟨i3, i3_eq⟩
      have seven : (x.people.val[p.val]'(by simpa using plt)).carried.minimum.length = 7 :=
        (hv.carried _ (List.getElem_mem _)).2.1
      step with forward_year_spec _ i2 i3 seven (by omega) as ⟨left, moved, mc_eq, mm_eq, mlen⟩
      step with gifts_out_spec hv hs hd ht hp ⟨p.val, plt⟩ p rfl as ⟨gl, gm, fg_eq, glen⟩
      step with canada_federal_spec x.canada_rates f' small as ⟨i4, i4_eq⟩
      step with canada_provincial_spec x.canada_rates f' small as ⟨i5, i5_eq⟩
      step with canada_recovery_spec x.canada_rates f' small as ⟨i6, i6_eq⟩
      have emp := small.income.employment
      step with canada_contributions_spec x.canada_rates.payroll f'.income.employment f'.income.top_up rs.payrollOk
        (by scalar_tac) as ⟨i7, i7_eq⟩
      have room : out.length < Usize.max := by have := cfl.property; scalar_tac
      step with alloc.vec.Vec.push_spec out _ room as ⟨out1, out1_eq⟩
      step as ⟨i8, i8_eq⟩
      have hc : canadaReturnOf x.people.length
          ({ person := p, filed := f', federal := i4, provincial := i5, recovery := i6, contributions := i7,
             carried := left, moved := moved, gifts := gl, gifts_moved := gm } : taxes.returns.CanadaReturn) =
          some (Stages.At.caReturn g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried ⟨p.val, plt⟩) := by
        simp only [canadaReturnOf, person, plt, ↓reduceDIte, Option.map_some, Option.some.injEq]
        unfold Stages.At.caReturn
        simp only []
        rw [← rep1.filed, hd.canadaRates, CanadaReturn.mk.injEq]
        refine ⟨rfl, rfl, i4_eq, i5_eq, i6_eq, i7_eq, ?_, ?_⟩
        · rw [mc_eq, mm_eq, i2_eq, i3_eq]
          rfl
        · rw [hd.canadaRates] at fg_eq; exact fg_eq
      have parts := canada_parts_le small
      refine ⟨by omega, ?_, ?_, ?_, by omega⟩
      · simp only [alloc.vec.Vec.length, out1_eq, List.length_append, List.length_singleton] at olen ⊢; omega
      · rw [out1_eq, i8_eq, List.take_succ_eq_append_getElem lt', ← p_eq, List.filterMap_append,
          List.filterMap_append, List.map_append, oeq]
        simp [hc, person, plt]
      · intro c' mem
        rw [out1_eq] at mem
        rcases List.mem_append.mp mem with m | m
        · exact ook c' m
        · simp only [List.mem_singleton] at m
          rw [m]
          exact ⟨plt, small, ⟨by rw [i4_eq]; exact parts.1, by rw [i5_eq]; exact parts.2.1,
            by rw [i6_eq]; exact parts.2.2⟩, mlen, glen⟩
    · have all : i.val = cfl.length := by scalar_tac
      have tk : cfl.val.take i.val = cfl.val := by rw [all]; simp
      simp only [WP.spec_ok]
      rw [tk] at oeq
      exact ⟨trivial, oeq, by rw [olen, all], ook⟩
  · simp

/-! ## What each person carries out -/

/-- What a person carries out of the year, as `Stages.carriedOut` writes it. -/
theorem carriedOutWith_eq (usOutput : List (USReturn (Fin x.people.length))) (P : Fin x.people.length) :
    Stages.At.carriedOutWith g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried usOutput P =
      ⟨((usOutput.flatMap
            (·.carried)).find? (·.1 = P)).elim ((input x).carried P).foreign fun e c s => (e.2 c s).1,
        (Returns.distributionsOf g P ((input x).carried P).investment (Stages.xsUS g us (paidS x) P)).2,
        (((Stages.At.caReturns g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried).find?
            (·.person = P)).map (·.carried.1)).getD ((input x).carried P).minimum,
        (((Stages.At.caReturns g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried).find?
            (·.person = P)).map fun r => ((input x).carried P).rrspRoom - r.filed.rrspDeduction +
              Canada.newRoom ca.rates.rrspLimit r.filed.income.employment 0).getD ((input x).carried P).rrspRoom,
        Returns.sponsoredWages g (paidS x P), 0,
        ((usOutput.flatMap
            (·.losses)).find? (·.1 = P)).elim ((input x).carried P).usLosses (·.2),
        (((Stages.At.caReturns g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried).find?
            (·.person = P)).map (·.filed.lossesOut)).getD ((input x).carried P).canadaLosses,
        (((Stages.At.caReturns g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried).find?
            (·.person = P)).map (·.gifts.1)).getD ((input x).carried P).gifts⟩ := by
  unfold Stages.At.carriedOutWith
  rw [ctx.usd]

theorem carriedOut_eq (P : Fin x.people.length) :
    Stages.At.carriedOut g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried P =
      ⟨(((Stages.At.usReturns g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried).flatMap
            (·.carried)).find? (·.1 = P)).elim ((input x).carried P).foreign fun e c s => (e.2 c s).1,
        (Returns.distributionsOf g P ((input x).carried P).investment (Stages.xsUS g us (paidS x) P)).2,
        (((Stages.At.caReturns g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried).find?
            (·.person = P)).map (·.carried.1)).getD ((input x).carried P).minimum,
        (((Stages.At.caReturns g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried).find?
            (·.person = P)).map fun r => ((input x).carried P).rrspRoom - r.filed.rrspDeduction +
              Canada.newRoom ca.rates.rrspLimit r.filed.income.employment 0).getD ((input x).carried P).rrspRoom,
        Returns.sponsoredWages g (paidS x P), 0,
        (((Stages.At.usReturns g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried).flatMap
            (·.losses)).find? (·.1 = P)).elim ((input x).carried P).usLosses (·.2),
        (((Stages.At.caReturns g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried).find?
            (·.person = P)).map (·.filed.lossesOut)).getD ((input x).carried P).canadaLosses,
        (((Stages.At.caReturns g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried).find?
            (·.person = P)).map (·.gifts.1)).getD ((input x).carried P).gifts⟩ :=
  carriedOutWith_eq _ P

/-- **What each person carries out of the year is the specification's.** -/
theorem assemble_loop2_with_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1} (ht : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain y) (usr : alloc.vec.Vec taxes.returns.UsReturn)
    (car : alloc.vec.Vec taxes.returns.CanadaReturn)
    (usOutput : List (USReturn (Fin x.people.length)))
    (husr : usr.val.map (usReturn x.people.length) = usOutput)
    (huok : ∀ u ∈ usr.val, UsReturnOk x.people.length u)
    (hcar : car.val.filterMap (canadaReturnOf x.people.length) =
      Stages.At.caReturns g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried)
    (hcok : ∀ c ∈ car.val, CaReturnOk x c) :
    taxes.returns.assemble_from_loop2 x.people x.wrappers x.canada_rates x.paid y.xs_us y.paid usr car
      (alloc.vec.Vec.new _) 0#usize ⦃ out =>
      out.length = x.people.length ∧
      (∀ q : Fin x.people.length, ∃ c, out.val[q.val]? = some c ∧
        carry c = Stages.At.carriedOutWith g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried usOutput q) ∧
      ∀ c ∈ out.val, carryValid c ⦄ := by
  have hbig := big_eq
  have hb : (2 : ℕ) ^ 50 ≤ big := by simp [big]
  unfold taxes.returns.assemble_from_loop2
  apply loop.spec_decr_nat (measure := fun (_, i) => x.people.length - i.val)
    (inv := fun (out, i) => i.val ≤ x.people.length ∧ out.length = i.val ∧
      (∀ q : Fin x.people.length, q.val < i.val → ∃ c, out.val[q.val]? = some c ∧
        carry c = Stages.At.carriedOutWith g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried usOutput q) ∧
      ∀ c ∈ out.val, carryValid c)
  · rintro ⟨out, i⟩ ⟨le, olen, rows, ook⟩
    simp only
    unfold taxes.returns.assemble_from_loop2.body
    dsimp only
    split
    · have lt : i.val < x.people.length := by scalar_tac
      have lt' : i.val < x.people.val.length := by simpa using lt
      let P : Fin x.people.length := ⟨i.val, lt⟩
      obtain ⟨a, u, c, ug, cg, f, ga, t, cp, ha, hu, hug, hcg, hf, hga, htr, hcp, rep, rep1⟩ := ht.row P
      obtain ⟨alt, ha⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨ult, hu⟩ := List.getElem?_eq_some_iff.mp hu
      step with alloc.vec.Vec.index_usize_spec x.people i lt as ⟨per, per_eq⟩
      subst per_eq
      have mem : x.people.val[i.val]'lt' ∈ x.people.val := List.getElem_mem _
      have cv := hv.carried _ mem
      step with canada_of_spec car i as ⟨mine, mine_eq⟩
      step with foreign_out_spec usr i (x.people.val[i.val]'lt').carried.foreign (n := x.people.length) P rfl
        (fun u um m mm => ((huok u um).carried m mm).1) cv.1 (fun u um m mm => ((huok u um).carried m mm).2)
        as ⟨pc, pc_eq, pc_len⟩
      step with alloc.vec.Vec.index_usize_spec y.xs_us i ult as ⟨v5, v5_eq⟩
      rw [hu] at v5_eq
      subst v5_eq
      step with distributions_spec (personOr x.people.length P) x.paid x.wrappers (x.people.val[i.val]'lt').born
        (hv.born _ mem) (small_born hv hs P) _ _ (x.people.val[i.val]'lt').carried.investment (small_investment hs P)
        v5 rep.usPlaced (le_trans (Rep0.usFits rep hs) hb) (small_paymentOk hv hs) as ⟨ds, v6, ds_eq, inv_eq, _, _, _, _⟩
      have gb : g.born P = date (x.people.val[i.val]'lt').born := by rw [hd.born]; rfl
      have hab := abroad_eq hd P
      have hres : (g.facts P).status.residentInCanada = (x.people.val[i.val]'lt').facts.status.resident_in_canada := by
        rw [hd.facts]; rfl
      have e1 : perCategory (perSource carried) pc =
          ((usOutput.flatMap
            (·.carried)).find? (·.1 = P)).elim ((input x).carried P).foreign fun e c s => (e.2 c s).1 := by
        rw [pc_eq, husr]; rfl
      have e2 : (fun a => (nums v6).getD a 0) =
          (Returns.distributionsOf g P ((input x).carried P).investment (Stages.xsUS g us (paidS x) P)).2 := by
        show invAs v6 = _
        rw [inv_eq, rep.xsUS, Returns.distributionsOf, hd.wrapper, past59_eq, gb, hab, hres]
        rfl
      have hfind := returns_find_canada car.val P i rfl (fun c m => (hcok c m).person)
      rw [hcar] at hfind
      have room : out.length < Usize.max := by have := x.people.property; scalar_tac
      cases mine with
      | none =>
        simp only at mine_eq ⊢
        rw [mine_eq] at hfind
        step with copy_list_spec (x.people.val[i.val]'lt').carried.minimum as ⟨v7, v7_eq⟩
        step with alloc.vec.Vec.index_usize_spec y.paid i alt as ⟨v8, v8_eq⟩
        rw [ha] at v8_eq
        subst v8_eq
        step with sponsored_wages_spec (personOr x.people.length P) x.paid g x.wrappers hd.wrapper v8 rep.range
          (le_trans (Rep0.paidTotal rep hs) hb) 0#usize as ⟨i1, i1_eq⟩
        step with losses_out_of_spec usr i (x.people.val[i.val]'lt').carried.us_losses (n := x.people.length) P rfl
          (fun u um m mm => (huok u um).losses m mm) as ⟨l, l_eq⟩
        step with copy_list_spec (x.people.val[i.val]'lt').carried.gifts as ⟨v9, v9_eq⟩
        step with alloc.vec.Vec.push_spec out _ room as ⟨out1, out1_eq⟩
        step as ⟨p1, p1_eq⟩
        refine ⟨by omega, ?_, fun q hq => ?_, ?_, by omega⟩
        · simp only [alloc.vec.Vec.length, out1_eq, List.length_append, List.length_singleton] at olen ⊢; omega
        · by_cases old : q.val < i.val
          · obtain ⟨c', h1, h2⟩ := rows q old
            exact ⟨c', by rw [getElem?_push_old out1_eq (by simp only [alloc.vec.Vec.length] at olen; omega), h1], h2⟩
          · have : q = P := Fin.ext (by simp only [P]; omega)
            subst this
            refine ⟨_, getElem?_push_new out1_eq (by simp only [alloc.vec.Vec.length] at olen; omega), ?_⟩
            rw [carriedOutWith_eq]
            simp only [carry, Carry.mk.injEq]
            refine ⟨e1, e2, ?_, ?_, ?_, by simp, ?_, ?_, ?_⟩
            · rw [hfind]
              simp [forward, nums, v7_eq]
              rfl
            · rw [hfind]; rfl
            · rw [i1_eq, List.drop_zero, ← rep.paid]; rfl
            · rw [l_eq, husr]; rfl
            · rw [hfind]; rfl
            · rw [hfind]
              simp [forward, nums, v9_eq]
              rfl
        · intro c' cmem
          rw [out1_eq] at cmem
          rcases List.mem_append.mp cmem with m | m
          · exact ook c' m
          · simp only [List.mem_singleton] at m
            rw [m]
            refine ⟨pc_len, ?_, ?_⟩
            · simp only [alloc.vec.Vec.length, v7_eq]
              exact cv.2.1
            · simp only [alloc.vec.Vec.length, v9_eq]
              exact cv.2.2
      | some i1 =>
        simp only at mine_eq ⊢
        obtain ⟨hi, hfound⟩ := mine_eq
        rw [hfound] at hfind
        step with alloc.vec.Vec.index_usize_spec car i1 hi as ⟨cr, cr_eq⟩
        have crmem : cr ∈ car.val := by rw [cr_eq]; exact List.getElem_mem _
        have hok := hcok cr crmem
        rw [← cr_eq] at hfind
        have hread : canadaReturnOf x.people.length cr = some ⟨⟨cr.person.val, hok.person⟩, canadaReturn cr.filed,
            cr.federal.val, cr.provincial.val, cr.recovery.val, cr.contributions.val,
            (forward 7 cr.carried, forwardMoved cr.moved), (forward 5 cr.gifts, forwardMoved cr.gifts_moved)⟩ := by
          simp [canadaReturnOf, person, hok.person]
        rw [Option.bind_some, hread] at hfind
        step with copy_list_spec cr.carried as ⟨v7, v7_eq⟩
        step as ⟨i2, i2_eq⟩
        have emp := hok.filed.income.employment
        step with canada_new_room_spec x.canada_rates.rrsp_limit cr.filed.income.employment 0#u128 emp
          as ⟨i3, i3_eq⟩
        have hadd : i2.val + i3.val ≤ 2 ^ 51 := by
          have rr : (x.people.val[i.val]'lt').carried.rrsp_room.val ≤ 2 ^ 50 := small_rrspRoom hs P
          have rl : x.canada_rates.rrsp_limit.val ≤ 2 ^ 50 := hs.canada.1
          have nr := Canada.newRoom_le x.canada_rates.rrsp_limit.val cr.filed.income.employment.val 0
          rw [i2_eq, i3_eq]; omega
        step as ⟨i4, i4_eq⟩
        step with alloc.vec.Vec.index_usize_spec y.paid i alt as ⟨v8, v8_eq⟩
        rw [ha] at v8_eq
        subst v8_eq
        step with sponsored_wages_spec (personOr x.people.length P) x.paid g x.wrappers hd.wrapper v8 rep.range
          (le_trans (Rep0.paidTotal rep hs) hb) 0#usize as ⟨i5, i5_eq⟩
        step with losses_out_of_spec usr i (x.people.val[i.val]'lt').carried.us_losses (n := x.people.length) P rfl
          (fun u um m mm => (huok u um).losses m mm) as ⟨l, l_eq⟩
        step with canada_losses_out_spec cr.filed hok.filed.netCapitalLosses hok.filed.income.losses as ⟨i6, i6_eq⟩
        step with copy_list_spec cr.gifts as ⟨v9, v9_eq⟩
        step with alloc.vec.Vec.push_spec out _ room as ⟨out1, out1_eq⟩
        step as ⟨p1, p1_eq⟩
        refine ⟨by omega, ?_, fun q hq => ?_, ?_, by omega⟩
        · simp only [alloc.vec.Vec.length, out1_eq, List.length_append, List.length_singleton] at olen ⊢; omega
        · by_cases old : q.val < i.val
          · obtain ⟨c', h1, h2⟩ := rows q old
            exact ⟨c', by rw [getElem?_push_old out1_eq (by simp only [alloc.vec.Vec.length] at olen; omega), h1], h2⟩
          · have : q = P := Fin.ext (by simp only [P]; omega)
            subst this
            refine ⟨_, getElem?_push_new out1_eq (by simp only [alloc.vec.Vec.length] at olen; omega), ?_⟩
            rw [carriedOutWith_eq]
            simp only [carry, Carry.mk.injEq]
            refine ⟨e1, e2, ?_, ?_, ?_, by simp, ?_, ?_, ?_⟩
            · rw [hfind]
              simp [forward, nums, v7_eq]
            · rw [hfind, hd.canadaRates]
              simp only [Option.map_some, Option.getD_some]
              rw [i4_eq, i2_eq, i3_eq]
              rfl
            · rw [i5_eq, List.drop_zero, ← rep.paid]; rfl
            · rw [l_eq, husr]; rfl
            · rw [hfind]
              simp only [Option.map_some, Option.getD_some]
              rw [i6_eq]
            · rw [hfind]
              simp only [Option.map_some, Option.getD_some]
              simp [forward, nums, v9_eq]
        · intro c' cmem
          rw [out1_eq] at cmem
          rcases List.mem_append.mp cmem with m | m
          · exact ook c' m
          · simp only [List.mem_singleton] at m
            rw [m]
            refine ⟨pc_len, ?_, ?_⟩
            · simp only [alloc.vec.Vec.length, v7_eq]
              exact hok.carried
            · simp only [alloc.vec.Vec.length, v9_eq]
              exact hok.gifts
    · have all : i.val = x.people.length := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨by rw [olen, all], fun q => rows q (by omega), ook⟩
  · refine ⟨by simp, by simp, fun q hq => by simp at hq, by simp⟩

theorem assemble_loop2_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1} (ht : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain y) (usr : alloc.vec.Vec taxes.returns.UsReturn)
    (car : alloc.vec.Vec taxes.returns.CanadaReturn)
    (husr : usr.val.map (usReturn x.people.length) =
      Stages.At.usReturns g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried)
    (huok : ∀ u ∈ usr.val, UsReturnOk x.people.length u)
    (hcar : car.val.filterMap (canadaReturnOf x.people.length) =
      Stages.At.caReturns g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried)
    (hcok : ∀ c ∈ car.val, CaReturnOk x c) :
    taxes.returns.assemble_from_loop2 x.people x.wrappers x.canada_rates x.paid y.xs_us y.paid usr car
      (alloc.vec.Vec.new _) 0#usize ⦃ out =>
      out.length = x.people.length ∧
      (∀ q : Fin x.people.length, ∃ c, out.val[q.val]? = some c ∧
        carry c = Stages.At.carriedOut g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried q) ∧
      ∀ c ∈ out.val, carryValid c ⦄ :=
  assemble_loop2_with_spec hv hs hd ht usr car _ husr huok hcar hcok

/-! ## A year's returns -/

/-- What the Rust's year's returns satisfy beyond what they mean: every
return as its lemma says, at most one US return and one Canadian return per
person, and what each person carries out, one per person, needing no
clamping. -/
structure ReturnsOk (x : taxes.returns.Input) (r : taxes.returns.Returns) : Prop where
  us : ∀ u ∈ r.us.val, UsReturnOk x.people.length u
  usLen : r.us.length ≤ x.people.length
  canada : ∀ c ∈ r.canada.val, CaReturnOk x c
  canadaLen : r.canada.length ≤ x.people.length
  carriedLen : r.carried.length = x.people.length
  carried : ∀ c ∈ r.carried.val, carryValid c

theorem filers_length {people : alloc.vec.Vec taxes.returns.Person} {views : alloc.vec.Vec taxes.Legal}
    {paid : alloc.vec.Vec (alloc.vec.Vec Usize)} {gain : alloc.vec.Vec I128} {isUS : Bool} {fl : alloc.vec.Vec Usize}
    (h : fl.val.map (·.val) = (List.range people.length).filter (filesAt people views paid gain isUS)) :
    fl.length ≤ people.length := by
  have := congrArg List.length h
  simp only [List.length_map] at this
  have := List.length_filter_le (filesAt people views paid gain isUS) (List.range people.length)
  simp only [List.length_range] at this
  simp only [alloc.vec.Vec.length] at *
  omega

/-- The annual output from prepared US credit inputs and the preliminary
Canadian return stage. -/
def preparedAnnualReturnsFor (view : Stages.Views x.people.length) (caGain : Fin x.people.length → ℤ)
    (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
    (receipt : Fin x.people.length → US.Received)
    (paid : Fin x.people.length → US.Category → Source → ℕ) (treaty : Fin x.people.length → Kind → ℕ)
    (weights : Option ((Fin x.people.length → US.Category → Source → ℕ) × (Fin x.people.length → US.Category → Source → ℕ))) : Returns (Fin x.people.length) ℕ :=
  let usOutput := (Stages.groups g us (paidS x) (usGainS x g us)).map
    (Stages.At.usReturnPrepared g us (input x).carried receipt
      (memberTotalsWith receipt us.rates.limits weights) paid treaty)
  ⟨usOutput, Stages.At.caReturns g us ca view (usGainS x g us) caGain (input x).carried,
    Stages.At.carriedOutWith g us ca view (usGainS x g us) caGain (input x).carried usOutput⟩

def preparedAnnualReturns (ctx : AssemblyView x g ca)
    (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
    (receipt : Fin x.people.length → US.Received)
    (paid : Fin x.people.length → US.Category → Source → ℕ) (treaty : Fin x.people.length → Kind → ℕ)
    (weights : Option ((Fin x.people.length → US.Category → Source → ℕ) × (Fin x.people.length → US.Category → Source → ℕ))) : Returns (Fin x.people.length) ℕ :=
  preparedAnnualReturnsFor (g := g) (ca := ca) ctx.views ctx.caGain us receipt paid treaty weights

/-- File the year's returns and carry their results out with the supplied
US source weights. The original annual tables still determine filing and
Canadian tax. -/
theorem assemble_from_prepared_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {base y : taxes.returns.Year1} (ht : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain base)
    (hp : PaidRepAt x ctx.cad ctx.views.canada base.paid) (same : FilingTablesUnchanged base y)
    (receipt : Fin x.people.length → US.Received)
    (paid : Fin x.people.length → US.Category → Source → ℕ) (treaty : Fin x.people.length → Kind → ℕ)
    (rows : USRows x y receipt paid treaty)
    (assigned : Option (alloc.vec.Vec Weights × alloc.vec.Vec Weights))
    (weights : Option ((Fin x.people.length → US.Category → Source → ℕ) × (Fin x.people.length → US.Category → Source → ℕ)))
    (weightsRep : WeightsRep x.people.length assigned weights) :
    taxes.returns.assemble_from x ctx.cad y assigned ⦃ r => returns x.people.length r =
      preparedAnnualReturns ctx us receipt paid treaty weights ∧ ReturnsOk x r ⦄ := by
  unfold taxes.returns.assemble_from
  step with views_spec x.people true as ⟨vs, vs_eq⟩
  step with views_spec x.people false as ⟨cvs, cvs_eq⟩
  have vlen : vs.length = x.people.length := by simp [alloc.vec.Vec.length, vs_eq]
  have cvlen : cvs.length = x.people.length := by simp [alloc.vec.Vec.length, cvs_eq]
  have plen : x.people.length ≤ y.paid.length := by simp only [alloc.vec.Vec.length]; rw [same.paid, ht.paid_len]
  have glen : x.people.length ≤ y.us_gain.length := by simp only [alloc.vec.Vec.length]; rw [same.usGain, ht.us_gain_len]
  have cglen : x.people.length ≤ y.ca_gain.length := by simp only [alloc.vec.Vec.length]; rw [same.caGain, ht.ca_gain_len]
  step with filers_spec x.people vs y.paid y.us_gain true (by omega) plen glen as ⟨fl, fl_eq⟩
  have fin : ∀ q ∈ fl.val, q.val < x.people.length := by
    intro q m
    have : q.val ∈ (List.range x.people.length).filter (filesAt x.people vs y.paid y.us_gain true) := by
      rw [← fl_eq]; exact List.mem_map_of_mem m
    simpa using (List.mem_filter.mp this).1
  have hfl : fl.val.filterMap (person x.people.length) = Returns.filers g us (paidS x) (usGainS x g us) true :=
    filers_read g us (paidS x) (usGainS x g us) true _ (fun p => by simpa only [same.paid, same.usGain] using filesAt_us hv hd ht vs vs_eq p) fl.val fl_eq
  have spouse : ∀ q : Fin x.people.length, (us.view (g.facts q)).spouse =
      (vs.val[q.val]?).bind fun v => v.spouse.bind (person x.people.length) := by
    intro q
    rw [usView_eq hd q, vs_eq, List.getElem?_map, List.getElem?_eq_getElem (by simp)]
    rfl
  step with WP.spec_and (us_groups_spec g us vs fl x.joint fin (by omega) spouse hd.joint)
    (us_groups_members vs fl x.joint fun q m => by have := fin q m; omega) as ⟨groups, hg, hm⟩
  have hg' : groups.val.map (groupAs x.people.length) = Stages.groups g us (paidS x) (usGainS x g us) := by
    rw [hg, hfl]; rfl
  have hm' : ∀ grp ∈ groups.val, (∀ m ∈ grp.1.val, m.val < x.people.length) ∧ grp.1.length ≤ 2 :=
    fun grp mem => ⟨fun m mm => fin m ((hm grp mem).1 m mm), (hm grp mem).2⟩
  have glen' : groups.length ≤ x.people.length := by
    have h1 := congrArg List.length hg
    rw [usGroups_eq] at h1
    simp only [List.length_map] at h1
    have h2 := List.length_filterMap_le (usGroupOf (fun q => (us.view (g.facts q)).spouse.filter
      (· ∈ fl.val.filterMap (person x.people.length))) (g.joint (input x).year)
      (fl.val.filterMap (person x.people.length))) (fl.val.filterMap (person x.people.length))
    have h3 := List.length_filterMap_le (person x.people.length) fl.val
    have h4 := filers_length fl_eq
    simp only [alloc.vec.Vec.length] at *
    omega
  step with assemble_loop0_prepared_spec hv hs hd receipt paid treaty rows assigned weights weightsRep groups hm'  as ⟨usr, husr, usrlen, usrok⟩
  step with filers_spec x.people cvs y.paid y.ca_gain false (by omega) plen cglen as ⟨cfl, cfl_eq⟩
  have cfin : ∀ q ∈ cfl.val, q.val < x.people.length := by
    intro q m
    have : q.val ∈ (List.range x.people.length).filter (filesAt x.people cvs y.paid y.ca_gain false) := by
      rw [← cfl_eq]; exact List.mem_map_of_mem m
    simpa using (List.mem_filter.mp this).1
  have hcfl : cfl.val.filterMap (person x.people.length) = Returns.filers g ca ctx.views.canada ctx.caGain :=
    filers_read g ca ctx.views.canada ctx.caGain false _ (fun p => by simpa only [same.paid, same.caGain] using filesAt_ca hv hd ht cvs cvs_eq p) cfl.val cfl_eq
  simp only [same.paid, same.filed, same.xsUS]
  step with assemble_loop1_spec hv hs hd ht hp cfl cfin as ⟨rates, car, rates_eq, hcar, carlen, carok⟩
  subst rates_eq
  let usOutput := ((Stages.groups g us (paidS x) (usGainS x g us))).map
    (Stages.At.usReturnPrepared g us (input x).carried receipt
      (memberTotalsWith receipt us.rates.limits weights) paid treaty)
  have husr' : usr.val.map (usReturn x.people.length) = usOutput := by
    unfold usOutput
    rw [husr, ← hg', List.map_map]
    rfl
  have hcar' : car.val.filterMap (canadaReturnOf x.people.length) =
      Stages.At.caReturns g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried := by
    rw [hcar, hcfl]; rfl
  step with assemble_loop2_with_spec hv hs hd ht usr car usOutput husr' usrok hcar' carok as ⟨out, outlen, outrows, outok⟩
  refine ⟨?_, ?_⟩
  · unfold preparedAnnualReturns preparedAnnualReturnsFor
    simp only [returns, Returns.mk.injEq]
    refine ⟨husr', hcar', funext fun q => ?_⟩
    obtain ⟨c, h1, h2⟩ := outrows q
    simp only [carriedOut, List.getD_eq_getElem?_getD, List.getElem?_map, h1, Option.map_some, Option.getD_some]
    exact h2
  · have cfll := filers_length cfl_eq
    simp only [alloc.vec.Vec.length] at carlen cfll usrlen glen'
    exact ⟨usrok, by simp only [alloc.vec.Vec.length]; omega, carok, by simp only [alloc.vec.Vec.length]; omega,
      outlen, outok⟩

private theorem preparedAnnualReturns_unassigned (ctx : AssemblyView x g ca) :
    preparedAnnualReturns ctx us (Stages.At.received g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried)
      (Stages.At.canadaPaid g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried)
      (Stages.At.treaty g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried) none =
    Returns.assembleAt g us ca ctx.views.us ctx.views.canada (usGainS x g us) ctx.caGain (input x).carried
      ctx.views.toUS ctx.views.toCA := by
  have groups : Stages.groups g us (paidS x) (usGainS x g us) =
      Stages.groups g us ctx.views.us (usGainS x g us) := by rw [ctx.usd]
  refine Eq.trans ?_ (Stages.At.assemble_eq g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried).symm
  unfold preparedAnnualReturns preparedAnnualReturnsFor
  have usEq : (Stages.groups g us (paidS x) (usGainS x g us)).map
      (Stages.At.usReturnPrepared g us (input x).carried (Stages.At.received g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried)
        (memberTotalsWith (Stages.At.received g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried) us.rates.limits none)
        (Stages.At.canadaPaid g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried)
        (Stages.At.treaty g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried)) =
      Stages.At.usReturns g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried := by
    rw [groups]
    unfold Stages.At.usReturns
    apply List.map_congr_left
    intro grp _
    exact Stages.At.usReturnPrepared_unassigned g us ca ctx.views (usGainS x g us) ctx.caGain (input x).carried grp
  dsimp only
  rw [usEq]
  rfl

/-- Filing uses the already computed treaty and gain-source stages. Here both
countries share the common-unit payment view. -/
theorem assemble_from_at_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1} (ht : TablesRepAt x g us ca ctx.cad ctx.views ctx.caGain y)
    (hp : PaidRepAt x ctx.cad ctx.views.canada y.paid) :
    taxes.returns.assemble_from x ctx.cad y none ⦃ r => returns x.people.length r =
      Returns.assembleAt g us ca ctx.views.us ctx.views.canada (usGainS x g us) ctx.caGain (input x).carried
        ctx.views.toUS ctx.views.toCA ∧ ReturnsOk x r ⦄ := by
  apply WP.spec_mono (assemble_from_prepared_spec hv hs hd ht hp ⟨rfl, rfl, rfl, rfl, rfl⟩
    _ _ _ (usRows_ofTables hv hs hd ht) none none (noAssignedWeights x.people.length))
  rintro r ⟨eq, ok⟩
  exact ⟨eq.trans (preparedAnnualReturns_unassigned ctx), ok⟩

/-- The arithmetic and aligned-payment assumptions for the native tables.
The views' conversions leave amounts alone, and the same payment indices
read each country's native rows. -/
structure AssemblyInputs (ctx : AssemblyView x g ca) : Prop where
  sameLength : ctx.cad.length = x.paid.length
  chosen : CreditView x ctx.views
  smallUS : ∀ p a, a ≤ 2 ^ 75 → ctx.views.toUS p a ≤ 2 ^ 75
  smallCA : ∀ p a, a ≤ 4 * big → ctx.views.toCA p a ≤ 8 * big
  smallCap : ∀ p a, a ≤ 2 * 2 ^ 50 → ctx.views.toCA p a ≤ 4 * 2 ^ 50
  boundGift : ∀ p, total (ctx.views.canada p) giftGain ≤ 2 ^ 50
  boundGain : ∀ p, (ctx.caGain p).natAbs ≤ 2 ^ 50
  boundPaid : ∀ p, total (ctx.views.canada p) (·.amount) ≤ 2 ^ 50
  selectCA : ∀ p places, (∀ i ∈ places.val, i.val < x.paid.length) →
    placesAs (personOr x.people.length p) x.paid places = paidS x p →
    placesAs (personOr x.people.length p) ctx.cad places = ctx.views.canada p
  sourceRead : ∀ p c, itemsAs (personOr x.people.length p) ctx.cad c = Stages.xsCA g ca ctx.views.canada p →
    placed ctx.cad c → itemsAs (personOr x.people.length p) x.paid c = Stages.xsCA g ca (paidS x) p

/-- The native annual path after construction of the paired payment views,
from the treaty tables through both countries' returns and their carries. -/
theorem assemble_prepared_at_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    (ctx : AssemblyView x g ca)
    (ready : AssemblyInputs ctx) :
    (do
      let y ← taxes.returns.year1_at x ctx.cad
      taxes.returns.assemble_from x ctx.cad y none) ⦃ r => returns x.people.length r =
        Returns.assembleAt g us ca ctx.views.us ctx.views.canada (usGainS x g us) ctx.caGain (input x).carried
          ctx.views.toUS ctx.views.toCA ∧ ReturnsOk x r ⦄ := by
  step with year1_at_spec hv hs hd ctx.cad ctx.views ctx.usd ctx.caGain ctx.gainLaw ready.sameLength
    ready.chosen ready.smallUS ready.smallCA ready.smallCap ready.boundGift ready.boundGain ready.selectCA
    ready.boundPaid ready.sourceRead as ⟨y, rep, pr⟩
  exact assemble_from_at_spec hv hs hd rep pr

/-- Filing for the original common-unit entry point. -/
theorem assemble_from_common_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {y : taxes.returns.Year1} (ht : TablesRep x g us ca y) :
    taxes.returns.assemble_from x x.paid y none ⦃ r => returns x.people.length r =
      Returns.of g us ca (input x).paid (input x).usGains (input x).canadaGains (input x).carried ∧ ReturnsOk x r ⦄ := by
  let common : AssemblyView x g ca := ⟨x.paid, Stages.Views.common (paidS x), caGainS x g ca,
    rfl, fun _ => rfl, fun _ => rfl⟩
  exact assemble_from_at_spec (ctx := common) hv hs hd ht (paidRep_ofTables hs ht)

/-- **The Rust's year's returns are the specification's** (`Returns.of`). -/
theorem assemble_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca) :
    taxes.returns.assemble x ⦃ r => returns x.people.length r =
      Returns.of g us ca (input x).paid (input x).usGains (input x).canadaGains (input x).carried ∧ ReturnsOk x r ⦄ := by
  unfold taxes.returns.assemble
  step with year1_spec hv hs hd as ⟨y, ht⟩
  exact assemble_from_common_spec hv hs hd ht

/-! ## The year, assessed -/

theorem priorYear_le (tax agi : ℕ) (separate : Bool) : US.priorYear tax agi separate ≤ 2 * tax := by
  unfold US.priorYear; split <;> omega

theorem sum_le_of_count {α : Type} (l : List α) (f : α → ℕ) (B N : ℕ) (h : ∀ a ∈ l, f a ≤ B)
    (hl : l.length ≤ N) : (l.map f).sum ≤ N * B :=
  le_trans (sum_map_le_length_mul l f B h) (Nat.mul_le_mul_right _ hl)

theorem canadaReturnOf_ok {c : taxes.returns.CanadaReturn} (hok : CaReturnOk x c) :
    canadaReturnOf x.people.length c = some ⟨⟨c.person.val, hok.person⟩, canadaReturn c.filed, c.federal.val,
      c.provincial.val, c.recovery.val, c.contributions.val, (forward 7 c.carried, forwardMoved c.moved),
      (forward 5 c.gifts, forwardMoved c.gifts_moved)⟩ := by
  simp [canadaReturnOf, person, hok.person]

/-- **What each person carries out of the year, with their net tax owing to
Canada, is the specification's** (`Engine.carriedOut`). -/
theorem settle_loop_spec (r : taxes.returns.Returns) (hr : ReturnsOk x r) :
    taxes.returns.settle_loop x r (alloc.vec.Vec.new _) 0#usize ⦃ o =>
      o.1 = r.us ∧ o.2.1 = r.canada ∧ o.2.2.1 = r.carried ∧ o.2.2.2.length = x.people.length ∧
      (∀ q : Fin x.people.length, ∃ c, o.2.2.2.val[q.val]? = some c ∧
        carry c = Engine.carriedOut (returns x.people.length r) (input x).withheld q) ∧
      ∀ c ∈ o.2.2.2.val, carryValid c ⦄ := by
  have hlen := hr.carriedLen
  unfold taxes.returns.settle_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => r.carried.length - i.val)
    (inv := fun (out, i) => i.val ≤ r.carried.length ∧ out.length = i.val ∧
      (∀ q : Fin x.people.length, q.val < i.val → ∃ c, out.val[q.val]? = some c ∧
        carry c = Engine.carriedOut (returns x.people.length r) (input x).withheld q) ∧
      ∀ c ∈ out.val, carryValid c)
  · rintro ⟨out, i⟩ ⟨le, olen, rows, ook⟩
    simp only
    unfold taxes.returns.settle_loop.body
    dsimp only
    split
    · have lt : i.val < r.carried.length := by scalar_tac
      have lt' : i.val < r.carried.val.length := by simpa using lt
      have ilt : i.val < x.people.length := by rw [← hlen]; exact lt
      let P : Fin x.people.length := ⟨i.val, ilt⟩
      have hfind := returns_find_canada r.canada.val P i rfl (fun c m => (hr.canada c m).person)
      step with canada_of_spec r.canada i as ⟨o, o_eq⟩
      apply WP.spec_bind (Pₘ := fun owing : U128 => owing.val =
        (((returns x.people.length r).canada.find? (·.person = P)).map
          (Engine.canadaOwing (input x).withheld)).getD 0)
      · cases o with
        | none =>
          simp only at o_eq ⊢
          simp only [WP.spec_ok]
          show _ = ((((r.canada.val.filterMap (canadaReturnOf x.people.length)).find? (·.person = P)).map
            (Engine.canadaOwing (input x).withheld)).getD 0)
          rw [hfind, o_eq]
          rfl
        | some j =>
          simp only at o_eq ⊢
          obtain ⟨hj, hfound⟩ := o_eq
          step with alloc.vec.Vec.index_usize_spec r.canada j hj as ⟨cr, cr_eq⟩
          have crmem : cr ∈ r.canada.val := by rw [cr_eq]; exact List.getElem_mem _
          have hok := hr.canada cr crmem
          have b92 : (2 : ℕ) ^ 92 ≤ 2 ^ 120 := by norm_num
          step with canada_owing_wide_spec x cr hok.person (le_trans hok.parts.1 b92) (le_trans hok.parts.2.1 b92)
            (le_trans hok.parts.2.2 b92) as ⟨ow, ow1, ow2⟩
          show _ = ((((r.canada.val.filterMap (canadaReturnOf x.people.length)).find? (·.person = P)).map
            (Engine.canadaOwing (input x).withheld)).getD 0)
          rw [hfind, hfound, ← cr_eq, Option.bind_some, canadaReturnOf_ok hok]
          exact ow2 _ (by rw [canadaReturnOf_ok hok]; rfl)
      · rintro owing owing_eq
        step with alloc.vec.Vec.index_usize_spec r.carried i lt as ⟨c, c_eq⟩
        step with copy_carry_spec c owing as ⟨c1, c1_eq, c1_ok⟩
        have room : out.length < Usize.max := by have := r.carried.property; scalar_tac
        step with alloc.vec.Vec.push_spec out c1 room as ⟨out1, out1_eq⟩
        step as ⟨i1, i1_eq⟩
        have hc : (returns x.people.length r).carried P = carry c := by
          show (r.carried.val.map carry).getD i.val Carry.none = carry c
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt', c_eq]
          rfl
        refine ⟨by omega, ?_, fun q hq => ?_, ?_, by omega⟩
        · simp only [alloc.vec.Vec.length, out1_eq, List.length_append, List.length_singleton] at olen ⊢; omega
        · by_cases old : q.val < i.val
          · obtain ⟨c', h1, h2⟩ := rows q old
            exact ⟨c', by rw [getElem?_push_old out1_eq (by simp only [alloc.vec.Vec.length] at olen; omega), h1], h2⟩
          · have : q = P := Fin.ext (by simp only [P]; omega)
            subst this
            refine ⟨c1, getElem?_push_new out1_eq (by simp only [alloc.vec.Vec.length] at olen; omega), ?_⟩
            rw [c1_eq]
            unfold Engine.carriedOut
            rw [hc, owing_eq]
            rfl
        · intro c' cmem
          rw [out1_eq] at cmem
          rcases List.mem_append.mp cmem with m | m
          · exact ook c' m
          · simp only [List.mem_singleton] at m
            rw [m]
            exact c1_ok (hr.carried c (by rw [c_eq]; exact List.getElem_mem _))
    · have all : i.val = r.carried.length := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨trivial, trivial, trivial, by rw [olen, all, hlen], fun q => rows q (by omega), ook⟩
  · refine ⟨by simp, by simp, fun q hq => by simp at hq, by simp⟩

/-- **What the Rust's assessed year reads exactly**: every person it names
among the `n` people, every member's year needing no clamping, each entry of
a US return's members' carried tax ten years long, each Canadian return's
minimum tax carried seven years long, and what each person carries, one per
person, needing no clamping. -/
structure OutputValid (n : ℕ) (a : taxes.returns.Assessed) : Prop where
  us : ∀ u ∈ a.year.us.val, (∀ m ∈ u.members.val, m.val < n) ∧ (∀ m ∈ u.years.val, m.1.val < n ∧ receivedValid m.2) ∧
    ∀ m ∈ u.carried.val, m.1.val < n ∧ ∀ k s, (perSource id (perCategory id m.2 k) s).1.left.length = 10
  canada : ∀ c ∈ a.year.canada.val, c.person.val < n ∧ c.carried.length = 7 ∧ c.gifts.length = 5
  yearCarriedLen : a.year.carried.length = n
  yearCarried : ∀ c ∈ a.year.carried.val, carryValid c
  carriedLen : a.carried.length = n
  carried : ∀ c ∈ a.carried.val, carryValid c

/-- **Settlement of an assembled year.** This does not assume how the
returns were assembled. Their representation and bounds are required. -/
theorem settle_spec (r : taxes.returns.Returns) (r_ok : ReturnsOk x r) (hn : x.people.length < 2 ^ 32) :
    taxes.returns.settle x r ⦃ a =>
      assessed x.people.length a = (input x).settle (input x).canadaRates (returns x.people.length r) ∧
      OutputValid x.people.length a ⦄ := by
  unfold taxes.returns.settle
  step with settle_loop_spec r r_ok as ⟨v, v1, v2, carried, h1, h2, h3, clen, crows, cok⟩
  subst h1 h2 h3
  have hc : ∀ u ∈ r.us.val, ∀ m ∈ u.carried.val, m.1.val < x.people.length :=
    fun u um m mm => ((r_ok.us u um).carried m mm).1
  have ul : r.us.val.length ≤ 2 ^ 32 := le_of_lt (lt_of_le_of_lt r_ok.usLen hn)
  have cl : r.canada.val.length ≤ 2 ^ 32 := le_of_lt (lt_of_le_of_lt r_ok.canadaLen hn)
  -- What the year refunds.
  have per1 : ∀ u ∈ r.us.val, (u.carried.val.map backsOf).sum ≤ 2 * 2 ^ 80 := by
    intro u um
    have h2 := (r_ok.us u um).carriedLen
    simp only [alloc.vec.Vec.length] at h2
    exact sum_le_of_count u.carried.val backsOf _ 2 (r_ok.us u um).backs h2
  have fits1 : (r.us.val.map fun u => (u.carried.val.map backsOf).sum).sum ≤ wide :=
    le_trans (sum_le_of_count r.us.val _ _ _ per1 ul) (by norm_num [wide])
  step with refund_wide_spec r (n := x.people.length) hc fits1 as ⟨rf, rf_eq⟩
  -- The base of the next year's US instalments.
  have per2 : ∀ u ∈ r.us.val, priorOf u ≤ 128 * big := by
    intro u um
    obtain ⟨o1, o2, o3, o4⟩ := (r_ok.us u um).owed
    have := priorYear_le (owed u.owed).total u.agi.val (decide (filing u.filing = .separate))
    have ht : (owed u.owed).total ≤ 64 * big := by simp only [US.Owed.total, owed]; omega
    unfold priorOf
    omega
  have fits2 : Engine.usBase (returns x.people.length r) ≤ wide := by
    rw [returns_usBase_eq]
    exact le_trans (sum_le_of_count r.us.val priorOf _ _ per2 ul) (by norm_num [big, wide])
  step with us_base_wide_spec r x.people.length (fun u um => (r_ok.us u um).owed) fits2 as ⟨ub, ub_eq⟩
  -- The base of the next year's Canadian instalments.
  have per3 : ∀ c ∈ r.canada.val, canadaBaseOf x c ≤ 3 * 2 ^ 92 := by
    intro c cm
    have hok := r_ok.canada c cm
    obtain ⟨p1, p2, p3⟩ := hok.parts
    unfold canadaBaseOf
    rw [canadaReturnOf_ok hok]
    simp only [Option.elim]
    generalize (2 : ℕ) ^ 92 = K at p1 p2 p3 ⊢
    split
    · omega
    · simp only [Engine.canadaOwing, Canada.netTaxOwing]; omega
  have fits3 : Engine.canadaBase (input x).canadaRates (returns x.people.length r) (input x).withheld
      (input x).carried ≤ wide := by
    rw [returns_canadaBase_eq]
    exact le_trans (sum_le_of_count r.canada.val _ _ _ per3 cl) (by norm_num [wide])
  have b92 : (2 : ℕ) ^ 92 ≤ 2 ^ 120 := by norm_num
  step with canada_base_wide_spec x r (fun c m => (r_ok.canada c m).person)
    (fun c m => ⟨le_trans (r_ok.canada c m).parts.1 b92, le_trans (r_ok.canada c m).parts.2.1 b92,
      le_trans (r_ok.canada c m).parts.2.2 b92⟩) fits3 as ⟨cb, cb_eq⟩
  refine ⟨?_, ?_⟩
  · unfold Engine.Input.settle
    refine (Engine.Assessed.mk.injEq _ _ _ _ _ _ _ _ _ _).mpr ⟨rfl, rf_eq, ub_eq, cb_eq, funext fun q => ?_⟩
    obtain ⟨c, h1, h2⟩ := crows q
    simp only [carriedOut, List.getD_eq_getElem?_getD, List.getElem?_map, h1, Option.map_some, Option.getD_some]
    exact h2
  · exact ⟨fun u um => ⟨(r_ok.us u um).members, (r_ok.us u um).years, (r_ok.us u um).carried⟩,
      fun c cm => ⟨(r_ok.canada c cm).person, (r_ok.canada c cm).carried, (r_ok.canada c cm).gifts⟩, r_ok.carriedLen, r_ok.carried, clen, cok⟩

/-- **The Rust's year, assessed, is the specification's**
(`Engine.Input.assess`), and reads exactly (`OutputValid`). -/
theorem assess_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca) :
    taxes.returns.assess x ⦃ a =>
      assessed x.people.length a = (input x).assess g us ca ∧ OutputValid x.people.length a ⦄ := by
  unfold taxes.returns.assess
  step with assemble_spec hv hs hd as ⟨r, r_eq, r_ok⟩
  step with settle_spec r r_ok hs.people as ⟨a, a_eq, a_ok⟩
  exact ⟨by rw [a_eq, r_eq, ← hd.canadaRates]; rfl, a_ok⟩

end Setting

end Merrillfront.Law.RustTaxes
