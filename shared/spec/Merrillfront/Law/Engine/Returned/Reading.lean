module

public import Merrillfront.Law.Engine.Returned.Carry
public import Merrillfront.Law.Engine.Returned.Holding

/-!
# What the Rust reads of a person's payments is what the law reads

One lemma for each function of `returns/reading.rs`, up to a person's
payments with what each country reads of them (`reported`) and their year as
a US return reads it (`us_received`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes.Returned.Reading

open taxes.returns.reading

variable {n : ℕ} (p : Fin n) {ws : alloc.vec.Vec taxes.Wrapper} {q : Usize} {a b y : U128} {ab : Bool}
  {sh : taxes.Shelters} {x : taxes.Payment} {i j : taxes.treaty.Item} {r : Row} {ps qs : alloc.vec.Vec taxes.Payment}
  {es us : alloc.vec.Vec (taxes.Payment × taxes.treaty.Item)} {rs : alloc.vec.Vec Row}

attribute [local grind =] UScalar.ofNatCore_val_eq Usize.ofNatCore_val_eq

/-- A payment to `p`; an item; and a row, with its source. -/
def pay (x : taxes.Payment) : Payment (Fin n) ℕ Item := ⟨p, date x.date, x.account.val, x.amount.val, flow x.flow⟩
def entry (e : taxes.Payment × taxes.treaty.Item) := (pay p e.1, treatyItem e.2)
def row (r : Row) := (entry p (r.paid, r.item), source r.source)

/-! ## One payment -/

theorem same_kind (k k' : taxes.Kind) : taxes.same_kind k k' = .ok (decide (kind k = kind k')) := by
  cases k <;> cases k' <;> simp [taxes.same_kind, taxes.kind_index, kind]

theorem same_source (z z' : taxes.Source) : taxes.same_source z z' = .ok (decide (source z = source z')) := by
  cases z <;> cases z' <;> simp [taxes.same_source, taxes.source_index, source]

theorem same_wrapper (w w' : taxes.Wrapper) : taxes.same_wrapper w w' = .ok (decide (RustTaxes.wrapper w = RustTaxes.wrapper w')) := by
  cases w <;> cases w' <;> simp [taxes.same_wrapper, taxes.wrapper_index, RustTaxes.wrapper]

theorem same_item : taxes.treaty.same_item i j = .ok (decide (treatyItem i = treatyItem j)) := by
  rcases i with _ | _ | _ | _ | _ | ⟨_ | _⟩ <;> rcases j with _ | _ | _ | _ | _ | ⟨_ | _⟩ <;>
    simp [taxes.treaty.same_item, taxes.treaty.same_benefit, treatyItem, benefit, UScalar.eq_equiv, Bool.decide_and] <;> grind

theorem item_kind (i : taxes.treaty.Item) : ∃ k, taxes.treaty.kind i = .ok k ∧ kind k = (treatyItem i).kind := by
  cases i <;> simp [taxes.treaty.kind, kind, treatyItem, CanadaUS.Item.kind]

theorem item_of (x : taxes.Payment) : ∃ o, taxes.returns.item_of x = .ok o ∧ (pay p x).item? = o.map item := by
  cases h : x.flow <;> simp [taxes.returns.item_of, h, pay, flow, Payment.item?]

@[grind →] theorem wrapper_of {w : taxes.Wrapper} : taxes.returns.wrapper ws q = .ok w → RustTaxes.wrapper w = wrappers ws q.val := by
  unfold taxes.returns.wrapper; back
  rintro (⟨h, hw⟩ | ⟨h, rfl⟩) <;> simp_all [wrappers, List.getD, RustTaxes.wrapper]

@[grind →] theorem shelters_of {w : taxes.Wrapper} {o : Bool} : taxes.shelters sh w = .ok o → o = shelters sh (RustTaxes.wrapper w) := by
  cases w <;> runs taxes.shelters shelters, RustTaxes.wrapper

@[grind →] theorem item_treaty {t : taxes.Item} : taxes.returns.item_treaty t = .ok i → treatyItem i = (item t).treaty := by
  cases t <;> runs taxes.returns.item_treaty treatyItem, item, Item.treaty, benefit, program

@[grind →] theorem pension {w : taxes.Wrapper} {o : Option Bool} : taxes.returns.pension w = .ok o → o = (RustTaxes.wrapper w).pension := by
  cases w <;> runs taxes.returns.pension RustTaxes.wrapper, Wrapper.pension

theorem read_one {o : Option taxes.treaty.Item} : taxes.returns.read ws sh x = .ok o →
    o.map treatyItem = (pay p x).read (wrappers ws) (shelters sh) := by
  rcases x with ⟨_, _, _, _, _ | _ | _ | _ | _⟩ <;> runs taxes.returns.read Payment.read, pay, flow, treatyItem

@[grind →] theorem treaty_source {o : taxes.Source} : taxes.treaty.source ab a i = .ok o →
    source o = CanadaUS.source ab a.val (treatyItem i) := by
  cases i <;> unfold taxes.treaty.source taxes.treaty.us_may_tax taxes.treaty.at_home <;>
    runs taxes.us.sale_at_home CanadaUS.source, CanadaUS.usMayTax, CanadaUS.atHome, US.saleAtHome, source, treatyItem, benefit

theorem date_year (d : taxes.Date) : (date d).year = d.year.val := by unfold date; split <;> rfl

/-! ## The payments of the year, and what a country reads of them -/

theorem paid_to (hq : q.val = p.val) : paid_to a ps q = .ok qs →
    qs.val.map (pay p) = Returns.paidTo ⟨a.val⟩ (ps.val.filterMap (payment n)) p := by
  intro run
  rw [pick_loop ps.val (·.2.val) (·.1.val.map (pay p)) (·.val.map (pay p))
    (fun x => if x.person.val = p.val ∧ x.date.year.val = a.val then some (pay p x) else none) ?_ run]
  · simp only [Returns.paidTo, List.filter_filterMap]
    refine List.filterMap_congr fun x _ => ?_
    by_cases h : x.person.val = p.val
    · simp [payment, person, h, pay, Option.filter, Date.taxYear, date_year]
    · by_cases l : x.person.val < n <;> simp [payment, person, h, l, Option.filter, Fin.ext_iff]
  · rintro ⟨_, _⟩ o; runs paid_to_loop.body

theorem items_of {g : Given (Fin n) ℕ} (hw : g.wrapper = wrappers ws) {T : Wrapper → Bool} (hT : ∀ a, T (g.wrapper a) = shelters sh (g.wrapper a)) :
    items ws sh ps = .ok es → es.val.map (entry p) = Returns.items g T (ps.val.map (pay p)) := by
  intro run
  have read x : (pay p x).read g.wrapper T = (pay p x).read g.wrapper (shelters sh) := by simp only [Payment.read, hT]
  rw [pick_loop ps.val (·.2.val) (·.1.val.map (entry p)) (·.val.map (entry p))
    (fun x => ((pay p x).read g.wrapper (shelters sh)).map (pay p x, ·)) ?_ run]
  · simp [Returns.items, List.filterMap_map, read]
  · rintro ⟨_, _⟩ o; unfold items_loop.body; back
    rintro (⟨_, x, hx, o, ho, out, hp, i, hi, rfl⟩ | ⟨_, rfl⟩)
    · have := read_one p ho
      cases o <;> simp_all [push_inv, entry, ← this]
    · grind

theorem total_filter {α : Type} (l : List α) (c : α → Bool) (f : α → ℕ) :
    total (l.filter c) f = total l fun e => if c e then f e else 0 := by
  induction l with
  | nil => rfl
  | cons e l ih => by_cases h : c e <;> simp_all [total]

theorem gross_of : gross es i = .ok y →
    y.val = total ((es.val.map (entry p)).filter (·.2 = treatyItem i)) (·.1.amount) := by
  intro run
  rw [sum_loop es.val (·.2.val) (·.1.val) (·.val) (fun e => if treatyItem e.2 = treatyItem i then e.1.amount.val else 0) ?_ run]
  · rw [total_filter]; simp [total, entry, pay, Function.comp_def]; congr
  · rintro ⟨_, _⟩ o; unfold gross_loop.body; simp only [same_item]; back; grind

theorem rows_of {g : Given (Fin n) ℕ} (hg : g.abroad p = ab) : rows ab es us = .ok rs →
    rs.val.map (row p) = (es.val.map (entry p)).map fun e => (e, Returns.source g p (us.val.map (entry p)) e.2) := by
  intro run
  rw [push_loop es.val (·.2.val) (·.1.val.map (row p)) (·.val.map (row p))
    (fun e => (entry p e, Returns.source g p (us.val.map (entry p)) (treatyItem e.2))) ?_ run]
  · simp [entry]
  · rintro ⟨_, _⟩ o; have := @gross_of n p; subst hg; runs rows_loop.body row, Returns.source

/-! ## What the rows come to -/

/-- What a part of a return counts of a row: `f`, whatever its source. -/
def Counts (ws : alloc.vec.Vec taxes.Wrapper) (pick : Pick) (f : Payment (Fin n) ℕ Item × CanadaUS.Item → ℕ) : Prop :=
  ∀ r c w, counts pick r = .ok c → (c = true → worth ws pick r = .ok w) → (if c then w.val else 0) = f (row p r).1

theorem amount_of {z : Option taxes.Source} {pick : Pick} {f} (each : Counts p ws pick f) :
    amount ws rs pick z = .ok y →
    y.val = total (rs.val.map (row p)) fun e => if z.all (source · = e.2) then f e.1 else 0 := by
  intro run
  rw [sum_loop rs.val (·.2.val) (·.1.val) (·.val) (fun r => if z.all (source · = source r.source) then f (row p r).1 else 0) ?_ run]
  · simp [total]; rfl
  · rintro ⟨_, _⟩ o; unfold amount_loop.body arises; cases z <;> simp only [same_source] <;> back <;> grind [Counts]

theorem sources_of {pick : Pick} {f} (each : Counts p ws pick f) {t : taxes.PerSource U128} (run : sources ws rs pick = .ok t)
    (z : Source) : amounts t z = total (rs.val.map (row p)) fun e => if e.2 = z then f e.1 else 0 := by
  revert run; unfold sources; back
  rintro ⟨a, ha, b, hb, c, hc, rfl⟩
  cases z <;> simp [amounts, perSource, amount_of p each ha, amount_of p each hb, amount_of p each hc, source, eq_comm]

/-! ## The US's reading -/

theorem counts_from (k : taxes.Kind) : Counts p ws (.From k) fun e => if e.2.kind = kind k then e.1.amount else 0 := by
  intro r c w
  obtain ⟨o, ho, -⟩ := item_of p r.paid; obtain ⟨k', hk, hk'⟩ := item_kind r.item
  simp only [counts, worth, ho, hk, bind_ok, same_kind, row, entry, pay, ← hk']; grind

theorem counts_qualified : Counts p ws .Qualified fun e =>
    if (e.1.item?.any fun | .dividends _ _ q => q | _ => false) ∧ e.2.kind = .dividends then e.1.amount else 0 := by
  intro r c w
  obtain ⟨o, ho, ho'⟩ := item_of p r.paid; obtain ⟨k', hk, hk'⟩ := item_kind r.item
  simp only [counts, worth, ho, hk, bind_ok, same_kind, row, entry, ← hk', ho']
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _⟩ <;> simp [item, pay] <;> grind [kind]

theorem deferred_of {o : Option (taxes.us.Deferring × U128)} (run : taxes.returns.deferred_of ws x = .ok o) :
    (pay p x).deferred (wrappers ws) = o.map fun d => (deferring d.1, d.2.val) := by
  revert run; rcases x with ⟨_, _, _, _, ⟨_, _ | t⟩ | _ | _ | _ | _⟩ <;> simp only [taxes.returns.deferred_of] <;> back <;>
    try (rintro rfl; rfl)
  rintro ⟨w, hw, q, hq, h⟩
  simp only [Payment.deferred, pay, flow, Option.map_some, deferral, ← wrapper_of hw]
  cases w <;> simp only [taxes.returns.deferring, Result.ok.injEq] at hq <;> subst hq <;> revert h <;> back <;>
    simp [RustTaxes.wrapper, Wrapper.deferring] <;> grind [deferring]

theorem same_deferring (k k' : taxes.us.Deferring) :
    taxes.returns.same_deferring k k' = .ok (decide (deferring k = deferring k')) := by
  cases k <;> cases k' <;> simp [taxes.returns.same_deferring, deferring]

theorem counts_deferred (d : taxes.us.Deferring) : Counts p ws (.Deferred d) fun e => if e.2.kind = .wages then
    ((e.1.deferred (wrappers ws)).filter (·.1 = deferring d)).elim 0 (·.2) else 0 := by
  intro r c w
  obtain ⟨o, ho, -⟩ := item_of p r.paid; obtain ⟨k', hk, hk'⟩ := item_kind r.item
  simp only [counts, worth, ho, hk, bind_ok, same_kind, row, entry, ← hk']; back
  rintro rfl hw
  by_cases hk : kind k' = kind taxes.Kind.Wages
  · obtain ⟨o, ho, hw⟩ := hw (by simpa using hk)
    rw [deferred_of p ho]
    revert hw
    rcases o with _ | ⟨f, _⟩ <;> simp only [same_deferring, Option.map] <;> back <;>
      grind [Option.filter, kind]
  · simp_all [kind]

theorem counts_benefits (b : Bool) : Counts p ws (.Section86 b) fun e => bif (match e.2 with
    | .benefits t => decide (CanadaUS.benefit b t = .socialSecurity)
    | _ => false) then e.1.amount else 0 := by
  intro r c w
  obtain ⟨o, ho, -⟩ := item_of p r.paid
  simp only [counts, worth, ho, bind_ok, row, entry]
  rcases r.item with _ | _ | _ | _ | _ | ⟨_ | _⟩ <;> cases b <;>
    simp [taxes.treaty.benefit, taxes.returns.social_security, treatyItem, benefit, CanadaUS.benefit, pay] <;> grind

/-! ## What the payments come to -/

theorem paid_total_of {of : Of} (f : Payment (Fin n) ℕ Item → ℕ) (each : ∀ x w, paid_worth ws of x = .ok w → w.val = f (pay p x)) :
    paid_total ws ps of = .ok y → y.val = total (ps.val.map (pay p)) f := by
  intro run
  rw [sum_loop ps.val (·.2.val) (·.1.val) (·.val) (fun x => f (pay p x)) ?_ run]
  · simp [total]; rfl
  · rintro ⟨_, _⟩ o; runs paid_total_loop.body

theorem contributed_to {w : taxes.Wrapper} : paid_total ws ps (.Contributed w) = .ok y →
    y.val = Returns.contributedTo (wrappers ws) (ps.val.map (pay p)) (RustTaxes.wrapper w) := by
  refine paid_total_of p _ ?_
  rintro ⟨_, _, a, _, _ | _ | _ | _ | _⟩ w <;> simp only [paid_worth, same_wrapper, pay, flow] <;> back <;> grind

theorem premium {g : Given (Fin n) ℕ} (hw : g.wrapper = wrappers ws) : taxes.returns.reading.premium ws x = .ok y →
    y.val = Returns.premium g (pay p x) := by
  rw [Returns.premium, hw]; cases hf : x.flow <;> unfold taxes.returns.reading.premium <;> simp only [hf, pay, flow, same_wrapper] <;>
    back <;> grind [RustTaxes.wrapper]

theorem premiums {g : Given (Fin n) ℕ} (hw : g.wrapper = wrappers ws) : paid_total ws ps .Premium = .ok y →
    y.val = total (ps.val.map (pay p)) (Returns.premium g) :=
  paid_total_of p _ fun _ _ h => premium p hw (by simpa [paid_worth] using h)

theorem given_of {cash : Bool} : paid_total ws ps (.Given cash) = .ok y →
    y.val = Returns.givenOf (ps.val.map (pay p)) cash := by
  refine paid_total_of p _ ?_
  rintro ⟨_, _, a, _, _ | _ | _ | _ | ⟨_ | _⟩⟩ w <;> cases cash <;> simp only [paid_worth, pay, flow, gift] <;> back <;> grind

theorem donated {loss : Bool} : paid_total ws ps (.Donated loss) = .ok y →
    y.val = Returns.donated (ps.val.map (pay p)) loss := by
  refine paid_total_of p _ ?_
  rintro ⟨_, _, a, _, _ | _ | _ | _ | ⟨_ | _⟩⟩ w <;> simp only [paid_worth, pay, flow, gift] <;> back <;> grind [loss]

theorem sponsored_wages {g : Given (Fin n) ℕ} (hw : g.wrapper = wrappers ws) : paid_total ws ps .Sponsored = .ok y →
    y.val = Returns.sponsoredWages g (ps.val.map (pay p)) := by
  unfold Returns.sponsoredWages; rw [hw]
  refine paid_total_of p _ ?_
  rintro ⟨_, _, a, _, ⟨_ | _ | _ | _ | _ | _, _ | _⟩ | _ | _ | _ | _⟩ w <;> simp only [paid_worth, same_wrapper, pay, flow, item, deferral, Option.map] <;>
    back <;> grind [RustTaxes.wrapper]

/-! ## The retirement distributions -/

theorem check_day {d : taxes.Date} : taxes.returns.reading.check_day d = .ok () → dateValid d := by
  unfold taxes.returns.reading.check_day; back; grind [dateValid, Holding.days_in]

theorem past59 {born d : taxes.Date} {o : Bool} {g : Given (Fin n) ℕ} (hb : g.born p = date born) :
    taxes.returns.reading.past59 born d = .ok o → o = g.past59 p (date d) := by
  unfold taxes.returns.reading.past59; back
  simp only [UScalar.eq_equiv, UScalar.ofNatCore_val_eq]
  rintro ⟨_, h, _, h', e, he, f, hf, k, hk, l, hl, m, hm, H⟩
  simp only [Given.past59, hb, date, check_day h, check_day h', _root_.dite_true]
  rcases H with ⟨c, rfl⟩ | ⟨c, ⟨d, rfl⟩ | ⟨d, rfl⟩⟩ <;> rw [Bool.eq_iff_iff] <;> simp <;> omega

@[grind →] theorem plan_of {w : taxes.Wrapper} {o : taxes.us.Plan} : taxes.returns.plan w a b = .ok o →
    plan o = (RustTaxes.wrapper w).plan a.val b.val := by
  cases w <;> runs taxes.returns.plan plan, RustTaxes.wrapper, Wrapper.plan, recovery

theorem excluded {d : taxes.us.Distribution} : taxes.us.excluded d = .ok y → y.val = (distribution d).excluded := by
  rcases d with ⟨⟨_ | _⟩ | _ | _ | _ | _ | _, _, _, _, _, _⟩ <;> unfold taxes.us.excluded <;> back <;>
    grind [distribution, plan, recovery, US.Distribution.excluded]

/-- A person's investment in each account's contract. -/
def invested (v : alloc.vec.Vec U128) (a : ℕ) : ℕ := (nums v).getD a 0

theorem includes_annuity {c : Bool} : includes_annuity ab i = .ok c →
    c = (match treatyItem i with | .benefits b => decide (CanadaUS.benefit ab b = .annuity) | _ => false) := by
  rcases i with _ | _ | _ | _ | _ | ⟨_ | _⟩ <;> cases ab <;>
    simp [taxes.returns.reading.includes_annuity, taxes.treaty.benefit, taxes.returns.annuity, treatyItem, benefit, CanadaUS.benefit, eq_comm]

theorem investment_in {v : alloc.vec.Vec U128} : taxes.returns.investment_in v q = .ok y → y.val = invested v q.val := by
  unfold taxes.returns.investment_in; back
  rintro (⟨h, hy⟩ | ⟨h, rfl⟩) <;> simp_all [invested, nums, List.getD]

theorem invested_set {v : alloc.vec.Vec U128} (h : q.val < v.val.length) :
    invested (v.set q b) = Function.update (invested v) q.val b.val := by
  funext k
  by_cases e : k = q.val <;> simp [invested, nums, List.getD, e, h, Function.update, eq_comm]

theorem distribution_of {born : taxes.Date} {g : Given (Fin n) ℕ} (hw : g.wrapper = wrappers ws) (hb : g.born p = date born)
    (ha : g.abroad p = ab) {o : Option taxes.us.Distribution} : taxes.returns.reading.distribution ws born ab a x = .ok o →
    o.map distribution = Returns.distribution g p a.val (pay p x) := by
  have hr : (g.facts p).status.residentInCanada = ab := ha
  obtain ⟨i, hi, hi'⟩ := item_of p x
  unfold taxes.returns.reading.distribution Returns.distribution
  rw [hi, hi', hr, ha, hw]
  cases hf : x.flow <;> simp only [pay, hf, flow, bind_ok]
  case Withdrawn worth =>
    back; rintro ⟨w, hw', q, hq, run⟩; revert run
    have := pension hq; rw [wrapper_of hw'] at this; rw [← this]
    cases q <;> back
    · rintro rfl; rfl
    · rintro ⟨r, hr, c, hc, z, hz, rfl⟩
      simp [distribution, plan_of hr, wrapper_of hw', ← past59 p hb hc, treaty_source hz, treatyItem, category, US.category]
  all_goals
    cases i <;> simp only [Option.map_none, Option.map_some] <;> back <;> try (rintro rfl; rfl)
    rintro ⟨j, hj, c, hc, h⟩
    have hc := includes_annuity hc; rw [item_treaty hj] at hc
    split at hc <;> grind [distribution, plan, category, US.category]

theorem distribution_amount {g : Given (Fin n) ℕ} {i : ℕ} {x : Payment (Fin n) ℕ Item} {d : US.Distribution}
    (h : Returns.distribution g p i x = some d) : d.amount = x.amount := by
  revert h; unfold Returns.distribution; dsimp only; split
  · rw [Option.map_eq_some_iff]; rintro ⟨_, -, rfl⟩; rfl
  · split <;> simp; rintro rfl; rfl
  · simp

theorem included_of {g : Given (Fin n) ℕ} (hw : g.wrapper = wrappers ws) {d : Option taxes.us.Distribution} {i : ℕ}
    (hd : d.map distribution = Returns.distribution g p i (pay p x)) : taxes.returns.reading.included ws x d = .ok y →
    { pay p x with amount := y.val } = Returns.included g (pay p x, d.map distribution) := by
  have amount : ∀ e ∈ d, e.amount.val = x.amount.val := by
    rintro e rfl; exact distribution_amount p hd.symm
  unfold taxes.returns.reading.included; back; rintro ⟨w, hw', q, hq, h⟩; revert h
  have hq := pension hq; rw [wrapper_of hw'] at hq
  simp only [Returns.included, hw, show (pay p x).account = x.account.val from rfl, ← hq]
  rcases q with _ | _ | _
  · back; rintro rfl; rfl
  · simp only [Bool.false_eq_true, Option.some.injEq, ↓reduceIte]; back; rintro rfl; rfl
  · simp only [↓reduceIte]
    rcases d with _ | d <;> back
    · rintro rfl; rfl
    · rintro ⟨t, ht, h⟩
      have h := CA.share h; have le := (distribution d).taxable_le; have e := amount d rfl
      rw [USA.taxable ht, e, CA.share_whole (show (distribution d).taxable ≤ x.amount.val from e ▸ le)] at h
      simp [h]

theorem distributions_of {born : taxes.Date} {v : alloc.vec.Vec U128}
    {o : alloc.vec.Vec taxes.us.Distribution × alloc.vec.Vec taxes.Payment × alloc.vec.Vec U128}
    {g : Given (Fin n) ℕ} (hw : g.wrapper = wrappers ws) (hb : g.born p = date born) (ha : g.abroad p = ab) :
    distributions ws born ab v ps ps = .ok o →
    let r := Returns.distributions g p (invested v) (ps.val.map (pay p))
    o.1.val.map distribution = r.1.filterMap (·.2) ∧ o.2.1.val.map (pay p) = r.1.map (Returns.included g) ∧ invested o.2.2 = r.2 := by
  unfold distributions; back; rintro ⟨_, -, v', hv, run⟩
  have := list_loop ps.val (·.2.2.2.val) (fun s l o => let r := Returns.distributions g p (invested s.2.2.1) (l.map (pay p))
    o.1.val.map distribution = s.1.val.map distribution ++ r.1.filterMap (·.2) ∧
      o.2.1.val.map (pay p) = s.2.1.val.map (pay p) ++ r.1.map (Returns.included g) ∧ invested o.2.2 = r.2) ?_ run
  · rw [show invested v = invested v' by funext a; rw [invested, invested, nums, nums, Carry.copy_list hv]]; simpa using this
  · rintro ⟨out, seen, v, i⟩ o; unfold distributions_loop.body; back
    rintro (⟨h, x, hx, held, hh, d, ho, c, hc, a, ha', seen', hs, out', e, hm, m, hm', t, ht, l, hl, -, had, v₂, hv₂, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · obtain rfl : x = c := by simpa [hx] using hc
      have hu : invested v₂ = Function.update (invested v) x.account.val l.val := by
        rcases hv₂ with ⟨h, _, _, ⟨-, rfl⟩, rfl⟩ | ⟨h, rfl⟩
        · exact invested_set h
        · have : invested v x.account.val = 0 := by simp_all [invested, nums, List.getD]
          simp only [h, decide_false, Bool.false_or, decide_eq_true_eq] at had
          rw [had, ← this, Function.update_eq_self]
      have hd := distribution_of p hw hb ha ho; rw [investment_in hh] at hd ht
      refine ⟨x, hx, hi, fun rest o ih => ?_⟩
      have he : e.val = (d.map distribution).elim 0 (·.excluded) ∧ out'.val.map distribution = out.val.map distribution ++ (d.map distribution).toList := by
        cases d <;> revert hm <;> back
        · rintro ⟨rfl, rfl⟩; simp
        · rintro ⟨_, ho, _, hx, rfl, rfl⟩; simp [ho, excluded hx]
      have hs : seen'.val.map (pay p) = seen.val.map (pay p) ++ [Returns.included g (pay p x, d.map distribution)] := by
        rw [hs, List.map_append, ← included_of p hw hd ha']; rfl
      simp only [ih, hu, List.map_cons, Returns.distributions, show (pay p x).account = x.account.val from rfl, ← hd, ← premium p hw hm', hl, ht, he, hs,
        List.append_assoc, List.filterMap_cons]
      cases d <;> simp
    · simp_all [Returns.distributions]

section US

variable {g : Given (Fin n) ℕ} {L : List (Payment (Fin n) ℕ Item × CanadaUS.Item)} {t : taxes.PerSource U128}
  (hr : rs.val.map (row p) = L.map fun e => (e, Returns.source g p L e.2))
include hr

theorem us_income {k : taxes.Kind} (hk : kind k = .wages ∨ kind k = .interest ∨ kind k = .dividends)
    (run : sources ws rs (.From k) = .ok t) : amounts t = Returns.usIncome g p L (kind k) := by
  funext z
  rw [sources_of p (counts_from p k) run, hr]
  simp only [total, List.map_map, Returns.usIncome, Returns.amount, hk, true_and]
  congr; funext e; simp; grind

theorem us_qualified (run : sources ws rs .Qualified = .ok t) : amounts t = Returns.usQualified g p L := by
  funext z
  rw [sources_of p (counts_qualified p) run, hr]
  simp only [total, List.map_map, Returns.usQualified, Returns.amount]
  congr; funext e; simp; grind

theorem deferred_into (hw : g.wrapper = wrappers ws) {d : taxes.us.Deferring} (run : sources ws rs (.Deferred d) = .ok t) :
    amounts t = Returns.deferredInto g p L (deferring d) := by
  funext z
  rw [sources_of p (counts_deferred p d) run, hr]
  simp only [total, List.map_map, Returns.deferredInto, hw]
  congr; funext e; simp; grind

theorem us_benefits {b : Bool} (run : amount ws rs (.Section86 b) none = .ok y) : y.val = Returns.amount L fun e => match e.2 with
    | .benefits t => CanadaUS.benefit b t = .socialSecurity
    | _ => false := by
  rw [amount_of p (counts_benefits p b) run, hr]
  simp only [total, List.map_map, Returns.amount]
  congr; funext e; simp [cond_eq_ite]

end US

/-! ## Canada's reading -/

section Canada

variable {g : Given (Fin n) ℕ} {L O : List (Payment (Fin n) ℕ Item × CanadaUS.Item)} {pick : Pick}
  (hr : rs.val.map (row p) = L.map fun e => (e, Returns.source g p O e.2))
include hr

/-- The items each part of Canada's income is made of (`Returns.caIncome`). -/
def picked : Pick → Payment (Fin n) ℕ Item × CanadaUS.Item → Bool
  | .Employment => fun e => e.1.item? ≠ some .parentalEi ∧ e.2.kind = .wages
  | .ParentalEi => fun e => e.1.item? = some .parentalEi
  | .TopUp => fun e => e.1.item? = some .qualifyingTopUp
  | .Arrangement => fun e => e.2 = .pensions true false
  | .Rrsp => fun e => e.2 = .pensions false false
  | .Cpp => fun e => e.1.item? = some (.benefits .cpp)
  | .Oas => fun e => e.1.item? = some (.benefits .oas)
  | .SocialSecurity => fun e => e.1.item? = some (.benefits .socialSecurity)
  | .Interest => fun e => e.2.kind = .interest ∨ e.2 = .dividends true
  | .Eligible => fun e => e.1.item?.any fun | .dividends false true _ => true | _ => false
  | .Other => fun e => e.1.item?.any fun | .dividends false false _ => true | _ => false
  | _ => fun _ => false

/-- Those parts. -/
def ofIncome : Pick → Prop
  | .From _ | .Qualified | .Deferred _ | .Section86 _ | .Canada _ => False
  | _ => True

omit hr in
theorem counts_picked (h : ofIncome pick) {o : Bool} : counts pick r = .ok o → o = picked pick (row p r).1 := by
  obtain ⟨o', ho, ho'⟩ := item_of p r.paid; obtain ⟨k, hk, hk'⟩ := item_kind r.item
  cases pick <;> simp only [ofIncome] at h <;>
    simp only [counts, ho, hk, bind_ok, same_kind, same_item, row, entry, ho', ← hk', picked]
  all_goals rcases o' with _ | ⟨_ | _ | ⟨_ | _, _ | _, _⟩ | ⟨_ | _ | _⟩ | _ | _⟩ <;> simp [item, program, kind, treatyItem, eq_comm] <;> grind

theorem ca_amount (h : ofIncome pick) (run : amount ws rs pick none = .ok y) : y.val = Returns.amount L (picked pick) := by
  have hc r o (e : counts pick r = .ok o) := counts_picked p h e
  have hw : ∀ r, worth ws pick r = .ok r.paid.amount := by cases pick <;> simp_all [ofIncome, worth]
  revert hc; generalize picked pick = c; intro hc
  rw [amount_of p (f := fun e => if c e then e.1.amount else 0) (fun r o w h h' => by
    cases hc r o h; have := h'; simp only [hw, Result.ok.injEq] at this; split <;> simp_all [row, entry, pay]) run, hr]
  simp [total, Returns.amount, Function.comp_def]

omit hr in
theorem canada_amount : taxes.returns.canada_amount x = .ok y → y.val = Returns.canadaAmount (pay p x, treatyItem i) := by
  obtain ⟨o, ho, ho'⟩ := item_of p x
  simp only [taxes.returns.canada_amount, Returns.canadaAmount, ho, ho', bind_ok]
  rcases o with _ | ⟨_ | _ | ⟨_ | _, _ | _, _⟩ | ⟨_ | _ | _⟩ | _ | _⟩ <;> simp only [item, program, Option.map] <;> back <;>
    grind [pay, Canada.Income.grossUpEligible, Canada.Income.grossUpOther, Canada.fifteen, Rate.of_eq]

theorem ca_sources {k : taxes.Kind} {t : taxes.PerSource U128} (run : sources ws rs (.Canada k) = .ok t) (z : Source) :
    amounts t z = total L fun e => if e.2.kind = kind k ∧ Returns.source g p O e.2 = z then Returns.canadaAmount e else 0 := by
  rw [sources_of p (f := fun e => if e.2.kind = kind k then Returns.canadaAmount e else 0) (fun r c w h h' => by
    obtain ⟨o, ho, -⟩ := item_of p r.paid; obtain ⟨k', hk, hk'⟩ := item_kind r.item
    revert h h'; simp only [counts, worth, ho, hk, bind_ok, same_kind]
    have := canada_amount p (x := r.paid) (i := r.item) (y := w)
    grind [row, entry]) run, hr]
  simp only [total, List.map_map, Function.comp_def]
  congr; funext e; grind

end Canada

theorem all_at {z : taxes.Source} {t : taxes.PerSource U128} : all_at a z = .ok t →
    amounts t = fun s => if s = source z then a.val else 0 := by
  cases z <;> unfold taxes.returns.reading.all_at <;> back <;> rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rfl⟩ <;> funext s <;>
    cases s <;> simp [amounts, perSource, source]

/-! ## What was reported of a person -/

theorem taxed {year : TaxYear} {P S R : Type} {t : TaxTreatment year P Wrapper S R} (ht : ∀ a, t.shelters (wrappers ws a) = shelters sh (wrappers ws a))
    (hy : year = ⟨a.val⟩) {v : alloc.vec.Vec taxes.Realized} {z : I128} : taxes.returns.reading.taxed a sh ws v = .ok z →
    z.val = t.taxed (wrappers ws) (v.val.map realized) := by
  intro run; subst hy
  rw [sum_loop v.val (·.2.val) (·.1.val) (·.val) (fun r => if r.date.year.val = a.val ∧ shelters sh (wrappers ws r.account.val) = false then r.gain.val else 0) ?_ run]
  · simp [TaxTreatment.taxed, ht, realized, Date.taxYear, date_year, Function.comp_def]
  · rintro ⟨_, _⟩ o; unfold taxed_loop.body; back; simp only [UScalar.eq_equiv]; grind

section Year

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}

/-- The payments of the year, and the gain each country's records realized in it. -/
def paidIn (x : taxes.returns.Input) : Fin x.people.length → List (Payment (Fin x.people.length) ℕ Item) :=
  Returns.paidTo (input x).year (input x).paid
def usGain (g : Given (Fin x.people.length) ℕ) (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
    (p : Fin x.people.length) : ℤ := us.taxed g.wrapper ((input x).usGains p)
def caGain (g : Given (Fin x.people.length) ℕ) (ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates)
    (p : Fin x.people.length) : ℤ := ca.taxed g.wrapper ((input x).canadaGains p) - Returns.donated (paidIn x p) true

/-- `y` holds what was reported of `p`. -/
structure ReportOf (g : Given (Fin x.people.length) ℕ) (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
    (ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates) (y : Reported) (p : Fin x.people.length) : Prop where
  paid : y.paid.val.map (pay p) = paidIn x p
  canadian : y.canadian.val.map (pay p) = paidIn x p
  rowsUS : y.us.val.map (row p) = (Returns.Stage.xsUS g us (paidIn x) p).map fun e => (e, Returns.source g p (Returns.Stage.xsUS g us (paidIn x) p) e.2)
  rowsCA : y.canada.val.map (row p) =
    (Returns.Stage.xsCA g ca (paidIn x) (input x).carried p).map fun e => (e, Returns.source g p (Returns.Stage.allCA g ca (paidIn x) p) e.2)
  usGain : y.us_gain.val = usGain g us p
  caGain : y.canada_gain.val = caGain g ca p
  distributions : y.distributions.val.map distribution = (Returns.Stage.plans g (paidIn x) (input x).carried p).1.filterMap (·.2)
  investment : invested y.investment = (Returns.Stage.plans g (paidIn x) (input x).carried p).2

variable (hd : (input x).Describes g us ca) {P : Fin x.people.length} (hq : q.val = P.val)
include hd hq

theorem reported {y : Reported} (run : taxes.returns.reading.reported x x.paid q = .ok y) : ReportOf g us ca y P := by
  revert run; unfold taxes.returns.reading.reported; back
  rintro ⟨who, hw, v, hv, c, hc, ds, seen, inv, hds, u, hu, d, hd', e, he, l, hl, l', hl', r, hr, s, hs, i, hi, j, hj, k, hk, rfl⟩
  obtain rfl : v = c := by simpa [hv] using hc
  have hv := paid_to P hq hv
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  have hg : g.wrapper = wrappers x.wrappers := hd.wrapper
  have ha : g.abroad P = x.people.val[q.val].facts.status.resident_in_canada := by
    simp only [Given.abroad, hd.facts, hq]; rfl
  have plans := distributions_of P hg (by rw [hd.born]; simp only [input, hq]) ha hds
  have held : invested x.people.val[q.val].carried.investment = ((input x).carried P).investment := by simp only [input, hq]; rfl
  rw [hv, held] at plans; obtain ⟨h1, h2, h3⟩ := plans
  refine ⟨hv, hv, ?_, ?_, ?_, ?_, h1, h3⟩
  · unfold Returns.Stage.xsUS; rw [rows_of P ha hr, items_of P hg hd.usShelters hu, hv]; rfl
  · rw [rows_of P ha hs, items_of P hg hd.canadaShelters he, items_of P hg hd.canadaShelters hd', h2, hv]; rfl
  · rw [taxed (hg ▸ hd.usShelters) rfl hi, usGain, hg]; congr 1; simp only [input, hq]
  · rw [hk, taxed (hg ▸ hd.canadaShelters) rfl hj, hl', donated P hl, hv, caGain, hg]; congr 2; simp only [input, hq]

theorem us_received {y : Reported} (h : ReportOf g us ca y P) {z : taxes.Source} {m : taxes.us.Received}
    (run : taxes.returns.reading.us_received x q y z = .ok m) :
    receivedValid m ∧ received m = Returns.usReceived g (year := (input x).year) P (Returns.Stage.xsUS g us (paidIn x) P) (usGain g us P) (source z)
      ((Returns.Stage.plans g (paidIn x) (input x).carried P).1.filterMap (·.2)) (Returns.contributedTo g.wrapper (paidIn x P) .ira) ((input x).carried P).sponsorWages
      ((input x).carried P).usLosses (Returns.givenOf (paidIn x P) true) := by
  revert run; unfold taxes.returns.reading.us_received; back
  rintro ⟨who, hw, wa, hwa, int, hint, di, hdi, gn, hgn, gs, hgs, no, hno, ql, hql, el, hel, go, hgo, ds, hds, be, hbe, co, hco,
    ag, hag, lo, hlo, ca, hca, rfl⟩
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  have hg : g.wrapper = wrappers x.wrappers := hd.wrapper
  have ha : g.abroad P = x.people.val[q.val].facts.status.resident_in_canada := by
    simp only [Given.abroad, hd.facts, hq]; rfl
  have rows := h.rowsUS
  have wages := us_income P rows (by simp [kind]) hwa
  have interest := us_income P rows (by simp [kind]) hint
  have dividends := us_income P rows (by simp [kind]) hdi
  have qualified := us_qualified P rows hql
  have elective := deferred_into P rows hg hel
  have governmental := deferred_into P rows hg hgo
  have ben := us_benefits P rows hbe
  have contributed := contributed_to P hco
  have cash := given_of P hca
  have loss := loss hlo
  have gains : amounts gs = fun s => if s = source z then (usGain g us P).toNat else 0 := by
    rw [← h.usGain, ← hgn]; exact all_at hgs
  have none : ∀ k s, k = .pensions ∨ k = .benefits → Returns.usIncome g P (Returns.Stage.xsUS g us (paidIn x) P) k s = 0 := by
    rintro k s (rfl | rfl) <;> simp [Returns.usIncome, Returns.amount, total]
  have nothing : amounts no = fun _ => 0 := by
    revert hno; unfold taxes.nothing; back; rintro rfl; funext s; cases s <;> rfl
  have inc : income { wages := wa, interest := int, dividends := di, gains := gs, pensions := no, benefits := no } =
      ⟨fun k s => if k = .gains then (if s = source z then (usGain g us P).toNat else 0)
        else Returns.usIncome g P (Returns.Stage.xsUS g us (paidIn x) P) k s⟩ := by
    simp only [income, Income.mk.injEq]; funext k s
    cases k <;> simp [wages, interest, dividends, gains, nothing, none, kind]
  refine ⟨fun s => ⟨?_, ?_⟩, ?_⟩
  · rw [qualified, dividends]; exact Returns.usQualified_le g P _ s
  · rw [elective, governmental, wages]; exact Returns.deferredInto_le g P _ s
  simp only [received, Returns.usReceived, US.Received.mk.injEq]
  have hage : ag.val = g.age P (input x).year := by
    revert hag; unfold taxes.returns.age Given.age; back; rw [hd.born]; simp [input, date_year, hq]
  refine ⟨inc, ?_, ?_, by simp only [input, hq]; rfl, ?_, ?_, by simp, ?_, hage, by rw [loss, h.usGain], by simp only [input, hq]; rfl, ?_, ?_, ?_, ha.symm, ?_, ?_, trivial⟩
  · funext s
    simpa [inc, qualified] using Returns.usQualified_le g P (Returns.Stage.xsUS g us (paidIn x) P) s
  · funext k s
    have := Returns.deferredInto_le g P (Returns.Stage.xsUS g us (paidIn x) P) s
    cases k <;> simp [inc, elective, governmental, deferring] <;> omega
  · rw [USA.copy_distributions hds]; exact h.distributions
  · rw [ben, ← ha]; rfl
  · rw [contributed, h.paid, hg]; rfl
  · rw [cash, h.paid]
  · simp only [hq]; exact (hd.currencyLoss P).symm
  · simp only [hq]; exact (hd.currencyGain P).symm
  · simp only [hq]; exact (hd.shortGain P).symm
  · simp only [hq]; exact (hd.shortLoss P).symm

omit hq in
/-- **Everyone's**: the loop over the people gives what was reported of each. -/
theorem all_reported {o : alloc.vec.Vec Reported} (run : taxes.returns.reading.all_reported x x.paid = .ok o) :
    List.Forall₂ (ReportOf g us ca) o.val (List.finRange x.people.length) := by
  refine table_loop (List.finRange x.people.length) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  rintro ⟨out, p⟩ o; unfold all_reported_loop.body; back
  rintro (⟨h, y, hy, out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
  · exact ⟨⟨p.val, h⟩, y, by simp [h], hp, ho, reported hd rfl hy⟩
  · exact ⟨by simpa using h, rfl⟩

end Year

end Merrillfront.Law.RustTaxes.Returned.Reading
