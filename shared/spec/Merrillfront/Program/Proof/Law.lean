module

public import Merrillfront.Program.Proof.Returns
public import Merrillfront.Program.Proof.Act
public import Merrillfront.Law.Engine.Returned.Paying

/-! # Whatever the Rust says is due, is the law

`bills` gives each year's bill in each country. It reads a year's returns once, as February closes the year, and an instalment as its
month begins. `LawIs` says that what it kept is what the page would find by reading the whole history again. -/

@[expose] public section

namespace Domain.Tax.Proof
open Aeneas.Std Merrillfront.Law Merrillfront.Law.RustTaxes.Returned household

variable {f : Facts} {g : household.Facts} {r : household.Household} {h h' : Household} {c : household.Country}

/-! ## When tax is paid -/

/-- The month a day of a year's is in, and an instalment's share, as the Rust has them. -/
def monthOf (d : taxes.paying.Payday) (year : ℕ) : ℕ := 12 * (year + if d.next then 1 else 0) + (d.month.val - 1)

theorem month_of_is {d : taxes.paying.Payday} {year m : U32} (run : law.month_of d year = .ok m) : m.val = monthOf d year.val := by
  revert run; unfold law.month_of monthOf; back'
  rintro ⟨y, hy, a, ha, b, hb, hm⟩
  rcases hy with ⟨next, hy⟩ | ⟨next, rfl⟩ <;> simp [next] <;> omega

theorem us_place : taxes.paying.US.val = 0 := by unfold taxes.paying.US; rfl
theorem canada_place : taxes.paying.CANADA.val = 1 := by unfold taxes.paying.CANADA; rfl

/-- The Rust's days are the statutes'. -/
theorem law_is {p : taxes.paying.Paying} (run : law.law c = .ok p) (year : ℕ) :
    p.instalments.val.map (fun i => (monthOf i.day year, i.share.val)) = (Facts.paying (country c)).instalments.map (fun (d, r) => (Facts.index (d.on ⟨year⟩), r.millionths)) ∧
      monthOf p.due year = Facts.index ((Facts.paying (country c)).due.on ⟨year⟩) ∧ (p.counts_withheld = true ↔ country c = .us) := by
  obtain ⟨i, hi, run⟩ := (by simpa only [law.law, bind_inv] using run : ∃ i, act.country c = .ok i ∧ _)
  obtain ⟨days, next, month, held⟩ := Paying.of_ run
  have same : (if i.val = 0 then US.paying else Canada.paying) = Facts.paying (country c) := by rw [country_is hi]; cases c <;> rfl
  simp only [same] at days next month held
  refine ⟨?_, by simp [monthOf, next, month, Facts.index, Merrillfront.Payday.on], ?_⟩
  · have := congrArg (List.map fun ((n, m, s) : Bool × ℕ × ℕ) => (12 * (year + if n then 1 else 0) + (m - 1), s)) days
    simpa [List.map_map, Function.comp_def, monthOf, Facts.index, Merrillfront.Payday.on] using this
  · rw [held]; cases c <;> simp [Facts.paying, country, US.paying, Canada.paying]

/-- An instalment's day and share of a base, as the page lists them. -/
theorem days_are {p : taxes.paying.Paying} (run : law.law c = .ok p) (base year : ℕ) : (Facts.paying (country c)).instalments.map (fun (d, r) => (Facts.index (d.on ⟨year⟩), r.of base)) =
    p.instalments.val.map fun i => (monthOf i.day year, i.share.val * base / 1000000) := by
  have := congrArg (List.map fun (m, r) => (m, r * base / 1000000)) (law_is run year).1
  rw [List.map_map, List.map_map] at this; refine Eq.trans (List.map_congr_left ?_) this.symm
  rintro ⟨d, r⟩ -; simp only [Function.comp, RustTaxes.Rate.of_eq]

theorem falls_is {year m : U32} {b : Bool} (run : law.falls c year m = .ok b) (base : ℕ) :
    ((Facts.paying (country c)).instalments.map fun (d, r) => (Facts.index (d.on ⟨year.val⟩), r.of base)).any (·.1 = m.val) = b := by
  revert run; unfold law.falls; back; rintro ⟨p, hp, run⟩
  rw [days_are hp, List.any_map]
  have := list_loop p.instalments.val (·.2.val) (fun s l y => (s.1 || l.any fun i => decide (monthOf i.day year.val = m.val)) = y) (by
    rintro ⟨any, i⟩ o; unfold law.falls_loop.body; back'
    rintro ⟨_, rfl, ⟨lt, e, he, k, hk, a, ha, i', hi, rfl⟩ | ⟨lt, rfl⟩⟩
    · refine ⟨e, he, hi, fun l y hy => ?_⟩
      rw [← hy, List.any_cons, ← month_of_is hk]
      rcases ha with ⟨rfl, rfl⟩ | ⟨ne, rfl⟩ <;> simp
      simp [show ¬k.val = m.val from fun h => ne (UScalar.eq_of_val_eq h)]
    · exact ⟨by simpa [Array.to_slice] using lt, by simp⟩) run
  rw [← this]; simp only [Bool.false_or, UScalar.ofNatCore_val_eq, List.drop_zero]; rfl

theorem fallen_is {p : taxes.paying.Paying} (hp : law.law c = .ok p) {base n : U128} {year m : U32} (run : law.fallen p base year m = .ok n) :
    n.val = (((((Facts.paying (country c)).instalments.map fun (d, r) => (Facts.index (d.on ⟨year.val⟩), r.of base.val)).filter (·.1 ≤ m.val)).map (·.2)).sum : ℕ) := by
  rw [days_are hp, picked, List.filterMap_map]
  have := sum_loop p.instalments.val (·.2.val) (·.1.val) (·.val) (fun i => if monthOf i.day year.val ≤ m.val then i.share.val * base.val / 1000000 else 0) (by
    rintro ⟨sum, i⟩ o; unfold law.fallen_loop.body; back'
    rintro ⟨_, rfl, ⟨lt, e, he, k, hk, a, ha, i', hi, rfl⟩ | ⟨lt, rfl⟩⟩
    · refine ⟨e, he, hi, ?_⟩
      rw [← month_of_is hk]
      rcases ha with ⟨le, q, hq, b, hb, ha⟩ | ⟨le, rfl⟩
      · rw [ha, CA.rate_of hb, hq, ite_eq_left le]
      · rw [ite_eq_right le]; rfl
    · exact ⟨by simpa [Array.to_slice] using lt, rfl⟩) run
  rw [this]; simp only [UScalar.ofNatCore_val_eq, List.drop_zero, zero_add]
  generalize p.instalments.val = l
  induction l with
  | nil => rfl
  | cons i l ih => by_cases h : monthOf i.day year.val ≤ m.val <;> simp_all

/-- What is held back toward a country's tax for a year. -/
def heldBack (f : Facts) (h : Household) (c : Country) (year : ℕ) : ℤ := ((List.range f.people).map fun p =>
  (Facts.held h (.withheld c year p) + if c = .us then 0 else Facts.held h (.premiums year p) : ℤ)).sum

section Household
variable (is : Is f r h) (told : Lawful g f)
include is told

theorem held_is {y : Usize} {n : U128} (run : law.held r g c y = .ok n) : (n.val : ℤ) = heldBack f h (country c) (f.first + y.val) := by
  revert run; unfold law.held; back; rintro ⟨o, ho, run⟩
  have now := year_at is ho
  have := sum_loop (List.range f.people) (·.2.val) (·.1.val) (·.val) (fun p => Facts.held h (.withheld (country c) (f.first + y.val) p) +
      if country c = .us then 0 else Facts.held h (.premiums (f.first + y.val) p)) (by
    rintro ⟨sum, who⟩ o; unfold law.held_loop.body; back
    rintro (⟨lt, v, hv, s, hs, who', hw, rfl⟩ | ⟨lt, rfl⟩)
    · rw [← told.people] at lt
      refine ⟨who.val, by simp [lt], hw, ?_⟩
      rw [now.held, now.premiums]
      cases c <;> revert hv <;> back' <;> simp only [us_place, canada_place]
      · rintro ⟨t, ht, hv⟩; simp only [country, slot, entry_is ht hv, hs]; rfl
      · rintro ⟨t, ht, a, ha, b, hb, hv⟩; simp only [country, slot, entry_is ht ha, hb, hs, hv]; rfl
    · exact ⟨by simpa [told.people] using lt, rfl⟩) run
  rw [heldBack, this]; simp only [UScalar.ofNatCore_val_eq, List.drop_zero, zero_add]; push_cast
  rw [List.map_map]; congr 2; funext p; dsimp; split <;> simp
end Household

/-! ## The page's bill, in the Rust's order -/

/-- A household as its month began. -/
def atDawn (h : Household) : Household := { h with history := h.history.filter (·.month < h.month) }

/-- What one of a country's cents is worth in US cents. -/
def worth (f : Facts) (h : Household) (c : Country) (year : ℕ) : ℚ := if c = .us then 1 else f.dollar h year

/-- What a country asks so far toward a year's tax, if an instalment falls this month. -/
def asks (f : Facts) (h : Household) (c : Country) (year : ℕ) : Option ℤ :=
  let days := (Facts.paying c).instalments.map fun (d, r) => (Facts.index (d.on ⟨year⟩), r.of (f.base h year c))
  let share : ℤ := ((days.filter (·.1 ≤ h.month)).map (·.2)).sum - if c = .us then heldBack f h c year else 0
  if days.any (·.1 = h.month) then some (min share (max 0 (f.ofYear h year c - heldBack f h c year)) / worth f h c year).floor else none

theorem due_is (h : Household) (c : Country) (year : ℕ) : let paid := h.paid (.tax c year) (unit f c)
    f.due h c year = ⟨.tax c year, unit f c, if Facts.index ((Facts.paying c).due.on ⟨year⟩) ≤ h.month
      then ((f.ofYear h year c - heldBack f h c year : ℤ) / worth f h c year).floor else (asks f (atDawn h) c year).elim paid (max paid)⟩ := by
  unfold Facts.due asks atDawn worth heldBack
  by_cases over : Facts.index ((Facts.paying c).due.on ⟨year⟩) ≤ h.month
  · simp only [over, ite_true]; cases c <;> rfl
  · simp only [over, ite_false]; rw [apply_ite fun o : Option ℤ => o.elim _ _]; cases c <;> rfl

/-! ## Finished years -/

/-- What a finished year came to. -/
structure ClosedIs (f : Facts) (h : Household) (year : ℕ) (c : household.Closed) : Prop where
  tax : ∀ k, (c.tax.val[slot k]!).val = f.ofYear h year k
  base : ∀ k, (c.base.val[slot k]!).val = f.base h (year + 1) k
  carried : ∀ (p : f.Member) x, c.carried.val[p.val]? = some x → RustTaxes.carry x = (f.carried h (year + 1)).1 p
  investment : RustTaxes.invested c.investment = (f.carried h (year + 1)).2

/-- Two households whose returns agree up to a year. -/
structure Same (f : Facts) (h h' : Household) (year : ℕ) : Prop where
  sales : ∀ y ≤ year, (f.sales h').filter (·.month / 12 = y) = (f.sales h).filter (·.month / 12 = y)
  paid : ∀ y ≤ year, during h'.history y = during h.history y
  died : ∀ p, ∀ y ≤ year + 1, (h'.history.any fun e => e.word = .died p ∧ e.month / 12 < y) = h.history.any fun e => e.word = .died p ∧ e.month / 12 < y
  held : ∀ y ≤ year, ∀ p, Facts.held h' (.withheld .canada y p) = Facts.held h (.withheld .canada y p)
  prices : ∀ y, f.first ≤ y → y ≤ year → Facts.prices h' y = Facts.prices h y

/-- Something happened in each year so far. -/
def Lived (f : Facts) (h : Household) (year : ℕ) : Prop := ∀ y, f.first ≤ y → y ≤ year → ∃ e ∈ h.history, e.month / 12 = y

/-- **From February on, nothing changes a finished year**: neither a new month, nor what happens in it. -/
theorem same_ {year : ℕ} (lived : Lived f h year) (now : h'.history = h.history ∨ ∃ e, h'.history = h.history ++ [e] ∧ 12 * (year + 1) < e.month ∧
    ∀ c y p, e.word = .withheld c y p → y = e.month / 12) : Same f h h' year := by
  have prices (all : ∀ y ≤ year, h'.history.filter (·.month / 12 = y) = h.history.filter (·.month / 12 = y)) :
      ∀ y, f.first ≤ y → y ≤ year → Facts.prices h' y = Facts.prices h y := fun y lo hi => by
    obtain ⟨e, mem, at_⟩ := lived y lo hi
    unfold Facts.prices; rw [all y hi]
    cases k : (h.history.filter (·.month / 12 = y)).getLast? with
    | none => rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at k; exact absurd (by simpa using at_) (k e mem)
    | some => rfl
  rcases now with now | ⟨e, now, late, own⟩
  · exact ⟨fun y _ => by simp only [Facts.sales, Facts.replaced, now], fun y _ => by rw [now], fun p y _ => by rw [now], fun y _ p => by simp only [Facts.held, now],
      prices fun y _ => by rw [now]⟩
  · refine ⟨fun y hi => ?_, fun y hi => ?_, fun p y hi => ?_, fun y hi p => ?_, prices fun y hi => ?_⟩
    · have all (k : Household) : f.sales k = (sold f k.history).map fun s => _ := rfl
      rw [all, all, now, sold_next, List.map_append, List.filter_append, (List.filter_eq_nil_iff (l := List.map _ (Option.toList _))).mpr, List.append_nil, List.filter_map, List.filter_map]
      · refine List.map_congr_left fun s mem => ?_
        obtain ⟨mem, at_⟩ := List.mem_filter.mp mem
        have at_ : s.month / 12 = y := by simpa using at_
        rw [replaced_next now (sold_before mem), replaces, ite_eq_right (by omega), add_zero]
      · intro s mem
        obtain ⟨s, sold, rfl⟩ := List.mem_map.mp mem
        have := (sale_when (Option.mem_toList.mp sold)).1
        simp; omega
    · rw [now, during_next, ite_eq_right (by omega), List.append_nil]
    · rw [now, List.any_append]; simp; intros; omega
    · unfold Facts.held; rw [now, List.filter_append, (List.filter_eq_nil_iff (l := [e])).mpr, List.append_nil]
      intro x mem; obtain rfl := List.mem_singleton.mp mem
      simp only [decide_eq_true_eq]; intro w; have := own _ _ _ w; omega
    · rw [now, List.filter_append, (List.filter_eq_nil_iff (l := [e])).mpr, List.append_nil]
      intro x mem; obtain rfl := List.mem_singleton.mp mem; simp; omega

theorem Same.returns {year y : ℕ} (same : Same f h h' year) (told : Lawful g f) (begun : f.first ≤ y) (past : y ≤ year) (k : (f.Member → Carry) × (Account → ℕ)) :
    f.returns h' y k = f.returns h y k := by
  have figures := told.near begun fun z lo hi => same.prices z lo (hi.trans past)
  have paid := congrArg (List.flatMap fun (b, e) => (f.payments b e).filterMap fun x => (f.member? x.person).map ({ x with person := · })) (same.paid y past)
  simp only [during, List.flatMap_map] at paid
  unfold Facts.returns Facts.usLaw Facts.canadaLaw Facts.dollar
  simp only [same.sales y past, figures, same.prices y begun past, fun p => same.died p y (by omega), fun p => same.died p (y + 1) (by omega)]
  congr 1

theorem Same.carried {year : ℕ} (same : Same f h h' year) (told : Lawful g f) : ∀ y ≤ year + 1, f.carried h' y = f.carried h y
  | 0, _ => rfl
  | y + 1, past => by
    unfold Facts.carried; split
    · rfl
    · rw [same.returns told (by omega) (by omega), same.carried told y (by omega)]; simp only [same.held y (by omega)]

theorem Same.returnsOf {year y : ℕ} (same : Same f h h' year) (told : Lawful g f) (begun : f.first ≤ y) (past : y ≤ year) : f.returnsOf h' y = f.returnsOf h y := by
  unfold Facts.returnsOf; rw [same.returns told begun past, same.carried told y (by omega)]

theorem ClosedIs.still {year : ℕ} {c : household.Closed} (same : Same f h h' year) (told : Lawful g f) (begun : f.first ≤ year) (was : ClosedIs f h year c) :
    ClosedIs f h' year c where
  tax k := by rw [was.tax]; unfold Facts.ofYear; rw [same.returnsOf told begun le_rfl]
  base k := by
    rw [was.base]; unfold Facts.base; simp only [Nat.add_sub_cancel]
    rw [same.returnsOf told begun le_rfl, told.near begun fun z lo hi => same.prices z lo hi, same.carried told year (by omega)]; simp only [same.held year le_rfl]
  carried p x at_ := by rw [was.carried p x at_, same.carried told _ le_rfl]
  investment := by rw [was.investment, same.carried told _ le_rfl]

/-! ## An event leaves alone what the law has kept -/

/-- What the law has kept of a year. -/
def ofLaw (o : household.Year) : Option household.Closed × Array (Option I128) 2#usize := (o.closed, o.asked)

/-- The same month, and the same kept of every year. -/
def Still (r r' : household.Household) : Prop := r'.month = r.month ∧ r'.years.val.map ofLaw = r.years.val.map ofLaw

theorem set_kept {years : alloc.vec.Vec household.Year} {y : Usize} {a b : household.Year} (at_ : years.val[y.val]? = some a) (same : ofLaw b = ofLaw a := by rfl) :
    (years.set y b).val.map ofLaw = years.val.map ofLaw := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map, put b at_]; split <;> simp_all

theorem paid_still {p a : Usize} {n : U128} {fl : taxes.Flow} (run : act.paid r g p a n fl = .ok r') : Still r r' := by
  revert run; unfold act.paid; back
  rintro ⟨_, -, _, -, _, -, _, -, _, -, _, -, o, _, ⟨ho, rfl⟩, v, -, rfl⟩; exact ⟨rfl, set_kept ho⟩

theorem contributed_still {who : Usize} {cs : alloc.vec.Vec household.Change} (run : act.contributed r g who cs = .ok r') : Still r r' := by
  refine list_loop cs.val (·.2.val) (fun s _ y => Still s.1 y) ?_ run
  rintro ⟨r, i⟩ o; unfold act.contributed_loop.body; simp only [Reading.same_wrapper]; back
  rintro (⟨h, c, hc, _, -, _, -, _, -, _, -, r₁, run, j, hj, rfl⟩ | ⟨h, rfl⟩)
  · refine ⟨c, hc, hj, fun _ _ rest => ?_⟩
    rcases run with ⟨-, ⟨-, run⟩ | ⟨-, rfl⟩⟩ | ⟨-, rfl⟩
    exacts [⟨rest.1.trans (paid_still run).1, rest.2.trans (paid_still run).2⟩, rest, rest]
  · exact ⟨by simpa using h, rfl, rfl⟩

theorem received_still {i : taxes.Item} {who a : Usize} {cs : alloc.vec.Vec household.Change} (run : act.received r g i who a cs = .ok r') : Still r r' := by
  revert run; unfold act.received
  cases i <;> back <;> rintro ⟨_, -, run⟩ <;> first
    | exact paid_still run
    | (obtain ⟨r₁, first, rest⟩ := run
       exact ⟨(contributed_still rest).1.trans (paid_still first).1, (contributed_still rest).2.trans (paid_still first).2⟩)

theorem replace_in_kept {years ys : alloc.vec.Vec household.Year} {y x : Usize} {month : U32} {n : U128} (run : act.replace_in years y x month n = .ok ys) :
    ys.val.map ofLaw = years.val.map ofLaw := by
  revert run; unfold act.replace_in; back
  rintro ⟨o, _, ⟨ho, rfl⟩, run⟩; revert run; simp only [replace_eq]; back; rintro ⟨v, -, o', _, ⟨ho', rfl⟩, rfl⟩
  exact (set_kept ho').trans (set_kept ho)

theorem buy_still {c : household.Change} {us ca : U128} (run : act.buy r g c us ca = .ok r') : Still r r' := by
  revert run; unfold act.buy; back
  rintro ⟨_, -, n, -, v, -, w, -, b, -, p, -, i, _, ⟨-, rfl⟩, i1, -, i2, -, ⟨-, y, -, ys, h, ⟨-, z, -, zs, h', rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, rfl⟩⟩
  · exact ⟨rfl, (replace_in_kept h').trans (replace_in_kept h)⟩
  · exact ⟨rfl, replace_in_kept h⟩
  · exact ⟨rfl, rfl⟩

theorem sell_still {p : Usize} {c : household.Change} {got : Option household.Change} (run : act.sell r g p c got = .ok r') : Still r r' := by
  revert run; unfold act.sell; back
  rintro ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, y, -, o, _, ⟨ho, rfl⟩, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -,
    sales, -, _, -, _, -, _, ys, hys, _, -, run⟩
  have : ys = r.years.set y { o with sales } := by rcases hys with ⟨-, _, -, _, -, _, _, -, _, _, -, -, h⟩ | ⟨-, -, h⟩ <;> exact h.symm
  subst this; rcases run with ⟨-, _, -, rfl⟩ | ⟨-, _, _, -, rfl⟩ <;> exact ⟨rfl, set_kept ho⟩

theorem die_still {who : Usize} (run : act.die r g who = .ok r') : Still r r' := by
  revert run; unfold act.die; back; simp only [replace_eq]; back
  rintro ⟨_, -, _, -, _, -, _, _, -, _, -, _, _, -, ⟨-, _, -, _, _, -, _, _, -, _, -, _, _, -, rfl⟩ | ⟨-, rfl⟩⟩ <;> exact ⟨rfl, rfl⟩

theorem note_still {w : household.Word} {cs : alloc.vec.Vec household.Change} (run : act.note r g w cs = .ok r') : Still r r' := by
  revert run; unfold act.note; back
  rintro ⟨gone, -, got, -, run⟩; revert run
  cases w with
  | Received => cases got <;> back <;> [(rintro rfl; exact ⟨rfl, rfl⟩); exact received_still]
  | Withheld => back; rintro ⟨_, -, _, -, _, -, _, -, o, _, ⟨ho, rfl⟩, _, -, _, _, -, _, _, -, _, -, rfl⟩; exact ⟨rfl, set_kept ho⟩
  | Premiums => back; rintro ⟨_, -, _, -, _, -, _, -, o, _, ⟨ho, rfl⟩, _, _, -, _, -, rfl⟩; exact ⟨rfl, set_kept ho⟩
  | Tax => back'; rintro ⟨_, -, _, -, _, -, _, -, o, _, ⟨ho, rfl⟩, _, -, _, -, _, -, _, -, rfl⟩; exact ⟨rfl, set_kept ho⟩
  | Move =>
    cases gone <;> cases got <;> back <;> try (rintro rfl; exact ⟨rfl, rfl⟩)
    unfold act.moved; simp only [Reading.same_wrapper]; back; rintro ⟨_, -, _, -, _, -, _, -, _, -, ⟨-, _, -, _, -, _, -, _, -, _, -, _, -, run⟩ | ⟨-, _, -, _, -, ⟨-, rfl⟩ | ⟨-, _, -, _, -, _, -, run⟩⟩⟩
    exacts [paid_still run, ⟨rfl, rfl⟩, paid_still run]
  | Gave => cases gone <;> back <;> [(rintro rfl; exact ⟨rfl, rfl⟩); (rintro ⟨_, -, _, -, run⟩; exact paid_still run)]
  | Died => exact die_still
  | _ => back; rintro rfl; exact ⟨rfl, rfl⟩

/-- What happens in a month changes nothing the law has kept, and holds nothing back for another year. -/
theorem add_still {w : household.Word} {cs : alloc.vec.Vec household.Change} (run : act.add r g w cs = .ok r') :
    Still r r' ∧ ∀ c y p, word w = .withheld c y p → y = r.month.val / 12 := by
  suffices ∀ {r'}, act.read r g w cs = .ok r' → Still r r' ∧ ∀ c y p, word w = .withheld c y p → y = r.month.val / 12 by
    revert run; unfold act.add; back
    rintro ⟨r₁, hr, v, -, n, -, t, -, ⟨-, y, -, l, -, o, _, ⟨ho, rfl⟩, rfl⟩ | ⟨-, rfl⟩⟩
    · exact (this hr).imp_left fun still => ⟨still.1, (set_kept ho).trans still.2⟩
    · exact (this hr).imp_left fun still => ⟨still.1, still.2⟩
  clear run; intro r' run
  revert run; unfold act.read; back; rintro ⟨n, -, run⟩; revert run
  cases w <;> back <;> simp only [word, reduceCtorEq, false_implies, implies_true, and_true]
  case Buy => rintro ⟨_, -, _, -, _, -, _, -, _, -, _, -, run⟩; exact buy_still run
  case Had => rintro ⟨_, -, _, -, _, -, run⟩; exact buy_still run
  case Sell => rintro ⟨_, -, _, -, _, -, _, -, run⟩; exact sell_still run
  case Withheld =>
    rintro ⟨_, -, run⟩; refine ⟨note_still run, ?_⟩
    revert run; unfold act.note; back'; rintro ⟨_, -, _, -, m, ⟨-, hm⟩, _, rfl, -⟩ _ _ _ ⟨⟩; exact hm
  all_goals rintro ⟨_, -, run⟩; exact note_still run

/-! ## What the law has kept -/

/-- What is kept of a finished year is what it came to. -/
def Finished (f : Facts) (r : household.Household) (h : Household) : Prop := ∀ {i o c}, r.years.val[i]? = some o → o.closed = some c → ClosedIs f h (f.first + i) c

/-- **What a household has kept of its law is what the page finds by reading the whole history again.** -/
structure LawIs (f : Facts) (r : household.Household) (h : Household) : Prop where
  listed : r.years.val.length = r.month.val / 12 + 1 - f.first
  lived : ∀ y, f.first ≤ y → 12 * (y + 1) < r.month.val → ∃ e ∈ h.history, e.month / 12 = y
  closed : Finished f r h
  past : ∀ {i o c}, r.years.val[i]? = some o → o.closed = some c → 12 * (f.first + i + 1) < r.month.val
  asked : ∀ {i o}, r.years.val[i]? = some o → r.years.val.length ≤ i + 2 → ∀ k, (o.asked.val[slot k]!).map (·.val) = asks f (atDawn h) k (f.first + i)

theorem LawIs.add {w : household.Word} {cs : alloc.vec.Vec household.Change} (is : Is f r h) (told : Lawful g f) (keeps : LawIs f r h) (run : act.add r g w cs = .ok r') :
    LawIs f r' (h.add (word w) (changes cs)) := by
  obtain ⟨⟨month, years⟩, own⟩ := add_still run
  have was {i : ℕ} {o : household.Year} (at_ : r'.years.val[i]? = some o) : ∃ o', r.years.val[i]? = some o' ∧ o.closed = o'.closed ∧ o.asked = o'.asked := by
    have := congrArg (·[i]?) years
    simp only [List.getElem?_map, at_, Option.map_some] at this
    obtain ⟨o', ho, same⟩ := Option.map_eq_some_iff.mp this.symm
    exact ⟨o', ho, (Prod.ext_iff.mp same).imp Eq.symm Eq.symm⟩
  have length : r'.years.val.length = r.years.val.length := by simpa using congrArg List.length years
  refine ⟨by rw [length, month, keeps.listed], fun y lo past => ?_, fun {i o c} at_ hc => ?_, fun {i o c} at_ hc => ?_, fun {i o} at_ last k => ?_⟩
  · obtain ⟨e, mem, at_⟩ := keeps.lived y lo (month ▸ past)
    exact ⟨e, List.mem_append_left _ mem, at_⟩
  · obtain ⟨o', ho, same, -⟩ := was at_
    have past := keeps.past ho (same ▸ hc)
    refine (keeps.closed ho (same ▸ hc)).still (same_ (fun y lo hi => keeps.lived y lo (by omega)) (.inr ⟨_, rfl, ?_, fun c y p w => ?_⟩)) told (by omega)
    · change _ < h.month; rw [is.month]; exact past
    · exact (own c y p w).trans (by rw [← is.month])
  · obtain ⟨o', ho, same, -⟩ := was at_
    exact month ▸ keeps.past ho (same ▸ hc)
  · obtain ⟨o', ho, -, same⟩ := was at_
    rw [same, keeps.asked ho (length ▸ last)]
    congr 1; simp [atDawn, Domain.Household.add]; rfl

theorem closed_inv {o : household.Year} {c : household.Closed} : household.law.closed o = .ok c ↔ o.closed = some c := by
  unfold household.law.closed; cases o.closed <;> simp

/-- An entry of a pair. -/
theorem slot_at {α : Type} [Inhabited α] {v : Array α 2#usize} {i : Usize} {a : α} {k : Country} (at_ : v.val[i.val]? = some a) (hi : i.val = slot k) : v.val[slot k]! = a := by
  rw [List.getElem!_eq_getElem?_getD, ← hi, at_]; rfl

section Kept
variable (is : Is f r h) (told : Lawful g f) (closed : Finished f r h)
include told closed

theorem carried_is {y who : Usize} {c : taxes.returns.Carry} (p : who.val < f.people) (run : law.carried r g y who = .ok c) :
    RustTaxes.carry c = (f.carried h (f.first + y.val)).1 ⟨who.val, p⟩ := by
  revert run; unfold law.carried; back; simp only [carry_copied, closed_inv, Result.ok.injEq]
  rintro (⟨rfl, c, hc, rfl⟩ | ⟨ne, i, hi, o, ho, c, hc, x, hx, rfl⟩)
  · rw [told.before _ _ hc]; show _ = (f.carried h f.first).1 _
    cases k : f.first with
    | zero => rfl
    | succ n => unfold Facts.carried; rw [ite_eq_left (by omega)]
  · rw [(closed ho hc).carried ⟨who.val, p⟩ _ hx, show f.first + i.val + 1 = f.first + y.val by omega]

theorem investment_is {y : Usize} {v : alloc.vec.Vec U128} (run : law.investment r g y = .ok v) : RustTaxes.invested v = (f.carried h (f.first + y.val)).2 := by
  revert run; unfold law.investment; back; simp only [copied (c := core.clone.CloneU128) fun _ => rfl, closed_inv, Result.ok.injEq]
  rintro (⟨rfl, rfl⟩ | ⟨ne, i, hi, o, ho, c, hc, rfl⟩)
  · rw [← told.investment]; show _ = (f.carried h f.first).2
    cases k : f.first with
    | zero => rfl
    | succ n => unfold Facts.carried; rw [ite_eq_left (by omega)]
  · rw [(closed ho hc).investment, show f.first + i.val + 1 = f.first + y.val by omega]

theorem base_is {i y : Usize} {n : U128} {k : Country} (hi : i.val = slot k) (run : law.base r g i y = .ok n) : n.val = f.base h (f.first + y.val) k := by
  revert run; unfold law.base; back'; simp only [closed_inv]
  rintro (⟨rfl, hn⟩ | ⟨ne, j, hj, o, ho, c, hc, hn⟩)
  · have := slot_at hn hi
    unfold Facts.base; rw [ite_eq_left (by simp)]
    cases k <;> simp only [told.lastUs, told.lastCanada] <;> exact congrArg _ this.symm
  · rw [show f.first + y.val = f.first + j.val + 1 by omega, ← (closed ho hc).base, slot_at hn hi]

include is in
theorem share_is {y : Usize} {n : I128} (begun : g.first.val + y.val ≤ r.month.val / 12) (run : law.share r g c y = .ok n) : let year := f.first + y.val
    n.val = ((((Facts.paying (country c)).instalments.map fun (d, r) => (Facts.index (d.on ⟨year⟩), r.of (f.base h year (country c)))).filter (·.1 ≤ h.month)).map (·.2)).sum -
      if country c = .us then heldBack f h (country c) year else 0 := by
  intro year; revert run; unfold law.share; back'
  rintro ⟨p, hp, i, hi, b, hb, _, rfl, t, ht, s, hs, run⟩
  have ht : t.val = year := by rw [ht, year_fits begun, ← told.first]
  have hs := fallen_is hp hs
  rw [base_is told closed (country_is hi) hb, ht, ← is.month] at hs
  have hs := congrArg (Nat.cast (R := ℤ)) hs
  rw [Nat.cast_list_sum, List.map_map] at hs
  have counts := (law_is hp 0).2.2
  rcases run with ⟨w, a, ha, u, hu, d, hd, hn⟩ | ⟨w, hn⟩
  · rw [ite_eq_left (counts.mp w), hn, ha, hs, hd, held_is is told hu]; rfl
  · rw [ite_eq_right (fun e => w (counts.mpr e)), hn, hs, sub_zero]; rfl

omit closed in
include is in
theorem in_money_is {year : U32} {n o : I128} (run : law.in_its_money r g c year n = .ok o) : o.val = ((n.val : ℚ) / worth f h (country c) year.val).floor := by
  revert run; unfold law.in_its_money worth; cases c <;> back
  · intro same; simp [country, same]
  · rintro ⟨p, hp, run⟩
    rw [floor_is run]
    simp only [country, reduceCtorEq, ite_false]; rw [dollar_is is told.toTold hp, price]
    congr 1; rw [show (SCALE.val : ℚ) = 10 ^ 12 by unfold SCALE; norm_num]; rw [div_div_eq_mul_div]

include is in
theorem instalments_is {y : Usize} {t : I128} {o : Option I128} (begun : g.first.val + y.val ≤ r.month.val / 12) (tax : t.val = f.ofYear h (f.first + y.val) (country c))
    (run : law.instalments r g c y t = .ok o) : o.map (·.val) = asks f h (country c) (f.first + y.val) := by
  revert run; unfold law.instalments; back'
  rintro ⟨_, rfl, n, hn, b, hb, run⟩
  have hn : n.val = f.first + y.val := by rw [hn, year_fits begun, ← told.first]
  have any := falls_is hb (f.base h (f.first + y.val) (country c)); rw [hn, ← is.month] at any
  unfold asks; simp only [any]
  rcases run with ⟨rfl, u, hu, d, hd, e, he, w, hw, s, hs, l, hl, m, hm, rfl⟩ | ⟨no, rfl⟩
  · have hw : w.val = max 0 (f.ofYear h (f.first + y.val) (country c) - heldBack f h (country c) (f.first + y.val)) := by
      rw [← tax, ← held_is is told hu, ← hd, ← he]; revert hw; unfold rule.larger; back
      rintro (⟨h, e⟩ | ⟨h, e⟩) <;> rw [← e] <;> simp at h ⊢ <;> omega
    have hl : l.val = min s.val w.val := by revert hl; unfold rule.smaller; back; rintro (⟨h, e⟩ | ⟨h, e⟩) <;> omega
    rw [Option.map_some, ite_eq_left rfl, in_money_is is told hm, hl, hw, share_is is told closed begun hs, hn]
  · rw [ite_eq_right no]; rfl

include is in
/-- What `arrive` asks, before anything has happened in the month. -/
theorem asked_is {y : Usize} {a : Array (Option I128) 2#usize} (begun : g.first.val + y.val ≤ r.month.val / 12) (run : law.asked r g y = .ok a) (k : Country) :
    (a.val[slot k]!).map (·.val) = asks f h k (f.first + y.val) := by
  revert run; unfold law.asked; back'
  rintro ⟨_, rfl, n, hn, b, hb, run⟩
  have figured {x : taxes.returns.Assessed} {u t : I128} {o p : Option I128} (hx : law.returns_of r g y = .ok x) (due : taxes.returns.net_due x.year x.refund = .ok (u, t))
      (ho : law.instalments r g .Us y u = .ok o) (hp : law.instalments r g .Canada y t = .ok p) (ha : Array.make 2#usize [o, p] = a) :
      (a.val[slot k]!).map (·.val) = asks f h k (f.first + y.val) := by
    obtain ⟨us, canada⟩ := (returns_is is told begun (fun who c p run => carried_is told closed p run) (fun v run => investment_is told closed run) hx).2 u t due
    subst ha
    cases k
    · exact instalments_is is told closed begun us ho
    · exact instalments_is is told closed begun canada hp
  rcases run with ⟨-, x, hx, u, t, due, o, ho, p, hp, ha⟩ | ⟨us, b', hb', ⟨-, x, hx, u, t, due, o, ho, p, hp, ha⟩ | ⟨canada, rfl⟩⟩
  · exact figured hx due ho hp ha
  · exact figured hx due ho hp ha
  · have hn : n.val = f.first + y.val := by rw [hn, year_fits begun, ← told.first]
    unfold asks; rw [← hn, is.month]
    cases k
    · rw [show Country.us = country .Us from rfl]; simp [falls_is hb, us]; rfl
    · rw [show Country.canada = country .Canada from rfl]; simp [falls_is hb', canada]; rfl

include is in
/-- What `arrive` keeps of the year before, as February begins. -/
theorem close_kept {y : Usize} {c : household.Closed} (last : r.years.val.length = y.val + 2) (begun : g.first.val + y.val ≤ r.month.val / 12) (run : law.close r g = .ok c) :
    ClosedIs f h (f.first + y.val) c ∧ ∃ e ∈ h.history, e.month / 12 = f.first + y.val := by
  revert run; unfold law.close; back
  rintro ⟨i, hi, o, ho, _, prices, a, ha, u, t, due, rfl⟩
  obtain rfl : i = y := UScalar.eq_of_val_eq (by omega)
  obtain ⟨page, tax⟩ := returns_is is told begun (fun who c p run => carried_is told closed p run) (fun v run => investment_is told closed run) ha
  have late : ¬ f.first + i.val + 1 ≤ f.first := by omega
  refine ⟨⟨fun k => ?_, fun k => ?_, fun p x at_ => ?_, ?_⟩, ?_⟩
  · have := tax u t due; cases k <;> [exact this.1; exact this.2]
  · unfold Facts.base; rw [ite_eq_right late]; cases k <;> [exact congrArg (·.usBase) page; exact congrArg (·.canadaBase) page]
  · have := congrFun (congrArg (·.carried) page) p
    simp only [RustTaxes.assessed, RustTaxes.carriedOut, List.getD, List.getElem?_map, at_, Option.map_some, Option.getD_some] at this
    rw [this]; unfold Facts.carried; rw [ite_eq_right (by omega)]; rfl
  · refine (congrArg (·.returns.investment) page).trans ?_; unfold Facts.carried; rw [ite_eq_right (by omega)]; rfl
  · have := (year_at is ho).prices
    cases k : (h.history.filter (·.month / 12 = f.first + i.val)).getLast? with
    | none => obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp prices; rw [hl, k] at this; cases this
    | some e => have := List.mem_filter.mp (List.mem_of_getLast? k); exact ⟨e, this.1, by simpa using this.2⟩

include is in
theorem bill_is {y : Usize} {b : household.Bill} (keeps : LawIs f r h) (run : law.due r g c y = .ok b) : bill b = f.due h (country c) (f.first + y.val) := by
  revert run; unfold law.due; back'; simp only [closed_inv]
  rintro ⟨_, rfl, n, hn, p, hp, m, hm, a, ha, u, hu, rfl⟩
  have lt : y.val < r.years.val.length := by rcases ha with ⟨-, o, ho, -⟩ | ⟨-, o, ho, -⟩ <;> exact (List.getElem?_eq_some_iff.mp ho).1
  have listed := keeps.listed
  have hn : n.val = f.first + y.val := by rw [hn, year_fits (k := g.first.val) (m := r.month) (by have := told.first; omega), ← told.first]
  have due := (month_of_is hm).trans (law_is hp n.val).2.1; rw [hn] at due
  have april : Facts.index ((Facts.paying (country c)).due.on ⟨f.first + y.val⟩) = 12 * (f.first + y.val + 1) + 3 := by cases c <;> rfl
  rw [due_is, bill, word, unit_is told.toTold hu, hn, ← due, is.month]
  congr 1
  rcases ha with ⟨over, o, ho, x, hx, i, hi, t, ht, s, hs, d, hd, w, hw, ha⟩ | ⟨early, o, ho, i, hi, t, ht, q, hq, ha⟩
  · rw [ite_eq_left over, in_money_is is told ha, hn, hw, hd, held_is is told hs, ← (closed ho hx).tax, slot_at ht (country_is hi)]
  · rw [ite_eq_right early, ← keeps.asked ho (by omega), slot_at hq (country_is hi), (year_at is ho).paid, slot_at ht (country_is hi)]
    revert ha; unfold law.so_far
    cases q <;> back
    · intro same; exact same.symm
    · unfold rule.larger; back; rintro (⟨h, e⟩ | ⟨h, e⟩) <;> simp [← e] <;> omega

omit closed in
include is in
/-- **Every bill is the page's.** -/
theorem bills_is {bs : alloc.vec.Vec household.Bill} (keeps : LawIs f r h) (run : household.law.bills r g = .ok bs) : bs.val.map bill = f.law h := by
  have := list_loop (List.range r.years.val.length) (·.2.val) (fun s l y => y.val.map bill = s.1.val.map bill ++ l.flatMap fun i => [f.due h .us (f.first + i), f.due h .canada (f.first + i)]) (by
    rintro ⟨out, y⟩ o; unfold law.bills_loop.body; back
    rintro (⟨lt, a, ha, v, hv, b, hb, w, hw, z, hz, rfl⟩ | ⟨lt, rfl⟩)
    · refine ⟨y.val, by simp [lt], hz, fun l y' ih => ?_⟩
      rw [ih, hw, hv]; simp [bill_is is told keeps.closed keeps ha, bill_is is told keeps.closed keeps hb, country]
    · exact ⟨by simpa using lt, by simp⟩) run
  rw [this, Facts.law, List.range'_eq_map_range, List.flatMap_map, is.month, ← keeps.listed]; rfl
end Kept

/-! ## A month arrives -/

/-- A month begins, and with January its year. -/
theorem begin_kept {m : household.Market} (run : act.begin r g m = .ok r') : r'.month.val = r.month.val + 1 ∧
    ((r'.month.val % 12 ≠ 0 ∨ r'.month.val / 12 < g.first.val) ∧ r'.years = r.years ∨
      r'.month.val % 12 = 0 ∧ g.first.val ≤ r'.month.val / 12 ∧ ∃ o, r'.years.val = r.years.val ++ [o] ∧ o.closed = none) := by
  revert run; unfold act.begin act.blank; simp only [replace_eq]; back'
  rintro ⟨_, -, _, -, _, -, _, -, t, ht, z, -, i, hi, run⟩
  have hi : i.val = t.val % 12 := (rem32_inv (by simp)).mp hi
  simp only [UScalar.eq_equiv, UScalar.ofNatCore_val_eq, hi] at run
  rcases run with ⟨jan, i', ⟨-, hi'⟩, ⟨le, o, ⟨v, -, rfl⟩, ys, hys, rfl⟩ | ⟨lt, rfl⟩⟩ | ⟨jan, rfl⟩
  · exact ⟨ht, .inr ⟨jan, hi' ▸ le, _, hys, rfl⟩⟩
  · exact ⟨ht, .inl ⟨.inr (hi' ▸ Nat.lt_of_not_le lt), rfl⟩⟩
  · exact ⟨ht, .inl ⟨.inl jan, rfl⟩⟩

/-- February closes the year before, if the history has one. -/
theorem close_run (run : act.close r g = .ok r') : (r.month.val % 12 ≠ 1 ∨ r.years.val.length < 2) ∧ r' = r ∨ r.month.val % 12 = 1 ∧
    ∃ (y : Usize) (o : household.Year) (c : household.Closed), r.years.val.length = y.val + 2 ∧ r.years.val[y.val]? = some o ∧ law.close r g = .ok c ∧
      r' = { r with years := r.years.set y { o with closed := some c } } := by
  revert run; unfold act.close; back
  rintro ⟨i, hi, run⟩
  have hi : i.val = r.month.val % 12 := (rem32_inv (by simp)).mp hi
  simp only [UScalar.eq_equiv, UScalar.ofNatCore_val_eq, hi] at run
  rcases run with ⟨feb, ⟨two, c, hc, y, hy, o, _, ⟨ho, rfl⟩, rfl⟩ | ⟨one, rfl⟩⟩ | ⟨feb, rfl⟩
  · exact .inr ⟨feb, y, o, c, hy, ho, hc, rfl⟩
  · exact .inl ⟨.inr (by omega), rfl⟩
  · exact .inl ⟨.inl feb, rfl⟩

/-- An instalment is asked for one year, and the rest stay. -/
theorem ask_run {n : Usize} (is : Is f r h) (told : Lawful g f) (closed : Finished f r h) (listed : r.years.val.length = r.month.val / 12 + 1 - f.first) (pos : 0 < n.val)
    (run : act.ask r g n = .ok r') : r'.month = r.month ∧ r'.years.val.length = r.years.val.length ∧ ∀ {i o'}, r'.years.val[i]? = some o' → ∃ o, r.years.val[i]? = some o ∧
      o'.closed = o.closed ∧ if i + n.val = r.years.val.length then ∀ k, (o'.asked.val[slot k]!).map (·.val) = asks f h k (f.first + i) else o'.asked = o.asked := by
  revert run; unfold act.ask; back
  rintro (⟨le, y, hy, a, ha, o, _, ⟨ho, rfl⟩, rfl⟩ | ⟨lt, rfl⟩)
  · refine ⟨rfl, by simp, fun {i o'} at_ => ?_⟩
    have asked := asked_is is told closed (by have := told.first; have := (List.getElem?_eq_some_iff.mp ho).1; omega) ha
    rw [put _ ho] at at_
    split at at_
    · obtain rfl := Option.some.inj at_; subst i
      exact ⟨o, ho, rfl, by rw [ite_eq_left (by omega)]; exact asked⟩
    · exact ⟨o', at_, rfl, by rw [ite_eq_right (by omega)]⟩
  · exact ⟨rfl, rfl, fun {i o'} at_ => ⟨o', at_, rfl, by rw [ite_eq_right (by have := (List.getElem?_eq_some_iff.mp at_).1; omega)]⟩⟩

theorem arrive_keeps {r₁ r₂ r₃ r₄ : household.Household} {m : household.Market} {m' : Market} (told : Lawful g f) (is : Is f r h) (keeps : LawIs f r h)
    (begins : act.begin r g m = .ok r₁) (is₁ : Is f r₁ { h with month := h.month + 1, market := m' }) (closes : act.close r₁ g = .ok r₂)
    (last : act.ask r₂ g 2#usize = .ok r₃) (this : act.ask r₃ g 1#usize = .ok r₄) : LawIs f r₄ { h with month := h.month + 1, market := m' } := by
  generalize now : ({ h with month := h.month + 1, market := m' } : Household) = h' at *
  have history : h'.history = h.history := by rw [← now]
  obtain ⟨month, years⟩ := begin_kept begins
  have first := told.first; have listed := keeps.listed
  have listed₁ : r₁.years.val.length = r₁.month.val / 12 + 1 - f.first := by
    rcases years with ⟨no, same⟩ | ⟨jan, begun, o, more, -⟩
    · rw [same]; omega
    · rw [more, List.length_append, List.length_singleton]; omega
  have old {i : ℕ} {o : household.Year} {c} (at_ : r₁.years.val[i]? = some o) (hc : o.closed = some c) : r.years.val[i]? = some o := by
    rcases years with ⟨-, same⟩ | ⟨-, -, o', more, none⟩
    · rwa [same] at at_
    · rw [more, List.getElem?_append] at at_
      split at at_
      · exact at_
      · obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? at_); simp [none] at hc
  have closed₁ : Finished f r₁ h' := fun {i o c} at_ hc => (keeps.closed (old at_ hc) hc).still
    (same_ (fun y lo hi => keeps.lived y lo (by have := keeps.past (old at_ hc) hc; omega)) (.inl history)) told (by omega)
  have is₂ := close_is is₁ closes
  obtain ⟨month₂, length₂, closed₂, past₂, lived⟩ : r₂.month = r₁.month ∧ r₂.years.val.length = r₁.years.val.length ∧ Finished f r₂ h' ∧
      (∀ {i o c}, r₂.years.val[i]? = some o → o.closed = some c → 12 * (f.first + i + 1) < r₂.month.val) ∧
      ∀ y, f.first ≤ y → 12 * (y + 1) < r₂.month.val → ∃ e ∈ h.history, e.month / 12 = y := by
    have past {i : ℕ} {o : household.Year} {c} (at_ : r₁.years.val[i]? = some o) (hc : o.closed = some c) : 12 * (f.first + i + 1) < r₁.month.val := by
      have := keeps.past (old at_ hc) hc; omega
    rcases close_run closes with ⟨no, rfl⟩ | ⟨feb, y, o, c, two, ho, hc, rfl⟩
    · exact ⟨rfl, rfl, closed₁, past, fun y lo hi => keeps.lived y lo (by omega)⟩
    · obtain ⟨page, e, mem, at_⟩ := close_kept is₁ told closed₁ two (by omega) hc
      refine ⟨rfl, by simp, fun {i o' c'} at_ hc' => ?_, fun {i o' c'} at_ hc' => ?_, fun y' lo hi => ?_⟩
      · dsimp only at at_; rw [put _ ho] at at_; split at at_
        · obtain rfl := Option.some.inj at_; obtain rfl := Option.some.inj hc'; subst i; exact page
        · exact closed₁ at_ hc'
      · dsimp only at at_ ⊢; rw [put _ ho] at at_; split at at_
        · subst i; omega
        · exact past at_ hc'
      · dsimp only at hi
        by_cases before : 12 * (y' + 1) < r.month.val
        · exact keeps.lived y' lo before
        · exact ⟨e, history ▸ mem, by omega⟩
  obtain ⟨month₃, length₃, asked₃⟩ := ask_run is₂ told closed₂ (by rw [length₂, month₂, listed₁]) (by simp) last
  have closed₃ : Finished f r₃ h' := fun {i o c} at_ hc => by obtain ⟨o', ho, same, -⟩ := asked₃ at_; exact closed₂ ho (same ▸ hc)
  obtain ⟨month₄, length₄, asked₄⟩ := ask_run (ask_is is₂ last) told closed₃ (by rw [length₃, length₂, month₃, month₂, listed₁]) (by simp) this
  refine ⟨by rw [length₄, length₃, length₂, month₄, month₃, month₂, listed₁], fun y lo past => ?_, fun {i o c} at_ hc => ?_, fun {i o c} at_ hc => ?_, fun {i o} at_ two k => ?_⟩
  · rw [history]; exact lived y lo (by rwa [month₄, month₃] at past)
  · obtain ⟨o', ho, same, -⟩ := asked₄ at_; exact closed₃ ho (same ▸ hc)
  · obtain ⟨o', ho, same, -⟩ := asked₄ at_; obtain ⟨o₂, ho₂, same₂, -⟩ := asked₃ ho
    rw [month₄, month₃]; exact past₂ ho₂ (same₂ ▸ same ▸ hc)
  · have dawn : atDawn h' = h' := by
      subst now; unfold atDawn; dsimp only; congr 1
      exact List.filter_eq_self.mpr fun e mem => by simpa using Nat.lt_succ_of_le (is.past e mem)
    obtain ⟨o', ho, -, asked⟩ := asked₄ at_
    obtain ⟨o₂, ho₂, -, asked'⟩ := asked₃ ho
    have := (List.getElem?_eq_some_iff.mp at_).1
    rw [dawn]
    by_cases this_ : i + 1 = r₃.years.val.length
    · rw [ite_eq_left (by simpa using this_)] at asked; exact asked k
    · rw [ite_eq_right (by simpa using this_)] at asked
      rw [asked]; rw [ite_eq_left (by simp; omega)] at asked'; exact asked' k

/-- **The law of the US and Canada, in Rust, is the page's**, for a household and all that ever happens to it. -/
theorem law_keeps (told : Lawful g f) : Keeps g f f.law (LawIs f) where
  told := told.toTold
  add is keeps run := keeps.add is told run
  arrive is keeps begins is₁ closes last this := arrive_keeps told is keeps begins is₁ closes last this
  bills is keeps run := bills_is is told keeps run

/-- Nothing is kept of a household to which nothing has happened. -/
theorem empty_keeps {month : U32} {market : household.Market} {owner : alloc.vec.Vec Usize} {people : Usize} {m : Market} (early : month.val < 12 * f.first)
    (run : act.empty month market owner people = .ok r) : LawIs f r ⟨[], month.val, m⟩ := by
  revert run; unfold act.empty; back
  rintro ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩
  exact ⟨by simp; omega, fun y lo past => by simp only at past; omega, nofun, nofun, nofun⟩

/-- **A month lived in Rust is the month lived on the page, under the law of the US and Canada**, with a world and a policy that are the
page's. Beside it, what was paid of each thing the household chose to spend. -/
theorem month_lived {W P : Type} {w : act.World W} {p : act.Policy P} {world : W} {policy : P} {ns : alloc.vec.Vec I128} {world' : World Word} {policy' : Policy Word}
    (told : Lawful g f) (brings : ∀ {r h n}, Is f r h → w.next world r = .ok n → Brings n (world' h))
    (decides : ∀ {r h d}, Is f r h → p.decide policy r = .ok d → decision d = policy' h)
    (is : Is f r h ∧ LawIs f r h) (run : act.live w p world g policy r = .ok (r', ns)) :
    (Is f r' (live world' f.law policy' h) ∧ LawIs f r' (live world' f.law policy' h)) ∧
      ns.val.map (·.val) = spent (policy' h).payer (settled f.law h (policy' h)) (policy' h).spends :=
  live_is (fun is _ => brings is) (fun is _ => decides is) (law_keeps told) is run

end Domain.Tax.Proof
