module

public import Merrillfront.Program.Proof.Figures
public import Merrillfront.Law.Engine.Returned.Assess

/-! # A year's returns are the page's

`law.rs` builds what the statutes' engine is given of a year. Whatever the engine then returns is the page's `Facts.returns`. -/

@[expose] public section

namespace Domain.Tax.Proof
open Aeneas.Std Merrillfront.Law Merrillfront.Law.RustTaxes.Returned Reading household
open Merrillfront (TaxTreatment)

variable {f : Facts} {g : household.Facts} {r : household.Household} {h : Household} {n : ℕ}

/-! ## The engine, for a list of people -/

/-- What the engine is given of a person is what the statutes are. -/
structure PersonIs (G : Given (Fin n) ℕ) (year : ℕ) (usGains usShort caGains : Fin n → List (Merrillfront.Realized ℕ)) (carried : Fin n → Merrillfront.Law.Carry)
    (w : taxes.returns.Person) (p : Fin n) : Prop where
  facts : RustTaxes.facts n w.facts = G.facts p
  born : RustTaxes.date w.born = G.born p
  us : RustTaxes.legal n w.us_view = US.view (G.facts p)
  canada : RustTaxes.legal n w.canada_view = Canada.view (G.facts p)
  usGains : w.us_gains.val.map RustTaxes.realized = usGains p
  usShort : w.us_short.val.map RustTaxes.realized = usShort p
  currency : (w.us_currency_gain.val = (G.usCurrency ⟨year⟩ p).toNat) ∧ w.us_currency_loss.val = (-G.usCurrency ⟨year⟩ p).toNat
  canadaGains : w.canada_gains.val.map RustTaxes.realized = caGains p
  carried : RustTaxes.carry w.carried = carried p
  withheld : w.withheld.val = G.withheld p

theorem engine_is {X : taxes.returns.Input} {a : taxes.returns.Assessed} {year : ℕ} {G : Given (Fin n) ℕ}
    {us : TaxTreatment ⟨year⟩ (Fin n) Wrapper Status US.Rates} {ca : TaxTreatment ⟨year⟩ (Fin n) Wrapper Status Canada.Rates}
    {usGains usShort caGains : Fin n → List (Merrillfront.Realized ℕ)} {carried : Fin n → Merrillfront.Law.Carry}
    {R : Returns (Fin n) ℕ} (page : R = Returns.of G us ca (X.paid.val.filterMap (RustTaxes.payment n)) usGains usShort caGains carried (RustTaxes.invested X.investment))
    (people : List.Forall₂ (PersonIs G year usGains usShort caGains carried) X.people.val (List.finRange n))
    (now : X.year.val = year) (wrapper : G.wrapper = RustTaxes.wrappers X.wrappers)
    (joint : G.joint = X.joint)
    (figures : us.rates = RustTaxes.figures X.us_figures) (rates : ca.rates = RustTaxes.canadaRates X.canada_rates)
    (usView : us.view = US.view) (caView : ca.view = Canada.view)
    (usShelters : ∀ a, us.shelters (G.wrapper a) = RustTaxes.shelters X.us_shelters (G.wrapper a))
    (caShelters : ∀ a, ca.shelters (G.wrapper a) = RustTaxes.shelters X.canada_shelters (G.wrapper a))
    (run : taxes.returns.assess X = .ok a) :
    RustTaxes.assessed n a = ⟨R, R.refund, Engine.usBase R, Engine.canadaBase ca.rates R carried⟩ ∧
      ∀ u c, taxes.returns.net_due a.year a.refund = .ok (u, c) → u.val = ((R.us.map (·.due)).sum : ℕ) - (R.refund : ℤ) ∧ c.val = (total (List.finRange n) fun p => (R.canada p).elim 0 (·.due) : ℕ) := by
  obtain rfl : X.people.val.length = n := by simpa using people.length_eq
  subst now page
  have at_ (p : Fin X.people.val.length) := table_at people (List.getElem?_eq_getElem p.isLt)
  have hd : (RustTaxes.input X).Describes G us ca := by
    exact {
      facts := funext fun p => (at_ p).facts.symm
      born := funext fun p => (at_ p).born.symm
      wrapper := wrapper, joint := joint
      currencyLoss := fun p => (at_ p).currency.2.symm
      currencyGain := fun p => (at_ p).currency.1.symm
      usFigures := figures, canadaRates := rates, usShelters := usShelters, canadaShelters := caShelters
      usView := fun p => by rw [usView]; exact ((at_ p).facts ▸ (at_ p).us).symm
      canadaView := fun p => by rw [caView]; exact ((at_ p).facts ▸ (at_ p).canada).symm
      withheld := funext fun p => (at_ p).withheld.symm }
  have := assess_ hd run
  have e1 : (RustTaxes.input X).usGains = usGains := funext fun p => (at_ p).usGains
  have e4 : (RustTaxes.input X).usShort = usShort := funext fun p => (at_ p).usShort
  have e2 : (RustTaxes.input X).canadaGains = caGains := funext fun p => (at_ p).canadaGains
  have e3 : (RustTaxes.input X).carried = carried := funext fun p => (at_ p).carried
  unfold Engine.Input.assess Engine.Input.settle at this
  rw [e1, e2, e3, e4] at this
  refine ⟨this, fun u c due => ?_⟩
  have due := net_due_ hd run due
  rwa [show RustTaxes.returns X.people.length a.year = _ from congrArg Engine.Assessed.returns this, show a.refund.val = _ from congrArg Engine.Assessed.refund this] at due

/-! ## Numbers -/

theorem wide (x : U32) : (UScalar.cast UScalarTy.U128 x).val = x.val := by
  have := x.hBounds; rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; scalar_tac

theorem first_day_is {m : U32} {d : taxes.Date} (run : law.first_day m = .ok d) : RustTaxes.date d = day m.val := by
  revert run; unfold law.first_day; back'; rintro ⟨a, ⟨-, ha⟩, _, rfl, b, hb, c, hc, _, rfl, rfl⟩
  have hb : b.val = m.val % 12 := (rem32_inv (by simp)).mp hb
  have ok : RustTaxes.dateValid ⟨UScalar.cast .U128 a, UScalar.cast .U128 c, 1#u128⟩ := by
    have := Merrillfront.one_le_daysIn a.val c.val
    simp only [RustTaxes.dateValid, wide]; simp; omega
  rw [RustTaxes.date, dite_eq_left ok]; unfold day
  simp only [Merrillfront.Date.mk.injEq, wide, ha, hc, hb]; simp

/-- What counts of a sale's gain, if so many of its shares were replaced. -/
def counts (s : Facts.Sale) (replaced gain : ℤ) : ℤ := if gain < 0 then -(-gain * max 0 (s.shares - replaced) / s.shares) else gain

theorem counted_is {s : household.Sale} {x o : I128} (run : counted s x = .ok o) : o.val = counts (sale s) s.replaced.val x.val := by
  revert run; unfold counted counts; back
  rintro (⟨h, a, ha, b, hb, c, hc, d, ⟨-, hd⟩, e, he, ho⟩ | ⟨h, eq⟩)
  · have neg : x.val < 0 := by simpa using h
    have : ((s.shares.val - s.replaced.val : ℕ) : ℤ) = max 0 ((s.shares.val : ℤ) - s.replaced.val) := by omega
    rw [ite_eq_left neg, ho, he, hd, hc, hb, loss ha]
    push_cast [this, Int.toNat_of_nonneg (show 0 ≤ -x.val by omega)]; simp [sale]
  · rw [ite_eq_right (by simpa using h), ← eq]

theorem up {a b : ℤ} (pos : 0 < b) : (a + (b - 1)) / b = -(-a / b) := by
  have := Int.lt_ediv_add_one_mul_self (a + (b - 1)) pos; have := Int.ediv_mul_le (a + (b - 1)) pos.ne'
  rw [eq_comm, neg_eq_iff_eq_neg]
  refine le_antisymm ?_ ?_
  · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul pos]; nlinarith
  · rw [Int.le_ediv_iff_mul_le pos]; nlinarith

theorem floor_is {x o : I128} {a b : U128} (run : law.floor x a b = .ok o) : o.val = ⌊(x.val : ℚ) * a.val / b.val⌋ := by
  have := Rat.floor_intCast_div_natCast (x.val * a.val) b.val
  push_cast at this; rw [this]; clear this
  revert run; unfold law.floor; back
  rintro (⟨h, l, hl, m, hm, k, hk, t, ht, q, ⟨hb, hq⟩, z, hz, ho⟩ | ⟨h, k, hk, t, ht, q, ⟨hb, hq⟩, ho⟩)
  · have neg : x.val < 0 := by simpa using h
    have pos : 1 ≤ b.val := by omega
    have e : m.val = -x.val * a.val := by rw [hm, loss hl]; push_cast [Int.toNat_of_nonneg (show 0 ≤ -x.val by omega)]; rfl
    have hk : (t.val : ℤ) = m.val + (b.val - 1) := by omega
    have := up (a := m.val) (b := b.val) (by omega)
    rw [ho, hz, hq]; push_cast; rw [hk, this, e]; simp
  · rw [ho, hq, ht, hk]; push_cast; rw [Int.toNat_of_nonneg (by simpa using h)]

theorem entry_is {t : List (alloc.vec.Vec U128)} {i j : ℕ} {v : alloc.vec.Vec U128} {a : U128} (hv : t[i]? = some v) (ha : v.val[j]? = some a) :
    amount (entry t i j) = a.val := by
  rw [entry, hv, Option.bind_some, ha]; rfl

/-! ## Someone's sales -/

/-- A sale, with what counts of its gains. -/
def countedSale (s : household.Sale) : Facts.Sale :=
  { sale s with us := counts (sale s) s.replaced.val s.us.val, canada := counts (sale s) s.replaced.val s.canada.val }

theorem canadian_is' {s : household.Sale} {loonie : U128} {o : I128} (run : law.canadian s loonie = .ok o) :
    o.val = (price loonie * (countedSale s).canada).floor := by
  revert run; unfold law.canadian; back; rintro ⟨x, hx, run⟩
  rw [floor_is run, counted_is hx, price_eq]; congr 1; simp only [countedSale]; ring

theorem sales_in {year : ℕ} {y : household.Year} (is : YearIs f h year y) : (f.sales h).filter (·.month / 12 = year) = y.sales.val.map countedSale := by
  have := congrArg (List.map fun (s, k) => ({ s with us := counts s k s.us, canada := counts s k s.canada } : Facts.Sale)) is.sales
  rw [List.map_map, List.map_map] at this
  unfold Facts.sales; rw [List.filter_map]
  exact this.symm

theorem months {year : ℕ} {y : household.Year} (is : YearIs f h year y) {s : household.Sale} (mem : s ∈ y.sales.val) : s.month.val / 12 = year := by
  have := List.mem_map_of_mem (f := countedSale) mem
  rw [← sales_in is] at this; exact of_decide_eq_true (List.mem_filter.mp this).2

theorem realized_is {s : household.Sale} {x : I128} {o : taxes.Realized} (run : law.realized s x = .ok o) :
    RustTaxes.realized o = ⟨day s.month.val, s.account.val, x.val⟩ := by
  revert run; unfold law.realized; back; rintro ⟨d, hd, rfl⟩; simp [RustTaxes.realized, first_day_is hd]

theorem picked {α β : Type} (l : List α) (p : α → Bool) (g : α → β) : (l.filter p).map g = l.filterMap fun a => if p a then some (g a) else none := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

section Gains
variable {v : alloc.vec.Vec household.Sale} {who : Usize} {loonie : U128}

theorem us_gains_is {long : Bool} {o : alloc.vec.Vec taxes.Realized} (run : law.us_gains v who long = .ok o) : o.val.map RustTaxes.realized =
    ((v.val.map countedSale).filter fun s => s.who = who.val ∧ bif long then s.long else !s.long).map fun s => ⟨day s.month, s.account, s.us⟩ := by
  rw [picked, List.filterMap_map]
  refine pick_loop v.val (·.2.val) (·.1.val.map RustTaxes.realized) (·.val.map RustTaxes.realized) _ ?_ run
  rintro ⟨out, i⟩ o; unfold law.us_gains_loop.body; back
  rintro (⟨h, s, hs, out', ho, i', hi, rfl⟩ | ⟨h, rfl⟩)
  · refine ⟨s, hs, hi, ?_⟩
    rcases ho with ⟨rfl, ⟨rfl, x, hx, z, hz, ho⟩ | ⟨ne, rfl⟩⟩ | ⟨ne, rfl⟩
    · cases l : s.long <;> simp [countedSale, sale, l, ho, realized_is hz, counted_is hx]
    · cases l : s.long <;> cases long <;> simp_all [countedSale, sale]
    · simp [countedSale, sale, UScalar.eq_equiv] at ne ⊢; simp [ne]
  · exact ⟨by simpa using h, rfl⟩

theorem canada_gains_is {o : alloc.vec.Vec taxes.Realized} (run : law.canada_gains v who loonie = .ok o) : o.val.map RustTaxes.realized =
    ((v.val.map countedSale).filter fun s => s.who = who.val ∧ True).map fun s => ⟨day s.month, s.account, (price loonie * s.canada).floor⟩ := by
  rw [picked, List.filterMap_map]
  refine pick_loop v.val (·.2.val) (·.1.val.map RustTaxes.realized) (·.val.map RustTaxes.realized) _ ?_ run
  rintro ⟨out, i⟩ o; unfold law.canada_gains_loop.body; back
  rintro (⟨h, s, hs, out', ho, i', hi, rfl⟩ | ⟨h, rfl⟩)
  · refine ⟨s, hs, hi, ?_⟩
    rcases ho with ⟨rfl, x, hx, z, hz, ho⟩ | ⟨ne, rfl⟩
    · simp [countedSale, sale, ho, realized_is hz, canadian_is' hx]
    · simp [countedSale, sale, UScalar.eq_equiv] at ne ⊢; simp [ne]
  · exact ⟨by simpa using h, rfl⟩

end Gains

/-! ## What the household is -/

section Household
variable (is : Is f r h)
include is

theorem dollar_is {year : U32} {n : U128} (told : Told g f) (run : law.price r g year LOONIE = .ok n) : f.dollar h year.val = price n := by
  rw [Facts.dollar, told.loonie, ← loonie]; exact (price_is is told run).2

theorem died_is {who : Usize} {year : U32} {b : Bool} (run : law.died r who year = .ok b) :
    (h.history.any fun e => e.word = .died who.val ∧ e.month / 12 < year.val) = b := by
  revert run; unfold law.died; back; rintro ⟨m, hm, run⟩
  have := is.died _ _ hm
  have : (h.history.any fun e => e.word = .died who.val ∧ e.month / 12 < year.val) = (m.map (·.val)).toList.any (· / 12 < year.val) := by
    rw [← this, List.any_map, List.any_filter]; congr 1
  rw [this]
  cases m with
  | none => simpa using run
  | some m => revert run; back'; rintro ⟨i, ⟨-, hi⟩, eq⟩; simpa [hi] using eq
theorem facts_is {year : U32} {who : Usize} {o : taxes.Facts} (told : Told g f) (run : law.facts r g year who = .ok o) :
    let died := fun (who : Person) (before : ℕ) => h.history.any fun e => e.word = .died who ∧ e.month / 12 < before
    RustTaxes.facts f.people o = {
      member := !died who.val (year.val + 1), status := f.status who.val
      spouse := if died who.val year.val then none else ((f.spouse who.val).filter (!died · year.val)).bind f.member? } := by
  intro died
  revert run; unfold law.facts; back
  rintro ⟨s, hs, t, ht, y, hy, b, hb, st, hst, rfl⟩
  have hb := died_is is hb; rw [hy] at hb
  have hst := told.status _ _ hst; have hs := told.spouse _ _ hs
  have seen (a : Usize) : RustTaxes.person f.people a = f.member? a.val := rfl
  rw [RustTaxes.facts, Merrillfront.Facts.mk.injEq, hst, hs]
  refine ⟨by rw [← hb]; simp only [Bool.not_eq_true, Bool.decide_eq_false, died], ?_, rfl⟩
  cases s with
  | none => simp at ht; simp [← ht]
  | some s =>
    revert ht; back
    rintro ⟨_, -, _, -, _, -, _, -, b1, h1, ⟨y1, rfl⟩ | ⟨n1, b2, h2, ⟨y2, rfl⟩ | ⟨n2, rfl⟩⟩⟩
    · have h1 := died_is is h1; simp only [died, h1, y1]; rfl
    · have h1 := died_is is h1; have h2 := died_is is h2; simp only [died, h1, h2, y2, n1, Option.map_some, Option.filter]; rfl
    · have h1 := died_is is h1; have h2 := died_is is h2; simp only [died, h1, h2, n1, n2, seen, Option.map_some, Option.filter]; rfl

end Household

theorem us_view_is {o : taxes.Facts} {l : taxes.Legal} (run : law.us_view o = .ok l) : RustTaxes.legal n l = US.view (RustTaxes.facts n o) := by
  simp only [law.us_view, Result.ok.injEq] at run; subst run; rfl

theorem canada_view_is {o : taxes.Facts} {l : taxes.Legal} (run : law.canada_view o = .ok l) : RustTaxes.legal n l = Canada.view (RustTaxes.facts n o) := by
  simp only [law.canada_view, Result.ok.injEq] at run; subst run; rfl

theorem carry_copied (c : taxes.returns.Carry) : taxes.returns.Carry.Insts.CoreCloneClone.clone c = .ok c := by
  have nums := copied (c := core.clone.CloneU128) fun _ => rfl
  simp [taxes.returns.Carry.Insts.CoreCloneClone.clone, taxes.us.year.Carry.Insts.CoreCloneClone.clone, taxes.canada.year.Carry.Insts.CoreCloneClone.clone,
    taxes.us.foreign_tax_credit.PerCategory.Insts.CoreCloneClone.clone, taxes.PerSource.Insts.CoreCloneClone.clone,
    taxes.us.carryover.Carried.Insts.CoreCloneClone.clone, taxes.us.capital_loss.Losses.Insts.CoreCloneClone.clone, nums, lift,
    core.clone.impls.CloneU128.clone]

/-! ## The year's returns -/

/-- What the law's own proof is told besides `Told`: what each person carries into the first year. -/
structure Lawful (g : household.Facts) (f : Facts) : Prop extends Told g f where
  people : f.people = g.spouse.val.length
  /-- An account past the end of the list is an ordinary one. -/
  wrappers : f.wrapper = RustTaxes.wrappers g.wrapper
  before : ∀ p c, g.before.val[p]? = some c → RustTaxes.carry c = f.before p
  investment : f.investment = RustTaxes.invested g.investment
  /-- Figures after 2027 follow from that year's prices, so the records begin by then. -/
  early : f.first ≤ 2027

/-- A year's figures follow from the prices up to that year. -/
theorem near {year : ℕ} (begun : f.first ≤ year) (early : f.first ≤ 2027) (same : ∀ y, f.first ≤ y → y ≤ year → Facts.prices h' y = Facts.prices h y) :
    f.figures h' year = f.figures h year := by
  have (set : ℕ) (late : 2027 ≤ set) (past : ¬year ≤ set) : Facts.prices h' set = Facts.prices h set := same set (by omega) (by omega)
  have a := this 2027 le_rfl; have b := this 2030 (by omega)
  simp only [Facts.figures, indexed, growth, same year begun le_rfl]
  by_cases h : year ≤ 2027 <;> by_cases h' : year ≤ 2030 <;> simp [*]

/-- The page's shelters are the statutes', and so are the crate's. -/
theorem sheltered (ws : alloc.vec.Vec taxes.Wrapper) (a : ℕ) : US.shelters (RustTaxes.wrappers ws a) = RustTaxes.shelters taxes.US_SHELTERS (RustTaxes.wrappers ws a) ∧
    Canada.shelters (RustTaxes.wrappers ws a) = RustTaxes.shelters taxes.CANADA_SHELTERS (RustTaxes.wrappers ws a) := by
  unfold RustTaxes.wrappers taxes.US_SHELTERS taxes.CANADA_SHELTERS; rw [List.getD, List.getElem?_map]
  cases ws.val[a]? with
  | none => exact ⟨rfl, rfl⟩
  | some w => cases w <;> exact ⟨rfl, rfl⟩

/-- A year that has begun fits the crate's own numbering. -/
theorem year_fits {y : Usize} {m : U32} {k : ℕ} (now : k + y.val ≤ m.val / 12) : (UScalar.cast UScalarTy.U32 y).val = y.val := by
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; have := m.hBounds; scalar_tac

section Returns
variable (is : Is f r h) (told : Lawful g f)

include is in
/-- A year on the Rust's list. -/
theorem year_at {y : Usize} {o : household.Year} (at_ : r.years.val[y.val]? = some o) : YearIs f h (f.first + y.val) o := by
  have := is.years y.val; rwa [at_] at this

include is told in
theorem returns_is {y : Usize} {a : taxes.returns.Assessed} (begun : g.first.val + y.val ≤ r.month.val / 12)
    (carries : ∀ (who : Usize) c (p : who.val < f.people), law.carried r g y who = .ok c → RustTaxes.carry c = (f.carried h (f.first + y.val)).1 ⟨who.val, p⟩)
    (invested : ∀ v, law.investment r g y = .ok v → RustTaxes.invested v = (f.carried h (f.first + y.val)).2)
    (run : law.returns_of r g y = .ok a) : let year := f.first + y.val; let R := f.returnsOf h year
    RustTaxes.assessed f.people a = ⟨R, R.refund, Engine.usBase R, Engine.canadaBase (f.figures h year).canada R (f.carried h year).1⟩ ∧
      ∀ u c, taxes.returns.net_due a.year a.refund = .ok (u, c) → u.val = f.ofYear h year .us ∧ c.val = f.ofYear h year .canada := by
  intro year R
  revert run; unfold law.returns_of; back'
  rintro ⟨_, rfl, i, hi, o, ho, _, -, uf, cr, hf, _, rfl, ps, hps, _, hw, _, hp, inv, hi', run⟩
  rw [copied fun _ => rfl, Result.ok.injEq] at hw hp; subst hw hp
  have hi : i.val = year := by rw [hi, year_fits begun, ← told.first]
  have now := year_at is ho
  have paid : (h.history.zipIdx.filter (·.1.month / 12 = year)).flatMap (fun (e, i) =>
      (f.payments (h.history.take i) e).filterMap fun x => (f.member? x.person).map ({ x with person := · })) = o.payments.val.filterMap (RustTaxes.payment f.people) := by
    have := congrArg (List.filterMap fun x : Merrillfront.Payment Person Account Item => (f.member? x.person).map ({ x with person := · })) now.payments
    rw [List.filterMap_map, List.filterMap_flatMap, during, List.flatMap_map] at this
    exact this.symm
  have figures := Figures.figures_is is told.toTold hf
  refine (engine_is (X := ⟨_, _, _, _, _, _, _, _, _, _⟩) (G := ?G) (us := f.usLaw h year) (ca := f.canadaLaw h year) (usGains := ?usGains) (usShort := ?usShort) (caGains := ?caGains) ?page ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run).imp id fun due u c run => ?_
  case page => simp only [R, Facts.returnsOf, Facts.returns]; rw [paid, sales_in now, ← invested _ hi']
  · refine table_loop (List.finRange f.people) (·.2.val) (·.1.val) (·.val) _ ?_ hps (by simp)
    rintro ⟨out, who⟩ o'; unfold law.people_loop.body; back
    rintro (⟨lt, c, hc, p, hp, out', ho', who', hw, rfl⟩ | ⟨lt, rfl⟩)
    · rw [← told.people] at lt
      refine ⟨⟨who.val, lt⟩, p, by simp [lt], hw, ho', ?_⟩
      have := carries who c lt hc
      revert hp; unfold law.person; back'
      rintro ⟨_, rfl, z, hz, o2, ho2, fa, hfa, d, hd, l, hl, l1, hl1, lg, hlg, sh, hsh, lo, hlo, cg, hcg, v2, hv2, wh, hwh, rfl⟩
      have hz : z.val = year := by rw [hz, year_fits begun, ← told.first]
      obtain rfl : o = o2 := Option.some.inj (ho.symm.trans ho2)
      have facts := facts_is is told.toTold hfa
      rw [hz] at facts
      have dollar := dollar_is is told.toTold hlo; rw [hz] at dollar
      exact {
        facts := facts
        born := (told.born _ _ hd).symm
        us := (us_view_is hl).trans (congrArg US.view facts)
        canada := (canada_view_is hl1).trans (congrArg Canada.view facts)
        usGains := us_gains_is (long := true) hlg
        usShort := us_gains_is (long := false) hsh
        currency := ⟨rfl, rfl⟩
        canadaGains := by rw [canada_gains_is hcg, ← dollar]
        carried := this
        withheld := by
          refine Eq.trans ?_ (now.held .canada who.val).symm
          rw [taxes.paying.CANADA] at hv2; exact (entry_is hv2 hwh).symm }
    · exact ⟨by simpa [told.people] using lt, rfl⟩
  · exact (wide i).trans hi
  · exact told.wrappers
  · exact told.joint
  · rw [← hi]; exact congrArg (·.us) figures
  · rw [← hi]; exact congrArg (·.canada) figures
  · rfl
  · rfl
  · intro a; dsimp only; rw [told.wrappers]; exact (sheltered _ _).1
  · intro a; dsimp only; rw [told.wrappers]; exact (sheltered _ _).2
  · simpa [Facts.ofYear, Nat.cast_list_sum, Function.comp_def, total] using due u c run
end Returns

end Domain.Tax.Proof
