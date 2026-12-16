module

public import Merrillfront.Law.Engine.Proof.US
public import Merrillfront.Law.Engine.Proof.Canada
public import Merrillfront.Law.Engine.Proof.Treaty

/-!
# The Rust readers of a year's returns

What the translated Rust of `returns.rs` computes of the payments, gains and
people it is given, read as `Law/Returns.lean` says: what a payment is to
each country (`item_treaty`, `pension`, `plan`, `deferring`, `wrapper`,
`read`, `item_of`, `deferred_of`); a person's age and whether they have
attained 59½ (`age`, `past59`); the payments to a person in a year
(`paid_to`, `Returns.paidTo`) and what a country reads of them (`items`,
`Returns.items`); where an item arises (`source`, `Returns.source`); the US
return's reading of a person (`us_income_sources`, `us_qualified_from`,
`us_benefits_from`, `deferred_sources`, `distributions`, `contributed_to`,
`sponsored_wages`, `us_received`, `us_from_us`); Canada's (`canada_amount`,
`picks`, `ca_income`, `ca_base`); what a country taxes of a record of gains
(`taxed`); whom a country files for and on which US returns (`filers`,
`us_groups`, `group_of`, `partner`, `contains`, `idx_of`, `views`); and the
totals of a return's members (`totals_of`, `US.totals`).

**Reading.** A Rust payment is read with its person given by any `who`
(`paymentAs`); among `n` people, `personOr` (`payment_eq`,
`filterMap_payment`). A Rust list of places in `paid` reads as the payments
there (`placesAs`), and a list of places with the treaty's descriptions as
those pairs (`itemsAs`); what does not depend on the person is read with
`anyone`. A country's reading of a person is stated with a `Given` whose
wrapper is the Rust's (`g.wrapper = wrappers w`) and whose person is abroad
as the Rust's flag says. A vector of investments reads as a function of the
account, nothing past its end (`invAs`).

**Overflow.** Each lemma assumes, of the specification's values, what keeps
the Rust's integers in range: every place in range and any gain item's tax
at most `big` (`placed`); the amounts the payments read pay at most `big` in
all, and twice that where Canada grosses up dividends; a record's gains and
losses at most `big` in absolute value in all; dates valid and the worth
before a withdrawal at most `big` where distributions read them
(`paymentOk`); investments, gains and contributions at most `big`. The
bounds callers need are proved of the specification (`amount_le_total`,
`usIncome_le`, `canadaAmount_le`, `caBase_total_le`, `grossOf_le`,
`total_items_le`, `taxed_natAbs_le`), and the results say what is small:
each distribution (`usDistributionSmall`) and a member's whole year
(`receivedValid`, `usReceivedWithin`).

-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-! ## Reading payments -/

/-- A Rust payment, its person read by `who`. -/
def paymentAs {P : Type} (who : Usize → P) (x : taxes.Payment) : Payment P ℕ Item :=
  ⟨who x.person, date x.date, x.account.val, x.amount.val, flow x.flow⟩

/-- The second currency view replaces money fields and preserves the payment
identity, treaty item, and any already-recorded Canadian gain on a gift. -/
def paymentWithAmounts {P : Type} (x : Payment P ℕ Item) (amount related : ℕ) : Payment P ℕ Item :=
  { x with amount, flow := match x.flow with
    | .income i d => .income i (d.map fun z => { z with amount := related })
    | .withdrawn _ => .withdrawn related
    | other => other }

theorem canadian_payment_spec {P : Type} (who : Usize → P) (x : taxes.Payment) (amounts : taxes.returns.CanadaAmounts) :
    taxes.returns.canadian_payment x amounts ⦃ r => paymentAs who r =
      paymentWithAmounts (paymentAs who x) amounts.amount.val amounts.deferral_or_account_value.val ⦄ := by
  cases x with
  | mk person date account amount flow =>
    cases flow <;> simp [taxes.returns.canadian_payment, paymentAs, paymentWithAmounts, RustTaxes.flow]
    rename_i d
    cases d <;> simp [deferral]

@[simp]
theorem read_paymentWithAmounts {P : Type} (x : Payment P ℕ Item) (amount related : ℕ)
    (wrapper : ℕ → Wrapper) (shelters : Wrapper → Bool) :
    (paymentWithAmounts x amount related).read wrapper shelters = x.read wrapper shelters := by
  cases x with
  | mk person date account cash flow => cases flow <;> rfl

/-- A person among `n`, or `d` if the number is out of range. -/
def personOr (n : ℕ) (d : Fin n) (q : Usize) : Fin n := (person n q).getD d

theorem personOr_val {n : ℕ} (d : Fin n) {q : Usize} (h : q.val < n) : personOr n d q = ⟨q.val, h⟩ := by
  simp [personOr, person, h]

theorem personOr_injective {n : ℕ} (d : Fin n) {q r : Usize} (hq : q.val < n) (hr : r.val < n)
    (same : personOr n d q = personOr n d r) : q = r := by
  rw [personOr_val d hq, personOr_val d hr] at same
  simp only [Fin.mk.injEq] at same
  exact UScalar.eq_equiv _ _ |>.mpr same

theorem payment_eq {n : ℕ} (d : Fin n) {x : taxes.Payment} (h : x.person.val < n) :
    payment n x = some (paymentAs (personOr n d) x) := by
  simp [payment, paymentAs, person, h, personOr_val d h]

theorem filterMap_payment {n : ℕ} (d : Fin n) (paid : List taxes.Payment) (all : ∀ x ∈ paid, x.person.val < n) :
    paid.filterMap (payment n) = paid.map (paymentAs (personOr n d)) := by
  induction paid with
  | nil => rfl
  | cons x rest ih =>
    rw [List.filterMap_cons, payment_eq d (all x List.mem_cons_self),
      ih fun y mem => all y (List.mem_cons_of_mem _ mem), List.map_cons]

/-- The payments at a list of places in `paid`. -/
def placesOf {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment) (l : List Usize) :
    List (Payment P ℕ Item) :=
  l.filterMap fun i => paid.val[i.val]?.map (paymentAs who)

/-- The payments at a Rust list of places in `paid`. -/
def placesAs {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment) (idx : alloc.vec.Vec Usize) :
    List (Payment P ℕ Item) :=
  placesOf who paid idx.val

/-- Payments at places in `paid`, each with the treaty's description. -/
def itemsOf {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment) (l : List (Usize × taxes.treaty.Item)) :
    List (Payment P ℕ Item × CanadaUS.Item) :=
  l.filterMap fun e => paid.val[e.1.val]?.map fun x => (paymentAs who x, treatyItem e.2)

/-- A Rust list of places in `paid`, each with the treaty's description. -/
def itemsAs {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment)
    (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) : List (Payment P ℕ Item × CanadaUS.Item) :=
  itemsOf who paid xs.val

section Lists

variable {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment)

@[simp] theorem placesOf_nil : placesOf who paid [] = [] := rfl

theorem placesOf_cons {i : Usize} (l : List Usize) (h : i.val < paid.length) :
    placesOf who paid (i :: l) = paymentAs who (paid.val[i.val]'(by simpa using h)) :: placesOf who paid l := by
  simp [placesOf, List.getElem?_eq_getElem (show i.val < paid.val.length by simpa using h)]

theorem placesOf_append (l m : List Usize) : placesOf who paid (l ++ m) = placesOf who paid l ++ placesOf who paid m := by
  simp [placesOf]

@[simp] theorem itemsOf_nil : itemsOf who paid [] = [] := rfl

theorem itemsOf_cons {e : Usize × taxes.treaty.Item} (l : List (Usize × taxes.treaty.Item)) (h : e.1.val < paid.length) :
    itemsOf who paid (e :: l) =
      (paymentAs who (paid.val[e.1.val]'(by simpa using h)), treatyItem e.2) :: itemsOf who paid l := by
  simp [itemsOf, List.getElem?_eq_getElem (show e.1.val < paid.val.length by simpa using h)]

theorem itemsOf_append (l m : List (Usize × taxes.treaty.Item)) :
    itemsOf who paid (l ++ m) = itemsOf who paid l ++ itemsOf who paid m := by
  simp [itemsOf]

theorem itemsOf_drop {l : List (Usize × taxes.treaty.Item)} {i : ℕ} (lt : i < l.length)
    (h : l[i].1.val < paid.length) :
    itemsOf who paid (l.drop i) =
      (paymentAs who (paid.val[l[i].1.val]'(by simpa using h)), treatyItem l[i].2) :: itemsOf who paid (l.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons lt, itemsOf_cons _ _ _ h]

theorem placesOf_drop {l : List Usize} {i : ℕ} (lt : i < l.length) (h : l[i].val < paid.length) :
    placesOf who paid (l.drop i) =
      paymentAs who (paid.val[l[i].val]'(by simpa using h)) :: placesOf who paid (l.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons lt, placesOf_cons _ _ _ h]

end Lists

/-! ## What a payment is, to each country -/

@[step]
theorem item_treaty_spec (i : taxes.Item) :
    taxes.returns.item_treaty i ⦃ r => treatyItem r = (item i).treaty ⦄ := by
  unfold taxes.returns.item_treaty
  rcases i with _ | _ | _ | (_ | _ | _) | _ | _ <;> simp [treatyItem, item, program, Item.treaty, benefit]

@[step]
theorem pension_spec (w : taxes.Wrapper) : taxes.returns.pension w ⦃ r => r = (wrapper w).pension ⦄ := by
  unfold taxes.returns.pension
  cases w <;> simp [wrapper, Wrapper.pension]

@[step]
theorem returns_plan_spec (w : taxes.Wrapper) (worth amount : U128) :
    taxes.returns.plan w worth amount ⦃ r => plan r = (wrapper w).plan worth.val amount.val ⦄ := by
  unfold taxes.returns.plan
  cases w <;> (try step as ⟨d, d_eq⟩) <;> simp_all [plan, recovery, wrapper, Wrapper.plan]

@[step]
theorem returns_deferring_spec (w : taxes.Wrapper) :
    taxes.returns.deferring w ⦃ r => r.map deferring = (wrapper w).deferring ⦄ := by
  unfold taxes.returns.deferring
  cases w <;> simp [wrapper, Wrapper.deferring, deferring]

@[step]
theorem returns_wrapper_spec (w : alloc.vec.Vec taxes.Wrapper) (a : Usize) :
    taxes.returns.wrapper w a ⦃ r => wrapper r = wrappers w a.val ⦄ := by
  unfold taxes.returns.wrapper
  dsimp only
  split
  · have lt : a.val < w.length := by scalar_tac
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨r, r_eq⟩
    simp [wrappers, r_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a.val < w.val.length by simpa using lt)]
  · have : w.length ≤ a.val := by scalar_tac
    simp only [WP.spec_ok]
    simp [wrappers, List.getD_eq_getElem?_getD, wrapper, List.getElem?_eq_none (show w.val.length ≤ a.val by simpa using this)]

@[step]
theorem readers_shelters_spec (s : taxes.Shelters) (w : taxes.Wrapper) :
    taxes.shelters s w ⦃ r => r = shelters s (wrapper w) ⦄ := by
  unfold taxes.shelters
  cases w <;> simp [shelters, wrapper]

@[step]
theorem read_spec {P : Type} (who : Usize → P) (w : alloc.vec.Vec taxes.Wrapper) (s : taxes.Shelters)
    (x : taxes.Payment) :
    taxes.returns.read w s x ⦃ r => r.map treatyItem = (paymentAs who x).read (wrappers w) (shelters s) ⦄ := by
  unfold taxes.returns.read
  rcases x with ⟨person, d, account, amount, flow⟩
  rcases flow with ⟨i, d⟩ | i | worth | _ | _
  · step as ⟨t, t_eq⟩
    simp [Payment.read, paymentAs, flow, t_eq]
  · step as ⟨v, v_eq⟩
    step as ⟨b, b_eq⟩
    split
    · simp_all [Payment.read, paymentAs, flow]
    · step as ⟨t, t_eq⟩
      simp_all [Payment.read, paymentAs, flow]
  · step as ⟨v, v_eq⟩
    step as ⟨o, o_eq⟩
    split <;> simp_all [Payment.read, paymentAs, flow, treatyItem]
  · simp [Payment.read, paymentAs, flow]
  · simp [Payment.read, paymentAs, flow]

/-- Anyone: a payment read without its person, for what does not depend on
whom it was paid to. -/
def anyone (_ : Usize) : Unit := ()

theorem item?_paymentAs {P : Type} (who : Usize → P) (x : taxes.Payment) :
    (paymentAs who x).item? = (paymentAs anyone x).item? := rfl

theorem deferred_paymentAs {P : Type} (who : Usize → P) (wr : ℕ → Wrapper) (x : taxes.Payment) :
    (paymentAs who x).deferred wr = (paymentAs anyone x).deferred wr := rfl

theorem amount_paymentAs {P : Type} (who : Usize → P) (x : taxes.Payment) :
    (paymentAs who x).amount = x.amount.val := rfl

@[step]
theorem item_of_spec (x : taxes.Payment) :
    taxes.returns.item_of x ⦃ r => r.map item = (paymentAs anyone x).item? ⦄ := by
  unfold taxes.returns.item_of
  rcases x with ⟨person, d, account, amount, _ | _ | _ | _⟩ <;> simp [Payment.item?, paymentAs, flow]

@[step]
theorem deferred_of_spec (w : alloc.vec.Vec taxes.Wrapper) (x : taxes.Payment) :
    taxes.returns.deferred_of w x ⦃ r =>
      r.map (fun d => (deferring d.1, d.2.val)) = (paymentAs anyone x).deferred (wrappers w) ⦄ := by
  unfold taxes.returns.deferred_of
  rcases x with ⟨person, date, account, amount, flow⟩
  rcases flow with ⟨i, _ | d⟩ | i | worth | _
  · simp [Payment.deferred, paymentAs, flow]
  · step as ⟨v, v_eq⟩
    step as ⟨o, o_eq⟩
    split
    · simp_all [Payment.deferred, paymentAs, flow, deferral]
    · step as ⟨m, m_eq⟩
      simp_all [Payment.deferred, paymentAs, flow, deferral]
  all_goals simp [Payment.deferred, paymentAs, flow]

/-! ## What the household gives -/

@[step]
theorem returns_age_spec (born : taxes.Date) (year : U128) :
    taxes.returns.age born year ⦃ r => r.val = year.val - (date born).year ⦄ := by
  unfold taxes.returns.age
  step as ⟨r, r_eq⟩
  rw [r_eq]
  unfold date; split <;> rfl

@[step]
theorem past59_spec (born d : taxes.Date) (bornOk : dateValid born) (dOk : dateValid d)
    (fits : 12 * d.year.val + d.month.val ≤ big) (bornFits : 12 * born.year.val + born.month.val ≤ big) :
    taxes.returns.past59 born d ⦃ r => r =
      let months := 12 * (date d).year + (date d).month - (12 * (date born).year + (date born).month)
      (714 < months || (months == 714 && (date born).day ≤ (date d).day)) ⦄ := by
  unfold taxes.returns.past59
  have : big = 2 ^ 56 := rfl
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  step as ⟨c, c_eq⟩
  step as ⟨e, e_eq⟩
  step as ⟨m, m_eq⟩
  simp only [date, bornOk, dOk, _root_.dite_true]
  split
  · simp only [WP.spec_ok]
    have : 714 < m.val := by scalar_tac
    simp_all
  · split
    · simp only [WP.spec_ok]
      have : m.val = 714 := by scalar_tac
      simp_all
    · simp only [WP.spec_ok]
      have : m.val < 714 := by scalar_tac
      simp_all

/-! ## Small comparisons -/

@[step]
theorem social_security_spec (i : taxes.treaty.Included) :
    taxes.returns.social_security i ⦃ r => r = decide (included i = .socialSecurity) ⦄ := by
  unfold taxes.returns.social_security
  cases i <;> simp [included]

@[step]
theorem annuity_spec (i : taxes.treaty.Included) :
    taxes.returns.annuity i ⦃ r => r = decide (included i = .annuity) ⦄ := by
  unfold taxes.returns.annuity
  cases i <;> simp [included]

@[step]
theorem same_deferring_spec (a b : taxes.us.Deferring) :
    taxes.returns.same_deferring a b ⦃ r => r = decide (deferring a = deferring b) ⦄ := by
  unfold taxes.returns.same_deferring
  cases a <;> cases b <;> simp [deferring]

@[step]
theorem investment_in_spec (inv : alloc.vec.Vec U128) (a : Usize) :
    taxes.returns.investment_in inv a ⦃ r => r.val = (nums inv).getD a.val 0 ⦄ := by
  unfold taxes.returns.investment_in
  dsimp only
  split
  · have lt : a.val < inv.length := by scalar_tac
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨r, r_eq⟩
    simp [nums, r_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a.val < inv.val.length by simpa using lt)]
  · have : inv.length ≤ a.val := by scalar_tac
    simp only [WP.spec_ok]
    simp [nums, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show inv.val.length ≤ a.val by simpa using this)]


/-! ## Kinds and sources by name -/

@[simp] theorem readers_kind_wages : kind .Wages = .wages := rfl
@[simp] theorem readers_kind_interest : kind .Interest = .interest := rfl
@[simp] theorem readers_kind_dividends : kind .Dividends = .dividends := rfl
@[simp] theorem readers_kind_gains : kind .Gains = .gains := rfl
@[simp] theorem readers_kind_pensions : kind .Pensions = .pensions := rfl
@[simp] theorem readers_kind_benefits : kind .Benefits = .benefits := rfl
@[simp] theorem readers_source_us : source .Us = .us := rfl
@[simp] theorem readers_source_canada : source .Canada = .canada := rfl
@[simp] theorem readers_source_resourced : source .Resourced = .resourced := rfl

/-! ## The payments to a person, and what a country reads of them -/

theorem readers_big : big = 2 ^ 56 := rfl

theorem date_year (d : taxes.Date) : (date d).year = d.year.val := by
  unfold date; split <;> rfl

section Places

variable {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment)

theorem paidTo_append [DecidableEq P] (y : TaxYear) (l : List (Payment P ℕ Item)) (x : Payment P ℕ Item) (p : P) :
    Returns.paidTo y (l ++ [x]) p = Returns.paidTo y l p ++ if x.person = p ∧ x.date.taxYear = y then [x] else [] := by
  simp only [Returns.paidTo, List.filter_append, List.filter_cons, List.filter_nil, decide_eq_true_eq]

theorem paidTo_one (x : taxes.Payment) (year : U128) (p : Usize) (inj : who x.person = who p → x.person = p) :
    ((paymentAs who x).person = who p ∧ (paymentAs who x).date.taxYear = ⟨year.val⟩) ↔
      (x.person = p ∧ x.date.year = year) := by
  simp only [paymentAs, Date.taxYear, date_year, TaxYear.mk.injEq]
  constructor
  · rintro ⟨same, inYear⟩
    exact ⟨inj same, UScalar.eq_equiv _ _ |>.mpr inYear⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- **The places of the payments to and from `p` dated in `year`** are
`Returns.paidTo`'s, people read by any `who` that tells `p` from the others. -/
@[step]
theorem paid_to_spec [DecidableEq P] (year : U128) (p : Usize) (inj : ∀ x ∈ paid.val, who x.person = who p → x.person = p) :
    taxes.returns.paid_to year paid p ⦃ r => (∀ i ∈ r.val, i.val < paid.length) ∧ r.length ≤ paid.length ∧
      placesAs who paid r = Returns.paidTo ⟨year.val⟩ (paid.val.map (paymentAs who)) (who p) ⦄ := by
  unfold taxes.returns.paid_to taxes.returns.paid_to_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => paid.length - i.val)
    (inv := fun (out, i) => i.val ≤ paid.length ∧ (∀ j ∈ out.val, j.val < paid.length) ∧ out.length ≤ i.val ∧
      placesOf who paid out.val = Returns.paidTo ⟨year.val⟩ ((paid.val.take i.val).map (paymentAs who)) (who p))
  · rintro ⟨out, i⟩ ⟨le, inRange, len, out_eq⟩
    simp only
    unfold taxes.returns.paid_to_loop.body
    dsimp only
    split
    · have lt : i.val < paid.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨x, x_eq⟩
      have lt' : i.val < paid.val.length := by simpa using lt
      have take : (paid.val.take (i.val + 1)).map (paymentAs who) =
          (paid.val.take i.val).map (paymentAs who) ++ [paymentAs who x] := by
        rw [List.take_succ_eq_append_getElem lt', x_eq, List.map_append, List.map_singleton]
      have mem : x ∈ paid.val := by rw [x_eq]; exact List.getElem_mem _
      have one := paidTo_one who x year p (inj x mem)
      have space : out.val.length < Usize.max := by
        have := paid.property; simp only [alloc.vec.Vec.length] at len lt; omega
      have keep : ¬ (x.person = p ∧ x.date.year = year) →
          Returns.paidTo ⟨year.val⟩ ((paid.val.take (i.val + 1)).map (paymentAs who)) (who p) =
            Returns.paidTo ⟨year.val⟩ ((paid.val.take i.val).map (paymentAs who)) (who p) := by
        intro no
        rw [take, paidTo_append, ite_eq_right (fun yes => no (one.mp yes)), List.append_nil]
      split
      · rename_i same
        split
        · rename_i inYear
          step with alloc.vec.Vec.push_spec _ _ space as ⟨out1, out1_eq⟩
          step as ⟨i1, i1_eq⟩
          refine ⟨by omega, ?_, ?_, ?_, by omega⟩
          · intro j jmem
            rw [out1_eq, List.mem_append, List.mem_singleton] at jmem
            rcases jmem with jmem | rfl
            · exact inRange j jmem
            · exact lt
          · simp only [alloc.vec.Vec.length, out1_eq, List.length_append, List.length_singleton] at len ⊢
            omega
          · rw [out1_eq, placesOf_append, out_eq, i1_eq, take, paidTo_append, ite_eq_left (one.mpr ⟨same, inYear⟩),
              placesOf_cons _ _ _ lt]
            simp [x_eq]
        · step as ⟨i1, i1_eq⟩
          refine ⟨by omega, inRange, by omega, ?_, by omega⟩
          rw [out_eq, i1_eq, keep (fun ⟨_, yes⟩ => by contradiction)]
      · step as ⟨i1, i1_eq⟩
        refine ⟨by omega, inRange, by omega, ?_, by omega⟩
        rw [out_eq, i1_eq, keep (fun ⟨yes, _⟩ => by contradiction)]
    · have all : i.val = paid.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨inRange, by omega, ?_⟩
      rw [placesAs, out_eq, all, List.take_of_length_le (by simp)]
  · simp [placesOf, Returns.paidTo]

theorem items_append (g : Given P ℕ) (sh : Wrapper → Bool) (l m : List (Payment P ℕ Item)) :
    Returns.items g sh (l ++ m) = Returns.items g sh l ++ Returns.items g sh m := by
  simp [Returns.items, List.filterMap_append]

/-- **What a country that shelters `s` reads of the payments at `xs`** is
`Returns.items`'s, each with the treaty's description. -/
@[step]
theorem items_spec (g : Given P ℕ) (w : alloc.vec.Vec taxes.Wrapper) (gw : g.wrapper = wrappers w)
    (s : taxes.Shelters) (xs : alloc.vec.Vec Usize) (inRange : ∀ i ∈ xs.val, i.val < paid.length) :
    taxes.returns.items w s paid xs ⦃ r => (∀ e ∈ r.val, e.1.val < paid.length) ∧ r.length ≤ xs.length ∧
      itemsAs who paid r = Returns.items g (shelters s) (placesAs who paid xs) ⦄ := by
  unfold taxes.returns.items taxes.returns.items_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => xs.length - i.val)
    (inv := fun (out, i) => i.val ≤ xs.length ∧ (∀ e ∈ out.val, e.1.val < paid.length) ∧ out.length ≤ i.val ∧
      itemsOf who paid out.val = Returns.items g (shelters s) (placesOf who paid (xs.val.take i.val)))
  · rintro ⟨out, i⟩ ⟨le, outRange, len, out_eq⟩
    simp only
    unfold taxes.returns.items_loop.body
    dsimp only
    split
    · have lt : i.val < xs.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨j, j_eq⟩
      have jlt : j.val < paid.length := inRange j (by rw [j_eq]; exact List.getElem_mem _)
      step with alloc.vec.Vec.index_usize_spec _ _ jlt as ⟨x, x_eq⟩
      subst x_eq
      step with read_spec who w s _ as ⟨o, o_eq⟩
      have take : placesOf who paid (xs.val.take (i.val + 1)) =
          placesOf who paid (xs.val.take i.val) ++ [paymentAs who paid.val[j.val]] := by
        rw [List.take_succ_eq_append_getElem (by simpa using lt), placesOf_append, ← j_eq,
          placesOf_cons _ _ _ jlt]
        rfl
      have space : out.val.length < Usize.max := by
        have := xs.property; simp only [alloc.vec.Vec.length] at len lt; omega
      cases o with
      | none =>
        simp only
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, outRange, by omega, ?_, by omega⟩
        rw [out_eq, i1_eq, take, items_append]
        simp [Returns.items, gw, ← o_eq]
      | some t =>
        simp only
        step with alloc.vec.Vec.push_spec _ _ space as ⟨out1, out1_eq⟩
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, ?_, ?_, ?_, by omega⟩
        · intro e emem
          rw [out1_eq, List.mem_append, List.mem_singleton] at emem
          rcases emem with emem | rfl
          · exact outRange e emem
          · exact jlt
        · simp only [alloc.vec.Vec.length, out1_eq, List.length_append, List.length_singleton] at len ⊢
          omega
        · rw [out1_eq, itemsOf_append, out_eq, i1_eq, take, items_append, itemsOf_cons _ _ _ jlt]
          simp [Returns.items, gw, ← o_eq]
    · have all : i.val = xs.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨outRange, by omega, ?_⟩
      rw [itemsAs, out_eq, all, List.take_of_length_le (by simp)]
      rfl
  · simp [itemsOf, placesOf, Returns.items]

theorem placesOf_total_drop (l : List Usize) (i : ℕ) (f : Payment P ℕ Item → ℕ) :
    total (placesOf who paid (l.drop i)) f ≤ total (placesOf who paid l) f := by
  conv => rhs; rw [← List.take_append_drop i l, placesOf_append]
  simp [total]

theorem contributedTo_cons (wr : ℕ → Wrapper) (x : Payment P ℕ Item) (l : List (Payment P ℕ Item)) (w : Wrapper) :
    Returns.contributedTo wr (x :: l) w = Returns.contributedTo wr [x] w + Returns.contributedTo wr l w := by
  simp [Returns.contributedTo, total]

theorem contributedTo_le (wr : ℕ → Wrapper) (l : List (Payment P ℕ Item)) (w : Wrapper) :
    Returns.contributedTo wr l w ≤ total l (·.amount) := by
  refine total_le _ _ _ fun x _ => ?_
  split
  · split <;> simp
  · simp

theorem total_cons {α : Type} (x : α) (l : List α) (f : α → ℕ) : total (x :: l) f = f x + total l f := by
  simp [total]

/-- The end of a sum from the `i`th on, bounding this one's part by its
value. -/
theorem tail_val_spec (here : U128) (F : Usize → Result U128) (i : Usize) (h S : ℕ) (hv : here.val = h)
    (room : i.val < Usize.max) (rec : ∀ i1 : Usize, i1.val = i.val + 1 → F i1 ⦃ r => r.val = S ⦄)
    (fits : here.val + S ≤ U128.max) :
    (do let i1 ← i + 1#usize; let rest ← F i1; here + rest) ⦃ r => r.val = h + S ⦄ := by
  step as ⟨i1, i1_eq⟩
  step with rec i1 i1_eq as ⟨rest, rest_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, hv, rest_eq]

/-- The end of a sum from the `i`th on: this one's part, and the rest's. -/
theorem tail_spec (here : U128) (F : Usize → Result U128) (i : Usize) (h S : ℕ) (hv : here.val = h)
    (room : i.val < Usize.max) (rec : ∀ i1 : Usize, i1.val = i.val + 1 → F i1 ⦃ r => r.val = S ⦄)
    (fits : h + S ≤ U128.max) :
    (do let i1 ← i + 1#usize; let rest ← F i1; here + rest) ⦃ r => r.val = h + S ⦄ := by
  step as ⟨i1, i1_eq⟩
  step with rec i1 i1_eq as ⟨rest, rest_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, hv, rest_eq]

/-- **What the payments at `xs` from the `i`th on contributed to accounts of
wrapper `w`**, `Returns.contributedTo`'s. -/
@[step]
theorem contributed_to_spec (w : alloc.vec.Vec taxes.Wrapper) (xs : alloc.vec.Vec Usize) (wr : taxes.Wrapper)
    (inRange : ∀ i ∈ xs.val, i.val < paid.length) (fits : total (placesAs who paid xs) (·.amount) ≤ big) :
    ∀ i : Usize, taxes.returns.contributed_to w paid xs wr i ⦃ r =>
      r.val = Returns.contributedTo (wrappers w) (placesOf who paid (xs.val.drop i.val)) (wrapper wr) ⦄ := by
  intro i
  induction h : xs.length - i.val generalizing i with
  | zero =>
    rw [taxes.returns.contributed_to]
    have : ¬ i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : xs.val.drop i.val = [] := by simp; scalar_tac
    simp [this, Returns.contributedTo, total]
  | succ n ih =>
    rw [taxes.returns.contributed_to]
    have lt : i.val < xs.length := by omega
    have : i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨j, j_eq⟩
    have jlt : j.val < paid.length := inRange j (by rw [j_eq]; exact List.getElem_mem _)
    step with alloc.vec.Vec.index_usize_spec _ _ jlt as ⟨x, x_eq⟩
    have drop : placesOf who paid (xs.val.drop i.val) =
        paymentAs who x :: placesOf who paid (xs.val.drop (i.val + 1)) := by
      rw [placesOf_drop who paid (by simpa using lt) (by rw [← j_eq]; exact jlt)]
      simp [x_eq, j_eq]
    have bound := le_trans (placesOf_total_drop who paid xs.val i.val _) fits
    rw [drop, total_cons, readers_big] at bound
    have rest_le := contributedTo_le (wrappers w) (placesOf who paid (xs.val.drop (i.val + 1))) (wrapper wr)
    have here_le : Returns.contributedTo (wrappers w) [paymentAs who x] (wrapper wr) ≤ (paymentAs who x).amount := by
      have := contributedTo_le (wrappers w) [paymentAs who x] (wrapper wr)
      rwa [total, List.map_singleton, List.sum_singleton] at this
    rw [drop, contributedTo_cons]
    apply WP.spec_bind (Pₘ := fun here => here.val = Returns.contributedTo (wrappers w) [paymentAs who x] (wrapper wr))
    · rcases x with ⟨xp, xd, xa, xm, _ | _ | _ | _ | _⟩
      · simp [Returns.contributedTo, total, paymentAs, flow]
      · simp [Returns.contributedTo, total, paymentAs, flow]
      · simp [Returns.contributedTo, total, paymentAs, flow]
      · simp only
        step as ⟨v, v_eq⟩
        step as ⟨b, b_eq⟩
        split <;> simp_all [Returns.contributedTo, total, paymentAs, flow]
      · simp [Returns.contributedTo, total, paymentAs, flow]
    · intro here here_eq
      refine tail_spec here _ i _ _ here_eq (by have := xs.property; simp only [alloc.vec.Vec.length] at lt; omega)
        (fun i1 i1_eq => ?_) (by scalar_tac)
      have := ih i1 (by rw [i1_eq]; omega)
      rwa [i1_eq] at this

theorem givenOf_cons (x : Payment P ℕ Item) (l : List (Payment P ℕ Item)) (c : Bool) :
    Returns.givenOf (x :: l) c = Returns.givenOf [x] c + Returns.givenOf l c := by
  simp [Returns.givenOf, total]

theorem givenOf_le (l : List (Payment P ℕ Item)) (c : Bool) : Returns.givenOf l c ≤ total l (·.amount) := by
  refine total_le _ _ _ fun x _ => ?_
  split
  · split <;> simp
  · simp

/-- **What the payments at `xs` from the `i`th on gave**, in cash only or all
of it, `Returns.givenOf`'s. -/
@[step]
theorem given_of_spec (xs : alloc.vec.Vec Usize) (cashOnly : Bool)
    (inRange : ∀ i ∈ xs.val, i.val < paid.length) (fits : total (placesAs who paid xs) (·.amount) ≤ big) :
    ∀ i : Usize, taxes.returns.given_of paid xs cashOnly i ⦃ r =>
      r.val = Returns.givenOf (placesOf who paid (xs.val.drop i.val)) cashOnly ⦄ := by
  intro i
  induction h : xs.length - i.val generalizing i with
  | zero =>
    rw [taxes.returns.given_of]
    have : ¬ i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : xs.val.drop i.val = [] := by simp; scalar_tac
    simp [this, Returns.givenOf, total]
  | succ n ih =>
    rw [taxes.returns.given_of]
    have lt : i.val < xs.length := by omega
    have : i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨j, j_eq⟩
    have jlt : j.val < paid.length := inRange j (by rw [j_eq]; exact List.getElem_mem _)
    step with alloc.vec.Vec.index_usize_spec _ _ jlt as ⟨x, x_eq⟩
    have drop : placesOf who paid (xs.val.drop i.val) =
        paymentAs who x :: placesOf who paid (xs.val.drop (i.val + 1)) := by
      rw [placesOf_drop who paid (by simpa using lt) (by rw [← j_eq]; exact jlt)]
      simp [x_eq, j_eq]
    have bound := le_trans (placesOf_total_drop who paid xs.val i.val _) fits
    rw [drop, total_cons, readers_big] at bound
    have rest_le := givenOf_le (placesOf who paid (xs.val.drop (i.val + 1))) cashOnly
    have here_le : Returns.givenOf [paymentAs who x] cashOnly ≤ (paymentAs who x).amount := by
      have := givenOf_le [paymentAs who x] cashOnly
      rwa [total, List.map_singleton, List.sum_singleton] at this
    rw [drop, givenOf_cons]
    apply WP.spec_bind (Pₘ := fun here => here.val = Returns.givenOf [paymentAs who x] cashOnly)
    · rcases x with ⟨xp, xd, xa, xm, _ | _ | _ | _ | (_ | _)⟩
      · simp [Returns.givenOf, total, paymentAs, flow]
      · simp [Returns.givenOf, total, paymentAs, flow]
      · simp [Returns.givenOf, total, paymentAs, flow]
      · simp [Returns.givenOf, total, paymentAs, flow]
      · simp [Returns.givenOf, total, paymentAs, flow, gift]
      · cases cashOnly <;> simp [Returns.givenOf, total, paymentAs, flow, gift]
    · intro here here_eq
      refine tail_spec here _ i _ _ here_eq (by have := xs.property; simp only [alloc.vec.Vec.length] at lt; omega)
        (fun i1 i1_eq => ?_) (by scalar_tac)
      have := ih i1 (by rw [i1_eq]; omega)
      rwa [i1_eq] at this

/-- Canada's gain or loss on the securities a payment gives, whole. -/
def giftGain (x : Payment P ℕ Item) : ℕ :=
  match x.flow with
  | .given (.securities g) => g.natAbs
  | _ => 0

theorem donated_cons (x : Payment P ℕ Item) (l : List (Payment P ℕ Item)) (loss : Bool) :
    Returns.donated (x :: l) loss = Returns.donated [x] loss + Returns.donated l loss := by
  simp [Returns.donated, total]

theorem donated_le (l : List (Payment P ℕ Item)) (loss : Bool) : Returns.donated l loss ≤ total l giftGain := by
  refine total_le _ _ _ fun x _ => ?_
  obtain ⟨_, _, _, _, f⟩ := x
  rcases f with _ | _ | _ | _ | (_ | g) <;> simp [giftGain]
  split <;> omega

/-- **Canada's gains, or losses, on the securities the payments at `xs` from
the `i`th on gave**, `Returns.donated`'s. -/
@[step]
theorem donated_spec (xs : alloc.vec.Vec Usize) (loss : Bool)
    (inRange : ∀ i ∈ xs.val, i.val < paid.length) (fits : total (placesAs who paid xs) giftGain ≤ big) :
    ∀ i : Usize, taxes.returns.donated paid xs loss i ⦃ r =>
      r.val = Returns.donated (placesOf who paid (xs.val.drop i.val)) loss ⦄ := by
  intro i
  induction h : xs.length - i.val generalizing i with
  | zero =>
    rw [taxes.returns.donated]
    have : ¬ i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : xs.val.drop i.val = [] := by simp; scalar_tac
    simp [this, Returns.donated, total]
  | succ n ih =>
    rw [taxes.returns.donated]
    have lt : i.val < xs.length := by omega
    have : i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨j, j_eq⟩
    have jlt : j.val < paid.length := inRange j (by rw [j_eq]; exact List.getElem_mem _)
    step with alloc.vec.Vec.index_usize_spec _ _ jlt as ⟨x, x_eq⟩
    have drop : placesOf who paid (xs.val.drop i.val) =
        paymentAs who x :: placesOf who paid (xs.val.drop (i.val + 1)) := by
      rw [placesOf_drop who paid (by simpa using lt) (by rw [← j_eq]; exact jlt)]
      simp [x_eq, j_eq]
    have bound := le_trans (placesOf_total_drop who paid xs.val i.val _) fits
    rw [drop, total_cons, readers_big] at bound
    have rest_le := donated_le (placesOf who paid (xs.val.drop (i.val + 1))) loss
    have here_le : Returns.donated [paymentAs who x] loss ≤ giftGain (paymentAs who x) := by
      have := donated_le [paymentAs who x] loss
      rwa [total, List.map_singleton, List.sum_singleton] at this
    rw [drop, donated_cons]
    apply WP.spec_bind (Pₘ := fun here => here.val = Returns.donated [paymentAs who x] loss)
    · rcases x with ⟨xp, xd, xa, xm, _ | _ | _ | _ | (_ | g)⟩
      · simp [Returns.donated, total, paymentAs, flow]
      · simp [Returns.donated, total, paymentAs, flow]
      · simp [Returns.donated, total, paymentAs, flow]
      · simp [Returns.donated, total, paymentAs, flow]
      · simp [Returns.donated, total, paymentAs, flow, gift]
      · have hg : g.val.natAbs ≤ 2 ^ 56 := by
          simp only [giftGain, paymentAs, flow, gift] at bound; omega
        have gmin : I128.min < g.val := by
          have : -(2 ^ 56 : ℤ) ≤ g.val := by omega
          scalar_tac
        cases loss
        · simp only [Bool.false_eq_true, ↓reduceIte]
          step with to_nat_spec g as ⟨v, v_eq⟩
          simp [v_eq, Returns.donated, total, paymentAs, flow, gift]
        · simp only [↓reduceIte]
          step with loss_spec g gmin as ⟨v, v_eq⟩
          simp [v_eq, Returns.donated, total, paymentAs, flow, gift]
    · intro here here_eq
      refine tail_spec here _ i _ _ here_eq (by have := xs.property; simp only [alloc.vec.Vec.length] at lt; omega)
        (fun i1 i1_eq => ?_) (by scalar_tac)
      have := ih i1 (by rw [i1_eq]; omega)
      rwa [i1_eq] at this

end Places

/-! ## Finding a person in a list -/

@[step]
theorem contains_spec (v : alloc.vec.Vec Usize) (x : Usize) :
    taxes.returns.contains v x ⦃ r => r = decide (x ∈ v.val) ⦄ := by
  unfold taxes.returns.contains taxes.returns.contains_loop
  apply loop.spec_decr_nat (measure := fun i => v.length - i.val)
    (inv := fun i => i.val ≤ v.length ∧ x ∉ v.val.take i.val)
  · rintro i ⟨le, absent⟩
    unfold taxes.returns.contains_loop.body
    dsimp only
    split
    · have lt : i.val < v.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨y, y_eq⟩
      split
      · rename_i same
        simp only [WP.spec_ok]
        have : x ∈ v.val := by rw [← same, y_eq]; exact List.getElem_mem _
        simp [this]
      · rename_i differ
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [i1_eq, List.take_succ_eq_append_getElem (by simpa using lt)]
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨absent, fun h => differ (by rw [y_eq, h])⟩
    · have all : i.val = v.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [all, List.take_of_length_le (by simp)] at absent
      simp [absent]
  · simp

theorem idxOf_of_take {l : List Usize} {x : Usize} {i : ℕ} (lt : i < l.length) (here : l[i] = x)
    (absent : x ∉ l.take i) : l.idxOf x = i := by
  induction l generalizing i with
  | nil => simp at lt
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at here
      subst here
      simp
    | succ i =>
      simp only [List.take_succ_cons, List.mem_cons, not_or] at absent
      simp only [List.getElem_cons_succ] at here
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at lt
      rw [List.idxOf_cons, ih lt here absent.2, beq_false_of_ne (Ne.symm absent.1)]
      rfl

/-- **The place of `x` in `v`**, `List.idxOf`. -/
@[step]
theorem idx_of_spec (v : alloc.vec.Vec Usize) (x : Usize) :
    taxes.returns.idx_of v x ⦃ r => r.val = v.val.idxOf x ⦄ := by
  unfold taxes.returns.idx_of taxes.returns.idx_of_loop
  apply loop.spec_decr_nat (measure := fun i => v.length - i.val)
    (inv := fun i => i.val ≤ v.length ∧ x ∉ v.val.take i.val)
  · rintro i ⟨le, absent⟩
    unfold taxes.returns.idx_of_loop.body
    dsimp only
    split
    · have lt : i.val < v.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨y, y_eq⟩
      split
      · rename_i same
        simp only [WP.spec_ok]
        exact (idxOf_of_take (by simpa using lt) (by rw [← y_eq, same]) absent).symm
      · rename_i differ
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [i1_eq, List.take_succ_eq_append_getElem (by simpa using lt)]
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨absent, fun h => differ (by rw [y_eq, h])⟩
    · have all : i.val = v.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [all, List.take_of_length_le (by simp)] at absent
      rw [List.idxOf_eq_length absent]
      simp
  · simp

/-- **The place of the first group with `p` in it.** -/
@[step]
theorem group_of_spec (groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing)) (p : Usize) :
    taxes.returns.group_of groups p ⦃ r =>
      r.map (·.val) = groups.val.findIdx? (fun grp => decide (p ∈ grp.1.val)) ∧
        ∀ i, r = some i → i.val < groups.length ⦄ := by
  unfold taxes.returns.group_of taxes.returns.group_of_loop
  apply loop.spec_decr_nat (measure := fun i => groups.length - i.val)
    (inv := fun i => i.val ≤ groups.length ∧
      ∀ j (lt : j < groups.val.length), j < i.val → p ∉ (groups.val[j]'lt).1.val)
  · rintro i ⟨le, absent⟩
    unfold taxes.returns.group_of_loop.body
    dsimp only
    split
    · have lt : i.val < groups.length := by scalar_tac
      have lt' : i.val < groups.val.length := by simpa using lt
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨grp, f, grp_eq⟩
      step as ⟨b, b_eq⟩
      have at_i : (groups.val[i.val]'lt').1 = grp := by rw [← grp_eq]
      split
      · rename_i yes
        simp only [WP.spec_ok, Option.map_some]
        refine ⟨?_, fun k k_eq => by cases k_eq; exact lt⟩
        rw [eq_comm, List.findIdx?_eq_some_iff_getElem]
        refine ⟨lt', by rw [at_i]; simp_all, fun j ji => by simpa using absent j (by omega) ji⟩
      · rename_i no
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, fun j jlt ji => ?_, by omega⟩
        rcases Nat.lt_or_eq_of_le (show j ≤ i.val by omega) with ji | rfl
        · exact absent j jlt ji
        · rw [at_i]; simp_all
    · have all : i.val = groups.length := by scalar_tac
      simp only [WP.spec_ok, Option.map_none]
      refine ⟨?_, fun k k_eq => by cases k_eq⟩
      rw [eq_comm, List.findIdx?_eq_none_iff]
      intro grp mem
      obtain ⟨j, jlt, rfl⟩ := List.mem_iff_getElem.mp mem
      simpa using absent j jlt (by simp only [alloc.vec.Vec.length] at all; omega)
  · refine ⟨by simp, fun j _ ji => by simp at ji⟩

/-- A group found by its place is the group found. -/
theorem findIdx?_find? {α β : Type} (l : List α) (pa : α → Bool) (f : α → β) (pb : β → Bool)
    (same : ∀ a ∈ l, pb (f a) = pa a) :
    ((l.findIdx? pa).bind fun i => l[i]?).map f = (l.map f).find? pb := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have := same a List.mem_cons_self
    have ih := ih fun b mem => same b (List.mem_cons_of_mem _ mem)
    by_cases h : pa a
    · simp [List.findIdx?_cons, h, this]
    · simp only [List.findIdx?_cons, h, List.map_cons, List.find?_cons, this]
      rw [← ih]
      cases l' : rest.findIdx? pa <;> simp

/-! ## The gains a country taxes -/

/-- What a country that shelters `sh` taxes in `year` of a record of gains
(`TaxTreatment.taxed`'s body). -/
def taxedIn (year : ℕ) (sh : Wrapper → Bool) (wr : ℕ → Wrapper) (rs : List (Realized ℕ)) : ℤ :=
  (rs.map fun r => if r.date.taxYear = ⟨year⟩ ∧ sh (wr r.account) = false then r.gain else 0).sum

theorem taxed_eq_taxedIn {year : TaxYear} {P S R : Type} (t : TaxTreatment year P Wrapper S R) (wr : ℕ → Wrapper)
    (rs : List (Realized ℕ)) : t.taxed wr rs = taxedIn year.year t.shelters wr rs := rfl

theorem taxedIn_cons (year : ℕ) (sh : Wrapper → Bool) (wr : ℕ → Wrapper) (r : Realized ℕ) (rs : List (Realized ℕ)) :
    taxedIn year sh wr (r :: rs) =
      (if r.date.taxYear = ⟨year⟩ ∧ sh (wr r.account) = false then r.gain else 0) + taxedIn year sh wr rs := by
  simp [taxedIn]

theorem taxedIn_natAbs_le (year : ℕ) (sh : Wrapper → Bool) (wr : ℕ → Wrapper) (rs : List (Realized ℕ)) :
    (taxedIn year sh wr rs).natAbs ≤ (rs.map fun r => r.gain.natAbs).sum := by
  induction rs with
  | nil => simp [taxedIn]
  | cons r rest ih =>
    simp only [taxedIn, List.map_cons, List.sum_cons] at ih ⊢
    refine le_trans (Int.natAbs_add_le _ _) ?_
    split <;> simp <;> omega

/-- **What a country taxes of a record of gains, from the `i`th on**: those
realized in `year`, in the accounts it does not shelter. -/
@[step]
theorem taxed_spec (year : U128) (s : taxes.Shelters) (w : alloc.vec.Vec taxes.Wrapper)
    (rs : alloc.vec.Vec taxes.Realized) (small : (rs.val.map fun r => r.gain.val.natAbs).sum ≤ big) :
    ∀ i : Usize, taxes.returns.taxed year s w rs i ⦃ r =>
      r.val = taxedIn year.val (shelters s) (wrappers w) ((rs.val.drop i.val).map realized) ⦄ := by
  intro i
  induction h : rs.length - i.val generalizing i with
  | zero =>
    rw [taxes.returns.taxed]
    have : ¬ i < alloc.vec.Vec.len rs := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : rs.val.drop i.val = [] := by simp; scalar_tac
    simp [this, taxedIn]
  | succ n ih =>
    rw [taxes.returns.taxed]
    have lt : i.val < rs.length := by omega
    have : i < alloc.vec.Vec.len rs := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨r, r_eq⟩
    have drop : rs.val.drop i.val = r :: rs.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using lt), r_eq]
    have bound : ((rs.val.drop i.val).map fun r => r.gain.val.natAbs).sum ≤ big := by
      have := List.sum_take_add_sum_drop (rs.val.map fun r => r.gain.val.natAbs) i.val
      rw [← List.map_drop] at this
      omega
    rw [drop, readers_big] at bound
    simp only [List.map_cons, List.sum_cons] at bound
    have rest_le := taxedIn_natAbs_le year.val (shelters s) (wrappers w) ((rs.val.drop (i.val + 1)).map realized)
    simp only [List.map_map] at rest_le
    have gains : ((rs.val.drop (i.val + 1)).map ((fun r : Realized ℕ => r.gain.natAbs) ∘ realized)) =
        (rs.val.drop (i.val + 1)).map fun r => r.gain.val.natAbs := rfl
    rw [gains] at rest_le
    rw [drop, List.map_cons, taxedIn_cons]
    split
    · rename_i inYear
      have taxYear : (realized r).date.taxYear = ⟨year.val⟩ := by
        simp only [realized, Date.taxYear, date_year, inYear]
      step as ⟨v, v_eq⟩
      step as ⟨b, b_eq⟩
      split
      · rename_i sheltered
        have no : ¬ ((realized r).date.taxYear = ⟨year.val⟩ ∧
            shelters s (wrappers w (realized r).account) = false) := by
          simp only [realized]
          rw [← v_eq, ← b_eq, sheltered]
          simp
        step as ⟨i1, i1_eq⟩
        step with ih i1 (by rw [i1_eq]; omega) as ⟨rest, rest_eq⟩
        rw [i1_eq] at rest_eq
        have : rest.val.natAbs ≤ 2 ^ 56 := by rw [rest_eq]; omega
        have : -(2 ^ 56 : ℤ) ≤ rest.val ∧ rest.val ≤ 2 ^ 56 := by omega
        step as ⟨t, t_eq⟩
        rw [t_eq, rest_eq, ite_eq_right no]
      · rename_i open_
        have yes : (realized r).date.taxYear = ⟨year.val⟩ ∧
            shelters s (wrappers w (realized r).account) = false := by
          refine ⟨taxYear, ?_⟩
          simp only [realized]
          rw [← v_eq, ← b_eq]
          simpa using open_
        step as ⟨i1, i1_eq⟩
        step with ih i1 (by rw [i1_eq]; omega) as ⟨rest, rest_eq⟩
        rw [i1_eq] at rest_eq
        have : rest.val.natAbs + r.gain.val.natAbs ≤ 2 ^ 56 := by rw [rest_eq]; omega
        have : -(2 ^ 56 : ℤ) ≤ rest.val + r.gain.val ∧ rest.val + r.gain.val ≤ 2 ^ 56 := by omega
        step as ⟨t, t_eq⟩
        rw [t_eq, rest_eq, ite_eq_left yes]
        rfl
    · rename_i other
      have no : ¬ ((realized r).date.taxYear = ⟨year.val⟩ ∧
          shelters s (wrappers w (realized r).account) = false) := by
        simp only [realized, Date.taxYear, date_year, TaxYear.mk.injEq]
        exact fun ⟨same, _⟩ => other (UScalar.eq_equiv _ _ |>.mpr same)
      step as ⟨i1, i1_eq⟩
      step with ih i1 (by rw [i1_eq]; omega) as ⟨rest, rest_eq⟩
      rw [i1_eq] at rest_eq
      have : rest.val.natAbs ≤ 2 ^ 56 := by rw [rest_eq]; omega
      have : -(2 ^ 56 : ℤ) ≤ rest.val ∧ rest.val ≤ 2 ^ 56 := by omega
      step as ⟨t, t_eq⟩
      rw [t_eq, rest_eq, ite_eq_right no]

/-! ## Who files -/

/-- The views of each person, the US's or Canada's. -/
@[step]
theorem views_spec (people : alloc.vec.Vec taxes.returns.Person) (us : Bool) :
    taxes.returns.views people us ⦃ r => r.val = people.val.map fun q => if us then q.us_view else q.canada_view ⦄ := by
  unfold taxes.returns.views taxes.returns.views_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => people.length - i.val)
    (inv := fun (out, i) => i.val ≤ people.length ∧
      out.val = (people.val.map fun q => if us then q.us_view else q.canada_view).take i.val)
  · rintro ⟨out, i⟩ ⟨le, out_eq⟩
    simp only
    unfold taxes.returns.views_loop.body
    dsimp only
    split
    · have lt : i.val < people.length := by scalar_tac
      have space : out.val.length < Usize.max := by
        have := people.property; rw [out_eq]; simp only [alloc.vec.Vec.length] at lt; simp; omega
      split
      all_goals
        step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨q, q_eq⟩
        step with alloc.vec.Vec.push_spec _ _ space as ⟨out1, out1_eq⟩
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [out1_eq, out_eq, i1_eq, List.take_succ_eq_append_getElem (by simpa using lt)]
        simp_all
    · have all : i.val = people.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [out_eq, all, List.take_of_length_le (by simp)]
  · simp

theorem also_files_spec (p : taxes.returns.Person) (married us : Bool) :
    taxes.returns.also_files p married us ⦃ r => r = (p.facts.member && married ||
      us && (p.us_currency_gain.val != 0 || p.us_currency_loss.val != 0 ||
                p.us_short_gain.val != 0 || p.us_short_loss.val != 0)) ⦄ := by
  cases h : p.facts.member <;> cases married <;> cases us <;>
    simp [taxes.returns.also_files, h] <;> split_ifs <;> simp_all
  all_goals rw [Bool.eq_iff_iff]; simp

/-- Whether the Rust files for the person at place `p`: a country taxes them,
and they had a payment or a gain, or are a married member. -/
def filesAt (people : alloc.vec.Vec taxes.returns.Person) (views : alloc.vec.Vec taxes.Legal)
    (paid : alloc.vec.Vec (alloc.vec.Vec Usize)) (gain : alloc.vec.Vec I128) (us : Bool) (p : ℕ) : Bool :=
  match people.val[p]?, views.val[p]?, paid.val[p]?, gain.val[p]? with
  | some q, some v, some x, some gn =>
    v.taxes && (decide (0 < x.length) || decide (gn.val ≠ 0) || (q.facts.member && v.spouse.isSome ||
      us && (q.us_currency_gain.val != 0 || q.us_currency_loss.val != 0 ||
                q.us_short_gain.val != 0 || q.us_short_loss.val != 0)))
  | _, _, _, _ => false

/-- **Whom a country files for**, in the order of the people. -/
@[step]
theorem filers_spec (people : alloc.vec.Vec taxes.returns.Person) (views : alloc.vec.Vec taxes.Legal)
    (paid : alloc.vec.Vec (alloc.vec.Vec Usize)) (gain : alloc.vec.Vec I128) (us : Bool) (vlen : people.length ≤ views.length)
    (plen : people.length ≤ paid.length) (glen : people.length ≤ gain.length) :
    taxes.returns.filers people views paid gain us ⦃ r =>
      r.val.map (·.val) = (List.range people.length).filter (filesAt people views paid gain us) ⦄ := by
  unfold taxes.returns.filers taxes.returns.filers_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => people.length - i.val)
    (inv := fun (out, i) => i.val ≤ people.length ∧ out.length ≤ i.val ∧
      out.val.map (·.val) = (List.range i.val).filter (filesAt people views paid gain us))
  · rintro ⟨out, p⟩ ⟨le, len, out_eq⟩
    simp only
    unfold taxes.returns.filers_loop.body
    dsimp only
    split
    · have lt : p.val < people.length := by scalar_tac
      have lt1 : p.val < people.val.length := by simpa using lt
      have lt2 : p.val < views.val.length := by simp only [alloc.vec.Vec.length] at vlen; omega
      have lt3 : p.val < paid.val.length := by simp only [alloc.vec.Vec.length] at plen; omega
      have lt4 : p.val < gain.val.length := by simp only [alloc.vec.Vec.length] at glen; omega
      have fa : filesAt people views paid gain us p.val = ((views.val[p.val]).taxes &&
          (decide (0 < (paid.val[p.val]).length) || decide ((gain.val[p.val]).val ≠ 0) ||
            ((people.val[p.val]).facts.member && (views.val[p.val]).spouse.isSome ||
              us && ((people.val[p.val]).us_currency_gain.val != 0 ||
                (people.val[p.val]).us_currency_loss.val != 0 ||
                (people.val[p.val]).us_short_gain.val != 0 || (people.val[p.val]).us_short_loss.val != 0)))) := by
        simp [filesAt, List.getElem?_eq_getElem lt1, List.getElem?_eq_getElem lt2, List.getElem?_eq_getElem lt3,
          List.getElem?_eq_getElem lt4]
      have range : (List.range (p.val + 1)).filter (filesAt people views paid gain us) =
          (List.range p.val).filter (filesAt people views paid gain us) ++
            if filesAt people views paid gain us p.val then [p.val] else [] := by
        rw [List.range_succ, List.filter_append]
        split <;> simp_all
      have space : out.val.length < Usize.max := by
        have := people.property; simp only [alloc.vec.Vec.length] at len lt; omega
      step with alloc.vec.Vec.index_usize_spec _ _ (show p.val < views.length by simpa using lt2) as ⟨v, v_eq⟩
      subst v_eq
      have keep : filesAt people views paid gain us p.val = false → ∀ p1 : Usize, p1.val = p.val + 1 →
          p1.val ≤ people.length ∧ out.length ≤ p1.val ∧
            out.val.map (·.val) = (List.range p1.val).filter (filesAt people views paid gain us) := by
        intro no p1 p1_eq
        refine ⟨by omega, by omega, ?_⟩
        rw [p1_eq, range, no, out_eq]
        simp
      have push : filesAt people views paid gain us p.val = true → ∀ out1 : alloc.vec.Vec Usize,
          out1.val = out.val ++ [p] → ∀ p1 : Usize, p1.val = p.val + 1 →
          p1.val ≤ people.length ∧ out1.length ≤ p1.val ∧
            out1.val.map (·.val) = (List.range p1.val).filter (filesAt people views paid gain us) := by
        intro yes out1 out1_eq p1 p1_eq
        refine ⟨by omega, ?_, ?_⟩
        · simp only [alloc.vec.Vec.length, out1_eq, List.length_append, List.length_singleton] at len ⊢
          omega
        · rw [p1_eq, range, yes, out1_eq, List.map_append, out_eq]
          simp
      apply WP.spec_bind (Pₘ := fun m => m = (views.val[p.val]).spouse.isSome)
      · split <;> simp_all
      intro married married_eq
      subst married_eq
      apply WP.spec_bind (Pₘ := fun out1 =>
          if filesAt people views paid gain us p.val then out1.val = out.val ++ [p] else out1 = out)
      · rw [fa]
        cases ht : (views.val[p.val]).taxes
        · simp
        · simp only [↓reduceIte]
          step with alloc.vec.Vec.index_usize_spec _ _ (show p.val < paid.length by simpa using lt3) as ⟨x, x_eq⟩
          subst x_eq
          split
          · step with alloc.vec.Vec.push_spec _ _ space as ⟨o, o_eq⟩
            simp_all
          · step with alloc.vec.Vec.index_usize_spec _ _ (show p.val < gain.length by simpa using lt4) as ⟨y, y_eq⟩
            subst y_eq
            split
            · step with alloc.vec.Vec.push_spec _ _ space as ⟨o, o_eq⟩
              simp_all
            · step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨z, z_eq⟩
              subst z_eq
              step with also_files_spec _ _ _ as ⟨b, hb⟩
              subst hb
              split
              all_goals first
                | (step with alloc.vec.Vec.push_spec _ _ space as ⟨o, o_eq⟩; simp_all)
                | simp_all
      · intro out1 out1_eq
        step as ⟨p1, p1_eq⟩
        cases hf : filesAt people views paid gain us p.val
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at out1_eq
          subst out1_eq
          have := keep hf p1 p1_eq
          exact ⟨this.1, this.2.1, this.2.2, by omega⟩
        · simp only [hf, ↓reduceIte] at out1_eq
          have := push hf out1 out1_eq p1 p1_eq
          exact ⟨this.1, this.2.1, this.2.2, by omega⟩
    · have all : p.val = people.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [out_eq, all]
  · simp


/-! ## Where an item of a person's arises -/

/-- Every place of `xs` is in `paid`, and Canada's tax on any gain among its
items at most `big` (`items` reads no gain). -/
def placed (paid : alloc.vec.Vec taxes.Payment) (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) : Prop :=
  ∀ e ∈ xs.val, e.1.val < paid.length ∧ ∀ t, treatyItem e.2 = .gains t → t ≤ big

/-- The amounts and items at places in `paid`, whoever they were paid to. -/
def pairsOf (paid : alloc.vec.Vec taxes.Payment) (l : List (Usize × taxes.treaty.Item)) : List (ℕ × CanadaUS.Item) :=
  l.filterMap fun e => paid.val[e.1.val]?.map fun x => (x.amount.val, treatyItem e.2)

theorem total_filter {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) :
    total (l.filter p) f = total l fun e => if p e then f e else 0 := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    rw [List.filter_cons, total_cons]
    split <;> simp_all [total_cons]

theorem ite_le_self (c : Prop) [Decidable c] (a : ℕ) : (if c then a else 0) ≤ a := by split <;> simp

theorem amount_le {α : Type} (l : List (α × CanadaUS.Item)) (pick : α × CanadaUS.Item → Bool) (f : α → ℕ) :
    total l (fun e => if pick e then f e.1 else 0) ≤ total l (fun e => f e.1) :=
  total_le _ _ _ fun _ _ => ite_le_self _ _

section Items

variable {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment)

theorem pairsOf_eq (l : List (Usize × taxes.treaty.Item)) :
    (itemsOf who paid l).map (fun e => (e.1.amount, e.2)) = pairsOf paid l := by
  simp only [itemsOf, pairsOf, List.map_filterMap]
  congr 1
  funext e
  cases paid.val[e.1.val]? <;> simp [paymentAs]

theorem total_itemsOf (l : List (Usize × taxes.treaty.Item)) (f : ℕ × CanadaUS.Item → ℕ) :
    total (itemsOf who paid l) (fun e => f (e.1.amount, e.2)) = total (pairsOf paid l) f := by
  rw [← pairsOf_eq who, total, total, List.map_map]
  rfl

theorem pairsOf_append (l m : List (Usize × taxes.treaty.Item)) :
    pairsOf paid (l ++ m) = pairsOf paid l ++ pairsOf paid m := by
  simp [pairsOf]

theorem pairsOf_cons {e : Usize × taxes.treaty.Item} (l : List (Usize × taxes.treaty.Item)) (h : e.1.val < paid.length) :
    pairsOf paid (e :: l) = ((paid.val[e.1.val]'(by simpa using h)).amount.val, treatyItem e.2) :: pairsOf paid l := by
  simp [pairsOf, List.getElem?_eq_getElem (show e.1.val < paid.val.length by simpa using h)]

theorem pairsOf_total_drop (l : List (Usize × taxes.treaty.Item)) (i : ℕ) (f : ℕ × CanadaUS.Item → ℕ) :
    total (pairsOf paid (l.drop i)) f ≤ total (pairsOf paid l) f := by
  conv => rhs; rw [← List.take_append_drop i l, pairsOf_append]
  simp [total]

theorem itemsOf_total_drop (l : List (Usize × taxes.treaty.Item)) (i : ℕ) (f : Payment P ℕ Item × CanadaUS.Item → ℕ) :
    total (itemsOf who paid (l.drop i)) f ≤ total (itemsOf who paid l) f := by
  conv => rhs; rw [← List.take_append_drop i l, itemsOf_append]
  simp [total]

/-- **What the items from the `i`th on pay of items like `item`.** -/
@[step]
theorem gross_from_spec (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (item : taxes.treaty.Item)
    (ok : placed paid xs) (fits : total (pairsOf paid xs.val) (·.1) ≤ big) :
    ∀ i : Usize, taxes.returns.gross_from paid xs item i ⦃ r =>
      r.val = total (pairsOf paid (xs.val.drop i.val)) fun e => if e.2 = treatyItem item then e.1 else 0 ⦄ := by
  intro i
  induction h : xs.length - i.val generalizing i with
  | zero =>
    rw [taxes.returns.gross_from]
    have : ¬ i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : xs.val.drop i.val = [] := by simp; scalar_tac
    simp [this, pairsOf, total]
  | succ n ih =>
    rw [taxes.returns.gross_from]
    have lt : i.val < xs.length := by omega
    have : i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨j, t, e_eq⟩
    obtain ⟨jlt, -⟩ := ok (j, t) (by rw [e_eq]; exact List.getElem_mem _)
    have drop : pairsOf paid (xs.val.drop i.val) =
        ((paid.val[j.val]'(by simpa using jlt)).amount.val, treatyItem t) :: pairsOf paid (xs.val.drop (i.val + 1)) := by
      rw [List.drop_eq_getElem_cons (by simpa using lt), ← e_eq, pairsOf_cons _ _ jlt]
    have bound := le_trans (pairsOf_total_drop paid xs.val i.val _) fits
    rw [drop, total_cons, readers_big] at bound
    have rest_le := amount_le (pairsOf paid (xs.val.drop (i.val + 1))) (fun e => decide (e.2 = treatyItem item)) id
    rw [drop, total_cons]
    step as ⟨b, b_eq⟩
    apply WP.spec_bind (Pₘ := fun here => here.val =
      if treatyItem t = treatyItem item then (paid.val[j.val]'(by simpa using jlt)).amount.val else 0)
    · split
      · step with alloc.vec.Vec.index_usize_spec _ _ jlt as ⟨x, x_eq⟩
        simp_all
      · simp_all
    · intro here here_eq
      refine tail_spec here _ i _ _ here_eq (by have := xs.property; simp only [alloc.vec.Vec.length] at lt; omega)
        (fun i1 i1_eq => ?_) ?_
      · have := ih i1 (by rw [i1_eq]; omega)
        rwa [i1_eq] at this
      · have := ite_le_self (treatyItem t = treatyItem item) (paid.val[j.val]'(by simpa using jlt)).amount.val
        simp only [id, decide_eq_true_eq] at rest_le
        scalar_tac

/-- What a person was paid in the year of items like `item`, as
`Returns.source` reads it. -/
def grossOf (paid : alloc.vec.Vec taxes.Payment) (xs : alloc.vec.Vec (Usize × taxes.treaty.Item))
    (item : CanadaUS.Item) : ℕ :=
  total ((pairsOf paid xs.val).filter (·.2 = item)) (·.1)

theorem source_itemsAs (g : Given P ℕ) (p : P) (xs : alloc.vec.Vec (Usize × taxes.treaty.Item))
    (item : CanadaUS.Item) :
    Returns.source g p (itemsAs who paid xs) item = CanadaUS.source (g.abroad p) (grossOf paid xs item) item := by
  unfold Returns.source grossOf
  rw [total_filter, total_filter]
  congr 1
  exact total_itemsOf who paid xs.val (fun e => if decide (e.2 = item) then e.1 else 0)

end Items

/-- **Where an item of a person arises** (`Returns.source`), by what they
were paid of items like it. -/
@[step]
theorem returns_source_spec (abroad : Bool) (paid : alloc.vec.Vec taxes.Payment)
    (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (item : taxes.treaty.Item) (ok : placed paid xs)
    (fits : total (pairsOf paid xs.val) (·.1) ≤ big) (itemOk : ∀ t, treatyItem item = .gains t → t ≤ big) :
    taxes.returns.source abroad paid xs item ⦃ r =>
      source r = CanadaUS.source abroad (grossOf paid xs (treatyItem item)) (treatyItem item) ⦄ := by
  unfold taxes.returns.source
  step with gross_from_spec paid xs item ok fits 0#usize as ⟨g, g_eq⟩
  step with treaty_source_spec abroad g item itemOk as ⟨r, r_eq⟩
  rw [r_eq, g_eq, grossOf, total_filter]
  simp

theorem amount_cons {α : Type} (x : Payment α ℕ Item × CanadaUS.Item) (l : List (Payment α ℕ Item × CanadaUS.Item))
    (pick : Payment α ℕ Item × CanadaUS.Item → Bool) :
    Returns.amount (x :: l) pick = (if pick x then x.1.amount else 0) + Returns.amount l pick := by
  simp [Returns.amount, total]

theorem amount_le_total {α : Type} (l : List (Payment α ℕ Item × CanadaUS.Item))
    (pick : Payment α ℕ Item × CanadaUS.Item → Bool) : Returns.amount l pick ≤ total l (·.1.amount) :=
  total_le _ _ _ fun e _ => by split <;> simp

section Sums

variable {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment)

theorem itemsOf_drop_placed {xs : alloc.vec.Vec (Usize × taxes.treaty.Item)} (ok : placed paid xs) {i : ℕ}
    (lt : i < xs.length) {j : Usize} {t : taxes.treaty.Item} (e_eq : (j, t) = xs.val[i]'(by simpa using lt)) :
    ∃ jlt : j.val < paid.length,
      itemsOf who paid (xs.val.drop i) =
        (paymentAs who (paid.val[j.val]'(by simpa using jlt)), treatyItem t) :: itemsOf who paid (xs.val.drop (i + 1)) ∧
      pairsOf paid (xs.val.drop i) =
        ((paid.val[j.val]'(by simpa using jlt)).amount.val, treatyItem t) :: pairsOf paid (xs.val.drop (i + 1)) ∧
      ∀ t', treatyItem t = .gains t' → t' ≤ big := by
  obtain ⟨jlt, tok⟩ := ok (j, t) (by rw [e_eq]; exact List.getElem_mem _)
  refine ⟨jlt, ?_, ?_, tok⟩
  · rw [List.drop_eq_getElem_cons (by simpa using lt), ← e_eq, itemsOf_cons _ _ _ jlt]
  · rw [List.drop_eq_getElem_cons (by simpa using lt), ← e_eq, pairsOf_cons _ _ jlt]

/-- What the items from the `i`th on pay of those `pick` picks is at most
what they pay. -/
theorem amount_drop_le (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (i : ℕ)
    (pick : Payment P ℕ Item × CanadaUS.Item → Bool) :
    Returns.amount (itemsOf who paid (xs.val.drop i)) pick ≤ total (pairsOf paid (xs.val.drop i)) (·.1) := by
  have := amount_le_total (itemsOf who paid (xs.val.drop i)) pick
  rwa [total_itemsOf who paid _ (·.1)] at this

/-- **A person's income of kind `k` from source `s`, of the kinds a US
return reads as income, from the `i`th item on** (`Returns.usIncome`). -/
@[step]
theorem us_income_from_spec (g : Given P ℕ) (p : P) (abroad : Bool) (hab : g.abroad p = abroad)
    (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (k : taxes.Kind) (s : taxes.Source) (ok : placed paid xs)
    (fits : total (pairsOf paid xs.val) (·.1) ≤ big) :
    ∀ i : Usize, taxes.returns.us_income_from abroad paid xs k s i ⦃ r =>
      r.val = Returns.amount (itemsOf who paid (xs.val.drop i.val)) (fun e => e.2.kind = kind k ∧
        (kind k = .wages ∨ kind k = .interest ∨ kind k = .dividends) ∧
          Returns.source g p (itemsAs who paid xs) e.2 = source s) ⦄ := by
  intro i
  induction h : xs.length - i.val generalizing i with
  | zero =>
    rw [taxes.returns.us_income_from]
    have : ¬ i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : xs.val.drop i.val = [] := by simp; scalar_tac
    simp [this, Returns.amount, total]
  | succ n ih =>
    rw [taxes.returns.us_income_from]
    have lt : i.val < xs.length := by omega
    have : i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨j, t, e_eq⟩
    obtain ⟨jlt, drop, pdrop, tok⟩ := itemsOf_drop_placed who paid ok lt e_eq
    have bound := le_trans (pairsOf_total_drop paid xs.val i.val _) fits
    rw [pdrop, total_cons, readers_big] at bound
    have rest_le := amount_drop_le who paid xs (i.val + 1) (fun e => e.2.kind = kind k ∧
        (kind k = .wages ∨ kind k = .interest ∨ kind k = .dividends) ∧
          Returns.source g p (itemsAs who paid xs) e.2 = source s)
    rw [drop, amount_cons]
    step as ⟨k1, k1_eq⟩
    step as ⟨b, b_eq⟩
    apply WP.spec_bind (Pₘ := fun here => here.val = if decide ((treatyItem t).kind = kind k ∧
        (kind k = .wages ∨ kind k = .interest ∨ kind k = .dividends) ∧
          Returns.source g p (itemsAs who paid xs) (treatyItem t) = source s) then
        (paid.val[j.val]'(by simpa using jlt)).amount.val else 0)
    · clear ih rest_le bound drop pdrop
      rw [source_itemsAs, hab]
      cases k <;> step* <;> simp_all
    · intro here here_eq
      have : here.val ≤ (paid.val[j.val]'(by simpa using jlt)).amount.val := by
        rw [here_eq]; split <;> simp
      refine tail_val_spec here _ i _ _ here_eq
        (by have := xs.property; simp only [alloc.vec.Vec.length] at lt; omega) (fun i1 i1_eq => ?_) (by scalar_tac)
      have := ih i1 (by rw [i1_eq]; omega)
      rwa [i1_eq] at this

end Sums


/-! ## The US's reading of a person, item by item -/

/-- Whether an item is a qualified dividend. -/
def qualifiedOf : Item → Bool
  | .dividends _ _ q => q
  | _ => false

/-- Whether §86 reads a benefit, for a resident of Canada or not. -/
def socialSecurityOf (resident : Bool) : CanadaUS.Item → Bool
  | .benefits b => CanadaUS.benefit resident b = .socialSecurity
  | _ => false

@[simp] theorem readers_treatyItem_pensions (a b : Bool) : treatyItem (.Pensions a b) = .pensions a b := rfl
@[simp] theorem readers_treatyItem_dividends (a : Bool) : treatyItem (.Dividends a) = .dividends a := rfl
@[simp] theorem readers_treatyItem_benefits (b : taxes.treaty.Benefit) :
    treatyItem (.Benefits b) = .benefits (benefit b) := rfl

section Sums

variable {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment)

/-- **Of a person's dividends from source `s`, the qualified ones, from the
`i`th item on** (`Returns.usQualified`). -/
@[step]
theorem us_qualified_from_spec (g : Given P ℕ) (p : P) (abroad : Bool) (hab : g.abroad p = abroad)
    (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (s : taxes.Source) (ok : placed paid xs)
    (fits : total (pairsOf paid xs.val) (·.1) ≤ big) :
    ∀ i : Usize, taxes.returns.us_qualified_from abroad paid xs s i ⦃ r =>
      r.val = Returns.amount (itemsOf who paid (xs.val.drop i.val)) (fun e => (e.1.item?.any qualifiedOf) ∧
        e.2.kind = .dividends ∧ Returns.source g p (itemsAs who paid xs) e.2 = source s) ⦄ := by
  intro i
  induction h : xs.length - i.val generalizing i with
  | zero =>
    rw [taxes.returns.us_qualified_from]
    have : ¬ i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : xs.val.drop i.val = [] := by simp; scalar_tac
    simp [this, Returns.amount, total]
  | succ n ih =>
    rw [taxes.returns.us_qualified_from]
    have lt : i.val < xs.length := by omega
    have : i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨j, t, e_eq⟩
    obtain ⟨jlt, drop, pdrop, tok⟩ := itemsOf_drop_placed who paid ok lt e_eq
    have bound := le_trans (pairsOf_total_drop paid xs.val i.val _) fits
    rw [pdrop, total_cons, readers_big] at bound
    have rest_le := amount_drop_le who paid xs (i.val + 1) (fun e => (e.1.item?.any qualifiedOf) ∧
        e.2.kind = .dividends ∧ Returns.source g p (itemsAs who paid xs) e.2 = source s)
    rw [drop, amount_cons]
    step with alloc.vec.Vec.index_usize_spec _ _ jlt as ⟨x, x_eq⟩
    subst x_eq
    step with item_of_spec _ as ⟨o, o_eq⟩
    apply WP.spec_bind (Pₘ := fun q => q = (o.map item).any qualifiedOf)
    · rcases o with _ | (_ | _ | _ | _ | _ | _) <;> simp [item, qualifiedOf]
    intro q q_eq
    apply WP.spec_bind (Pₘ := fun here => here.val = if decide ((((paymentAs who paid.val[j.val]).item?.any qualifiedOf) ∧
        (treatyItem t).kind = .dividends ∧ Returns.source g p (itemsAs who paid xs) (treatyItem t) = source s)) then
        (paid.val[j.val]'(by simpa using jlt)).amount.val else 0)
    · clear ih rest_le bound drop pdrop
      rw [source_itemsAs, hab, item?_paymentAs, ← o_eq, ← q_eq]
      step* <;> simp_all
    · intro here here_eq
      have : here.val ≤ (paid.val[j.val]'(by simpa using jlt)).amount.val := by
        rw [here_eq]; split <;> simp
      refine tail_val_spec here _ i _ _ here_eq
        (by have := xs.property; simp only [alloc.vec.Vec.length] at lt; omega) (fun i1 i1_eq => ?_) (by scalar_tac)
      have := ih i1 (by rw [i1_eq]; omega)
      rwa [i1_eq] at this

/-- **The social security benefits §86 reads, from the `i`th item on.** -/
@[step]
theorem us_benefits_from_spec (resident : Bool) (xs : alloc.vec.Vec (Usize × taxes.treaty.Item))
    (ok : placed paid xs) (fits : total (pairsOf paid xs.val) (·.1) ≤ big) :
    ∀ i : Usize, taxes.returns.us_benefits_from resident paid xs i ⦃ r =>
      r.val = Returns.amount (itemsOf who paid (xs.val.drop i.val)) (fun e => socialSecurityOf resident e.2) ⦄ := by
  intro i
  induction h : xs.length - i.val generalizing i with
  | zero =>
    rw [taxes.returns.us_benefits_from]
    have : ¬ i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : xs.val.drop i.val = [] := by simp; scalar_tac
    simp [this, Returns.amount, total]
  | succ n ih =>
    rw [taxes.returns.us_benefits_from]
    have lt : i.val < xs.length := by omega
    have : i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨j, t, e_eq⟩
    obtain ⟨jlt, drop, pdrop, tok⟩ := itemsOf_drop_placed who paid ok lt e_eq
    have bound := le_trans (pairsOf_total_drop paid xs.val i.val _) fits
    rw [pdrop, total_cons, readers_big] at bound
    have rest_le := amount_drop_le who paid xs (i.val + 1) (fun e => socialSecurityOf resident e.2)
    rw [drop, amount_cons]
    apply WP.spec_bind (Pₘ := fun here => here.val = if socialSecurityOf resident (treatyItem t) then
        (paid.val[j.val]'(by simpa using jlt)).amount.val else 0)
    · clear ih rest_le bound drop pdrop
      cases t with
      | Benefits b =>
        simp only [readers_treatyItem_benefits, socialSecurityOf]
        step with benefit_spec resident b as ⟨inc, inc_eq⟩
        step as ⟨b1, b1_eq⟩
        split
        · step with alloc.vec.Vec.index_usize_spec _ _ jlt as ⟨x, x_eq⟩
          simp_all
        · simp_all
      | _ => simp [treatyItem, socialSecurityOf]
    · intro here here_eq
      have : here.val ≤ (paid.val[j.val]'(by simpa using jlt)).amount.val := by
        rw [here_eq]; split <;> simp
      refine tail_val_spec here _ i _ _ here_eq
        (by have := xs.property; simp only [alloc.vec.Vec.length] at lt; omega) (fun i1 i1_eq => ?_) (by scalar_tac)
      have := ih i1 (by rw [i1_eq]; omega)
      rwa [i1_eq] at this

/-- What a person's wages from source `s` deferred into plans of kind `k`. -/
def deferTerm (g : Given P ℕ) (p : P) (ys : List (Payment P ℕ Item × CanadaUS.Item)) (wr : ℕ → Wrapper)
    (k : US.Deferring) (s : Source) (e : Payment P ℕ Item × CanadaUS.Item) : ℕ :=
  if e.2.kind = .wages ∧ Returns.source g p ys e.2 = s then ((e.1.deferred wr).filter (·.1 = k)).elim 0 (·.2) else 0

theorem deferTerm_le (g : Given P ℕ) (p : P) (ys : List (Payment P ℕ Item × CanadaUS.Item)) (wr : ℕ → Wrapper)
    (k : US.Deferring) (s : Source) (e : Payment P ℕ Item × CanadaUS.Item) : deferTerm g p ys wr k s e ≤ e.1.amount := by
  unfold deferTerm
  split
  · cases is : e.1.deferred wr with
    | none => simp
    | some ka =>
      have := Payment.deferred_le _ _ ka.1 ka.2 is
      simp only [Option.filter]
      split <;> simp [this]
  · simp

/-- **What a person deferred into plans of kind `k` out of wages arising at
`s`, from the `i`th item on** (`Returns.deferredInto`). -/
@[step]
theorem deferred_into_from_spec (g : Given P ℕ) (p : P) (abroad : Bool) (hab : g.abroad p = abroad)
    (w : alloc.vec.Vec taxes.Wrapper) (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (k : taxes.us.Deferring)
    (s : taxes.Source) (ok : placed paid xs) (fits : total (pairsOf paid xs.val) (·.1) ≤ big) :
    ∀ i : Usize, taxes.returns.deferred_into_from w abroad paid xs k s i ⦃ r =>
      r.val = total (itemsOf who paid (xs.val.drop i.val))
        (deferTerm g p (itemsAs who paid xs) (wrappers w) (deferring k) (source s)) ⦄ := by
  intro i
  induction h : xs.length - i.val generalizing i with
  | zero =>
    rw [taxes.returns.deferred_into_from]
    have : ¬ i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : xs.val.drop i.val = [] := by simp; scalar_tac
    simp [this, total]
  | succ n ih =>
    rw [taxes.returns.deferred_into_from]
    have lt : i.val < xs.length := by omega
    have : i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨j, t, e_eq⟩
    obtain ⟨jlt, drop, pdrop, tok⟩ := itemsOf_drop_placed who paid ok lt e_eq
    have bound := le_trans (pairsOf_total_drop paid xs.val i.val _) fits
    rw [pdrop, total_cons, readers_big] at bound
    have rest_le : total (itemsOf who paid (xs.val.drop (i.val + 1)))
        (deferTerm g p (itemsAs who paid xs) (wrappers w) (deferring k) (source s)) ≤
          total (pairsOf paid (xs.val.drop (i.val + 1))) (·.1) := by
      rw [← total_itemsOf who paid _ (·.1)]
      exact total_le _ _ _ fun e _ => deferTerm_le _ _ _ _ _ _ e
    rw [drop, total_cons]
    step as ⟨k1, k1_eq⟩
    step as ⟨b, b_eq⟩
    apply WP.spec_bind (Pₘ := fun here => here.val =
      deferTerm g p (itemsAs who paid xs) (wrappers w) (deferring k) (source s)
        (paymentAs who (paid.val[j.val]'(by simpa using jlt)), treatyItem t))
    · clear ih rest_le bound drop pdrop
      unfold deferTerm
      rw [source_itemsAs, hab, deferred_paymentAs]
      split
      · step as ⟨s1, s1_eq⟩
        step as ⟨b1, b1_eq⟩
        split
        · step with alloc.vec.Vec.index_usize_spec _ _ jlt as ⟨x, x_eq⟩
          subst x_eq
          step with deferred_of_spec w _ as ⟨o, o_eq⟩
          rw [← o_eq]
          clear o_eq
          rcases o with _ | ⟨d, a⟩
          · simp
          · simp only
            step as ⟨b2, b2_eq⟩
            split <;> simp_all [Option.filter]
        · simp_all
      · simp_all
    · intro here here_eq
      have : here.val ≤ (paid.val[j.val]'(by simpa using jlt)).amount.val := by
        rw [here_eq]; exact deferTerm_le _ _ _ _ _ _ _
      refine tail_val_spec here _ i _ _ here_eq
        (by have := xs.property; simp only [alloc.vec.Vec.length] at lt; omega) (fun i1 i1_eq => ?_) (by scalar_tac)
      have := ih i1 (by rw [i1_eq]; omega)
      rwa [i1_eq] at this

end Sums


/-! ## Canada's reading of a person, item by item -/

/-- A Canadian company's eligible dividend. -/
def eligibleOf : Item → Bool
  | .dividends false true _ => true
  | _ => false

/-- A Canadian company's other dividend. -/
def otherOf : Item → Bool
  | .dividends false false _ => true
  | _ => false

/-- Which items each part of Canada's income counts (`Returns.caIncome`). -/
def pickOf {P : Type} : taxes.returns.Pick → Payment P ℕ Item × CanadaUS.Item → Bool
  | .Employment, e => e.1.item? ≠ some .parentalEi ∧ e.2.kind = .wages
  | .ParentalEi, e => e.1.item? = some .parentalEi
  | .TopUp, e => e.1.item? = some .qualifyingTopUp
  | .Arrangement, e => e.2 = .pensions true false
  | .Rrsp, e => e.2 = .pensions false false
  | .Cpp, e => e.1.item? = some (.benefits .cpp)
  | .Oas, e => e.1.item? = some (.benefits .oas)
  | .SocialSecurity, e => e.1.item? = some (.benefits .socialSecurity)
  | .Interest, e => e.2.kind = .interest ∨ e.2 = .dividends true
  | .Eligible, e => e.1.item?.any eligibleOf
  | .Other, e => e.1.item?.any otherOf

theorem pickOf_paymentAs {P : Type} (who : Usize → P) (k : taxes.returns.Pick) (x : taxes.Payment)
    (it : CanadaUS.Item) : pickOf k (paymentAs who x, it) = pickOf k (paymentAs anyone x, it) := by
  cases k <;> rfl

@[step]
theorem picks_spec (k : taxes.returns.Pick) (x : taxes.Payment) (t : taxes.treaty.Item) :
    taxes.returns.picks k x t ⦃ b => b = pickOf k (paymentAs anyone x, treatyItem t) ⦄ := by
  unfold taxes.returns.picks
  cases k
  · step with item_of_spec x as ⟨o, o_eq⟩
    simp only [pickOf]
    rw [← o_eq]
    rcases o with _ | (_ | _ | _ | _ | _ | _)
    all_goals try (simp [item]; done)
    all_goals
      step as ⟨k1, k1_eq⟩
      step as ⟨b, b_eq⟩
      simp [item, b_eq, k1_eq]
  case ParentalEi | TopUp =>
    step with item_of_spec x as ⟨o, o_eq⟩
    simp only [pickOf]
    rw [← o_eq]
    rcases o with _ | (_ | _ | _ | _ | _ | _) <;> simp [item]
  · step as ⟨b, b_eq⟩
    simp_all [pickOf]
    rfl
  · step as ⟨b, b_eq⟩
    simp_all [pickOf]
    rfl
  all_goals try (
    step with item_of_spec x as ⟨o, o_eq⟩
    simp only [pickOf]
    rw [← o_eq]
    rcases o with _ | (_ | _ | ⟨u, el, q⟩ | (_ | _ | _) | _ | _) <;> (try cases u) <;> (try cases el) <;>
      simp [item, program, eligibleOf, otherOf])
  step as ⟨k1, k1_eq⟩
  step as ⟨b, b_eq⟩
  split
  · simp_all [pickOf]
  · step as ⟨c, c_eq⟩
    simp_all [pickOf]
    rfl

/-- What an item is worth in Canada's taxable income (`Returns.canadaAmount`),
of a payment read without its person or its treaty description. -/
def canadaValue (x : Payment Unit ℕ Item) : ℕ := Returns.canadaAmount (x, .interest false)

theorem canadaAmount_paymentAs {P : Type} (who : Usize → P) (x : taxes.Payment) (it : CanadaUS.Item) :
    Returns.canadaAmount (paymentAs who x, it) = canadaValue (paymentAs anyone x) := rfl

theorem canadaAmount_le {P : Type} (e : Payment P ℕ Item × CanadaUS.Item) : Returns.canadaAmount e ≤ 2 * e.1.amount := by
  unfold Returns.canadaAmount
  split
  · split <;> simp [Rate.of_eq, Canada.Income.grossUpEligible, Canada.Income.grossUpOther] <;> omega
  · omega
  · omega

@[step]
theorem canada_amount_spec (x : taxes.Payment) (small : x.amount.val ≤ big) :
    taxes.returns.canada_amount x ⦃ r => r.val = canadaValue (paymentAs anyone x) ⦄ := by
  unfold taxes.returns.canada_amount
  rw [readers_big] at small
  step with item_of_spec x as ⟨o, o_eq⟩
  unfold canadaValue Returns.canadaAmount
  simp only
  rw [← o_eq]
  rcases o with _ | (_ | _ | ⟨u, el, q⟩ | (_ | _ | _) | _ | _)
  · simp [paymentAs]
  · simp [item, paymentAs]
  · simp [item, paymentAs]
  · cases u
    · cases el
      · simp only [item, Bool.false_eq_true, ↓reduceIte, Option.map_some]
        have : (150000#u128).val * x.amount.val ≤ U128.max := by scalar_tac
        step as ⟨g, g_eq⟩
        step as ⟨r, r_eq⟩
        simp [r_eq, g_eq, paymentAs, Rate.of_eq, Canada.Income.grossUpOther]
      · simp only [item, Bool.false_eq_true, ↓reduceIte, Option.map_some]
        have : (380000#u128).val * x.amount.val ≤ U128.max := by scalar_tac
        step as ⟨g, g_eq⟩
        step as ⟨r, r_eq⟩
        simp [r_eq, g_eq, paymentAs, Rate.of_eq, Canada.Income.grossUpEligible]
    · simp [item, paymentAs]
  · simp only [item, program, Option.map_some]
    have : taxes.canada.FIFTEEN.val * x.amount.val ≤ U128.max := by rw [fifteen_val]; scalar_tac
    step as ⟨g, g_eq⟩
    step as ⟨r, r_eq⟩
    simp [r_eq, g_eq, fifteen_val, paymentAs, Rate.of_eq, Canada.fifteen]
  · simp [item, program, paymentAs]
  · simp [item, program, paymentAs]

  all_goals simp [item, paymentAs]

theorem total_two {α : Type} (l : List α) (f : α → ℕ) : total l (fun e => 2 * f e) = 2 * total l f := by
  induction l with
  | nil => rfl
  | cons x rest ih => simp only [total_cons, ih]; ring

section Sums

variable {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment)

/-- **What the items from the `i`th on pay of those `pick` counts**
(`Returns.amount`). -/
@[step]
theorem picked_from_spec (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (k : taxes.returns.Pick)
    (ok : placed paid xs) (fits : total (pairsOf paid xs.val) (·.1) ≤ big) :
    ∀ i : Usize, taxes.returns.picked_from paid xs k i ⦃ r =>
      r.val = Returns.amount (itemsOf who paid (xs.val.drop i.val)) (pickOf k) ⦄ := by
  intro i
  induction h : xs.length - i.val generalizing i with
  | zero =>
    rw [taxes.returns.picked_from]
    have : ¬ i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : xs.val.drop i.val = [] := by simp; scalar_tac
    simp [this, Returns.amount, total]
  | succ n ih =>
    rw [taxes.returns.picked_from]
    have lt : i.val < xs.length := by omega
    have : i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨j, t, e_eq⟩
    obtain ⟨jlt, drop, pdrop, tok⟩ := itemsOf_drop_placed who paid ok lt e_eq
    have bound := le_trans (pairsOf_total_drop paid xs.val i.val _) fits
    rw [pdrop, total_cons, readers_big] at bound
    have rest_le := amount_drop_le who paid xs (i.val + 1) (pickOf k)
    rw [drop, amount_cons]
    step with alloc.vec.Vec.index_usize_spec _ _ jlt as ⟨x, x_eq⟩
    subst x_eq
    step as ⟨b, b_eq⟩
    rw [pickOf_paymentAs, ← b_eq]
    apply WP.spec_bind (Pₘ := fun here => here.val = if b then (paid.val[j.val]'(by simpa using jlt)).amount.val else 0)
    · split <;> simp_all
    · intro here here_eq
      have : here.val ≤ (paid.val[j.val]'(by simpa using jlt)).amount.val := by
        rw [here_eq]; split <;> simp
      refine tail_val_spec here _ i _ _ here_eq
        (by have := xs.property; simp only [alloc.vec.Vec.length] at lt; omega) (fun i1 i1_eq => ?_) (by scalar_tac)
      have := ih i1 (by rw [i1_eq]; omega)
      rwa [i1_eq] at this

/-- Canada's amount of an item of kind `k` arising at `s`. -/
def caTerm (g : Given P ℕ) (p : P) (ys : List (Payment P ℕ Item × CanadaUS.Item)) (k : Kind) (s : Source)
    (e : Payment P ℕ Item × CanadaUS.Item) : ℕ :=
  if e.2.kind = k ∧ Returns.source g p ys e.2 = s then Returns.canadaAmount e else 0

theorem caTerm_le (g : Given P ℕ) (p : P) (ys : List (Payment P ℕ Item × CanadaUS.Item)) (k : Kind) (s : Source)
    (e : Payment P ℕ Item × CanadaUS.Item) : caTerm g p ys k s e ≤ 2 * e.1.amount := by
  unfold caTerm
  split
  · exact canadaAmount_le e
  · simp

/-- **Canada's amounts of the items from the `i`th on of kind `k` arising at
`s`**, the gross-ups summing to at most `big`. -/
@[step]
theorem ca_amount_from_spec (inUSD : alloc.vec.Vec taxes.Payment) (g : Given P ℕ) (p : P) (abroad : Bool) (hab : g.abroad p = abroad)
    (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (k : taxes.Kind) (s : taxes.Source) (ok : placed paid xs)
    (sourcePlaced : placed inUSD xs) (sourceFits : total (pairsOf inUSD xs.val) (·.1) ≤ big)
    (fits : 2 * total (pairsOf paid xs.val) (·.1) ≤ big) :
    ∀ i : Usize, taxes.returns.ca_amount_from abroad paid inUSD xs k s i ⦃ r =>
      r.val = total (itemsOf who paid (xs.val.drop i.val)) (caTerm g p (itemsAs who inUSD xs) (kind k) (source s)) ⦄ := by
  have fits1 : total (pairsOf paid xs.val) (·.1) ≤ big := by omega
  intro i
  induction h : xs.length - i.val generalizing i with
  | zero =>
    rw [taxes.returns.ca_amount_from]
    have : ¬ i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : xs.val.drop i.val = [] := by simp; scalar_tac
    simp [this, total]
  | succ n ih =>
    rw [taxes.returns.ca_amount_from]
    have lt : i.val < xs.length := by omega
    have : i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨j, t, e_eq⟩
    obtain ⟨jlt, drop, pdrop, tok⟩ := itemsOf_drop_placed who paid ok lt e_eq
    have bound := le_trans (pairsOf_total_drop paid xs.val i.val _) fits1
    rw [pdrop, total_cons] at bound
    have rest_le : total (itemsOf who paid (xs.val.drop (i.val + 1))) (caTerm g p (itemsAs who inUSD xs) (kind k) (source s)) ≤
        2 * total (pairsOf paid (xs.val.drop (i.val + 1))) (·.1) := by
      rw [← total_itemsOf who paid _ (·.1), ← total_two]
      exact total_le _ _ _ fun e _ => caTerm_le _ _ _ _ _ e
    have amount_le : (paid.val[j.val]'(by simpa using jlt)).amount.val ≤ big := by omega
    rw [drop, total_cons]
    step as ⟨k1, k1_eq⟩
    step as ⟨b, b_eq⟩
    apply WP.spec_bind (Pₘ := fun here => here.val =
      caTerm g p (itemsAs who inUSD xs) (kind k) (source s) (paymentAs who (paid.val[j.val]'(by simpa using jlt)), treatyItem t))
    · clear ih rest_le drop pdrop
      unfold caTerm
      rw [source_itemsAs, hab, canadaAmount_paymentAs]
      split
      · step as ⟨s1, s1_eq⟩
        step as ⟨b1, b1_eq⟩
        split
        · step with alloc.vec.Vec.index_usize_spec _ _ jlt as ⟨x, x_eq⟩
          subst x_eq
          step with canada_amount_spec _ amount_le as ⟨c, c_eq⟩
          simp_all
        · simp_all
      · simp_all
    · intro here here_eq
      have : here.val ≤ 2 * (paid.val[j.val]'(by simpa using jlt)).amount.val := by
        rw [here_eq]; exact caTerm_le _ _ _ _ _ _
      rw [readers_big] at fits bound
      refine tail_val_spec here _ i _ _ here_eq
        (by have := xs.property; simp only [alloc.vec.Vec.length] at lt; omega) (fun i1 i1_eq => ?_) (by scalar_tac)
      have := ih i1 (by rw [i1_eq]; omega)
      rwa [i1_eq] at this

end Sums


/-! ## By source -/

@[step]
theorem gain_sources_spec (gain : U128) (at_ : taxes.Source) :
    taxes.returns.gain_sources gain at_ ⦃ r => ∀ s, amounts r s = if s = source at_ then gain.val else 0 ⦄ := by
  unfold taxes.returns.gain_sources
  cases at_ <;> simp [taxes.same_source, taxes.source_index] <;> intro s <;> cases s <;> simp [amounts, perSource]

section Sources

variable {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment)

/-- **A person's income of kind `k` from each source** (`Returns.usIncome`). -/
@[step]
theorem us_income_sources_spec (g : Given P ℕ) (p : P) (abroad : Bool) (hab : g.abroad p = abroad)
    (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (k : taxes.Kind) (ok : placed paid xs)
    (fits : total (pairsOf paid xs.val) (·.1) ≤ big) :
    taxes.returns.us_income_sources abroad paid xs k ⦃ r =>
      ∀ s, amounts r s = Returns.usIncome g p (itemsAs who paid xs) (kind k) s ⦄ := by
  unfold taxes.returns.us_income_sources
  step with us_income_from_spec who paid g p abroad hab xs k .Us ok fits 0#usize as ⟨a, a_eq⟩
  step with us_income_from_spec who paid g p abroad hab xs k .Canada ok fits 0#usize as ⟨b, b_eq⟩
  step with us_income_from_spec who paid g p abroad hab xs k .Resourced ok fits 0#usize as ⟨c, c_eq⟩
  intro s
  cases s
  · simp only [amounts, perSource, a_eq]; rfl
  · simp only [amounts, perSource, b_eq]; rfl
  · simp only [amounts, perSource, c_eq]; rfl

/-- **Of a person's dividends from each source, the qualified ones**
(`Returns.usQualified`). -/
theorem us_qualified_eq (g : Given P ℕ) (p : P) (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (s : taxes.Source) :
    Returns.amount (itemsOf who paid (xs.val.drop (0#usize).val)) (fun e => (e.1.item?.any qualifiedOf) ∧
        e.2.kind = .dividends ∧ Returns.source g p (itemsAs who paid xs) e.2 = source s) =
      Returns.usQualified g p (itemsAs who paid xs) (source s) := rfl

/-- **What a person deferred into plans of kind `k` out of wages from each
source** (`Returns.deferredInto`). -/
@[step]
theorem deferred_sources_spec (g : Given P ℕ) (p : P) (abroad : Bool) (hab : g.abroad p = abroad)
    (w : alloc.vec.Vec taxes.Wrapper) (gw : g.wrapper = wrappers w) (xs : alloc.vec.Vec (Usize × taxes.treaty.Item))
    (k : taxes.us.Deferring) (ok : placed paid xs) (fits : total (pairsOf paid xs.val) (·.1) ≤ big) :
    taxes.returns.deferred_sources w abroad paid xs k ⦃ r =>
      ∀ s, amounts r s = Returns.deferredInto g p (itemsAs who paid xs) (deferring k) s ⦄ := by
  unfold taxes.returns.deferred_sources
  step with deferred_into_from_spec who paid g p abroad hab w xs k .Us ok fits 0#usize as ⟨a, a_eq⟩
  step with deferred_into_from_spec who paid g p abroad hab w xs k .Canada ok fits 0#usize as ⟨b, b_eq⟩
  step with deferred_into_from_spec who paid g p abroad hab w xs k .Resourced ok fits 0#usize as ⟨c, c_eq⟩
  intro s
  cases s
  · simp only [amounts, perSource, a_eq, ← gw]; rfl
  · simp only [amounts, perSource, b_eq, ← gw]; rfl
  · simp only [amounts, perSource, c_eq, ← gw]; rfl

/-- **Canada's taxable income of kind `k` from each source**
(`Returns.caBase`), for a kind other than gains. -/
@[step]
theorem ca_base_sources_spec (inUSD : alloc.vec.Vec taxes.Payment) (g : Given P ℕ) (p : P) (abroad : Bool) (hab : g.abroad p = abroad)
    (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (k : taxes.Kind) (deducted : U128) (ok : placed paid xs)
    (sourcePlaced : placed inUSD xs) (sourceFits : total (pairsOf inUSD xs.val) (·.1) ≤ big)
    (fits : 2 * total (pairsOf paid xs.val) (·.1) ≤ big) :
    taxes.returns.ca_base_sources abroad paid inUSD xs k deducted ⦃ r => ∀ (gain : ℕ) (gainAt : Source), kind k ≠ .gains →
      ∀ s, amounts r s = (Returns.caBaseAt g p (itemsAs who paid xs) (itemsAs who inUSD xs) gain gainAt deducted.val).amount (kind k) s ⦄ := by
  unfold taxes.returns.ca_base_sources
  step with ca_amount_from_spec who paid inUSD g p abroad hab xs k .Us ok sourcePlaced sourceFits fits 0#usize as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  apply WP.spec_bind (Pₘ := fun d => d.val = if kind k = .dividends then deducted.val else 0)
  · by_cases hk : kind k = .dividends
    · have : b = true := by simp [b_eq, hk]
      simp [this, hk]
    · have : b = false := by simp [b_eq, hk]
      simp [this, hk]
  intro d d_eq
  step as ⟨u, u_eq⟩
  step with ca_amount_from_spec who paid inUSD g p abroad hab xs k .Canada ok sourcePlaced sourceFits fits 0#usize as ⟨c, c_eq⟩
  step with ca_amount_from_spec who paid inUSD g p abroad hab xs k .Resourced ok sourcePlaced sourceFits fits 0#usize as ⟨e, e_eq⟩
  intro gain gainAt notGains s
  cases s
  · simp only [amounts, perSource, u_eq, a_eq, d_eq, Returns.caBaseAt, notGains, ↓reduceIte, and_true]
    rfl
  · simp only [amounts, perSource, c_eq, Returns.caBaseAt, notGains, ↓reduceIte]
    simp
    rfl
  · simp only [amounts, perSource, e_eq, Returns.caBaseAt, notGains, ↓reduceIte]
    simp
    rfl

theorem caBaseAt_cell_le (g : Given P ℕ) (p : P) (xs inUSD : List (Payment P ℕ Item × CanadaUS.Item)) (k : Kind) (s : Source) :
    total xs (fun e => if e.2.kind = k ∧ Returns.source g p inUSD e.2 = s then Returns.canadaAmount e else 0) ≤
      2 * total xs (·.1.amount) := by
  rw [← total_two]
  exact total_le _ _ _ fun e _ => by split <;> simp [canadaAmount_le]

theorem caBase_cell_le (g : Given P ℕ) (p : P) (xs : List (Payment P ℕ Item × CanadaUS.Item)) (k : Kind) (s : Source) :
    total xs (fun e => if e.2.kind = k ∧ Returns.source g p xs e.2 = s then Returns.canadaAmount e else 0) ≤
      2 * total xs (·.1.amount) := caBaseAt_cell_le g p xs xs k s

/-- **A person's taxable income in Canada by kind and by where it arises**
(`Returns.caBase`), the gross-ups summing to at most `big`. -/
@[step]
theorem ca_base_at_spec (inUSD : alloc.vec.Vec taxes.Payment) (g : Given P ℕ) (p : P) (abroad : Bool) (hab : g.abroad p = abroad)
    (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (gain : U128) (gainAt : taxes.Source) (deducted : U128)
    (ok : placed paid xs) (sourcePlaced : placed inUSD xs)
    (sourceFits : total (pairsOf inUSD xs.val) (·.1) ≤ big) (fits : 2 * total (pairsOf paid xs.val) (·.1) ≤ big) :
    taxes.returns.ca_base_at abroad paid inUSD xs gain gainAt deducted ⦃ r =>
      income r = Returns.caBaseAt g p (itemsAs who paid xs) (itemsAs who inUSD xs) gain.val (source gainAt) deducted.val ⦄ := by
  unfold taxes.returns.ca_base_at
  step with ca_base_sources_spec who paid inUSD g p abroad hab xs .Wages deducted ok sourcePlaced sourceFits fits as ⟨a, a_eq⟩
  step with ca_base_sources_spec who paid inUSD g p abroad hab xs .Interest deducted ok sourcePlaced sourceFits fits as ⟨b, b_eq⟩
  step with ca_base_sources_spec who paid inUSD g p abroad hab xs .Dividends deducted ok sourcePlaced sourceFits fits as ⟨c, c_eq⟩
  step as ⟨d, d_eq⟩
  step with ca_base_sources_spec who paid inUSD g p abroad hab xs .Pensions deducted ok sourcePlaced sourceFits fits as ⟨e, e_eq⟩
  step with ca_base_sources_spec who paid inUSD g p abroad hab xs .Benefits deducted ok sourcePlaced sourceFits fits as ⟨f, f_eq⟩
  simp only [income]
  congr 1
  funext k s
  cases k
  · exact a_eq gain.val (source gainAt) (by simp) s
  · exact b_eq gain.val (source gainAt) (by simp) s
  · exact c_eq gain.val (source gainAt) (by simp) s
  · show amounts d s = _
    rw [d_eq s]
    simp
  · exact e_eq gain.val (source gainAt) (by simp) s
  · exact f_eq gain.val (source gainAt) (by simp) s

/-- The single-table reader specializes the native reader to a common unit. -/
@[step]
theorem ca_base_spec (g : Given P ℕ) (p : P) (abroad : Bool) (hab : g.abroad p = abroad)
    (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (gain : U128) (gainAt : taxes.Source) (deducted : U128)
    (ok : placed paid xs) (fits : 2 * total (pairsOf paid xs.val) (·.1) ≤ big) :
    taxes.returns.ca_base abroad paid xs gain gainAt deducted ⦃ r =>
      income r = Returns.caBase g p (itemsAs who paid xs) gain.val (source gainAt) deducted.val ⦄ := by
  unfold taxes.returns.ca_base
  exact ca_base_at_spec who paid paid g p abroad hab xs gain gainAt deducted ok ok (by omega) fits

/-- **A person's income as Canada reads it** (`Returns.caIncome`). -/
@[step]
theorem ca_income_spec (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (gain : I128) (deducted : U128)
    (ok : placed paid xs) (fits : total (pairsOf paid xs.val) (·.1) ≤ big) (gainOk : I128.min < gain.val) :
    taxes.returns.ca_income paid xs gain deducted ⦃ r =>
      canadaIncome r = Returns.caIncome (itemsAs who paid xs) gain.val deducted.val ⦄ := by
  unfold taxes.returns.ca_income
  step with picked_from_spec who paid xs .Employment ok fits 0#usize as ⟨a, a_eq⟩
  step with picked_from_spec who paid xs .Arrangement ok fits 0#usize as ⟨b, b_eq⟩
  step with picked_from_spec who paid xs .Cpp ok fits 0#usize as ⟨c, c_eq⟩
  step with picked_from_spec who paid xs .Oas ok fits 0#usize as ⟨d, d_eq⟩
  step with picked_from_spec who paid xs .SocialSecurity ok fits 0#usize as ⟨e, e_eq⟩
  step with picked_from_spec who paid xs .Rrsp ok fits 0#usize as ⟨f, f_eq⟩
  step with picked_from_spec who paid xs .Interest ok fits 0#usize as ⟨h, h_eq⟩
  step as ⟨i, i_eq⟩
  step with picked_from_spec who paid xs .Eligible ok fits 0#usize as ⟨j, j_eq⟩
  step with picked_from_spec who paid xs .Other ok fits 0#usize as ⟨k, k_eq⟩
  step as ⟨l, l_eq⟩
  step as ⟨m, m_eq⟩
  step with picked_from_spec who paid xs .ParentalEi ok fits 0#usize as ⟨n, n_eq⟩
  step with picked_from_spec who paid xs .TopUp ok fits 0#usize as ⟨o, o_eq⟩
  simp only [canadaIncome, n_eq, o_eq, a_eq, b_eq, c_eq, d_eq, e_eq, f_eq, i_eq, h_eq, j_eq, k_eq, l_eq, m_eq]
  rfl

/-- **The wages the employer sponsoring a person's 401(k) or 403(b) paid them,
from the `i`th payment on** (`Returns.sponsoredWages`). -/
@[step]
theorem sponsored_wages_spec (g : Given P ℕ) (w : alloc.vec.Vec taxes.Wrapper) (gw : g.wrapper = wrappers w)
    (xs : alloc.vec.Vec Usize) (inRange : ∀ i ∈ xs.val, i.val < paid.length)
    (fits : total (placesAs who paid xs) (·.amount) ≤ big) :
    ∀ i : Usize, taxes.returns.sponsored_wages w paid xs i ⦃ r =>
      r.val = Returns.sponsoredWages g (placesOf who paid (xs.val.drop i.val)) ⦄ := by
  intro i
  induction h : xs.length - i.val generalizing i with
  | zero =>
    rw [taxes.returns.sponsored_wages]
    have : ¬ i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : xs.val.drop i.val = [] := by simp; scalar_tac
    simp [this, Returns.sponsoredWages, total]
  | succ n ih =>
    rw [taxes.returns.sponsored_wages]
    have lt : i.val < xs.length := by omega
    have : i < alloc.vec.Vec.len xs := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨j, j_eq⟩
    have jlt : j.val < paid.length := inRange j (by rw [j_eq]; exact List.getElem_mem _)
    step with alloc.vec.Vec.index_usize_spec _ _ jlt as ⟨x, x_eq⟩
    have drop : placesOf who paid (xs.val.drop i.val) =
        paymentAs who x :: placesOf who paid (xs.val.drop (i.val + 1)) := by
      rw [placesOf_drop who paid (by simpa using lt) (by rw [← j_eq]; exact jlt)]
      simp [x_eq, j_eq]
    have bound := le_trans (placesOf_total_drop who paid xs.val i.val _) fits
    rw [drop, total_cons, readers_big] at bound
    have le : ∀ l : List (Payment P ℕ Item), Returns.sponsoredWages g l ≤ total l (·.amount) := fun l =>
      total_le _ _ _ fun y _ => by split <;> (try split) <;> simp
    have rest_le := le (placesOf who paid (xs.val.drop (i.val + 1)))
    have cons : Returns.sponsoredWages g (paymentAs who x :: placesOf who paid (xs.val.drop (i.val + 1))) =
        Returns.sponsoredWages g [paymentAs who x] + Returns.sponsoredWages g (placesOf who paid (xs.val.drop (i.val + 1))) := by
      simp [Returns.sponsoredWages, total]
    rw [drop, cons]
    apply WP.spec_bind (Pₘ := fun here => here.val = Returns.sponsoredWages g [paymentAs who x])
    · rcases x with ⟨xp, xd, xa, xm, xf⟩
      rcases xf with ⟨(_ | _ | _ | _ | _ | _), _ | d⟩ | _ | _ | _
      all_goals try (simp [Returns.sponsoredWages, total, paymentAs, flow, item]; done)
      simp only
      step as ⟨v, v_eq⟩
      step as ⟨b, b_eq⟩
      split <;> simp_all [Returns.sponsoredWages, total, paymentAs, flow, item, deferral, wrapper]
    · intro here here_eq
      have : here.val ≤ (paymentAs who x).amount := by
        rw [here_eq]; have := le [paymentAs who x]; simpa [total] using this
      refine tail_val_spec here _ i _ _ here_eq
        (by have := xs.property; simp only [alloc.vec.Vec.length] at lt; omega) (fun i1 i1_eq => ?_) (by scalar_tac)
      have := ih i1 (by rw [i1_eq]; omega)
      rwa [i1_eq] at this

end Sources


/-! ## The US's returns -/

/-- **A filer's spouse for the US, if they file too.** -/
@[step]
theorem partner_spec (views : alloc.vec.Vec taxes.Legal) (filers : alloc.vec.Vec Usize) (q : Usize)
    (lt : q.val < views.length) :
    taxes.returns.partner views filers q ⦃ r =>
      r = (views.val[q.val]'(by simpa using lt)).spouse.filter fun s => decide (s ∈ filers.val) ⦄ := by
  unfold taxes.returns.partner
  step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨l, l_eq⟩
  subst l_eq
  cases hs : (views.val[q.val]'(by simpa using lt)).spouse with
  | none => simp
  | some s =>
    simp only
    step as ⟨b, b_eq⟩
    split <;> simp_all [Option.filter]

/-- A group of people, read among `n`. -/
def groupAs (n : ℕ) (grp : alloc.vec.Vec Usize × taxes.us.Filing) : List (Fin n) × US.Filing :=
  (grp.1.val.filterMap (person n), filing grp.2)

/-- The US's return of `p`, of `filers` whose spouses are `partner` (`Returns.usGroups`). -/
def usGroupOf {P : Type} [DecidableEq P] (partner : P → Option P) (joint : Bool) (filers : List P) (p : P) :
    Option (List P × US.Filing) :=
  match partner p with
  | none => some ([p], .other)
  | some q =>
    if joint && partner q == some p && q != p then
      if filers.idxOf p < filers.idxOf q then some ([p, q], .joint) else none
    else some ([p], .separate)

theorem usGroups_eq {n : ℕ} {year : TaxYear} {A : Type} (g : Given (Fin n) A)
    (us : TaxTreatment year (Fin n) Wrapper Status US.Rates) (filers : List (Fin n)) :
    Returns.usGroups g us filers =
      filers.filterMap (usGroupOf (fun q => (us.view (g.facts q)).spouse.filter (· ∈ filers)) (g.joint year) filers) :=
  rfl

theorem mem_filterMap_person {n : ℕ} (l : List Usize) (s : ℕ) (h : s < n) :
    (⟨s, h⟩ : Fin n) ∈ l.filterMap (person n) ↔ ∃ f ∈ l, f.val = s := by
  simp only [List.mem_filterMap, person]
  constructor
  · rintro ⟨f, mem, eq⟩
    split at eq
    · simp only [Option.some.injEq, Fin.mk.injEq] at eq
      exact ⟨f, mem, eq⟩
    · cases eq
  · rintro ⟨f, mem, rfl⟩
    exact ⟨f, mem, by simp [h]⟩

theorem idxOf_filterMap_person {n : ℕ} (l : List Usize) (all : ∀ y ∈ l, y.val < n) (x : Usize) (hx : x.val < n) :
    (l.filterMap (person n)).idxOf ⟨x.val, hx⟩ = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons y rest ih =>
    have hy := all y List.mem_cons_self
    have ih := ih fun z mem => all z (List.mem_cons_of_mem _ mem)
    rw [List.filterMap_cons, show person n y = some ⟨y.val, hy⟩ by simp [person, hy]]
    simp only [List.idxOf_cons, ih]
    by_cases same : y = x
    · subst same; simp
    · have : (⟨y.val, hy⟩ : Fin n) ≠ ⟨x.val, hx⟩ := fun h => same (UScalar.eq_equiv _ _ |>.mpr (by simpa using h))
      simp [beq_false_of_ne this, beq_false_of_ne same]

/-- The Rust's partner of `q`, read among `n`, is the specification's. -/
theorem partner_read {n : ℕ} (views : alloc.vec.Vec taxes.Legal) (filers : alloc.vec.Vec Usize)
    (fin : ∀ q ∈ filers.val, q.val < n) (q : Usize) (lt : q.val < views.length) (spouse : Option (Fin n))
    (hs : spouse = (views.val[q.val]'(by simpa using lt)).spouse.bind (person n)) :
    spouse.filter (· ∈ filers.val.filterMap (person n)) =
      ((views.val[q.val]'(by simpa using lt)).spouse.filter fun s => decide (s ∈ filers.val)).bind (person n) := by
  subst hs
  cases (views.val[q.val]'(by simpa using lt)).spouse with
  | none => rfl
  | some s =>
    by_cases mem : s ∈ filers.val
    · have hn := fin s mem
      simp [Option.filter, mem, person, hn, mem_filterMap_person filers.val s.val hn]
      exact ⟨s, mem, rfl⟩
    · by_cases hn : s.val < n
      · have : ¬ ∃ f ∈ filers.val, f.val = s.val := by
          rintro ⟨f, fmem, feq⟩
          exact mem (by rwa [show s = f from (UScalar.eq_equiv _ _ |>.mpr feq.symm)] )
        simp [Option.filter, mem, person, hn, mem_filterMap_person filers.val s.val hn, this]
      · simp [Option.filter, mem, person, hn]

theorem groupAs_one {n : ℕ} (m : alloc.vec.Vec Usize) (p : Usize) (hp : p.val < n) (m_eq : m.val = [p])
    (f : taxes.us.Filing) : groupAs n (m, f) = ([⟨p.val, hp⟩], filing f) := by
  simp [groupAs, m_eq, person, hp]

theorem groupAs_two {n : ℕ} (m : alloc.vec.Vec Usize) (p q : Usize) (hp : p.val < n) (hq : q.val < n)
    (m_eq : m.val = [p, q]) (f : taxes.us.Filing) : groupAs n (m, f) = ([⟨p.val, hp⟩, ⟨q.val, hq⟩], filing f) := by
  simp [groupAs, m_eq, person, hp, hq]

/-- **The US's returns for the year** (`Returns.usGroups`), of the filers
read among `n` people, their spouses for the US as `views` says. -/
@[step]
theorem us_groups_spec {n : ℕ} {year : TaxYear} {A : Type} (g : Given (Fin n) A)
    (us : TaxTreatment year (Fin n) Wrapper Status US.Rates) (views : alloc.vec.Vec taxes.Legal)
    (filers : alloc.vec.Vec Usize) (joint : Bool) (fin : ∀ q ∈ filers.val, q.val < n) (vlen : n ≤ views.length)
    (spouse : ∀ q : Fin n, (us.view (g.facts q)).spouse = (views.val[q.val]?).bind fun v => v.spouse.bind (person n))
    (hj : g.joint year = joint) :
    taxes.returns.us_groups views filers joint ⦃ r =>
      r.val.map (groupAs n) = Returns.usGroups g us (filers.val.filterMap (person n)) ⦄ := by
  rw [usGroups_eq]
  set L := filers.val.filterMap (person n) with L_eq
  set partner := fun q : Fin n => (us.view (g.facts q)).spouse.filter (· ∈ L) with partner_eq
  set F := usGroupOf partner (g.joint year) L with F_eq
  have read : ∀ q : Usize, (hq : q.val < n) → (lt : q.val < views.length) →
      partner ⟨q.val, hq⟩ =
        ((views.val[q.val]'(by simpa using lt)).spouse.filter fun s => decide (s ∈ filers.val)).bind (person n) := by
    intro q hq lt
    apply partner_read views filers fin q lt
    rw [spouse ⟨q.val, hq⟩, List.getElem?_eq_getElem (by simpa using lt)]
    rfl
  unfold taxes.returns.us_groups taxes.returns.us_groups_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => filers.length - i.val)
    (inv := fun (out, i) => i.val ≤ filers.length ∧ out.length ≤ i.val ∧
      out.val.map (groupAs n) = ((filers.val.take i.val).filterMap (person n)).filterMap F)
  · rintro ⟨out, i⟩ ⟨le, len, out_eq⟩
    simp only
    unfold taxes.returns.us_groups_loop.body
    dsimp only
    split
    · have lt : i.val < filers.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨p, p_eq⟩
      have pmem : p ∈ filers.val := by rw [p_eq]; exact List.getElem_mem _
      have hp := fin p pmem
      have pv : p.val < views.length := by omega
      have space : out.val.length < Usize.max := by
        have := filers.property; simp only [alloc.vec.Vec.length] at len lt; omega
      have take : (filers.val.take (i.val + 1)).filterMap (person n) =
          (filers.val.take i.val).filterMap (person n) ++ [⟨p.val, hp⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using lt), List.filterMap_append, ← p_eq]
        simp [person, hp]
      apply WP.spec_bind (Pₘ := fun o => o = (views.val[p.val]'(by simpa using pv)).spouse.filter
        fun s => decide (s ∈ filers.val))
      · exact partner_spec views filers p pv
      intro o o_eq
      have ho := read p hp pv
      rw [← o_eq] at ho
      apply WP.spec_bind (Pₘ := fun out1 => out1.length ≤ out.length + 1 ∧
        out1.val.map (groupAs n) = out.val.map (groupAs n) ++ (F ⟨p.val, hp⟩).toList)
      · cases o with
        | none =>
          step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) p (by simp; scalar_tac) as ⟨m, m_eq⟩
          step with alloc.vec.Vec.push_spec _ _ space as ⟨o2, o2_eq⟩
          have hF : F ⟨p.val, hp⟩ = some ([⟨p.val, hp⟩], .other) := by
            simp only [F_eq, usGroupOf, ho, Option.bind_none]
          refine ⟨by simp [o2_eq], ?_⟩
          rw [o2_eq, List.map_append, hF]
          simp [groupAs_one m p hp (by simpa using m_eq), filing]
        | some q =>
          have qmem : q ∈ filers.val := by
            have := (Option.filter_eq_some_iff.mp o_eq.symm).2
            simpa using this
          have hq := fin q qmem
          have qv : q.val < views.length := by omega
          have hp' : partner ⟨p.val, hp⟩ = some ⟨q.val, hq⟩ := by rw [ho]; simp [person, hq]
          step with partner_spec views filers q qv as ⟨o1, o1_eq⟩
          have ho1 := read q hq qv
          rw [← o1_eq] at ho1
          apply WP.spec_bind (Pₘ := fun mu => mu = (partner ⟨q.val, hq⟩ == some ⟨p.val, hp⟩))
          · rw [ho1]
            cases o1 with
            | none => simp
            | some r =>
              have rmem : r ∈ filers.val := by
                have := (Option.filter_eq_some_iff.mp o1_eq.symm).2
                simpa using this
              have hr := fin r rmem
              simp only [Option.bind_some, person, hr, ↓reduceDIte]
              by_cases h : r = p
              · subst h; simp
              · have : (⟨r.val, hr⟩ : Fin n) ≠ ⟨p.val, hp⟩ :=
                  fun e => h (UScalar.eq_equiv _ _ |>.mpr (by simpa using e))
                simp [h, this]
          intro mu mu_eq
          have qp : (q != p) = ((⟨q.val, hq⟩ : Fin n) != ⟨p.val, hp⟩) := by
            by_cases same : q = p
            · subst same; simp
            · have : (⟨q.val, hq⟩ : Fin n) ≠ ⟨p.val, hp⟩ := fun h => same (UScalar.eq_equiv _ _ |>.mpr (by simpa using h))
              rw [bne_iff_ne.mpr same, bne_iff_ne.mpr this]
          have hF : F ⟨p.val, hp⟩ =
              if joint && mu && (q != p) then
                if L.idxOf ⟨p.val, hp⟩ < L.idxOf ⟨q.val, hq⟩ then some ([⟨p.val, hp⟩, ⟨q.val, hq⟩], .joint) else none
              else some ([⟨p.val, hp⟩], .separate) := by
            simp only [F_eq, usGroupOf, hp', hj, mu_eq, qp]
          rw [hF]
          have idx : ∀ x : Usize, (hx : x.val < n) → L.idxOf ⟨x.val, hx⟩ = filers.val.idxOf x :=
            fun x hx => idxOf_filterMap_person filers.val fin x hx
          rw [idx p hp, idx q hq]
          cases joint <;> cases mu <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          all_goals try (
            step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) p (by simp; scalar_tac) as ⟨m, m_eq⟩
            step with alloc.vec.Vec.push_spec _ _ space as ⟨o2, o2_eq⟩
            refine ⟨by simp [o2_eq], ?_⟩
            rw [o2_eq, List.map_append]
            simp [groupAs_one m p hp (by simpa using m_eq), filing])
          by_cases same : q = p
          · have : (q != p) = false := by simp [same]
            simp only [this, Bool.false_eq_true, ↓reduceIte]
            step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) p (by simp; scalar_tac) as ⟨m, m_eq⟩
            step with alloc.vec.Vec.push_spec _ _ space as ⟨o2, o2_eq⟩
            refine ⟨by simp [o2_eq], ?_⟩
            rw [o2_eq, List.map_append]
            simp [groupAs_one m p hp (by simpa using m_eq), filing]
          · have : (q != p) = true := by simp [same]
            simp only [this, ↓reduceIte]
            step with idx_of_spec filers p as ⟨i2, i2_eq⟩
            step with idx_of_spec filers q as ⟨i3, i3_eq⟩
            by_cases lt23 : filers.val.idxOf p < filers.val.idxOf q
            · have : i2 < i3 := by scalar_tac
              simp only [this, lt23, ↓reduceIte]
              step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) p (by simp; scalar_tac) as ⟨m, m_eq⟩
              step with alloc.vec.Vec.push_spec m q (by simp [m_eq]; scalar_tac) as ⟨m1, m1_eq⟩
              step with alloc.vec.Vec.push_spec _ _ space as ⟨o2, o2_eq⟩
              refine ⟨by simp [o2_eq], ?_⟩
              rw [o2_eq, List.map_append]
              simp [groupAs_two m1 p q hp hq (by simp [m1_eq, m_eq]), filing]
            · have : ¬ i2 < i3 := by scalar_tac
              simp only [this, lt23, ↓reduceIte]
              simp
      · intro out1 ⟨len1, out1_eq⟩
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [out1_eq, out_eq, i1_eq, take, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        cases F ⟨p.val, hp⟩ <;> rfl
    · have all : i.val = filers.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [out_eq, all, List.take_of_length_le (by simp)]
  · simp


/-! ## A person's retirement distributions -/

/-- Whether a person born on `born` has attained 59½ on `d` (`Given.past59`). -/
def past59At (born d : Date) : Bool :=
  let months := 12 * d.year + d.month - (12 * born.year + born.month)
  714 < months || (months == 714 && born.day ≤ d.day)

theorem past59_eq {P A : Type} (g : Given P A) (p : P) : g.past59 p = past59At (g.born p) := rfl

/-- A Rust investment in each account's contract, by account; nothing past
the end. -/
def invAs (v : alloc.vec.Vec U128) (a : ℕ) : ℕ := (nums v).getD a 0

theorem invAs_set (v : alloc.vec.Vec U128) (i : Usize) (x : U128) (lt : i.val < v.length) :
    invAs (v.set i x) = Function.update (invAs v) i.val x.val := by
  funext a
  unfold invAs nums
  by_cases h : a = i.val
  · subst h
    simp [List.getD_eq_getElem?_getD, show i.val < v.val.length by simpa using lt]
  · simp [List.getD_eq_getElem?_getD, h, Function.update, Ne.symm h]

theorem invAs_out (v : alloc.vec.Vec U128) (a : ℕ) (le : v.length ≤ a) : invAs v a = 0 := by
  simp [invAs, nums, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show v.val.length ≤ a by simpa using le)]

/-- What a payment the distributions read must be: dated on a day, and
worth at most `big` before a withdrawal. -/
def paymentOk (x : taxes.Payment) : Prop :=
  dateValid x.date ∧ 12 * x.date.year.val + x.date.month.val ≤ big ∧ ∀ worth, x.flow = .Withdrawn worth → worth.val ≤ big

theorem distributions_nil {P : Type} (wr : ℕ → Wrapper) (p59 : Date → Bool) (ab res : Bool) (inv : ℕ → ℕ) :
    Returns.distributions (Person := P) wr p59 ab res inv [] = ([], inv) := by
  simp [Returns.distributions]

theorem distributions_append {P : Type} (wr : ℕ → Wrapper) (p59 : Date → Bool) (ab res : Bool) :
    ∀ (inv : ℕ → ℕ) (l : List (Payment P ℕ Item × CanadaUS.Item)) (e : Payment P ℕ Item × CanadaUS.Item),
      Returns.distributions wr p59 ab res inv (l ++ [e]) =
        ((Returns.distributions wr p59 ab res inv l).1 ++
          (Returns.distributions wr p59 ab res (Returns.distributions wr p59 ab res inv l).2 [e]).1,
         (Returns.distributions wr p59 ab res (Returns.distributions wr p59 ab res inv l).2 [e]).2)
  | inv, [], e => by simp [Returns.distributions]
  | inv, (x, item) :: l, e => by
    have ih := fun inv' => distributions_append wr p59 ab res inv' l e
    rcases item with _ | _ | _ | _ | ⟨u, per⟩ | b
    all_goals cases hf : x.flow
    all_goals simp only [List.cons_append, Returns.distributions, hf, ih]
    all_goals split <;> simp

theorem returns_plan_small_spec (w : taxes.Wrapper) (worth amount : U128) (h : worth.val ≤ big) :
    taxes.returns.plan w worth amount ⦃ r => plan r = (wrapper w).plan worth.val amount.val ∧ usPlanSmall r ⦄ := by
  unfold taxes.returns.plan
  cases w <;> (try step as ⟨d, d_eq⟩) <;> simp_all [plan, recovery, wrapper, Wrapper.plan, usPlanSmall] <;> omega

theorem invAs_le {v : alloc.vec.Vec U128} (vOk : ∀ a ∈ v.val, a.val ≤ big) (a : ℕ) : invAs v a ≤ big := by
  unfold invAs nums
  rw [List.getD_eq_getElem?_getD]
  cases h : (v.val.map (·.val))[a]? with
  | none => simp
  | some y =>
    simp only [Option.getD_some]
    obtain ⟨klt, keq⟩ := List.getElem?_eq_some_iff.mp h
    simp only [List.getElem_map] at keq
    rw [← keq]
    exact vOk _ (List.getElem_mem _)

theorem sumOf_append {α : Type} (l m : List α) (f : α → ℕ) : US.sumOf (l ++ m) f = US.sumOf l f + US.sumOf m f := by
  simp [US.sumOf]

/-- **A person's retirement distributions in the year, with the investment
in each account's contract left after them** (`Returns.distributions`): each
distribution as the specification's, small enough for `us.rs`, and in all
no more than the payments they read. -/
@[step]
theorem distributions_spec {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment)
    (w : alloc.vec.Vec taxes.Wrapper) (born : taxes.Date) (bornOk : dateValid born)
    (bornFits : 12 * born.year.val + born.month.val ≤ big) (abroad resident : Bool) (inv : alloc.vec.Vec U128)
    (invOk : ∀ a ∈ inv.val, a.val ≤ big) (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (ok : placed paid xs)
    (fits : total (pairsOf paid xs.val) (·.1) ≤ big) (paidOk : ∀ x ∈ paid.val, paymentOk x) :
    taxes.returns.distributions w born abroad resident inv paid xs ⦃ r =>
      r.1.val.map distribution = (Returns.distributions (wrappers w) (past59At (date born)) abroad resident
        (invAs inv) (itemsAs who paid xs)).1 ∧
      invAs r.2 = (Returns.distributions (wrappers w) (past59At (date born)) abroad resident
        (invAs inv) (itemsAs who paid xs)).2 ∧
      (∀ d ∈ r.1.val, usDistributionSmall d) ∧ (∀ a ∈ r.2.val, a.val ≤ big) ∧ r.2.length = inv.length ∧
      US.sumOf (r.1.val.map distribution) (·.amount) ≤ total (pairsOf paid xs.val) (·.1) ⦄ := by
  unfold taxes.returns.distributions taxes.returns.distributions_loop
  step as ⟨inv1, inv1_eq⟩
  apply loop.spec_decr_nat (measure := fun (_, _, i) => xs.length - i.val)
    (inv := fun (out, v, i) => i.val ≤ xs.length ∧ out.length ≤ i.val ∧ v.length = inv.length ∧
      (∀ a ∈ v.val, a.val ≤ big) ∧ (∀ d ∈ out.val, usDistributionSmall d) ∧
      out.val.map distribution = (Returns.distributions (wrappers w) (past59At (date born)) abroad resident
        (invAs inv) (itemsOf who paid (xs.val.take i.val))).1 ∧
      invAs v = (Returns.distributions (wrappers w) (past59At (date born)) abroad resident
        (invAs inv) (itemsOf who paid (xs.val.take i.val))).2 ∧
      US.sumOf (out.val.map distribution) (·.amount) ≤ total (pairsOf paid (xs.val.take i.val)) (·.1))
  · rintro ⟨out, v, i⟩ ⟨le, len, vlen, vOk, outOk, out_eq, v_eq, sum_le⟩
    simp only
    unfold taxes.returns.distributions_loop.body
    dsimp only
    split
    · have lt : i.val < xs.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨j, t, e_eq⟩
      obtain ⟨jlt, tok⟩ := ok (j, t) (by rw [e_eq]; exact List.getElem_mem _)
      step with alloc.vec.Vec.index_usize_spec _ _ jlt as ⟨x, x_eq⟩
      have xmem : x ∈ paid.val := by rw [x_eq]; exact List.getElem_mem _
      obtain ⟨dOk, dFits, worthOk⟩ := paidOk x xmem
      have ptake : pairsOf paid (xs.val.take (i.val + 1)) =
          pairsOf paid (xs.val.take i.val) ++ [(x.amount.val, treatyItem t)] := by
        rw [List.take_succ_eq_append_getElem (by simpa using lt), pairsOf_append, ← e_eq, pairsOf_cons _ _ jlt, x_eq]
        rfl
      have take : itemsOf who paid (xs.val.take (i.val + 1)) =
          itemsOf who paid (xs.val.take i.val) ++ [(paymentAs who x, treatyItem t)] := by
        rw [List.take_succ_eq_append_getElem (by simpa using lt), itemsOf_append, ← e_eq, itemsOf_cons _ _ _ jlt, x_eq]
        rfl
      have amount_le : x.amount.val ≤ big := by
        have := pairsOf_total_drop paid xs.val i.val (·.1)
        rw [List.drop_eq_getElem_cons (by simpa using lt), ← e_eq, pairsOf_cons _ _ jlt, total_cons, ← x_eq] at this
        simp only at this
        omega
      have space : out.val.length < Usize.max := by
        have := xs.property; simp only [alloc.vec.Vec.length] at len lt; omega
      apply WP.spec_bind (Pₘ := fun r => r.1.length ≤ out.length + 1 ∧ r.2.length = v.length ∧
          (∀ a ∈ r.2.val, a.val ≤ big) ∧ (∀ d ∈ r.1.val, usDistributionSmall d) ∧
          r.1.val.map distribution = out.val.map distribution ++ (Returns.distributions (wrappers w)
            (past59At (date born)) abroad resident (invAs v) [(paymentAs who x, treatyItem t)]).1 ∧
          invAs r.2 = (Returns.distributions (wrappers w) (past59At (date born)) abroad resident (invAs v)
            [(paymentAs who x, treatyItem t)]).2 ∧
          US.sumOf (r.1.val.map distribution) (·.amount) ≤ US.sumOf (out.val.map distribution) (·.amount) + x.amount.val)
      · cases t with
        | Pensions u per =>
          cases hf : x.flow with
          | Withdrawn worth =>
            have worth_le := worthOk worth hf
            step with past59_spec born x.date bornOk dOk dFits bornFits as ⟨b59, b59_eq⟩
            have b59_eq' : b59 = past59At (date born) (date x.date) := b59_eq
            apply WP.spec_bind (Pₘ := fun ex => ex = if b59 then some taxes.us.Exception.Aged else none)
            · split <;> simp
            intro ex ex_eq
            step as ⟨wv, wv_eq⟩
            step with returns_plan_small_spec wv worth x.amount worth_le as ⟨pl, pl_eq, pl_small⟩
            step as ⟨iv, iv_eq⟩
            step with treaty_source_spec abroad x.amount (.Pensions u per) (by simp [treatyItem]) as ⟨s, s_eq⟩
            have iv_le : iv.val ≤ big := by rw [iv_eq]; exact invAs_le vOk _
            set d : taxes.us.Distribution := ⟨pl, x.amount, iv, ex, .Passive, s⟩ with d_def
            have dSmall : usDistributionSmall d := ⟨amount_le, iv_le, pl_small⟩
            have dRead : distribution d =
                { plan := (wrappers w x.account.val).plan worth.val x.amount.val, amount := x.amount.val,
                  investment := invAs v x.account.val,
                  exception := if past59At (date born) (date x.date) then some .aged else none,
                  category := US.category .pensions,
                  source := CanadaUS.source abroad x.amount.val (.pensions u per) } := by
              rw [d_def]
              simp only [distribution, pl_eq, ← wv_eq, iv_eq, invAs, ex_eq, ← b59_eq', s_eq]
              cases b59 <;> simp [exception, category, US.category, treatyItem]
            apply WP.spec_bind (Pₘ := fun v2 => v2.length = v.length ∧ (∀ a ∈ v2.val, a.val ≤ big) ∧
              invAs v2 = Function.update (invAs v) x.account.val (invAs v x.account.val -
                (distribution d).excluded))
            · split
              · have alt : x.account.val < v.length := by scalar_tac
                step with alloc.vec.Vec.index_usize_spec _ _ alt as ⟨cur, cur_eq⟩
                step with us_excluded_spec _ dSmall as ⟨e1, e1_eq⟩
                step as ⟨nv, nv_eq⟩
                step with alloc.vec.Vec.index_mut_usize_spec _ _ alt as ⟨c, back, c_eq, back_eq⟩
                subst back_eq
                have cur_le : cur.val ≤ big := by rw [cur_eq]; exact vOk _ (List.getElem_mem _)
                refine ⟨by simp, ?_, ?_⟩
                · intro a amem
                  simp only [alloc.vec.Vec.set_val_eq] at amem
                  rcases List.mem_or_eq_of_mem_set amem with m | rfl
                  · exact vOk a m
                  · omega
                · rw [invAs_set _ _ _ alt, nv_eq, e1_eq]
                  congr 2
                  rw [cur_eq]
                  simp [invAs, nums, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (show x.account.val < v.val.length by simpa using alt)]
              · have out_of : v.length ≤ x.account.val := by scalar_tac
                simp only [WP.spec_ok]
                refine ⟨by simp, vOk, ?_⟩
                rw [invAs_out v _ out_of, Nat.zero_sub]
                funext a
                by_cases h : a = x.account.val
                · subst h; simp [invAs_out v _ out_of]
                · simp [h]
            rintro v2 ⟨v2len, v2Ok, v2_eq⟩
            step with alloc.vec.Vec.push_spec out _ space as ⟨o2, o2_eq⟩
            have D : Returns.distributions (wrappers w) (past59At (date born)) abroad resident (invAs v)
                [(paymentAs who x, treatyItem (.Pensions u per))] =
                ([distribution d], Function.update (invAs v) x.account.val (invAs v x.account.val -
                  (distribution d).excluded)) := by
              rw [dRead]
              simp [Returns.distributions, paymentAs, flow, hf, treatyItem]
            refine ⟨by simp [o2_eq], v2len, v2Ok, ?_, ?_, ?_, ?_⟩
            · intro d dmem
              rw [o2_eq, List.mem_append, List.mem_singleton] at dmem
              rcases dmem with m | rfl
              · exact outOk d m
              · exact dSmall
            · rw [o2_eq, List.map_append, D]
              rfl
            · rw [D, v2_eq]
            · rw [o2_eq, List.map_append, sumOf_append]
              simp [US.sumOf, distribution, d_def]
          | _ =>
            simp [Returns.distributions, paymentAs, flow, hf, treatyItem]
            exact ⟨vOk, outOk⟩
        | Benefits b =>
          step with benefit_spec resident b as ⟨inc, inc_eq⟩
          step as ⟨b1, b1_eq⟩
          by_cases hann : CanadaUS.benefit resident (benefit b) = .annuity
          · have : b1 = true := by simp_all
            simp only [this, ↓reduceIte]
            step with treaty_source_spec abroad x.amount (.Benefits b) (by simp [treatyItem]) as ⟨s, s_eq⟩
            step with alloc.vec.Vec.push_spec out _ space as ⟨o2, o2_eq⟩
            refine ⟨by simp [o2_eq], vOk, ?_, ?_, ?_, ?_⟩
            · intro d dmem
              rw [o2_eq, List.mem_append, List.mem_singleton] at dmem
              rcases dmem with m | rfl
              · exact outOk d m
              · exact ⟨amount_le, by simp [readers_big], trivial⟩
            · rw [o2_eq, List.map_append]
              simp [Returns.distributions, treatyItem, hann, distribution, plan, s_eq, category, US.category, paymentAs]
            · simp [Returns.distributions, treatyItem, hann]
            · rw [o2_eq, List.map_append, sumOf_append]
              simp [US.sumOf, distribution]
          · have : b1 = false := by simp_all
            simp [this, Returns.distributions, treatyItem, hann]
            exact ⟨vOk, outOk⟩
        | _ =>
          simp [Returns.distributions, treatyItem]
          exact ⟨vOk, outOk⟩
      · rintro ⟨out1, v1⟩ ⟨len1, vlen1, vOk1, outOk1, out1_eq, v1_eq, sum1⟩
        simp only at len1 vlen1 vOk1 outOk1 out1_eq v1_eq sum1
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, by omega, by omega, vOk1, outOk1, ?_, ?_, ?_, by omega⟩
        · rw [i1_eq, take, distributions_append, out1_eq, out_eq, ← v_eq]
        · rw [i1_eq, take, distributions_append, v1_eq, ← v_eq]
        · rw [i1_eq, ptake]
          simp only [total, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil] at sum_le ⊢
          omega
    · have all : i.val = xs.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [all, List.take_of_length_le (by simp)] at out_eq v_eq sum_le
      exact ⟨out_eq, v_eq, outOk, vOk, vlen, sum_le⟩
  · refine ⟨by simp, by simp, by simp [inv1_eq], by simpa [inv1_eq] using invOk, by simp, ?_, ?_, ?_⟩
    · simp [distributions_nil]
    · simp [distributions_nil]
      unfold invAs nums
      rw [inv1_eq]
    · simp [US.sumOf]


/-! ## What a US return adds up -/

/-- The totals at a list of places in `each`. -/
def totalsAt (each : alloc.vec.Vec taxes.us.Totals) (l : List Usize) : List US.Totals :=
  l.filterMap fun m => each.val[m.val]?.map totals

theorem usTotalsWithin_of_add {n : ℕ} {t u : US.Totals} (h : usTotalsWithin n (t.add u)) :
    usTotalsWithin n t ∧ usTotalsWithin n u := by
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l, m, o, fx⟩ := h
  simp only [US.Totals.add, US.Capital.add, US.Capital.gains] at a b c d e f g i j k l m o fx
  exact ⟨⟨by omega, by omega, by unfold US.Capital.gains; omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun c s => by have := k c s; omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by unfold US.Capital.gains; omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun c s => by have := k c s; omega, by omega, by omega, by omega, by omega⟩⟩

theorem foldr_add_append (l m : List US.Totals) :
    (l ++ m).foldr US.Totals.add US.Totals.zero = (l.foldr US.Totals.add US.Totals.zero).add (m.foldr US.Totals.add US.Totals.zero) := by
  induction l with
  | nil => simp [US.Totals.zero_add]
  | cons t rest ih => simp only [List.cons_append, List.foldr_cons, ih, US.Totals.add_assoc]

/-- **The totals of the members' years from the `i`th on** (`US.totals`),
their sum within `big`. -/
@[step]
theorem totals_of_spec (each : alloc.vec.Vec taxes.us.Totals) (members : alloc.vec.Vec Usize)
    (inRange : ∀ m ∈ members.val, m.val < each.length)
    (fits : usTotalsWithin big ((totalsAt each members.val).foldr US.Totals.add US.Totals.zero)) :
    ∀ i : Usize, taxes.returns.totals_of each members i ⦃ r =>
      totals r = (totalsAt each (members.val.drop i.val)).foldr US.Totals.add US.Totals.zero ⦄ := by
  intro i
  induction h : members.length - i.val generalizing i with
  | zero =>
    rw [taxes.returns.totals_of]
    have : ¬ i < alloc.vec.Vec.len members := by scalar_tac
    simp only [this, ↓reduceIte]
    have : members.val.drop i.val = [] := by simp; scalar_tac
    step as ⟨z, z_eq⟩
    simp [this, totalsAt, z_eq]
  | succ n ih =>
    rw [taxes.returns.totals_of]
    have lt : i.val < members.length := by omega
    have : i < alloc.vec.Vec.len members := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨m, m_eq⟩
    have mlt : m.val < each.length := inRange m (by rw [m_eq]; exact List.getElem_mem _)
    step with alloc.vec.Vec.index_usize_spec _ _ mlt as ⟨t, t_eq⟩
    step as ⟨i1, i1_eq⟩
    step with ih i1 (by rw [i1_eq]; omega) as ⟨rest, rest_eq⟩
    rw [i1_eq] at rest_eq
    have drop : totalsAt each (members.val.drop i.val) = totals t :: totalsAt each (members.val.drop (i.val + 1)) := by
      rw [List.drop_eq_getElem_cons (by simpa using lt), ← m_eq]
      simp [totalsAt, List.getElem?_eq_getElem (show m.val < each.val.length by simpa using mlt), t_eq]
    have whole : usTotalsWithin big ((totalsAt each (members.val.drop i.val)).foldr US.Totals.add US.Totals.zero) := by
      have := fits
      rw [← List.take_append_drop i.val members.val] at this
      simp only [totalsAt, List.filterMap_append] at this
      rw [foldr_add_append] at this
      exact (usTotalsWithin_of_add this).2
    rw [drop, List.foldr_cons] at whole
    obtain ⟨ht, hrest⟩ := usTotalsWithin_of_add whole
    rw [← rest_eq] at hrest
    step with us_add_spec t rest ht hrest as ⟨r, r_eq⟩
    rw [r_eq, rest_eq, drop, List.foldr_cons]

/-! ## What a US return counts of income arising in the US -/

theorem sumOf_partUS (ds : List US.Distribution) :
    US.sumOf ds usPartUS = total (ds.filter (·.source = .us)) US.Distribution.taxable := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    simp only [US.sumOf, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
    have : usPartUS d = if d.source = .us then d.taxable else 0 := rfl
    rw [this]
    split <;> simp_all [total_cons]

/-- **What a US return counts of a member's income of each kind arising in
the US** (`Returns.usFromUS`). -/
@[step]
theorem us_from_us_spec (m : taxes.us.Received) (ds : usDistributionsWithin big m.distributions)
    (pensions : m.income.pensions.us.val ≤ big) :
    taxes.returns.us_from_us m ⦃ r => r.wages.val = Returns.usFromUS (received m) .wages ∧
      r.dividends.val = Returns.usFromUS (received m) .dividends ∧
      r.pensions.val = Returns.usFromUS (received m) .pensions ⦄ := by
  unfold taxes.returns.us_from_us
  step with taxable_us_from_spec m.distributions ds 0#usize as ⟨d, d_eq⟩
  have : d.val ≤ big := by
    rw [d_eq]; exact us_sumOf_within ds _ us_partUS_le _
  have : m.income.pensions.us.val + d.val ≤ U128.max := by
    rw [readers_big] at this pensions; scalar_tac
  step as ⟨p, p_eq⟩
  simp [Returns.usFromUS, received, income, amounts, perSource, p_eq, d_eq, sumOf_partUS]


/-! ## A person's year as a US return reads it -/

theorem amount_itemsAs_le {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment)
    (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (pick : Payment P ℕ Item × CanadaUS.Item → Bool) :
    Returns.amount (itemsAs who paid xs) pick ≤ total (pairsOf paid xs.val) (·.1) := by
  have := amount_drop_le who paid xs 0 pick
  simpa [itemsAs] using this

/-- **A person's year as a US return reads it** (`Returns.usReceived`): its
qualified dividends within its dividends and its deferrals within its wages
(`receivedValid`), so the reading clamps nothing, and every amount within
`big` (`usReceivedWithin`). -/
@[step]
theorem us_received_spec {P : Type} (who : Usize → P) (g : Given P ℕ) (pp : P) (input : taxes.returns.Input)
    (p : Usize) (person : taxes.returns.Person) (hperson : input.people.val[p.val]? = some person)
    (fx : (-g.usCurrency ⟨input.year.val⟩ pp).toNat = person.us_currency_loss.val)
    (fxg : (g.usCurrency ⟨input.year.val⟩ pp).toNat = person.us_currency_gain.val)
    (fxSmall : person.us_currency_loss.val ≤ big ∧ person.us_currency_gain.val ≤ big)
    (sg : (g.usShort ⟨input.year.val⟩ pp).toNat = person.us_short_gain.val)
    (sl : (-g.usShort ⟨input.year.val⟩ pp).toNat = person.us_short_loss.val)
    (stSmall : person.us_short_gain.val ≤ big ∧ person.us_short_loss.val ≤ big)
    (hab : g.abroad pp = person.facts.status.resident_in_canada) (gw : g.wrapper = wrappers input.wrappers)
    (gb : g.born pp = date person.born) (bornOk : dateValid person.born)
    (bornFits : 12 * person.born.year.val + person.born.month.val ≤ big)
    (invOk : ∀ a ∈ person.carried.investment.val, a.val ≤ big) (xs : alloc.vec.Vec (Usize × taxes.treaty.Item))
    (ok : placed input.paid xs) (fits : total (pairsOf input.paid xs.val) (·.1) ≤ big)
    (paidOk : ∀ x ∈ input.paid.val, paymentOk x) (gain : I128) (gainAt : taxes.Source) (contributed : U128)
    (gainMin : I128.min < gain.val) (gainOk : gain.val.natAbs ≤ big) (contributedOk : contributed.val ≤ big)
    (lossesOk : person.carried.us_losses.short.val ≤ big ∧ person.carried.us_losses.long.val ≤ big)
    (cash : U128) (cashOk : cash.val ≤ big) :
    taxes.returns.us_received input p xs gain gainAt contributed cash ⦃ r =>
      receivedValid r ∧ usReceivedWithin big r ∧
      received r = Returns.usReceived g (year := ⟨input.year.val⟩) pp (itemsAs who input.paid xs) gain.val
        (source gainAt) (invAs person.carried.investment) contributed.val person.carried.sponsor_wages.val
        (losses person.carried.us_losses) cash.val ⦄ := by
  unfold taxes.returns.us_received
  obtain ⟨plt, hp⟩ := List.getElem?_eq_some_iff.mp hperson
  step with alloc.vec.Vec.index_usize_spec _ _ (by simpa using plt) as ⟨q, q_eq⟩
  have : q = person := by rw [q_eq]; exact hp
  subst this
  have hres : (g.facts pp).status.residentInCanada = q.facts.status.resident_in_canada := hab
  step with us_income_sources_spec who input.paid g pp _ hab xs .Wages ok fits as ⟨a, a_eq⟩
  step with us_income_sources_spec who input.paid g pp _ hab xs .Interest ok fits as ⟨b, b_eq⟩
  step with us_income_sources_spec who input.paid g pp _ hab xs .Dividends ok fits as ⟨c, c_eq⟩
  step with to_nat_spec gain as ⟨gn, gn_eq⟩
  have : gn.val ≤ big := by rw [gn_eq]; omega
  step with gain_sources_spec gn gainAt as ⟨gs, gs_eq⟩
  step with us_income_sources_spec who input.paid g pp _ hab xs .Pensions ok fits as ⟨e, e_eq⟩
  step with us_income_sources_spec who input.paid g pp _ hab xs .Benefits ok fits as ⟨f, f_eq⟩
  step with us_qualified_from_spec who input.paid g pp _ hab xs .Us ok fits 0#usize as ⟨q0, q0_eq⟩
  step with us_qualified_from_spec who input.paid g pp _ hab xs .Canada ok fits 0#usize as ⟨q1, q1_eq⟩
  step with us_qualified_from_spec who input.paid g pp _ hab xs .Resourced ok fits 0#usize as ⟨q2, q2_eq⟩
  step with deferred_sources_spec who input.paid g pp _ hab input.wrappers gw xs .Elective ok fits as ⟨de, de_eq⟩
  step with deferred_sources_spec who input.paid g pp _ hab input.wrappers gw xs .Governmental ok fits as ⟨dg, dg_eq⟩
  step with distributions_spec who input.paid input.wrappers q.born bornOk bornFits _ _ q.carried.investment invOk xs
    ok fits paidOk as ⟨ds, inv', ds_eq, inv_eq, dsOk, _, _, dsSum⟩
  step with us_benefits_from_spec who input.paid _ xs ok fits 0#usize as ⟨bn, bn_eq⟩
  step as ⟨ag, ag_eq⟩
  step with loss_spec gain gainMin as ⟨ls, ls_eq⟩
  have hq : ∀ s, amounts ⟨q0, q1, q2⟩ s = Returns.usQualified g pp (itemsAs who input.paid xs) s := by
    intro s
    cases s
    · simp only [amounts, perSource]; rw [q0_eq]; rfl
    · simp only [amounts, perSource]; rw [q1_eq]; rfl
    · simp only [amounts, perSource]; rw [q2_eq]; rfl
  have inc_le : ∀ k s, Returns.usIncome g pp (itemsAs who input.paid xs) k s ≤ big :=
    fun _ _ => le_trans (amount_itemsAs_le who input.paid xs _) fits
  have src : ∀ (x : taxes.PerSource U128) (F : Source → ℕ), (∀ s, amounts x s = F s) → (∀ s, F s ≤ big) →
      usSourcesWithin big x := by
    intro x F h le
    refine ⟨?_, ?_, ?_⟩
    · have := h .us; have := le .us; simp only [amounts, perSource] at *; omega
    · have := h .canada; have := le .canada; simp only [amounts, perSource] at *; omega
    · have := h .resourced; have := le .resourced; simp only [amounts, perSource] at *; omega
  refine ⟨?_, ?_, ?_⟩
  · intro s
    show amounts ⟨q0, q1, q2⟩ s ≤ amounts c s ∧ amounts de s + amounts dg s ≤ amounts a s
    rw [hq s, c_eq s, de_eq s, dg_eq s, a_eq s]
    exact ⟨Returns.usQualified_le g pp _ s, Returns.deferredInto_le g pp _ s⟩
  · refine ⟨⟨src a _ a_eq (inc_le _), src b _ b_eq (inc_le _), src c _ c_eq (inc_le _),
      src gs _ gs_eq (fun s => by split <;> omega), src e _ e_eq (inc_le _), src f _ f_eq (inc_le _)⟩,
      ⟨dsOk, le_trans dsSum fits⟩, ?_, by simp, contributedOk, by rw [ls_eq]; omega, lossesOk.1, lossesOk.2, cashOk,
        fxSmall.1, fxSmall.2, stSmall.1, stSmall.2⟩
    show bn.val ≤ big
    rw [bn_eq]
    have := amount_drop_le who input.paid xs 0 (fun e => socialSecurityOf q.facts.status.resident_in_canada e.2)
    simp only [List.drop_zero] at this ⊢
    omega
  · simp only [received, Returns.usReceived]
    congr 1
    · simp only [income]
      congr 1
      funext k s
      cases k <;> simp [a_eq, b_eq, c_eq, gs_eq, gn_eq, e_eq, f_eq]
    · funext s
      show min (amounts ⟨q0, q1, q2⟩ s) (amounts c s) = _
      rw [hq s, c_eq s]
      exact Nat.min_eq_left (Returns.usQualified_le g pp _ s)
    · funext k s
      have := Returns.deferredInto_le g pp (itemsAs who input.paid xs) s
      cases k
      · show min (amounts de s) (amounts a s) = _
        rw [de_eq s, a_eq s]
        simp only [deferring, readers_kind_wages] at this ⊢
        omega
      · show min (amounts dg s) (amounts a s - min (amounts de s) (amounts a s)) = _
        rw [de_eq s, dg_eq s, a_eq s]
        simp only [deferring, readers_kind_wages] at this ⊢
        omega
    · rw [ds_eq, Returns.distributionsOf, gw, past59_eq, gb, hab, hres]
    · rw [bn_eq, hres]
      rfl
    · rw [ag_eq, Given.age, gb]
    · exact fx.symm
    · exact fxg.symm
    · exact hab.symm
    · exact sg.symm
    · exact sl.symm


/-! ## The specification's forms, and the bounds callers need -/

/-- **What a country taxes of a record of gains** is `TaxTreatment.taxed`'s,
for a treatment of the year whose shelters are the Rust's. -/
theorem taxed_treatment_spec {P S R : Type} (year : U128) (t : TaxTreatment ⟨year.val⟩ P Wrapper S R)
    (s : taxes.Shelters) (sh : t.shelters = shelters s) (w : alloc.vec.Vec taxes.Wrapper)
    (rs : alloc.vec.Vec taxes.Realized) (small : (rs.val.map fun r => r.gain.val.natAbs).sum ≤ big) :
    taxes.returns.taxed year s w rs 0#usize ⦃ r => r.val = t.taxed (wrappers w) (rs.val.map realized) ⦄ := by
  have := taxed_spec year s w rs small 0#usize
  rw [taxed_eq_taxedIn, sh]
  simpa using this

/-- What a country taxes of a record is at most the record's gains and losses. -/
theorem taxed_natAbs_le {year : TaxYear} {P S R : Type} (t : TaxTreatment year P Wrapper S R) (wr : ℕ → Wrapper)
    (rs : List (Realized ℕ)) : (t.taxed wr rs).natAbs ≤ (rs.map fun r => r.gain.natAbs).sum :=
  taxedIn_natAbs_le _ _ _ _

theorem finEnum_toList_fin (n : ℕ) : FinEnum.toList (Fin n) = List.finRange n := by
  have nd : (List.finRange n).dedup = List.finRange n := List.Nodup.dedup (List.nodup_finRange n)
  apply List.ext_getElem
  · simp [FinEnum.toList]
  · intro i h1 h2
    simp only [FinEnum.toList, List.getElem_map, List.getElem_finRange]
    show (List.finRange n).dedup.get _ = _
    simp [List.get_eq_getElem, List.getElem_of_eq nd]

theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem filterMap_person_map {n : ℕ} (r : List Usize) (all : ∀ x ∈ r, x.val < n) :
    (r.filterMap (person n)).map Fin.val = r.map (·.val) := by
  induction r with
  | nil => rfl
  | cons x rest ih =>
    have hx := all x List.mem_cons_self
    rw [List.filterMap_cons, show person n x = some ⟨x.val, hx⟩ by simp [person, hx]]
    simp [ih fun y m => all y (List.mem_cons_of_mem _ m)]

/-- **Whom a country files for** (`Returns.filers`): the Rust's filers, read
among `n` people, when the Rust's test of each person is the
specification's. -/
theorem filers_read {n : ℕ} {year : TaxYear} {A R : Type} (g : Given (Fin n) A)
    (t : TaxTreatment year (Fin n) Wrapper Status R) (paidS : Fin n → List (Payment (Fin n) A Item))
    (gainS : Fin n → ℤ) (us : Bool) (F : ℕ → Bool)
    (hF : ∀ p : Fin n, F p.val = ((t.view (g.facts p)).taxes && (!(paidS p).isEmpty || gainS p != 0 ||
      ((g.facts p).member && (t.view (g.facts p)).spouse.isSome || us && (g.usCurrency year p != 0 || g.usShort year p != 0)))))
    (r : List Usize) (hr : r.map (·.val) = (List.range n).filter F) :
    r.filterMap (person n) = Returns.filers g t paidS gainS us := by
  have all : ∀ x ∈ r, x.val < n := by
    intro x m
    have : x.val ∈ (List.range n).filter F := by rw [← hr]; exact List.mem_map_of_mem m
    simpa using (List.mem_filter.mp this).1
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [filterMap_person_map r all, hr, Returns.filers, finEnum_toList_fin, ← map_val_finRange, List.filter_map]
  congr 1
  apply List.filter_congr
  intro p _
  simp [hF p, Bool.or_assoc]

theorem total_sum_comm {α β : Type} (l : List α) (K : List β) (f : β → α → ℕ) :
    (K.map fun k => total l (f k)).sum = total l (fun e => (K.map fun k => f k e).sum) := by
  induction K with
  | nil => simp [total]
  | cons k rest ih => simp only [List.map_cons, List.sum_cons, ih, total_add]

/-- **Canada's taxable income from a person's items is at most twice what
they pay**, with the taxable part of their gain. -/
theorem caBaseAt_total_le {P : Type} (g : Given P ℕ) (p : P) (xs inUSD : List (Payment P ℕ Item × CanadaUS.Item)) (gain : ℕ)
    (gainAt : Source) (deducted : ℕ) :
    (Returns.caBaseAt g p xs inUSD gain gainAt deducted).total ≤ 2 * total xs (·.1.amount) + gain := by
  let ind : Kind → Source → Payment P ℕ Item × CanadaUS.Item → ℕ := fun k s e =>
    if k = .gains then 0 else if e.2.kind = k ∧ Returns.source g p inUSD e.2 = s then Returns.canadaAmount e else 0
  let gk : Kind → Source → ℕ := fun k s =>
    if k = .gains ∧ s = gainAt then gain else 0
  have cell : ∀ k s, (Returns.caBaseAt g p xs inUSD gain gainAt deducted).amount k s ≤ total xs (ind k s) + gk k s := by
    intro k s
    simp only [Returns.caBaseAt, ind, gk]
    by_cases hk : k = .gains
    · subst hk; split <;> simp_all [total]
    · simp only [hk, ↓reduceIte, false_and, Nat.add_zero]
      omega
  have each : ∀ e : Payment P ℕ Item × CanadaUS.Item,
      (Kind.all.map fun k => (Source.all.map fun s => ind k s e).sum).sum ≤ 2 * e.1.amount := by
    intro e
    have := canadaAmount_le e
    simp only [ind]
    generalize e.2.kind = kk
    generalize Returns.source g p inUSD e.2 = ss
    cases kk <;> cases ss <;> simp [Kind.all, Source.all] <;> omega
  have gains : (Kind.all.map fun k => (Source.all.map fun s => gk k s).sum).sum = gain := by
    simp only [gk]
    cases gainAt <;> simp [Kind.all, Source.all]
  calc (Returns.caBaseAt g p xs inUSD gain gainAt deducted).total
      ≤ (Kind.all.map fun k => (Source.all.map fun s => total xs (ind k s) + gk k s).sum).sum := by
        unfold Income.total Income.sum
        simp only [↓reduceIte]
        apply List.sum_le_sum
        intro k _
        apply List.sum_le_sum
        intro s _
        exact cell k s
    _ = total xs (fun e => (Kind.all.map fun k => (Source.all.map fun s => ind k s e).sum).sum) +
          gain := by
        rw [← gains]
        simp only [List.sum_map_add]
        congr 1
        rw [← total_sum_comm]
        congr 1
        refine List.map_congr_left fun k _ => ?_
        rw [total_sum_comm]
    _ ≤ 2 * total xs (·.1.amount) + gain := by
        rw [← total_two]
        have := total_le xs _ _ fun e _ => each e
        omega

theorem caBase_total_le {P : Type} (g : Given P ℕ) (p : P) (xs : List (Payment P ℕ Item × CanadaUS.Item)) (gain : ℕ)
    (gainAt : Source) (deducted : ℕ) :
    (Returns.caBase g p xs gain gainAt deducted).total ≤ 2 * total xs (·.1.amount) + gain := caBaseAt_total_le g p xs xs gain gainAt deducted

/-- What a country reads of a person's items of a kind and source is at most
what they pay. -/
theorem usIncome_le {P : Type} (g : Given P ℕ) (p : P) (xs : List (Payment P ℕ Item × CanadaUS.Item)) (k : Kind)
    (s : Source) : Returns.usIncome g p xs k s ≤ total xs (·.1.amount) :=
  amount_le_total _ _

theorem grossOf_le (paid : alloc.vec.Vec taxes.Payment) (xs : alloc.vec.Vec (Usize × taxes.treaty.Item))
    (item : CanadaUS.Item) : grossOf paid xs item ≤ total (pairsOf paid xs.val) (·.1) := by
  unfold grossOf
  rw [total_filter]
  exact total_le _ _ _ fun e _ => ite_le_self _ _

/-- What `items` reads is at most the payments it reads. -/
theorem total_items_le {P : Type} (g : Given P ℕ) (sh : Wrapper → Bool) (xs : List (Payment P ℕ Item)) :
    total (Returns.items g sh xs) (·.1.amount) ≤ total xs (·.amount) := by
  induction xs with
  | nil => simp [Returns.items, total]
  | cons x rest ih =>
    simp only [Returns.items, List.filterMap_cons] at ih ⊢
    cases (x.read g.wrapper sh) <;> simp [total_cons] at ih ⊢ <;> omega

end Merrillfront.Law.RustTaxes
