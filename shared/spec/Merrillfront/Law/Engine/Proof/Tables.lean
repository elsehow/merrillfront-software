module

public import Merrillfront.Law.Engine.Proof.Readers
public import Merrillfront.Law.Engine.Proof.Gifts

/-!
# The Rust's tables of a year, person by person

Before it writes any return, the Rust computes, for each person in turn, the
steps of `Returns.assemble` that are one person's (`year1`, in `returns.rs`):
the places of their payments in the year and what each country reads of them,
each country's gain, the US tax on their income arising in the US
(`us_tax`), what the US would tax a non-citizen on it (`at_source`),
Canada's return as filed, where their gain arises, the treaty's credits on
each kind, and Canada's tax on each category's income from each source.
Here each table is proved to be the specification's stage of the same name
(`Stages`), for every person (`TablesRep`, `year1_spec`).

**Bounds.** Every amount the Rust adds or multiplies is bounded from the
input's being small (`Engine.Input.Small`): what was paid to a person, their
gains, what they carry, the figures (`small_*`). A member's year is then at
most 2⁵⁰ in each amount (`received_within`), so a return of one or two
members reads at most `big` (`groupTotals_within`). Canada's tax on a person
can be far more than `big`, because BC's minimum tax is the federal additional
tax scaled by BC's appropriate percentage over the federal one, which the
figures do not bound; it is at most 2⁷⁵ (`canadaTax_le`), and Canada's tax
on each category's income from each source at most 2⁷⁶.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-! ## Lists -/

theorem total_le_of_mem {α : Type} {l : List α} {a : α} (f : α → ℕ) (h : a ∈ l) : f a ≤ total l f := by
  induction l with
  | nil => cases h
  | cons b rest ih =>
    rw [total_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem total_filter_le {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) : total (l.filter p) f ≤ total l f := by
  rw [total_filter]
  exact total_le _ _ _ fun _ _ => ite_le_self _ _

/-! ## What a small input bounds -/

section Small

variable {x : taxes.returns.Input}

theorem input_people (x : taxes.returns.Input) : (input x).people = x.people.length := rfl

theorem bound_eq : Engine.Input.bound = 2 ^ 50 := rfl

/-- Every payment, read among the people. -/
theorem input_paid (hv : InputValid x) (d : Fin x.people.length) :
    (input x).paid = x.paid.val.map (paymentAs (personOr x.people.length d)) :=
  filterMap_payment d x.paid.val hv.payers

theorem mem_input_paid (hv : InputValid x) {y : taxes.Payment} (mem : y ∈ x.paid.val) :
    ∃ d : Fin x.people.length, paymentAs (personOr x.people.length d) y ∈ (input x).paid :=
  ⟨⟨y.person.val, hv.payers y mem⟩, by rw [input_paid hv]; exact List.mem_map_of_mem mem⟩

theorem small_payments (hs : (input x).Small) : total (input x).paid (input x).paymentSize ≤ 2 ^ 50 := by
  have := hs.size
  simp only [Engine.Input.size, bound_eq] at this
  omega

/-- **What was paid, added up, is at most 2⁵⁰.** -/
theorem small_paid_total (hs : (input x).Small) : total (input x).paid (·.amount) ≤ 2 ^ 50 :=
  le_trans (total_le _ _ _ fun y _ => by unfold Engine.Input.paymentSize; omega) (small_payments hs)

/-- What was paid to and from one person in the year. -/
theorem small_paidTo (hs : (input x).Small) (p : Fin (input x).people) :
    total (Returns.paidTo (input x).year (input x).paid p) (·.amount) ≤ 2 ^ 50 :=
  le_trans (total_filter_le _ _ _) (small_paid_total hs)

theorem small_person (hs : (input x).Small) (p : Fin (input x).people) :
    total ((input x).usGains p) (·.gain.natAbs) + total ((input x).canadaGains p) (·.gain.natAbs) +
      Engine.Input.carrySize ((input x).carried p) + (input x).withheld p +
        (input x).usCurrencyLoss p + (input x).usCurrencyGain p +
          (input x).usShortGain p + (input x).usShortLoss p ≤ 2 ^ 50 := by
  have := hs.size
  simp only [Engine.Input.size, bound_eq] at this
  have := total_le_of_mem (fun p => total ((input x).usGains p) (·.gain.natAbs) +
    total ((input x).canadaGains p) (·.gain.natAbs) + Engine.Input.carrySize ((input x).carried p) +
      (input x).withheld p + (input x).usCurrencyLoss p + (input x).usCurrencyGain p +
        (input x).usShortGain p + (input x).usShortLoss p) (List.mem_finRange p)
  omega

theorem small_currency (hs : (input x).Small) (p : Fin x.people.length) :
    (x.people.val[p.val]'(by simp)).us_currency_loss.val ≤ 2 ^ 50 ∧
    (x.people.val[p.val]'(by simp)).us_currency_gain.val ≤ 2 ^ 50 := by
  show (input x).usCurrencyLoss p ≤ _ ∧ (input x).usCurrencyGain p ≤ _
  have := small_person hs p
  omega

theorem small_short (hs : (input x).Small) (p : Fin x.people.length) :
    (x.people.val[p.val]'(by simp)).us_short_gain.val ≤ 2 ^ 50 ∧
    (x.people.val[p.val]'(by simp)).us_short_loss.val ≤ 2 ^ 50 := by
  show (input x).usShortGain p ≤ _ ∧ (input x).usShortLoss p ≤ _
  have := small_person hs p
  omega

theorem natAbs_sum_realized (l : List taxes.Realized) :
    total (l.map realized) (·.gain.natAbs) = (l.map fun r => r.gain.val.natAbs).sum := by
  simp [total, realized, Function.comp_def]

/-- A person's gains and losses in the US's record, added up. -/
theorem small_us_gains (hs : (input x).Small) (p : Fin x.people.length) :
    ((x.people.val[p.val]'(by simp)).us_gains.val.map fun r => r.gain.val.natAbs).sum ≤ 2 ^ 50 := by
  have := small_person hs p
  have h : total ((input x).usGains p) (·.gain.natAbs) = _ := natAbs_sum_realized _
  omega

/-- A person's gains and losses in Canada's record, added up. -/
theorem small_canada_gains (hs : (input x).Small) (p : Fin x.people.length) :
    ((x.people.val[p.val]'(by simp)).canada_gains.val.map fun r => r.gain.val.natAbs).sum ≤ 2 ^ 50 := by
  have := small_person hs p
  have h : total ((input x).canadaGains p) (·.gain.natAbs) = _ := natAbs_sum_realized _
  omega

theorem small_carry (hs : (input x).Small) (p : Fin (input x).people) :
    Engine.Input.carrySize ((input x).carried p) ≤ 2 ^ 50 := by
  have := small_person hs p
  omega

/-- The minimum tax a person carries in, added up. -/
theorem small_minimum (hv : InputValid x) (hs : (input x).Small) (p : Fin x.people.length) :
    (nums (x.people.val[p.val]'(by simp)).carried.minimum).sum ≤ 2 ^ 50 ∧
      ((input x).carried p).minimum.left.sum = (nums (x.people.val[p.val]'(by simp)).carried.minimum).sum := by
  have mem : x.people.val[p.val]'(by simp) ∈ x.people.val := List.getElem_mem _
  have seven := (hv.carried _ mem).2.1
  have eq : ((input x).carried p).minimum.left.sum = (nums (x.people.val[p.val]'(by simp)).carried.minimum).sum := by
    show (years 7 (nums _)).sum = _
    rw [years_eq (by simpa using seven)]
  refine ⟨?_, eq⟩
  have := small_carry hs p
  simp only [Engine.Input.carrySize] at this
  omega

/-- The gifts a person carries in, added up. -/
theorem small_gifts (hv : InputValid x) (hs : (input x).Small) (p : Fin x.people.length) :
    (nums (x.people.val[p.val]'(by simp)).carried.gifts).sum ≤ 2 ^ 50 ∧
      ((input x).carried p).gifts.left.sum = (nums (x.people.val[p.val]'(by simp)).carried.gifts).sum := by
  have mem : x.people.val[p.val]'(by simp) ∈ x.people.val := List.getElem_mem _
  have five := (hv.carried _ mem).2.2
  have eq : ((input x).carried p).gifts.left.sum = (nums (x.people.val[p.val]'(by simp)).carried.gifts).sum := by
    show (years 5 (nums _)).sum = _
    rw [years_eq (by simpa using five)]
  refine ⟨?_, eq⟩
  have := small_carry hs p
  simp only [Engine.Input.carrySize] at this
  omega

theorem small_rrspRoom (hs : (input x).Small) (p : Fin x.people.length) :
    (x.people.val[p.val]'(by simp)).carried.rrsp_room.val ≤ 2 ^ 50 := by
  have := small_carry hs p
  simp only [Engine.Input.carrySize] at this
  show ((input x).carried p).rrspRoom ≤ _
  omega

/-- The capital losses a person carries in, in each country. -/
theorem small_losses (hs : (input x).Small) (p : Fin x.people.length) :
    (x.people.val[p.val]'(by simp)).carried.us_losses.short.val ≤ 2 ^ 50 ∧
      (x.people.val[p.val]'(by simp)).carried.us_losses.long.val ≤ 2 ^ 50 ∧
      (x.people.val[p.val]'(by simp)).carried.canada_losses.val ≤ 2 ^ 50 := by
  have := small_carry hs p
  simp only [Engine.Input.carrySize, US.Losses.total] at this
  show ((input x).carried p).usLosses.short ≤ _ ∧ ((input x).carried p).usLosses.long ≤ _ ∧
    ((input x).carried p).canadaLosses ≤ _
  omega

theorem small_sponsorWages (hs : (input x).Small) (p : Fin x.people.length) :
    (x.people.val[p.val]'(by simp)).carried.sponsor_wages.val ≤ 2 ^ 50 := by
  have := small_carry hs p
  simp only [Engine.Input.carrySize] at this
  show ((input x).carried p).sponsorWages ≤ _
  omega

/-- Each investment a person carries in. -/
theorem small_investment (hs : (input x).Small) (p : Fin x.people.length) :
    ∀ a ∈ (x.people.val[p.val]'(by simp)).carried.investment.val, a.val ≤ big := by
  intro a mem
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
  have := hs.investment p i
  have h : ((input x).carried p).investment i = (x.people.val[p.val]'(by simp)).carried.investment.val[i].val := by
    show (nums _).getD i 0 = _
    simp [nums, lt]
  rw [h, bound_eq] at this
  have : (2 : ℕ) ^ 50 ≤ big := by simp [big]
  omega

theorem small_born (hv : InputValid x) (hs : (input x).Small) (p : Fin x.people.length) :
    12 * (x.people.val[p.val]'(by simp)).born.year.val + (x.people.val[p.val]'(by simp)).born.month.val ≤ big := by
  have year : (x.people.val[p.val]'(by simp)).born.year.val < 2 ^ 32 := by
    have := hs.born p
    rwa [show (input x).born p = date (x.people.val[p.val]'(by simp)).born from rfl, date_year] at this
  have mem : x.people.val[p.val]'(by simp) ∈ x.people.val := List.getElem_mem _
  have := (hv.born _ mem).2.1
  simp only [big]
  omega

/-- What the distributions read of each payment. -/
theorem small_paymentOk (hv : InputValid x) (hs : (input x).Small) : ∀ y ∈ x.paid.val, paymentOk y := by
  intro y mem
  obtain ⟨d, dmem⟩ := mem_input_paid hv mem
  have year := hs.dates _ dmem
  simp only [paymentAs, date_year] at year
  have ok := hv.dates y mem
  refine ⟨ok, by simp only [big]; have := ok.2.1; omega, fun worth hw => ?_⟩
  have := le_trans (total_le_of_mem _ dmem) (small_payments hs)
  simp only [Engine.Input.paymentSize, paymentAs, hw, flow] at this
  simp only [big]
  omega

/-- The US figures, each at most `big`. -/
theorem small_usFigures (hs : (input x).Small) : usFiguresSmall x.us_figures := by
  have h := hs.us
  have b : (2 : ℕ) ^ 50 ≤ big := by simp [big]
  simp only [Engine.Input.usSmall, bound_eq] at h
  have l := (h .joint).2.2.2.2.2.2.2.2
  refine ⟨fun f => ?_, fun f => ?_, ?_, fun f => ?_, fun f => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have := (h f).2.2.2.1; rw [show (input x).usFigures = figures x.us_figures from rfl, us_figures_basic] at this; omega
  · have := (h f).2.2.2.2.1; rw [show (input x).usFigures = figures x.us_figures from rfl, us_figures_aged] at this
    omega
  · have := (h .joint).2.2.2.2.2.2.2.1; exact le_trans this b
  · have := (h f).2.2.2.2.2.1
    rw [show (input x).usFigures = figures x.us_figures from rfl, us_figures_exemption] at this
    exact le_trans this b
  · have := (h f).2.2.2.2.2.2.1
    rw [show (input x).usFigures = figures x.us_figures from rfl, us_figures_exemption] at this
    exact le_trans this b
  · exact le_trans l.1 b
  · exact le_trans l.2.1 b
  · exact le_trans l.2.2.1 b
  · exact le_trans l.2.2.2.2.1 b
  · exact le_trans l.2.2.2.2.2 b

theorem small_part (p : taxes.canada.Part) (ok : partOk p) (h : Engine.Input.partSmall (part p)) : PartSmall p := by
  have b : (2 : ℕ) ^ 50 ≤ big := by simp [big]
  obtain ⟨sch, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨o1, o2⟩, ⟨e1, e2⟩⟩ := h
  simp only [bound_eq] at *
  refine ⟨ok, fun w mem => ?_, le_trans h1 b, le_trans h2 b, le_trans h3 b, le_trans h4 b, le_trans h5 b,
    le_trans h6 b, le_trans h7 b, le_trans h8 b, le_trans h9 b, le_trans h10 b, o1, ?_, e1, ?_⟩
  · have := sch (band w) (by simp only [part, schedule]; exact List.mem_map_of_mem mem)
    rw [bound_eq] at this
    exact le_trans this b
  · have : max p.other_credit.den.val 1 ≤ 2 ^ 20 := o2
    omega
  · have : max p.eligible_credit.den.val 1 ≤ 2 ^ 20 := e2
    omega

/-- Canada's figures, each at most `big`. -/
theorem small_canadaRates (hv : InputValid x) (hs : (input x).Small) : RatesSmall x.canada_rates := by
  have b : (2 : ℕ) ^ 50 ≤ big := by simp [big]
  obtain ⟨h1, hf, hp, h2, h3, h4, h5, h6, h7⟩ := hs.canada
  simp only [bound_eq] at *
  exact ⟨hv.canada, le_trans h1 b, small_part _ hv.canada.1 hf, small_part _ hv.canada.2.1 hp, le_trans h2 b,
    le_trans h3 b, le_trans h4 b, le_trans h5 b, le_trans h6 b, le_trans h7 b⟩

end Small

/-! ## A member's year, and a return's -/

theorem distributions_amount_le {P : Type} (wr : ℕ → Wrapper) (p59 : Date → Bool) (ab res : Bool)
    (xs : List (Payment P ℕ Item × CanadaUS.Item)) :
    ∀ inv : ℕ → ℕ, total (Returns.distributions wr p59 ab res inv xs).1 (·.amount) ≤ total xs (·.1.amount) := by
  induction xs with
  | nil => intro inv; simp [Returns.distributions, total]
  | cons e rest ih =>
    intro inv
    obtain ⟨y, item⟩ := e
    rw [total_cons]
    unfold Returns.distributions
    split
    · simp only [total_cons]
      exact Nat.add_le_add_left (ih _) _
    · split
      · simp only [total_cons]
        exact Nat.add_le_add_left (ih _) _
      · exact le_trans (ih _) (Nat.le_add_left _ _)
    · exact le_trans (ih _) (Nat.le_add_left _ _)

/-- **A member's year is at most `m` in each amount** when what they were
paid, their gain and their contribution each are. -/
theorem received_within {P : Type} {year : TaxYear} (g : Given P ℕ) (pp : P) (r : taxes.us.Received)
    (xs : List (Payment P ℕ Item × CanadaUS.Item)) (gain : ℤ) (gainAt : Source) (inv : ℕ → ℕ)
    (contributed sw : ℕ) (lc : US.Losses) (cash : ℕ) (hb : usReceivedWithin big r)
    (heq : received r = Returns.usReceived g (year := year) pp xs gain gainAt inv contributed sw lc cash)
    {m : ℕ} (hxs : total xs (·.1.amount) ≤ m) (hg : gain.natAbs ≤ m) (hc : contributed ≤ m)
    (hl : lc.short ≤ m ∧ lc.long ≤ m) (hcash : cash ≤ m)
    (fx : (-g.usCurrency year pp).toNat ≤ m ∧ (g.usCurrency year pp).toNat ≤ m)
    (st : (g.usShort year pp).toNat ≤ m ∧ (-g.usShort year pp).toNat ≤ m) : usReceivedWithin m r := by
  have inc : ∀ k s, (income r.income).amount k s ≤ m := by
    intro k s
    have h : (income r.income).amount k s =
        (Returns.usReceived g (year := year) pp xs gain gainAt inv contributed sw lc cash).income.amount k s :=
      congrArg (fun m => m.income.amount k s) heq
    rw [h]
    simp only [Returns.usReceived]
    split
    · split <;> omega
    · exact le_trans (usIncome_le g pp xs k s) hxs
  have hd : r.distributions.val.map distribution =
      (Returns.usReceived g (year := year) pp xs gain gainAt inv contributed sw lc cash).distributions :=
    congrArg US.Received.distributions heq
  have hben : r.benefits.val = (Returns.usReceived g (year := year) pp xs gain gainAt inv contributed sw lc cash).benefits :=
    congrArg US.Received.benefits heq
  have hloss : r.loss.val = (-gain).toNat := congrArg US.Received.loss heq
  have hcarried : losses r.carried = lc := congrArg US.Received.carried heq
  simp only [losses] at hcarried
  obtain ⟨hcs, hcl⟩ := hcarried
  obtain ⟨hls, hll⟩ := hl
  have hex : r.exempt_interest.val = 0 := congrArg US.Received.exemptInterest heq
  have hcon : r.contribution.val = contributed := congrArg US.Received.contribution heq
  have hcashr : r.cash.val = cash := congrArg US.Received.cash heq
  have loss : r.currency_loss.val = (-g.usCurrency year pp).toNat := congrArg US.Received.currencyLoss heq
  have gain : r.currency_gain.val = (g.usCurrency year pp).toNat := congrArg US.Received.currencyGain heq
  have shortGain : r.short_gain.val = (g.usShort year pp).toNat := congrArg US.Received.shortGain heq
  have shortLoss : r.short_loss.val = (-g.usShort year pp).toNat := congrArg US.Received.shortLoss heq
  refine ⟨⟨⟨inc .wages .us, inc .wages .canada, inc .wages .resourced⟩,
    ⟨inc .interest .us, inc .interest .canada, inc .interest .resourced⟩,
    ⟨inc .dividends .us, inc .dividends .canada, inc .dividends .resourced⟩,
    ⟨inc .gains .us, inc .gains .canada, inc .gains .resourced⟩,
    ⟨inc .pensions .us, inc .pensions .canada, inc .pensions .resourced⟩,
    ⟨inc .benefits .us, inc .benefits .canada, inc .benefits .resourced⟩⟩, ⟨hb.distributions.1, ?_⟩, ?_, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · show total (r.distributions.val.map distribution) (·.amount) ≤ m
    rw [hd]
    exact le_trans (distributions_amount_le _ _ _ _ xs inv) hxs
  · rw [hben]
    exact le_trans (amount_le_total xs _) hxs

theorem usTotalsWithin_zero : usTotalsWithin 0 US.Totals.zero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp [US.Totals.zero, US.Capital.gains]

/-- Totals each at most `T`, added up. -/
theorem usTotalsWithin_foldr {T : ℕ} :
    ∀ ts : List US.Totals, (∀ t ∈ ts, usTotalsWithin T t) →
      usTotalsWithin (ts.length * T) (ts.foldr US.Totals.add US.Totals.zero)
  | [], _ => by simpa using usTotalsWithin_zero
  | t :: rest, h => by
    have := (h t List.mem_cons_self).add (usTotalsWithin_foldr rest fun u m => h u (List.mem_cons_of_mem _ m))
    rw [List.foldr_cons, List.length_cons]
    exact this.mono (le_of_eq (by ring))

/-- What one member's year adds to a return, for a member whose year is at
most 2⁵⁰ in each amount. -/
def memberBound : ℕ := 16 * 2 ^ 50 + 1

/-- **A return of one or two members reads at most `big`.** -/
theorem groupTotals_within (ts : List US.Totals) (len : ts.length ≤ 2) (h : ∀ t ∈ ts, usTotalsWithin memberBound t) :
    usTotalsWithin big (ts.foldr US.Totals.add US.Totals.zero) :=
  (usTotalsWithin_foldr ts h).mono (by
    have := Nat.mul_le_mul_right memberBound len
    simp only [memberBound, big] at this ⊢
    omega)

/-! ## Canada's tax -/

section CanadaTax

variable (R : Canada.Rates) (X : Canada.Return)

theorem canadaTax_arith {F P Rc FR MT MA AT TX AJ Rg PM AD oas rcv oth el ga don : ℕ}
    (fed : F ≤ max FR MT) (fr : FR ≤ TX) (tax : TX ≤ AJ) (adj : AJ ≤ rcv + oth + el + ga)
    (mt : MT ≤ MA) (am : MA ≤ AT) (at_ : AT ≤ rcv + ga + don)
    (prov : P ≤ Rg + PM) (pr : Rg ≤ TX) (pm : PM ≤ AD * 2001000) (ad : AD ≤ MA)
    (recov : Rc ≤ oas) (oasr : oas ≤ rcv) :
    F + P + Rc ≤ 2001003 * (rcv + oth + el + ga + don) := by
  omega

/-- **Canada's tax on a return is at most about two million times its
income**: BC's minimum tax is the federal additional tax times BC's
appropriate percentage over the federal one, which can be a thousand times a
million. -/
theorem canadaTax_le_income :
    Canada.Return.tax R X ≤
      2001003 * (X.income.received + X.income.other + X.income.eligible + X.income.gains + X.donated) := by
  have adj := adjusted_le_income R X
  have tax := taxable_le_adjusted R X
  have fr : Canada.Return.federalRegular R X ≤ Canada.Return.taxable R X := by
    unfold Canada.Return.federalRegular Canada.Return.regular
    exact le_trans (Nat.sub_le _ _) (beforeForeign_le _ _ _)
  have am := minimumAmount_le R X
  have at_ := adjustedTaxable_le R X
  have mt : Canada.Return.minimumTax R X ≤ Canada.Return.minimumAmount R X := Canada.Return.minimumTax_le _ _
  have ad : Canada.Return.additionalTax R X ≤ Canada.Return.minimumAmount R X := by
    unfold Canada.Return.additionalTax
    split
    · exact Nat.zero_le _
    exact le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
  have fed : Canada.Return.federal R X ≤ max (Canada.Return.federalRegular R X) (Canada.Return.minimumTax R X) := by
    unfold Canada.Return.federal; exact le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
  have pr : Canada.Return.regular R X R.province (X.foreignTax - Canada.Return.federalCredit R X) ≤
      Canada.Return.taxable R X :=
    le_trans (Nat.sub_le _ _) (beforeForeign_le _ _ _)
  have share := provincialShare_le R
  have pm : Canada.Return.provincialMinimum R X ≤ Canada.Return.additionalTax R X * 2001000 := by
    unfold Canada.Return.provincialMinimum
    split
    · have h := Nat.div_le_div_right (c := 1000) (Nat.mul_le_mul_left (Canada.Return.additionalTax R X) share)
      generalize Canada.Return.additionalTax R X = A at h ⊢
      generalize Canada.Return.provincialShare R = S at h ⊢
      omega
    · exact Nat.zero_le _
  have prov : Canada.Return.provincial R X ≤
      Canada.Return.regular R X R.province (X.foreignTax - Canada.Return.federalCredit R X) +
        Canada.Return.provincialMinimum R X := by
    unfold Canada.Return.provincial; exact le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
  have recov : Canada.Return.recovery R X ≤ X.income.oas := Nat.min_le_left _ _
  have oas : X.income.oas ≤ X.income.received := by simp only [Canada.Income.received]; omega
  unfold Canada.Return.tax
  exact canadaTax_arith fed fr tax adj mt am at_ prov pr pm ad recov oas

end CanadaTax

/-- The bound on Canada's tax on a person of a small input: 2⁷⁵. -/
theorem canadaTax_le (R : Canada.Rates) (i : taxes.canada.Income) (X : Canada.Return) (hX : X.income = canadaIncome i)
    (h : i.employment.val ≤ 2 ^ 50 ∧ i.pension.val ≤ 2 ^ 50 ∧ i.arrangement.val ≤ 2 ^ 50 ∧ i.cpp.val ≤ 2 ^ 50 ∧
      i.oas.val ≤ 2 ^ 50 ∧ i.social_security.val ≤ 2 ^ 50 ∧ i.rrsp.val ≤ 2 ^ 50 ∧ i.rrif.val ≤ 2 ^ 50 ∧
      i.interest.val ≤ 2 ^ 50 ∧ i.eligible.val ≤ 2 ^ 50 ∧ i.other.val ≤ 2 ^ 50 ∧ i.parental_ei.val ≤ 2 ^ 50 ∧ i.gains.val ≤ 2 ^ 50)
    (hdon : X.donated ≤ 2 ^ 50) :
    Canada.Return.tax R X ≤ 2 ^ 75 := by
  have := canadaTax_le_income R X
  rw [hX] at this
  simp only [Canada.Income.received, canadaIncome] at this
  generalize Canada.Return.tax R X = T at this ⊢
  generalize X.donated = D at this hdon
  omega

/-! ## The Rust's small pieces -/

@[step]
theorem from_us_total_spec (f : taxes.returns.FromUs) (fits : f.wages.val + f.dividends.val + f.pensions.val ≤ U128.max) :
    taxes.returns.from_us_total f ⦃ r => r.val = f.wages.val + (f.dividends.val + (f.pensions.val + 0)) ⦄ := by
  unfold taxes.returns.from_us_total
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  step as ⟨r, r_eq⟩
  omega

/-- A foreign tax's part on a basket, for a tax that times the base's total
fits in 128 bits. -/
theorem tax_on_wide_spec (tax : U128) (base : taxes.Income) (c : taxes.us.Category) (s : taxes.Source)
    (small : usIncomeWithin big base) (fits : tax.val * (income base).total ≤ U128.max) :
    taxes.us.tax_on tax base c s ⦃ r => r.val = US.taxOn tax.val (income base) (category c) (source s) ⦄ := by
  unfold taxes.us.tax_on
  step as ⟨x, x_eq⟩
  step as ⟨w, w_eq⟩
  have : tax.val * min x.val w.val ≤ U128.max :=
    le_trans (Nat.mul_le_mul_left _ (by rw [w_eq]; exact Nat.min_le_right _ _)) fits
  step as ⟨r, r_eq⟩
  rw [r_eq, x_eq, w_eq]; rfl

/-- **Canada's tax on a category's income from a source, for §904**
(`canadaPaid`): what is left of it after the treaty's credits on income
arising in the US, and otherwise its part of Canada's tax. -/
theorem canada_paid_sources_at_spec (left : taxes.returns.FromUs) (before : U128) (base : taxes.Income)
    (c : taxes.us.Category) (quote : Option taxes.currency.Quote) (translate : ℕ → ℕ)
    (converted : ∀ amount : U128, amount.val ≤ before.val →
      taxes.returns.credit_amount amount quote ⦃ r => r.val = translate amount.val ⦄) (L : Kind → ℕ) (hw : left.wages.val = L .wages) (hd : left.dividends.val = L .dividends)
    (hp : left.pensions.val = L .pensions) (small : usIncomeWithin big base)
    (fits : before.val * (income base).total ≤ U128.max) (leftSmall : left.dividends.val + left.pensions.val ≤ U128.max) :
    taxes.returns.canada_paid_sources left before base c quote ⦃ r => ∀ s, amounts r s =
      if s = .us then total (Returns.fromUS.filter (US.category · = category c)) L
      else translate (US.taxOn before.val (income base) (category c) s) ⦄ := by
  have on : ∀ s : taxes.Source, taxes.returns.canada_paid_on left before base c s quote ⦃ r => r.val =
      if source s = .us then total (Returns.fromUS.filter (US.category · = category c)) L
      else translate (US.taxOn before.val (income base) (category c) (source s)) ⦄ := by
    intro s
    unfold taxes.returns.canada_paid_on
    step as ⟨b, b_eq⟩
    split
    · rename_i yes
      have hs : source s = .us := by rw [b_eq] at yes; exact of_decide_eq_true yes
      cases c
      · step as ⟨a, a_eq⟩
        step as ⟨r, r_eq⟩
        simp [hs, Returns.fromUS, US.category, category, total, r_eq, a_eq, hd, hp]
      · step as ⟨r, r_eq⟩
        simp [hs, Returns.fromUS, US.category, category, total, r_eq, hw]
    · rename_i no
      have hs : source s ≠ .us := by rw [b_eq] at no; exact fun h => no (decide_eq_true h)
      step with tax_on_wide_spec before base c s small fits as ⟨r, r_eq⟩
      have bound : r.val ≤ before.val := by rw [r_eq]; exact share_le _ _ _
      step with converted r bound as ⟨credit, credit_eq⟩
      simp [hs, r_eq, credit_eq]
  unfold taxes.returns.canada_paid_sources
  step with on .Us as ⟨a, a_eq⟩
  step with on .Canada as ⟨b, b_eq⟩
  step with on .Resourced as ⟨d, d_eq⟩
  intro s
  cases s
  · simpa [amounts, perSource, source] using a_eq
  · simpa [amounts, perSource, source] using b_eq
  · simpa [amounts, perSource, source] using d_eq

theorem canada_paid_sources_spec (left : taxes.returns.FromUs) (before : U128) (base : taxes.Income)
    (c : taxes.us.Category) (L : Kind → ℕ) (hw : left.wages.val = L .wages) (hd : left.dividends.val = L .dividends)
    (hp : left.pensions.val = L .pensions) (small : usIncomeWithin big base)
    (fits : before.val * (income base).total ≤ U128.max) (leftSmall : left.dividends.val + left.pensions.val ≤ U128.max) :
    taxes.returns.canada_paid_sources left before base c none ⦃ r => ∀ s, amounts r s =
      if s = .us then total (Returns.fromUS.filter (US.category · = category c)) L
      else US.taxOn before.val (income base) (category c) s ⦄ := by
  exact canada_paid_sources_at_spec left before base c none id (by intro a _; simp) L hw hd hp small fits leftSmall

theorem sale_at_home_wide_spec (usPerson homeAbroad : Bool) (gain paid : U128) (fits : 10 * paid.val ≤ U128.max) :
    taxes.us.sale_at_home usPerson homeAbroad gain paid ⦃ r => r = US.saleAtHome usPerson homeAbroad gain.val paid.val ⦄ := by
  unfold taxes.us.sale_at_home
  cases homeAbroad <;> cases usPerson <;> simp [US.saleAtHome]
  step as ⟨i, i_eq⟩
  simp [i_eq]

theorem at_home_wide_spec (homeAbroad : Bool) (gross : U128) (i : taxes.treaty.Item)
    (fits : ∀ t, treatyItem i = .gains t → 10 * t ≤ U128.max) :
    taxes.treaty.at_home homeAbroad gross i ⦃ r => r = CanadaUS.atHome homeAbroad gross.val (treatyItem i) ⦄ := by
  cases i with
  | Gains t =>
    simp only [taxes.treaty.at_home, treatyItem, CanadaUS.atHome]
    exact sale_at_home_wide_spec _ _ _ _ (fits t.val rfl)
  | Benefits b => cases b <;> simp [taxes.treaty.at_home, treatyItem, CanadaUS.atHome, benefit]
  | _ => simp [taxes.treaty.at_home, treatyItem, CanadaUS.atHome]

/-- **Where an item arises**, for a gain on which Canada's tax, times ten,
fits in 128 bits. -/
theorem treaty_source_wide_spec (homeAbroad : Bool) (gross : U128) (i : taxes.treaty.Item)
    (fits : ∀ t, treatyItem i = .gains t → 10 * t ≤ U128.max) :
    taxes.treaty.source homeAbroad gross i ⦃ r => source r = CanadaUS.source homeAbroad gross.val (treatyItem i) ⦄ := by
  unfold taxes.treaty.source
  step as ⟨b, b_eq⟩
  split
  · simp_all [CanadaUS.source, source]
  · step with at_home_wide_spec homeAbroad gross i fits as ⟨h, h_eq⟩
    split <;> simp_all [CanadaUS.source, source]

/-- **What the US would tax a non-citizen on items is at most twice what they
pay.** -/
theorem nonCitizenTax_le (rates : US.Rates) (married : Bool) (items : List (ℕ × CanadaUS.Item)) :
    CanadaUS.nonCitizenTax rates married items ≤ 2 * (items.map Prod.fst).sum := by
  rw [nonCitizenTax_eq]
  have h1 := sum_filter_map_le treatyFixedOn treatyFixedOn_le (fun x => CanadaUS.usMayTax x.1 x.2) items
  have h2 := sum_filter_map_le treatyWagesOn treatyWagesOn_le (fun x => CanadaUS.usMayTax x.1 x.2) items
  have h3 := tax_le (rates.ordinary (US.nonresidentFiling married))
    (((items.filter fun x => CanadaUS.usMayTax x.1 x.2).map treatyWagesOn).sum)
  omega

/-- **The members of each US return are filers, one or two.** -/
theorem us_groups_members (views : alloc.vec.Vec taxes.Legal) (filers : alloc.vec.Vec Usize) (joint : Bool)
    (vlen : ∀ q ∈ filers.val, q.val < views.length) :
    taxes.returns.us_groups views filers joint ⦃ r =>
      ∀ grp ∈ r.val, (∀ m ∈ grp.1.val, m ∈ filers.val) ∧ grp.1.length ≤ 2 ⦄ := by
  unfold taxes.returns.us_groups taxes.returns.us_groups_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => filers.length - i.val)
    (inv := fun (out, i) => i.val ≤ filers.length ∧ out.length ≤ i.val ∧
      ∀ grp ∈ out.val, (∀ m ∈ grp.1.val, m ∈ filers.val) ∧ grp.1.length ≤ 2)
  · rintro ⟨out, i⟩ ⟨le, len, good⟩
    simp only
    unfold taxes.returns.us_groups_loop.body
    dsimp only
    split
    · have lt : i.val < filers.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨p, p_eq⟩
      have pmem : p ∈ filers.val := by rw [p_eq]; exact List.getElem_mem _
      have space : out.val.length < Usize.max := by
        have := filers.property; simp only [alloc.vec.Vec.length] at len lt; omega
      step with partner_spec views filers p (vlen p pmem) as ⟨o, o_eq⟩
      apply WP.spec_bind (Pₘ := fun out1 => out1.length ≤ out.length + 1 ∧
        ∀ grp ∈ out1.val, (∀ m ∈ grp.1.val, m ∈ filers.val) ∧ grp.1.length ≤ 2)
      · cases o with
        | none =>
          step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) p (by simp; scalar_tac) as ⟨m, m_eq⟩
          step with alloc.vec.Vec.push_spec _ _ space as ⟨o2, o2_eq⟩
          refine ⟨by simp [o2_eq], fun grp gmem => ?_⟩
          rw [o2_eq, List.mem_append, List.mem_singleton] at gmem
          rcases gmem with gmem | rfl
          · exact good grp gmem
          · simp [m_eq, pmem]
        | some q =>
          have qmem : q ∈ filers.val := by
            have := (Option.filter_eq_some_iff.mp o_eq.symm).2
            simpa using this
          step with partner_spec views filers q (vlen q qmem) as ⟨o1, o1_eq⟩
          apply WP.spec_bind (Pₘ := fun (_ : Bool) => True)
          · split <;> simp
          intro mu _
          have one : ∀ f, (do
              let members ← alloc.vec.Vec.push (alloc.vec.Vec.new Usize) p
              alloc.vec.Vec.push out (members, f)) ⦃ out1 => out1.length ≤ out.length + 1 ∧
                ∀ grp ∈ out1.val, (∀ m ∈ grp.1.val, m ∈ filers.val) ∧ grp.1.length ≤ 2 ⦄ := by
            intro f
            step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) p (by simp; scalar_tac) as ⟨m, m_eq⟩
            step with alloc.vec.Vec.push_spec _ _ space as ⟨o2, o2_eq⟩
            refine ⟨by simp [o2_eq], fun grp gmem => ?_⟩
            rw [o2_eq, List.mem_append, List.mem_singleton] at gmem
            rcases gmem with gmem | rfl
            · exact good grp gmem
            · simp [m_eq, pmem]
          split
          · split
            · split
              · step as ⟨i2, i2_eq⟩
                step as ⟨i3, i3_eq⟩
                split
                · step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) p (by simp; scalar_tac) as ⟨m, m_eq⟩
                  step with alloc.vec.Vec.push_spec m q (by simp [m_eq]; scalar_tac) as ⟨m1, m1_eq⟩
                  step with alloc.vec.Vec.push_spec _ _ space as ⟨o2, o2_eq⟩
                  refine ⟨by simp [o2_eq], fun grp gmem => ?_⟩
                  rw [o2_eq, List.mem_append, List.mem_singleton] at gmem
                  rcases gmem with gmem | rfl
                  · exact good grp gmem
                  · simp [m1_eq, m_eq, pmem, qmem]
                · simp only [WP.spec_ok]
                  exact ⟨by omega, good⟩
              · exact one _
            · exact one _
          · exact one _
      · rintro out1 ⟨len1, good1⟩
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, by omega, good1, by omega⟩
    · simp only [WP.spec_ok]
      exact good
  · simp

/-! ## What the US would tax a non-citizen on -/

/-- The amounts and items of kind `k` among a person's paid `xs` that arise in
the US, for a person abroad or not. -/
def fromUSPairs (paid : alloc.vec.Vec taxes.Payment) (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (abroad : Bool)
    (k : Kind) : List (ℕ × CanadaUS.Item) :=
  (pairsOf paid xs.val).filter fun e => e.2.kind = k ∧ CanadaUS.source abroad (grossOf paid xs e.2) e.2 = .us

theorem fromUSPairs_le (paid : alloc.vec.Vec taxes.Payment) (xs : alloc.vec.Vec (Usize × taxes.treaty.Item))
    (abroad : Bool) (k : Kind) : ((fromUSPairs paid xs abroad k).map Prod.fst).sum ≤ total (pairsOf paid xs.val) (·.1) :=
  total_filter_le _ _ _

/-- **The amounts and items of kind `k` of a person's arising in the US.** -/
theorem from_us_items_spec (abroad : Bool) (paid : alloc.vec.Vec taxes.Payment)
    (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (k : taxes.Kind) (ok : placed paid xs)
    (fits : total (pairsOf paid xs.val) (·.1) ≤ big) :
    taxes.returns.from_us_items abroad paid xs k ⦃ r =>
      r.val.map (fun e => (e.1.val, treatyItem e.2)) = fromUSPairs paid xs abroad (kind k) ⦄ := by
  unfold taxes.returns.from_us_items taxes.returns.from_us_items_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => xs.length - i.val)
    (inv := fun (out, i) => i.val ≤ xs.length ∧ out.length ≤ i.val ∧
      out.val.map (fun e => (e.1.val, treatyItem e.2)) = (pairsOf paid (xs.val.take i.val)).filter
        fun e => e.2.kind = kind k ∧ CanadaUS.source abroad (grossOf paid xs e.2) e.2 = .us)
  · rintro ⟨out, i⟩ ⟨le, len, out_eq⟩
    simp only
    unfold taxes.returns.from_us_items_loop.body
    dsimp only
    split
    · have lt : i.val < xs.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨j, t, e_eq⟩
      obtain ⟨jlt, tok⟩ := ok (j, t) (by rw [e_eq]; exact List.getElem_mem _)
      have take : pairsOf paid (xs.val.take (i.val + 1)) = pairsOf paid (xs.val.take i.val) ++
          [((paid.val[j.val]'(by simpa using jlt)).amount.val, treatyItem t)] := by
        rw [List.take_succ_eq_append_getElem (by simpa using lt), pairsOf_append, ← e_eq, pairsOf_cons _ _ jlt]
        simp [pairsOf]
      have space : out.val.length < Usize.max := by
        have := xs.property; simp only [alloc.vec.Vec.length] at len lt; omega
      step as ⟨k1, k1_eq⟩
      step as ⟨b, b_eq⟩
      apply WP.spec_bind (Pₘ := fun out1 => out1.length ≤ out.length + 1 ∧
        out1.val.map (fun e => (e.1.val, treatyItem e.2)) = (pairsOf paid (xs.val.take (i.val + 1))).filter
          fun e => e.2.kind = kind k ∧ CanadaUS.source abroad (grossOf paid xs e.2) e.2 = .us)
      · rw [take, List.filter_append]
        split
        · rename_i yes
          rw [b_eq] at yes
          have hk : (treatyItem t).kind = kind k := by rw [← k1_eq]; exact of_decide_eq_true yes
          step with returns_source_spec abroad paid xs t ok fits tok as ⟨s, s_eq⟩
          step as ⟨b1, b1_eq⟩
          split
          · rename_i yes1
            rw [b1_eq] at yes1
            have hs : CanadaUS.source abroad (grossOf paid xs (treatyItem t)) (treatyItem t) = .us := by
              rw [← s_eq]; exact of_decide_eq_true yes1
            step with alloc.vec.Vec.index_usize_spec _ _ jlt as ⟨y, y_eq⟩
            step with alloc.vec.Vec.push_spec _ _ space as ⟨o2, o2_eq⟩
            refine ⟨by simp [o2_eq], ?_⟩
            rw [o2_eq, List.map_append, out_eq]
            simp [hk, hs, y_eq]
          · rename_i no1
            rw [b1_eq] at no1
            have hs : CanadaUS.source abroad (grossOf paid xs (treatyItem t)) (treatyItem t) ≠ .us := by
              rw [← s_eq]; exact fun h => no1 (decide_eq_true h)
            simp only [WP.spec_ok]
            refine ⟨by omega, ?_⟩
            rw [out_eq]
            simp [hs]
        · rename_i no
          rw [b_eq] at no
          have hk : (treatyItem t).kind ≠ kind k := by rw [← k1_eq]; exact fun h => no (decide_eq_true h)
          simp only [WP.spec_ok]
          refine ⟨by omega, ?_⟩
          rw [out_eq]
          simp [hk]
      · rintro out1 ⟨len1, out1_eq⟩
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, by omega, by rw [out1_eq, i1_eq], by omega⟩
    · have all : i.val = xs.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [out_eq, all, List.take_of_length_le (by simp)]
      rfl
  · simp [pairsOf]

/-- **What the US would tax a non-citizen on each kind of a person's income
arising in the US** (`atSource`). -/
theorem at_source_spec (x : taxes.returns.Input) (p : Usize) (xs : alloc.vec.Vec (Usize × taxes.treaty.Item))
    (person : taxes.returns.Person) (hperson : x.people.val[p.val]? = some person)
    (ok : placed x.paid xs) (fits : total (pairsOf x.paid xs.val) (·.1) ≤ big)
    (y' : US.Rates) (same : y'.toFigures = figures x.us_figures) (fok : figuresOk x.us_figures) :
    taxes.returns.at_source x p xs ⦃ r =>
      r.wages.val = CanadaUS.nonCitizenTax y' person.us_view.spouse.isSome
        (fromUSPairs x.paid xs person.facts.status.resident_in_canada .wages) ∧
      r.dividends.val = CanadaUS.nonCitizenTax y' person.us_view.spouse.isSome
        (fromUSPairs x.paid xs person.facts.status.resident_in_canada .dividends) ∧
      r.pensions.val = CanadaUS.nonCitizenTax y' person.us_view.spouse.isSome
        (fromUSPairs x.paid xs person.facts.status.resident_in_canada .pensions) ⦄ := by
  unfold taxes.returns.at_source
  obtain ⟨plt, hp⟩ := List.getElem?_eq_some_iff.mp hperson
  step with alloc.vec.Vec.index_usize_spec _ _ (by simpa using plt) as ⟨q, q_eq⟩
  have : q = person := by rw [q_eq]; exact hp
  subst this
  apply WP.spec_bind (Pₘ := fun m => m = q.us_view.spouse.isSome)
  · split <;> simp_all
  intro married m_eq
  have vfits : ∀ (k : taxes.Kind) (v : alloc.vec.Vec (U128 × taxes.treaty.Item)),
      v.val.map (fun e => (e.1.val, treatyItem e.2)) = fromUSPairs x.paid xs q.facts.status.resident_in_canada (kind k) →
        (v.val.map fun e => e.1.val).sum ≤ big := by
    intro k v v_eq
    have : (v.val.map fun e => e.1.val) = (v.val.map fun e => (e.1.val, treatyItem e.2)).map Prod.fst := by
      simp [Function.comp_def]
    rw [this, v_eq]
    exact le_trans (fromUSPairs_le _ _ _ _) fits
  step with from_us_items_spec _ x.paid xs .Wages ok fits as ⟨v, v_eq⟩
  step with non_citizen_tax_spec x.us_figures married v y' same fok (vfits _ v v_eq) as ⟨a, a_eq⟩
  step with from_us_items_spec _ x.paid xs .Dividends ok fits as ⟨v1, v1_eq⟩
  step with non_citizen_tax_spec x.us_figures married v1 y' same fok (vfits _ v1 v1_eq) as ⟨b, b_eq⟩
  step with from_us_items_spec _ x.paid xs .Pensions ok fits as ⟨v2, v2_eq⟩
  step with non_citizen_tax_spec x.us_figures married v2 y' same fok (vfits _ v2 v2_eq) as ⟨c, c_eq⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [a_eq, m_eq]; simp only [kind] at v_eq; rw [← v_eq]
  · rw [b_eq, m_eq]; simp only [kind] at v1_eq; rw [← v1_eq]
  · rw [c_eq, m_eq]; simp only [kind] at v2_eq; rw [← v2_eq]

/-- `atSource` read through the Rust's lists. -/
theorem atSource_eq {n : ℕ} {year : TaxYear} (g : Given (Fin n) ℕ)
    (us : TaxTreatment year (Fin n) Wrapper Status US.Rates) (paidS : Fin n → List (Payment (Fin n) ℕ Item))
    (p : Fin n) (who : Usize → Fin n) (paid : alloc.vec.Vec taxes.Payment)
    (xs : alloc.vec.Vec (Usize × taxes.treaty.Item)) (hxs : itemsAs who paid xs = Stages.xsUS g us paidS p)
    (abroad married : Bool) (hab : g.abroad p = abroad) (hm : Stages.married g us p = married) (k : Kind) :
    Stages.atSource g us paidS p k = CanadaUS.nonCitizenTax us.rates married (fromUSPairs paid xs abroad k) := by
  unfold Stages.atSource fromUSPairs
  rw [← hxs, hm, ← pairsOf_eq who, List.filter_map]
  congr 2
  apply List.filter_congr
  intro e _
  simp [source_itemsAs, hab]

/-! ## Vectors and items -/

theorem getElem?_push_old {α : Type} {l l' : List α} {a : α} (h : l' = l ++ [a]) {q : ℕ} (hq : q < l.length) :
    l'[q]? = l[q]? := by
  subst h; exact List.getElem?_append_left hq

theorem getElem?_push_new {α : Type} {l l' : List α} {a : α} (h : l' = l ++ [a]) {q : ℕ} (hq : q = l.length) :
    l'[q]? = some a := by
  subst h hq; simp

theorem treaty_ne_gains (i : Item) (t : ℕ) : i.treaty ≠ .gains t := by
  cases i <;> simp [Item.treaty]

theorem read_ne_gains {P : Type} (wr : ℕ → Wrapper) (sh : Wrapper → Bool) (y : Payment P ℕ Item)
    (i : CanadaUS.Item) (h : y.read wr sh = some i) (t : ℕ) : i ≠ .gains t := by
  unfold Payment.read at h
  split at h
  · cases h; exact treaty_ne_gains _ _
  · split at h
    · cases h
    · cases h; exact treaty_ne_gains _ _
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    simp
  · cases h
  · cases h

/-- **What a country reads of payments is placed**: no gain is among its
items. -/
theorem placed_of_items {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment) (g : Given P ℕ)
    (sh : Wrapper → Bool) (ps : List (Payment P ℕ Item)) (xs : alloc.vec.Vec (Usize × taxes.treaty.Item))
    (h : itemsAs who paid xs = Returns.items g sh ps) (range : ∀ e ∈ xs.val, e.1.val < paid.length) :
    placed paid xs := by
  intro e mem
  refine ⟨range e mem, fun t ht => ?_⟩
  have lt : e.1.val < paid.val.length := by simpa using range e mem
  have : (paymentAs who (paid.val[e.1.val]'lt), treatyItem e.2) ∈ Returns.items g sh ps := by
    rw [← h]
    simp only [itemsAs, itemsOf, List.mem_filterMap]
    exact ⟨e, mem, by simp [List.getElem?_eq_getElem lt]⟩
  simp only [Returns.items, List.mem_filterMap, Option.map_eq_some_iff] at this
  obtain ⟨y, _, i, hi, heq⟩ := this
  simp only [Prod.mk.injEq] at heq
  exact absurd (heq.2.trans ht) (read_ne_gains _ _ _ _ hi t)

/-! ## The setting -/

section Setting

variable (x : taxes.returns.Input) (g : Given (Fin x.people.length) ℕ)
  (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
  (ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates)

/-- The payments to and from each person in the year (`Returns.of`'s `paid`). -/
def paidS (p : Fin x.people.length) : List (Payment (Fin x.people.length) ℕ Item) :=
  Returns.paidTo (input x).year (input x).paid p

/-- The gain the US taxes of each person in the year. -/
def usGainS (p : Fin x.people.length) : ℤ := us.taxed g.wrapper ((input x).usGains p)

/-- The gain Canada taxes of each person in the year. -/
def caGainS (p : Fin x.people.length) : ℤ :=
  ca.taxed g.wrapper ((input x).canadaGains p) - Returns.donated (paidS x p) true

/-- **What the first loop computes of person `p`**: the places of their
payments, what each country reads of them, and each country's gain. -/
structure Rep0At (cad : alloc.vec.Vec taxes.Payment)
    (paidCA : Fin x.people.length → List (Payment (Fin x.people.length) ℕ Item)) (p : Fin x.people.length) (a : alloc.vec.Vec Usize) (u c : alloc.vec.Vec (Usize × taxes.treaty.Item))
    (ug cg : I128) : Prop where
  range : ∀ i ∈ a.val, i.val < x.paid.length
  paid : placesAs (personOr x.people.length p) x.paid a = paidS x p
  xsUS : itemsAs (personOr x.people.length p) x.paid u = Stages.xsUS g us (paidS x) p
  usPlaced : placed x.paid u
  xsCA : itemsAs (personOr x.people.length p) cad c = Stages.xsCA g ca paidCA p
  caPlaced : placed cad c
  usGain : ug.val = usGainS x g us p
  caGain : cg.val = ca.taxed g.wrapper ((input x).canadaGains p) - Returns.donated (paidCA p) true

abbrev Rep0 := Rep0At x g us ca x.paid (paidS x)

/-- The first loop's tables, every person's. -/
def Tab0At (cad : alloc.vec.Vec taxes.Payment) (paidCA : Fin x.people.length → List (Payment (Fin x.people.length) ℕ Item))
    (paid : alloc.vec.Vec (alloc.vec.Vec Usize)) (xs_us xs_ca : alloc.vec.Vec (alloc.vec.Vec (Usize × taxes.treaty.Item)))
    (us_gain ca_gain : alloc.vec.Vec I128) : Prop :=
  paid.length = x.people.length ∧ xs_us.length = x.people.length ∧ xs_ca.length = x.people.length ∧
    us_gain.length = x.people.length ∧ ca_gain.length = x.people.length ∧
    ∀ q : Fin x.people.length, ∃ a u c ug cg, paid.val[q.val]? = some a ∧ xs_us.val[q.val]? = some u ∧
      xs_ca.val[q.val]? = some c ∧ us_gain.val[q.val]? = some ug ∧ ca_gain.val[q.val]? = some cg ∧
      Rep0At x g us ca cad paidCA q a u c ug cg

abbrev Tab0 := Tab0At x g us ca x.paid (paidS x)

variable {x g us ca}

theorem small_paidS (hs : (input x).Small) (p : Fin x.people.length) : total (paidS x p) (·.amount) ≤ 2 ^ 50 :=
  small_paidTo hs p

theorem giftGain_le_size (y : Payment (Fin (input x).people) ℕ Item) : giftGain y ≤ (input x).paymentSize y := by
  obtain ⟨_, _, _, _, f⟩ := y
  rcases f with ⟨_, _ | _⟩ | _ | _ | _ | (_ | _) <;> simp [giftGain, Engine.Input.paymentSize]

/-- **Canada's gains and losses on what a person gave, with those in its
record, added up, are at most 2⁵⁰.** -/
theorem small_donated (hs : (input x).Small) (p : Fin x.people.length) :
    total (paidS x p) giftGain + total ((input x).canadaGains p) (·.gain.natAbs) ≤ 2 ^ 50 := by
  have h1 : total (paidS x p) giftGain ≤ total (input x).paid (input x).paymentSize :=
    le_trans (by unfold paidS Returns.paidTo; exact total_filter_le _ _ _)
      (total_le _ _ _ fun y _ => giftGain_le_size y)
  have := hs.size
  simp only [Engine.Input.size, bound_eq] at this
  have := total_le_of_mem (l := List.finRange (input x).people) (fun p => total ((input x).usGains p) (·.gain.natAbs) +
    total ((input x).canadaGains p) (·.gain.natAbs) + Engine.Input.carrySize ((input x).carried p) +
      (input x).withheld p + (input x).usCurrencyLoss p + (input x).usCurrencyGain p +
        (input x).usShortGain p + (input x).usShortLoss p) (List.mem_finRange p)
  simp only at this
  omega

theorem small_giftGain (hs : (input x).Small) (p : Fin x.people.length) : total (paidS x p) giftGain ≤ 2 ^ 50 := by
  have := small_donated hs p
  omega

theorem Rep0.caGain_common {p : Fin x.people.length} {a u c ug cg} (h : Rep0 x g us ca p a u c ug cg) :
    cg.val = caGainS x g ca p := h.caGain

theorem Rep0.paidTotal {cad paidCA} {p : Fin x.people.length} {a u c ug cg} (h : Rep0At x g us ca cad paidCA p a u c ug cg)
    (hs : (input x).Small) : total (placesAs (personOr x.people.length p) x.paid a) (·.amount) ≤ 2 ^ 50 := by
  rw [h.paid]; exact small_paidS hs p

theorem pairs_le_items {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment) (g : Given P ℕ)
    (sh : Wrapper → Bool) (ps : List (Payment P ℕ Item)) (xs : alloc.vec.Vec (Usize × taxes.treaty.Item))
    (h : itemsAs who paid xs = Returns.items g sh ps) : total (pairsOf paid xs.val) (·.1) ≤ total ps (·.amount) := by
  rw [← total_itemsOf who paid xs.val (·.1)]
  show total (itemsAs who paid xs) _ ≤ _
  rw [h]
  exact total_items_le g sh ps

theorem Rep0.usFits {cad paidCA} {p : Fin x.people.length} {a u c ug cg} (h : Rep0At x g us ca cad paidCA p a u c ug cg)
    (hs : (input x).Small) : total (pairsOf x.paid u.val) (·.1) ≤ 2 ^ 50 :=
  le_trans (pairs_le_items _ _ _ _ _ _ h.xsUS) (small_paidS hs p)

theorem Rep0.caFits {p : Fin x.people.length} {a u c ug cg} (h : Rep0 x g us ca p a u c ug cg)
    (hs : (input x).Small) : total (pairsOf x.paid c.val) (·.1) ≤ 2 ^ 50 :=
  le_trans (pairs_le_items _ _ _ _ _ _ h.xsCA) (small_paidS hs p)

theorem usGainS_le (hs : (input x).Small) (p : Fin x.people.length) : (usGainS x g us p).natAbs ≤ 2 ^ 50 := by
  have := taxed_natAbs_le us g.wrapper ((input x).usGains p)
  have := small_person hs p
  simp only [total] at *
  unfold usGainS
  omega

theorem caGainS_le (hs : (input x).Small) (p : Fin x.people.length) : (caGainS x g ca p).natAbs ≤ 2 ^ 50 := by
  have h1 := taxed_natAbs_le ca g.wrapper ((input x).canadaGains p)
  have h2 := small_donated hs p
  have h3 := donated_le (paidS x p) true
  simp only [total] at h2 h3
  unfold caGainS
  omega

/-! ## The first loop: payments, items and gains -/

theorem year1_loop0_at_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    (cad : alloc.vec.Vec taxes.Payment) (paidCA : Fin x.people.length → List (Payment (Fin x.people.length) ℕ Item))
    (sameLength : cad.length = x.paid.length)
    (selectCA : ∀ p places, (∀ i ∈ places.val, i.val < x.paid.length) →
      placesAs (personOr x.people.length p) x.paid places = paidS x p →
      placesAs (personOr x.people.length p) cad places = paidCA p)
    (giftBound : ∀ p, total (paidCA p) giftGain ≤ 2 ^ 50) :
    taxes.returns.year1_at_loop0 x.year x.people x.wrappers x.us_shelters x.canada_shelters x.paid cad
      (alloc.vec.Vec.len x.people) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize ⦃ r =>
      Tab0At x g us ca cad paidCA r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 ⦄ := by
  unfold taxes.returns.year1_at_loop0
  have hb : (2 : ℕ) ^ 50 ≤ big := by simp [big]
  have gw : g.wrapper = wrappers x.wrappers := hd.wrapper
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, i) => x.people.length - i.val)
    (inv := fun (paid, xs_us, xs_ca, us_gain, ca_gain, i) => i.val ≤ x.people.length ∧
      paid.length = i.val ∧ xs_us.length = i.val ∧ xs_ca.length = i.val ∧ us_gain.length = i.val ∧
      ca_gain.length = i.val ∧
      ∀ q : Fin x.people.length, q.val < i.val → ∃ a u c ug cg, paid.val[q.val]? = some a ∧
        xs_us.val[q.val]? = some u ∧ xs_ca.val[q.val]? = some c ∧ us_gain.val[q.val]? = some ug ∧
        ca_gain.val[q.val]? = some cg ∧ Rep0At x g us ca cad paidCA q a u c ug cg)
  · rintro ⟨paid, xs_us, xs_ca, us_gain, ca_gain, i⟩ ⟨le, l1, l2, l3, l4, l5, facts⟩
    simp only
    unfold taxes.returns.year1_at_loop0.body
    split
    · have lt : i.val < x.people.length := by scalar_tac
      have room : i.val < Usize.max := by have := x.people.property; simp only [alloc.vec.Vec.length] at lt; omega
      let P : Fin x.people.length := ⟨i.val, lt⟩
      have who_p : personOr x.people.length P i = P := personOr_val P lt
      have inj : ∀ y ∈ x.paid.val, personOr x.people.length P y.person = personOr x.people.length P i → y.person = i :=
        fun y mem same => personOr_injective P (hv.payers y mem) lt same
      step with paid_to_spec (personOr x.people.length P) x.paid x.year i inj as ⟨mine, mrange, mlen, mine_eq⟩
      have mine_eq' : placesAs (personOr x.people.length P) x.paid mine = paidS x P := by
        rw [mine_eq, ← input_paid hv P, who_p]; rfl
      step with items_spec (personOr x.people.length P) x.paid g x.wrappers gw x.us_shelters mine mrange
        as ⟨u, urange, ulen, u_eq⟩
      have u_eq' : itemsAs (personOr x.people.length P) x.paid u = Stages.xsUS g us (paidS x) P := by
        rw [u_eq, mine_eq']; unfold Stages.xsUS; rw [hd.usShelters]; rfl
      step with alloc.vec.Vec.push_spec xs_us u (by simp only [alloc.vec.Vec.length] at l2; omega)
        as ⟨xs_us1, xs_us1_eq⟩
      have caRange : ∀ q ∈ mine.val, q.val < cad.length := fun q mem => by rw [sameLength]; exact mrange q mem
      have mineCA := selectCA P mine mrange mine_eq'
      step with items_spec (personOr x.people.length P) cad g x.wrappers gw x.canada_shelters mine caRange
        as ⟨c, crange, clen, c_eq⟩
      have c_eq' : itemsAs (personOr x.people.length P) cad c = Stages.xsCA g ca paidCA P := by
        rw [c_eq, mineCA]; unfold Stages.xsCA; rw [hd.canadaShelters]; rfl
      step with alloc.vec.Vec.push_spec xs_ca c (by simp only [alloc.vec.Vec.length] at l3; omega)
        as ⟨xs_ca1, xs_ca1_eq⟩
      have gfits : total (placesAs (personOr x.people.length P) cad mine) giftGain ≤ big := by
        rw [mineCA]; exact le_trans (giftBound P) hb
      step with donated_spec (personOr x.people.length P) cad mine true caRange gfits 0#usize as ⟨lost, lost_eq⟩
      have lost_eq' : lost.val = Returns.donated (paidCA P) true := by
        rw [lost_eq, List.drop_zero, ← mineCA]; rfl
      have lostle : lost.val ≤ 2 ^ 50 := by
        rw [lost_eq']; exact le_trans (donated_le _ _) (giftBound P)
      step with alloc.vec.Vec.push_spec paid mine (by simp only [alloc.vec.Vec.length] at l1; omega)
        as ⟨paid1, paid1_eq⟩
      step with alloc.vec.Vec.index_usize_spec x.people i lt as ⟨q, q_eq⟩
      have usSmall := small_us_gains hs P
      have caSmall := small_canada_gains hs P
      rw [← q_eq] at usSmall caSmall
      step with taxed_treatment_spec x.year us x.us_shelters hd.usShelters x.wrappers q.us_gains (by omega)
        as ⟨ug, ug_eq⟩
      step with alloc.vec.Vec.push_spec us_gain ug (by simp only [alloc.vec.Vec.length] at l4; omega)
        as ⟨us_gain1, us_gain1_eq⟩
      step with taxed_treatment_spec x.year ca x.canada_shelters hd.canadaShelters x.wrappers q.canada_gains (by omega)
        as ⟨cg0, cg0_eq⟩
      have cg0le : cg0.val.natAbs ≤ 2 ^ 50 := by
        have h1 := taxed_natAbs_le ca (wrappers x.wrappers) (q.canada_gains.val.map realized)
        have h2 := natAbs_sum_realized q.canada_gains.val
        simp only [total] at h2
        rw [cg0_eq]
        exact le_trans h1 (le_of_eq_of_le h2 caSmall)
      have : -(2 ^ 50 : ℤ) ≤ cg0.val ∧ cg0.val ≤ 2 ^ 50 := by omega
      step with UScalar.hcast_inBounds_spec .I128 lost (by scalar_tac) as ⟨lc3, lc3_eq⟩
      step as ⟨cg, cg_eq⟩
      step with alloc.vec.Vec.push_spec ca_gain cg (by simp only [alloc.vec.Vec.length] at l5; omega)
        as ⟨ca_gain1, ca_gain1_eq⟩
      step as ⟨i1, i1_eq⟩
      have rep : Rep0At x g us ca cad paidCA P mine u c ug cg :=
        ⟨mrange, mine_eq', u_eq', placed_of_items _ _ _ _ _ _ u_eq urange, c_eq',
          placed_of_items _ _ _ _ _ _ c_eq crange,
          by rw [ug_eq, q_eq, ← gw]; rfl, by rw [cg_eq, lc3_eq, lost_eq', cg0_eq, q_eq, ← gw]; rfl⟩
      simp only [alloc.vec.Vec.length] at l1 l2 l3 l4 l5
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, by omega⟩
      · simp only [alloc.vec.Vec.length, paid1_eq, List.length_append, List.length_singleton]; omega
      · simp only [alloc.vec.Vec.length, xs_us1_eq, List.length_append, List.length_singleton]; omega
      · simp only [alloc.vec.Vec.length, xs_ca1_eq, List.length_append, List.length_singleton]; omega
      · simp only [alloc.vec.Vec.length, us_gain1_eq, List.length_append, List.length_singleton]; omega
      · simp only [alloc.vec.Vec.length, ca_gain1_eq, List.length_append, List.length_singleton]; omega
      · by_cases old : r.val < i.val
        · obtain ⟨a', u', c', ug', cg', h1, h2, h3, h4, h5, h6⟩ := facts r old
          exact ⟨a', u', c', ug', cg', by rw [getElem?_push_old paid1_eq (by omega), h1],
            by rw [getElem?_push_old xs_us1_eq (by omega), h2], by rw [getElem?_push_old xs_ca1_eq (by omega), h3],
            by rw [getElem?_push_old us_gain1_eq (by omega), h4], by rw [getElem?_push_old ca_gain1_eq (by omega), h5], h6⟩
        · have : r = P := Fin.ext (by simp only [P]; omega)
          subst this
          exact ⟨mine, u, c, ug, cg, getElem?_push_new paid1_eq (by omega), getElem?_push_new xs_us1_eq (by omega),
            getElem?_push_new xs_ca1_eq (by omega), getElem?_push_new us_gain1_eq (by omega),
            getElem?_push_new ca_gain1_eq (by omega), rep⟩
    · have all : i.val = x.people.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨by omega, by omega, by omega, by omega, by omega, fun q => facts q (by omega)⟩
  · refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, fun q hq => by simp at hq⟩

end Setting

theorem year1_loop0_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca) :
    taxes.returns.year1_at_loop0 x.year x.people x.wrappers x.us_shelters x.canada_shelters x.paid x.paid
      (alloc.vec.Vec.len x.people) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize ⦃ r =>
      Tab0 x g us ca r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 ⦄ := by
  exact year1_loop0_at_spec hv hs hd x.paid (paidS x) rfl (fun _ _ _ reading => reading) (small_giftGain hs)

/-! ## The US tax on each person's income arising in the US -/

theorem usFromUS_le (r : taxes.us.Received) {m : ℕ} (h : usReceivedWithin m r) (k : Kind) :
    Returns.usFromUS (received r) k ≤ 2 * m := by
  have inc : (received r).income.amount k .us ≤ m := by
    obtain ⟨⟨w, -, -⟩, ⟨i, -, -⟩, ⟨d, -, -⟩, ⟨g, -, -⟩, ⟨p, -, -⟩, ⟨b, -, -⟩⟩ := h.income
    cases k
    · exact w
    · exact i
    · exact d
    · exact g
    · exact p
    · exact b
  have ds : total ((received r).distributions.filter (·.source = .us)) US.Distribution.taxable ≤ m :=
    le_trans (total_filter_le _ _ _) (le_trans (total_le _ _ _ fun d _ => US.Distribution.taxable_le d)
      h.distributions.2)
  unfold Returns.usFromUS
  split <;> omega

theorem groupOf_find {n : ℕ} (groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing)) (P : Fin n) (p : Usize)
    (hp : p.val = P.val) :
    (groups.val.map (groupAs n)).find? (fun grp => decide (P ∈ grp.1)) =
      ((groups.val.findIdx? fun grp => decide (p ∈ grp.1.val)).bind fun i => groups.val[i]?).map (groupAs n) := by
  refine (findIdx?_find? groups.val _ (groupAs n) _ fun a _ => ?_).symm
  have := mem_filterMap_person a.1.val P.val P.isLt
  have e : p ∈ a.1.val ↔ ∃ f ∈ a.1.val, f.val = P.val := by
    constructor
    · intro m; exact ⟨p, m, hp⟩
    · rintro ⟨f, m, hf⟩
      rwa [show p = f from UScalar.eq_equiv _ _ |>.mpr (by rw [hp, hf])]
  simp only [Fin.eta] at this
  exact decide_eq_decide.mpr (this.trans e.symm)

theorem totalsAt_eq {n : ℕ} (each : alloc.vec.Vec taxes.us.Totals) (F : Fin n → US.Totals)
    (h : ∀ q : Fin n, ∃ t, each.val[q.val]? = some t ∧ totals t = F q) :
    ∀ l : List Usize, (∀ m ∈ l, m.val < n) → totalsAt each l = (l.filterMap (person n)).map F
  | [], _ => rfl
  | m :: rest, hl => by
    have hm := hl m List.mem_cons_self
    obtain ⟨t, ht, tF⟩ := h ⟨m.val, hm⟩
    have ih := totalsAt_eq each F h rest fun m' mem => hl m' (List.mem_cons_of_mem _ mem)
    have : totalsAt each (m :: rest) = totals t :: totalsAt each rest := by
      simp [totalsAt, ht]
    rw [this, ih, List.filterMap_cons, show person n m = some ⟨m.val, hm⟩ by simp [person, hm]]
    simp [tF]

section Setting

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}

theorem limits_eq (hd : (input x).Describes g us ca) : us.rates.limits = limits x.us_figures.limits := by
  rw [show us.rates.limits = us.rates.toFigures.limits from rfl, hd.usFigures]; rfl

/-- **Each person's year with their gain arising in Canada** (`first`), and
what it adds to a return, for the person at place `p`. -/
theorem first_spec {cad paidCA} (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    (P : Fin x.people.length) {a u c : _} {ug cg : I128} (rep : Rep0At x g us ca cad paidCA P a u c ug cg) (p : Usize)
    (hp : p.val = P.val) (contributed : U128)
    (contributed_eq : contributed.val = Returns.contributedTo g.wrapper (paidS x P) .ira) (cash : U128)
    (cash_eq : cash.val = Returns.givenOf (paidS x P) true) :
    taxes.returns.us_received x p u ug taxes.Source.Canada contributed cash ⦃ r =>
      receivedValid r ∧ usReceivedWithin big r ∧ usReceivedWithin (2 ^ 50) r ∧
      received r = Stages.first g us (paidS x) (usGainS x g us) (input x).carried P ⦄ := by
  have hb : (2 : ℕ) ^ 50 ≤ big := by simp [big]
  have gw : g.wrapper = wrappers x.wrappers := hd.wrapper
  have plt : P.val < x.people.val.length := by simp
  have mem : x.people.val[P.val]'plt ∈ x.people.val := List.getElem_mem _
  have hperson : x.people.val[p.val]? = some (x.people.val[P.val]'plt) := by
    rw [hp]; exact List.getElem?_eq_getElem plt
  have small := small_born hv hs P
  have inv := small_investment hs P
  have gle : ug.val.natAbs ≤ 2 ^ 50 := by
    have := usGainS_le (g := g) (us := us) hs P; rw [rep.usGain]; omega
  have gmin : I128.min < ug.val := by
    have : -(2 ^ 50 : ℤ) ≤ ug.val := by omega
    scalar_tac
  have cle : contributed.val ≤ 2 ^ 50 := by
    rw [contributed_eq]; exact le_trans (contributedTo_le _ _ _) (small_paidS hs P)
  have lle := small_losses hs P
  have fits := Rep0.usFits rep hs
  have cashle : cash.val ≤ 2 ^ 50 := by
    rw [cash_eq]; exact le_trans (givenOf_le _ _) (small_paidS hs P)
  have fx := small_currency hs P
  have st := small_short hs P
  step with us_received_spec (personOr x.people.length P) g P x p (x.people.val[P.val]'plt) hperson
    (hd.currencyLoss P) (hd.currencyGain P) ⟨by omega, by omega⟩
    (hd.shortGain P) (hd.shortLoss P) ⟨by omega, by omega⟩
    (by show (g.facts P).status.residentInCanada = _; rw [hd.facts]; rfl)
    gw (by rw [hd.born]; rfl) (hv.born _ mem) small inv u rep.usPlaced (by omega)
    (small_paymentOk hv hs) ug .Canada contributed gmin (by omega) (by omega) ⟨by omega, by omega⟩ cash (by omega)
    as ⟨r, valid, within, r_eq⟩
  refine ⟨valid, within, ?_, ?_⟩
  · refine received_within g P r _ _ _ _ _ _ _ _ within r_eq ?_ gle cle ⟨lle.1, lle.2.1⟩ cashle
      ⟨(hd.currencyLoss P).trans_le fx.1, (hd.currencyGain P).trans_le fx.2⟩
      ⟨(hd.shortGain P).trans_le st.1, (hd.shortLoss P).trans_le st.2⟩
    show total (itemsAs (personOr x.people.length P) x.paid u) (fun e => e.1.amount) ≤ _
    rw [itemsAs, total_itemsOf (personOr x.people.length P) x.paid u.val (·.1)]
    exact fits
  · rw [r_eq, rep.xsUS, rep.usGain, contributed_eq, cash_eq]
    rfl

/-- **What `us_tax`'s first loop computes of person `q`**: what their year with
their gain arising in Canada adds to a return, at most `memberBound`, and what
it counts of each kind arising in the US. -/
def RepT (q : Fin x.people.length) (t : taxes.us.Totals) (f : taxes.returns.FromUs) : Prop :=
  totals t = US.Received.totals us.rates.limits (Stages.first g us (paidS x) (usGainS x g us) (input x).carried q) ∧
    usTotalsWithin memberBound (totals t) ∧
    f.wages.val = Returns.usFromUS (Stages.first g us (paidS x) (usGainS x g us) (input x).carried q) .wages ∧
    f.dividends.val = Returns.usFromUS (Stages.first g us (paidS x) (usGainS x g us) (input x).carried q) .dividends ∧
    f.pensions.val = Returns.usFromUS (Stages.first g us (paidS x) (usGainS x g us) (input x).carried q) .pensions ∧
    f.wages.val ≤ 2 * big ∧ f.dividends.val ≤ 2 * big ∧ f.pensions.val ≤ 2 * big

theorem us_tax_loop0_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {cad paidCA paid xs_us xs_ca us_gain ca_gain} (h0 : Tab0At x g us ca cad paidCA paid xs_us xs_ca us_gain ca_gain) :
    taxes.returns.us_tax_loop0 x.year x.people x.wrappers x.joint x.joint_before x.us_shelters x.canada_shelters
      x.us_figures x.canada_rates x.paid xs_us paid us_gain (alloc.vec.Vec.len x.people) (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) 0#usize ⦃ r =>
      r.1 = x.us_figures ∧ r.2.1.length = x.people.length ∧ r.2.2.length = x.people.length ∧
      ∀ q : Fin x.people.length, ∃ t f, r.2.1.val[q.val]? = some t ∧ r.2.2.val[q.val]? = some f ∧
        RepT (x := x) (g := g) (us := us) q t f ⦄ := by
  unfold taxes.returns.us_tax_loop0
  obtain ⟨lp, lu, -, lg, -, h0⟩ := h0
  have hb : (2 : ℕ) ^ 50 ≤ big := by simp [big]
  have gw : g.wrapper = wrappers x.wrappers := hd.wrapper
  apply loop.spec_decr_nat (measure := fun (_, _, i) => x.people.length - i.val)
    (inv := fun (tots, fr, i) => i.val ≤ x.people.length ∧ tots.length = i.val ∧ fr.length = i.val ∧
      ∀ q : Fin x.people.length, q.val < i.val → ∃ t f, tots.val[q.val]? = some t ∧ fr.val[q.val]? = some f ∧
        RepT (x := x) (g := g) (us := us) q t f)
  · rintro ⟨tots, fr, i⟩ ⟨le, l1, l2, facts⟩
    simp only
    unfold taxes.returns.us_tax_loop0.body
    split
    · have lt : i.val < x.people.length := by scalar_tac
      let P : Fin x.people.length := ⟨i.val, lt⟩
      obtain ⟨a, u, c, ug, cg, ha, hu, -, hug, -, rep⟩ := h0 P
      obtain ⟨alt, ha⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨ult, hu⟩ := List.getElem?_eq_some_iff.mp hu
      obtain ⟨glt, hug⟩ := List.getElem?_eq_some_iff.mp hug
      step with alloc.vec.Vec.index_usize_spec paid i alt as ⟨v3, v3_eq⟩
      rw [ha] at v3_eq
      subst v3
      step with contributed_to_spec (personOr x.people.length P) x.paid x.wrappers a .Ira rep.range
        (le_trans (Rep0.paidTotal rep hs) hb) 0#usize as ⟨contributed, contributed_eq⟩
      have contributed_eq' : contributed.val = Returns.contributedTo g.wrapper (paidS x P) .ira := by
        rw [contributed_eq, List.drop_zero, gw, ← rep.paid]; rfl
      step with given_of_spec (personOr x.people.length P) x.paid a true rep.range
        (le_trans (Rep0.paidTotal rep hs) hb) 0#usize as ⟨cash, cash_eq⟩
      have cash_eq' : cash.val = Returns.givenOf (paidS x P) true := by
        rw [cash_eq, List.drop_zero, ← rep.paid]; rfl
      step with alloc.vec.Vec.index_usize_spec xs_us i ult as ⟨v4, v4_eq⟩
      rw [hu] at v4_eq
      subst v4
      step with alloc.vec.Vec.index_usize_spec us_gain i glt as ⟨i1, i1_eq⟩
      rw [hug] at i1_eq
      subst i1
      step with first_spec hv hs hd P rep i rfl contributed contributed_eq' cash cash_eq'
        as ⟨first, valid, within, within50, first_eq⟩
      step with member_totals_spec x.us_figures.limits first valid (small_usFigures hs).limits within
        as ⟨t, t_eq⟩
      have room : i.val < Usize.max := by have := x.people.property; simp only [alloc.vec.Vec.length] at lt; omega
      step with alloc.vec.Vec.push_spec tots t (by simp only [alloc.vec.Vec.length] at l1; omega)
        as ⟨tots1, tots1_eq⟩
      step with us_from_us_spec first within.distributions within.income.pensions.1 as ⟨fu, fw, fd, fp⟩
      step with alloc.vec.Vec.push_spec fr fu (by simp only [alloc.vec.Vec.length] at l2; omega) as ⟨fr1, fr1_eq⟩
      step as ⟨i3, i3_eq⟩
      have rept : RepT (x := x) (g := g) (us := us) P t fu := by
        refine ⟨by rw [t_eq, limits_eq hd, first_eq], ?_, by rw [fw, first_eq], by rw [fd, first_eq],
          by rw [fp, first_eq], by rw [fw]; exact usFromUS_le first within _, by rw [fd]; exact usFromUS_le first within _,
          by rw [fp]; exact usFromUS_le first within _⟩
        rw [t_eq]
        exact us_received_totals_within _ first valid within50
      simp only [alloc.vec.Vec.length] at l1 l2
      refine ⟨by omega, ?_, ?_, fun r hr => ?_, by omega⟩
      · simp only [alloc.vec.Vec.length, tots1_eq, List.length_append, List.length_singleton]; omega
      · simp only [alloc.vec.Vec.length, fr1_eq, List.length_append, List.length_singleton]; omega
      · by_cases old : r.val < i.val
        · obtain ⟨t', f', h1, h2, h3⟩ := facts r old
          exact ⟨t', f', by rw [getElem?_push_old tots1_eq (by omega), h1],
            by rw [getElem?_push_old fr1_eq (by omega), h2], h3⟩
        · have : r = P := Fin.ext (by simp only [P]; omega)
          subst this
          exact ⟨t, fu, getElem?_push_new tots1_eq (by omega), getElem?_push_new fr1_eq (by omega), rept⟩
    · have all : i.val = x.people.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨trivial, by omega, by omega, fun q => facts q (by omega)⟩
  · refine ⟨by simp, by simp, by simp, fun q hq => by simp at hq⟩

/-- **The US tax on each kind of a person's income arising in the US**: its
share of their return's regular tax (`usTax`), at most four times `big`. -/
def RepTax (q : Fin x.people.length) (t : taxes.returns.FromUs) : Prop :=
  t.wages.val = Stages.usTax g us (paidS x) (usGainS x g us) (input x).carried q .wages ∧
    t.dividends.val = Stages.usTax g us (paidS x) (usGainS x g us) (input x).carried q .dividends ∧
    t.pensions.val = Stages.usTax g us (paidS x) (usGainS x g us) (input x).carried q .pensions ∧
    t.wages.val ≤ 4 * big ∧ t.dividends.val ≤ 4 * big ∧ t.pensions.val ≤ 4 * big

theorem us_tax_loop1_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    (groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing))
    (hg : groups.val.map (groupAs x.people.length) = Stages.groups g us (paidS x) (usGainS x g us))
    (hm : ∀ grp ∈ groups.val, (∀ m ∈ grp.1.val, m.val < x.people.length) ∧ grp.1.length ≤ 2)
    (tots : alloc.vec.Vec taxes.us.Totals) (fr : alloc.vec.Vec taxes.returns.FromUs)
    (lt : tots.length = x.people.length) (lf : fr.length = x.people.length)
    (facts : ∀ q : Fin x.people.length, ∃ t f, tots.val[q.val]? = some t ∧ fr.val[q.val]? = some f ∧
      RepT (x := x) (g := g) (us := us) q t f) :
    taxes.returns.us_tax_loop1 x.us_figures groups (alloc.vec.Vec.len x.people) tots fr (alloc.vec.Vec.new _)
      0#usize ⦃ out => out.length = x.people.length ∧
      ∀ q : Fin x.people.length, ∃ t, out.val[q.val]? = some t ∧ RepTax (x := x) (g := g) (us := us) q t ⦄ := by
  unfold taxes.returns.us_tax_loop1
  have hbig := us_big_eq
  have F : ∀ q : Fin x.people.length, ∃ t, tots.val[q.val]? = some t ∧
      totals t = US.Received.totals us.rates.limits (Stages.first g us (paidS x) (usGainS x g us) (input x).carried q) :=
    fun q => by obtain ⟨t, f, h1, -, h3⟩ := facts q; exact ⟨t, h1, h3.1⟩
  apply loop.spec_decr_nat (measure := fun (_, i) => x.people.length - i.val)
    (inv := fun (out, i) => i.val ≤ x.people.length ∧ out.length = i.val ∧
      ∀ q : Fin x.people.length, q.val < i.val → ∃ t, out.val[q.val]? = some t ∧ RepTax (x := x) (g := g) (us := us) q t)
  · rintro ⟨out, i⟩ ⟨le, l1, done⟩
    simp only
    unfold taxes.returns.us_tax_loop1.body
    split
    · have ilt : i.val < x.people.length := by scalar_tac
      let P : Fin x.people.length := ⟨i.val, ilt⟩
      have room : out.val.length < Usize.max := by
        have := x.people.property; simp only [alloc.vec.Vec.length] at ilt l1; omega
      have hgo : Stages.groupOf g us (paidS x) (usGainS x g us) P =
          ((groups.val.findIdx? fun grp => decide (i ∈ grp.1.val)).bind fun j => groups.val[j]?).map
            (groupAs x.people.length) := by
        unfold Stages.groupOf
        rw [← hg]
        exact groupOf_find groups P i rfl
      step with group_of_spec groups i as ⟨o, o_eq, o_lt⟩
      apply WP.spec_bind (Pₘ := fun out1 => ∃ t, out1.val = out.val ++ [t] ∧
        RepTax (x := x) (g := g) (us := us) P t)
      · cases o with
        | none =>
          have : (groups.val.findIdx? fun grp => decide (i ∈ grp.1.val)) = none := by rw [← o_eq]; rfl
          rw [this] at hgo
          step with alloc.vec.Vec.push_spec out _ room as ⟨out1, out1_eq⟩
          have zero : ∀ k, Stages.usTax g us (paidS x) (usGainS x g us) (input x).carried P k = 0 := by
            intro k; unfold Stages.usTax; rw [hgo]; rfl
          exact ⟨_, out1_eq, by simp [RepTax, zero]⟩
        | some j =>
          have jlt := o_lt j rfl
          have : (groups.val.findIdx? fun grp => decide (i ∈ grp.1.val)) = some j.val := by rw [← o_eq]; rfl
          rw [this, Option.bind_some, List.getElem?_eq_getElem (by simpa using jlt), Option.map_some] at hgo
          step with alloc.vec.Vec.index_usize_spec groups j jlt as ⟨v, filing, v_eq⟩
          have vmem : (v, filing) ∈ groups.val := by rw [v_eq]; exact List.getElem_mem _
          obtain ⟨vrange, vlen⟩ := hm _ vmem
          rw [← v_eq] at hgo
          have hT := totalsAt_eq tots _ F v.val vrange
          have within : usTotalsWithin big ((totalsAt tots v.val).foldr US.Totals.add US.Totals.zero) := by
            rw [hT]
            refine groupTotals_within _ (by simp only [List.length_map]; exact le_trans (List.length_filterMap_le _ _) vlen)
              fun t tmem => ?_
            obtain ⟨q, -, rfl⟩ := List.mem_map.mp tmem
            obtain ⟨t', f', -, -, h3⟩ := facts q
            rw [← h3.1]; exact h3.2.1
          step with totals_of_spec tots v (fun m mem => by rw [lt]; exact vrange m mem) within 0#usize as ⟨t, t_eq⟩
          rw [List.drop_zero] at t_eq
          have small : usTotalsWithin big (totals t) := by rw [t_eq]; exact within
          have hT' : US.totals us.rates.limits ((groupAs x.people.length (v, filing)).1.map
              (Stages.first g us (paidS x) (usGainS x g us) (input x).carried)) = totals t := by
            rw [t_eq, hT]
            simp [US.totals, groupAs, List.map_map, Function.comp_def]
          step with regular_tax_spec x.us_figures filing t us.rates hd.usFigures hv.figures (small_usFigures hs) small
            as ⟨regular, regular_eq⟩
          step with us_gross_spec filing t small as ⟨gross0, gross0_eq⟩
          step with absorbed_spec t.capital small.short small.long small.gains as ⟨ab, ab_eq⟩
          step as ⟨gross, gross_eq⟩
          obtain ⟨t0, f, -, hf, rept⟩ := facts P
          obtain ⟨flt, hf⟩ := List.getElem?_eq_some_iff.mp hf
          step with alloc.vec.Vec.index_usize_spec fr i (by rw [lf]; exact ilt) as ⟨fu, fu_eq⟩
          rw [hf] at fu_eq
          subst fu
          have rle : regular.val ≤ 4 * big := by
            rw [regular_eq]
            exact le_trans (us_regularTax_le _ _ _) (le_trans (us_taxableIncome_le _ _ _) (us_agi_le _ small))
          have fits : ∀ y : U128, y.val ≤ 2 * big → regular.val * min y.val gross.val ≤ U128.max := by
            intro y hy
            have := Nat.mul_le_mul rle (le_trans (Nat.min_le_left y.val gross.val) hy)
            scalar_tac
          step with share_spec regular f.wages gross (fits _ rept.2.2.2.2.2.1) as ⟨a, a_eq⟩
          step with share_spec regular f.dividends gross (fits _ rept.2.2.2.2.2.2.1) as ⟨b, b_eq⟩
          step with share_spec regular f.pensions gross (fits _ rept.2.2.2.2.2.2.2) as ⟨c, c_eq⟩
          step with alloc.vec.Vec.push_spec out _ room as ⟨out1, out1_eq⟩
          have hu : ∀ k, Stages.usTax g us (paidS x) (usGainS x g us) (input x).carried P k =
              share regular.val (Returns.usFromUS (Stages.first g us (paidS x) (usGainS x g us) (input x).carried P) k)
                gross.val := by
            intro k
            unfold Stages.usTax
            rw [hgo]
            simp only [Option.elim]
            rw [hT', regular_eq, gross_eq, gross0_eq, ab_eq]
            rfl
          refine ⟨_, out1_eq, by rw [a_eq, hu, rept.2.2.1], by rw [b_eq, hu, rept.2.2.2.1], by rw [c_eq, hu, rept.2.2.2.2.1],
            by rw [a_eq]; exact le_trans (share_le _ _ _) rle, by rw [b_eq]; exact le_trans (share_le _ _ _) rle,
            by rw [c_eq]; exact le_trans (share_le _ _ _) rle⟩
      · rintro out1 ⟨t1, out1_eq, rep1⟩
        step as ⟨i1, i1_eq⟩
        simp only [alloc.vec.Vec.length] at l1
        refine ⟨by omega, ?_, fun r hr => ?_, by omega⟩
        · simp only [alloc.vec.Vec.length, out1_eq, List.length_append, List.length_singleton]; omega
        · by_cases old : r.val < i.val
          · obtain ⟨t', h1, h2⟩ := done r old
            exact ⟨t', by rw [getElem?_push_old out1_eq (by omega), h1], h2⟩
          · have : r = P := Fin.ext (by simp only [P]; omega)
            subst this
            exact ⟨t1, getElem?_push_new out1_eq (by omega), rep1⟩
    · have all : i.val = x.people.length := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨by omega, fun q => done q (by omega)⟩
  · refine ⟨by simp, by simp, fun q hq => by simp at hq⟩

/-- **The US tax each person's income arising in the US bears, by kind**
(`usTax`). -/
theorem us_tax_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {cad paidCA paid xs_us xs_ca us_gain ca_gain} (h0 : Tab0At x g us ca cad paidCA paid xs_us xs_ca us_gain ca_gain)
    (groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing))
    (hg : groups.val.map (groupAs x.people.length) = Stages.groups g us (paidS x) (usGainS x g us))
    (hm : ∀ grp ∈ groups.val, (∀ m ∈ grp.1.val, m.val < x.people.length) ∧ grp.1.length ≤ 2) :
    taxes.returns.us_tax x xs_us paid us_gain groups ⦃ out => out.length = x.people.length ∧
      ∀ q : Fin x.people.length, ∃ t, out.val[q.val]? = some t ∧ RepTax (x := x) (g := g) (us := us) q t ⦄ := by
  unfold taxes.returns.us_tax
  step with us_tax_loop0_spec hv hs hd h0 as ⟨f, tots, fr, f_eq, lt, lf, facts⟩
  subst f_eq
  exact us_tax_loop1_spec hv hs hd groups hg hm tots fr lt lf facts

end Setting

/-! ## Canada's reading of a person, bounded -/

theorem overFifteen_le (k : Kind) (income paid : ℕ) : Canada.overFifteen k income paid ≤ paid := by
  unfold Canada.overFifteen; split <;> omega

theorem nonBusinessIncomeTax_le (k : Kind) (income paid claim : ℕ) :
    Canada.nonBusinessIncomeTax k income paid claim ≤ paid := by
  unfold Canada.nonBusinessIncomeTax; omega

theorem caBaseAt_amount_le {P : Type} (g : Given P ℕ) (p : P) (xs inUSD : List (Payment P ℕ Item × CanadaUS.Item)) (gain : ℕ)
    (gainAt : Source) (deducted : ℕ) (k : Kind) (s : Source) :
    (Returns.caBaseAt g p xs inUSD gain gainAt deducted).amount k s ≤
      2 * total xs (·.1.amount) + gain := by
  have := caBaseAt_cell_le g p xs inUSD k s
  simp only [Returns.caBaseAt]
  split
  · split <;> omega
  · omega

theorem caBase_amount_le {P : Type} (g : Given P ℕ) (p : P) (xs : List (Payment P ℕ Item × CanadaUS.Item)) (gain : ℕ)
    (gainAt : Source) (deducted : ℕ) (k : Kind) (s : Source) :
    (Returns.caBase g p xs gain gainAt deducted).amount k s ≤
      2 * total xs (·.1.amount) + gain := caBaseAt_amount_le g p xs xs gain gainAt deducted k s

theorem usIncomeWithin_of (i : taxes.Income) {m : ℕ} (h : ∀ k s, (income i).amount k s ≤ m) : usIncomeWithin m i :=
  ⟨⟨h .wages .us, h .wages .canada, h .wages .resourced⟩, ⟨h .interest .us, h .interest .canada, h .interest .resourced⟩,
    ⟨h .dividends .us, h .dividends .canada, h .dividends .resourced⟩, ⟨h .gains .us, h .gains .canada, h .gains .resourced⟩,
    ⟨h .pensions .us, h .pensions .canada, h .pensions .resourced⟩,
    ⟨h .benefits .us, h .benefits .canada, h .benefits .resourced⟩⟩

/-- **A person's income as Canada reads it is at most 2⁵⁰ in each amount**,
when what they were paid and their gain are. -/
theorem caIncome_small {P : Type} (i : taxes.canada.Income) (xs : List (Payment P ℕ Item × CanadaUS.Item)) (gain : ℤ)
    (d : ℕ) (h : canadaIncome i = Returns.caIncome xs gain d) (hx : total xs (·.1.amount) ≤ 2 ^ 50)
    (hg : gain.natAbs ≤ 2 ^ 50) :
    i.employment.val ≤ 2 ^ 50 ∧ i.pension.val ≤ 2 ^ 50 ∧ i.arrangement.val ≤ 2 ^ 50 ∧ i.cpp.val ≤ 2 ^ 50 ∧
      i.oas.val ≤ 2 ^ 50 ∧ i.social_security.val ≤ 2 ^ 50 ∧ i.rrsp.val ≤ 2 ^ 50 ∧ i.rrif.val ≤ 2 ^ 50 ∧
      i.interest.val ≤ 2 ^ 50 ∧ i.eligible.val ≤ 2 ^ 50 ∧ i.other.val ≤ 2 ^ 50 ∧ i.parental_ei.val ≤ 2 ^ 50 ∧ i.gains.val ≤ 2 ^ 50 ∧
      i.losses.val ≤ 2 ^ 50 := by
  have am : ∀ pick, Returns.amount xs pick ≤ 2 ^ 50 := fun pick => le_trans (amount_le_total xs pick) hx
  have e1 : i.employment.val = _ := congrArg Canada.Income.employment h
  have e2 : i.pension.val = _ := congrArg Canada.Income.pension h
  have e3 : i.arrangement.val = _ := congrArg Canada.Income.arrangement h
  have e4 : i.cpp.val = _ := congrArg Canada.Income.cpp h
  have e5 : i.oas.val = _ := congrArg Canada.Income.oas h
  have e6 : i.social_security.val = _ := congrArg Canada.Income.socialSecurity h
  have e7 : i.rrsp.val = _ := congrArg Canada.Income.rrsp h
  have e8 : i.rrif.val = _ := congrArg Canada.Income.rrif h
  have e9 : i.interest.val = _ := congrArg Canada.Income.interest h
  have e10 : i.eligible.val = _ := congrArg Canada.Income.eligible h
  have e11 : i.other.val = _ := congrArg Canada.Income.other h
  have e12 : i.gains.val = _ := congrArg Canada.Income.gains h
  have ei : i.parental_ei.val = _ := congrArg Canada.Income.parentalEi h
  have e13 : i.losses.val = _ := congrArg Canada.Income.losses h
  simp only [Returns.caIncome] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 ei
  refine ⟨by rw [e1]; exact am _, by rw [e2]; omega, by rw [e3]; exact am _, by rw [e4]; exact am _,
    by rw [e5]; exact am _, by rw [e6]; exact am _, by rw [e7]; exact am _, by rw [e8]; omega,
    by rw [e9]; exact le_trans (Nat.sub_le _ _) (am _), by rw [e10]; exact am _, by rw [e11]; exact am _,
    by rw [ei]; exact am _, by rw [e12]; omega, by rw [e13]; omega⟩

theorem incomeSmall_of {i : taxes.canada.Income}
    (h : i.employment.val ≤ 2 ^ 50 ∧ i.pension.val ≤ 2 ^ 50 ∧ i.arrangement.val ≤ 2 ^ 50 ∧ i.cpp.val ≤ 2 ^ 50 ∧
      i.oas.val ≤ 2 ^ 50 ∧ i.social_security.val ≤ 2 ^ 50 ∧ i.rrsp.val ≤ 2 ^ 50 ∧ i.rrif.val ≤ 2 ^ 50 ∧
      i.interest.val ≤ 2 ^ 50 ∧ i.eligible.val ≤ 2 ^ 50 ∧ i.other.val ≤ 2 ^ 50 ∧ i.parental_ei.val ≤ 2 ^ 50 ∧ i.gains.val ≤ 2 ^ 50 ∧
      i.losses.val ≤ 2 ^ 50) : IncomeSmall i := by
  have b : (2 : ℕ) ^ 50 ≤ big := by simp [big]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ei, h12, h13⟩ := h
  exact ⟨le_trans h1 b, le_trans h2 b, le_trans h3 b, le_trans h4 b, le_trans h5 b, le_trans h6 b, le_trans h7 b,
    le_trans h8 b, le_trans h9 b, le_trans h10 b, le_trans h11 b, le_trans h12 b, le_trans h13 b, by simp only [big]; omega⟩

theorem placesOf_length {P : Type} (who : Usize → P) (paid : alloc.vec.Vec taxes.Payment) :
    ∀ l : List Usize, (∀ i ∈ l, i.val < paid.length) → (placesOf who paid l).length = l.length
  | [], _ => rfl
  | i :: rest, h => by
    rw [placesOf_cons _ _ _ (h i List.mem_cons_self), List.length_cons, List.length_cons,
      placesOf_length who paid rest fun j m => h j (List.mem_cons_of_mem _ m)]

section Setting

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}

theorem usView_eq (hd : (input x).Describes g us ca) (P : Fin x.people.length) :
    us.view (g.facts P) = legal x.people.length (x.people.val[P.val]'(by simp)).us_view := by
  rw [hd.facts]; exact hd.usView P

theorem spouse_isSome (hv : InputValid x) (P : Fin x.people.length) :
    ((x.people.val[P.val]'(by simp)).us_view.spouse.bind (person x.people.length)).isSome =
      (x.people.val[P.val]'(by simp)).us_view.spouse.isSome := by
  have mem : x.people.val[P.val]'(by simp) ∈ x.people.val := List.getElem_mem _
  have := (hv.spouses _ mem).2.1
  cases h : (x.people.val[P.val]'(by simp)).us_view.spouse with
  | none => rfl
  | some q => simp [person, this q h]

theorem married_eq (hv : InputValid x) (hd : (input x).Describes g us ca) (P : Fin x.people.length) :
    Stages.married g us P = (x.people.val[P.val]'(by simp)).us_view.spouse.isSome := by
  unfold Stages.married
  rw [usView_eq hd P]
  exact spouse_isSome hv P

theorem abroad_eq (hd : (input x).Describes g us ca) (P : Fin x.people.length) :
    g.abroad P = (x.people.val[P.val]'(by simp)).facts.status.resident_in_canada := by
  show (g.facts P).status.residentInCanada = _
  rw [hd.facts]; rfl

end Setting

theorem leftover_le (a b c d : ℕ) : CanadaUS.leftover a b c d ≤ c := by
  unfold CanadaUS.leftover; omega

theorem usCredit_le_us (a b c d : ℕ) : CanadaUS.usCredit a b c d ≤ a := by
  unfold CanadaUS.usCredit; omega

theorem int_le_of_natAbs {z : ℤ} {m : ℕ} (h : z.natAbs ≤ m) : -(m : ℤ) ≤ z ∧ z ≤ m := by
  rcases Int.natAbs_eq z with e | e <;> constructor <;> omega

section Setting

variable (x : taxes.returns.Input) (g : Given (Fin x.people.length) ℕ)
  (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
  (ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates)

/-- **What the second loop computes of person `q`**: Canada's return as filed,
small enough for its lemmas; Canada's tax on it before the foreign tax credit,
at most 2⁷⁵; where their gain arises; the treaty's credits on each kind
arising in the US, each at most four times `big`; and Canada's tax on each
category's income from each source, each at most 2⁷⁶. -/
structure Rep1At (view : Stages.Views x.people.length) (caGain : Fin x.people.length → ℤ) (q : Fin x.people.length) (f : taxes.canada.Return) (ga : taxes.Source) (t : taxes.returns.FromUs)
    (cp : taxes.us.PerCategory (taxes.PerSource U128)) : Prop where
  filed : canadaReturn f = Stages.At.filed g us ca view (usGainS x g us) caGain (input x).carried q
  filedSmall : ReturnSmall x.canada_rates f
  before : Stages.At.before g us ca view (usGainS x g us) caGain (input x).carried q ≤ 2 ^ 75
  gainAt : source ga = Stages.At.gainAt g us ca view (usGainS x g us) caGain (input x).carried q
  wages : t.wages.val = Stages.At.treaty g us ca view (usGainS x g us) caGain (input x).carried q .wages
  dividends :
    t.dividends.val = Stages.At.treaty g us ca view (usGainS x g us) caGain (input x).carried q .dividends
  pensions :
    t.pensions.val = Stages.At.treaty g us ca view (usGainS x g us) caGain (input x).carried q .pensions
  treatyLe : t.wages.val ≤ 4 * big ∧ t.dividends.val ≤ 4 * big ∧ t.pensions.val ≤ 4 * big
  canadaPaid : baskets cp = Stages.At.canadaPaid g us ca view (usGainS x g us) caGain (input x).carried q
  canadaPaidLe : ∀ c s, baskets cp c s ≤ 2 ^ 76

abbrev Rep1 := Rep1At x g us ca (Stages.Views.common (paidS x)) (caGainS x g ca)

variable {x g us ca}

theorem fromUS_filter_le (L : Kind → ℕ) (B : ℕ) (c : US.Category) (h1 : L .wages ≤ B) (h2 : L .dividends ≤ B)
    (h3 : L .pensions ≤ B) : total (Returns.fromUS.filter (US.category · = c)) L ≤ 2 * B := by
  cases c <;> simp [total, Returns.fromUS, US.category] <;> omega


end Setting

section Setting

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}

/-! ## The second loop: Canada's returns and the treaty's credits -/

theorem giftsSmall_of (hv : InputValid x) (hs : (input x).Small) : GiftsSmall x := fun q =>
  ⟨(hv.carried _ (List.getElem_mem _)).2.2, (small_gifts hv hs q).1⟩

theorem paidRep_of (hs : (input x).Small) {paid xs_us xs_ca us_gain ca_gain}
    (h0 : Tab0 x g us ca paid xs_us xs_ca us_gain ca_gain) : PaidRep x paid := by
  intro q
  obtain ⟨-, -, -, -, -, rows⟩ := h0
  obtain ⟨a, u, c, ug, cg, ha, -, -, -, -, rep⟩ := rows q
  exact ⟨a, ha, rep.range, rep.paid, small_paidS hs q⟩

/-- The selected quotes implement the views' two translations, on the
bounded amounts the annual table calculation can present. -/
def CreditView (x : taxes.returns.Input) (view : Stages.Views x.people.length)
    (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes)) : Prop :=
  ∀ (p : Fin x.people.length) (i : Usize), i.val = p.val →
    ((match quotes with
    | none => Result.ok (none, none)
    | some entries => do
      let row ← entries.index_usize i
      Result.ok (some row.usd_to_cad, some row.cad_to_usd)) :
      Result (Option taxes.currency.Quote × Option taxes.currency.Quote)) ⦃ r =>
      (∀ a : U128, a.val ≤ 4 * big → taxes.returns.credit_amount a r.1 ⦃ b => b.val = view.toCA p a.val ⦄) ∧
      (∀ a : U128, a.val ≤ 2 ^ 75 → taxes.returns.credit_amount a r.2 ⦃ b => b.val = view.toUS p a.val ⦄) ⦄

private theorem commonCreditView (x : taxes.returns.Input) : CreditView x (Stages.Views.common (paidS x)) none := by
  intro p i h
  simp [WP.spec_ok]

set_option maxHeartbeats 4000000 in
theorem year1_loop1_at_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    (cad : alloc.vec.Vec taxes.Payment) (view : Stages.Views x.people.length)
    (hUS : view.us = paidS x) (caGain : Fin x.people.length → ℤ)
    (gainLaw : ∀ p, caGain p = ca.taxed g.wrapper ((input x).canadaGains p) - Returns.donated (view.canada p) true)
    (sameLength : cad.length = x.paid.length) (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes))
    (chosen : CreditView x view quotes)
    (smallUS : ∀ p a, a ≤ 2 ^ 75 → view.toUS p a ≤ 2 ^ 75)
    (smallCA : ∀ p a, a ≤ 4 * big → view.toCA p a ≤ 8 * big)
    (smallCap : ∀ p a, a ≤ 2 * 2 ^ 50 → view.toCA p a ≤ 4 * 2 ^ 50)
    (boundGift : ∀ p, total (view.canada p) giftGain ≤ 2 ^ 50)
    (boundGain : ∀ p, (caGain p).natAbs ≤ 2 ^ 50)
    {paid xs_us xs_ca us_gain ca_gain} (h0 : Tab0At x g us ca cad view.canada paid xs_us xs_ca us_gain ca_gain)
    (hpaid : PaidRepAt x cad view.canada paid)
    (sourceRead : ∀ p : Fin x.people.length, ∀ c, xs_ca.val[p.val]? = some c →
      itemsAs (personOr x.people.length p) x.paid c = Stages.xsCA g ca (paidS x) p)
    (tax : alloc.vec.Vec taxes.returns.FromUs)
    (htax : ∀ q : Fin x.people.length, ∃ t, tax.val[q.val]? = some t ∧ RepTax (x := x) (g := g) (us := us) q t) :
    taxes.returns.year1_at_loop1 x.year x.people x.wrappers x.joint x.joint_before x.us_shelters x.canada_shelters
      x.us_figures x.canada_rates x.paid cad quotes (alloc.vec.Vec.len x.people) paid xs_us xs_ca us_gain ca_gain tax
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize ⦃ r =>
      r.1.length = x.people.length ∧ r.2.1.length = x.people.length ∧ r.2.2.1.length = x.people.length ∧
      r.2.2.2.length = x.people.length ∧
      ∀ q : Fin x.people.length, ∃ f ga t cp, r.1.val[q.val]? = some f ∧ r.2.1.val[q.val]? = some ga ∧
        r.2.2.1.val[q.val]? = some t ∧ r.2.2.2.val[q.val]? = some cp ∧ Rep1At x g us ca view caGain q f ga t cp ⦄ := by
  unfold taxes.returns.year1_at_loop1
  obtain ⟨lp, lu, lc, lg, lcg, h0⟩ := h0
  have hb : (2 : ℕ) ^ 50 ≤ big := by simp [big]
  have hbig : big = 2 ^ 56 := rfl
  have rs := small_canadaRates hv hs
  have hrates : ca.rates = canadaRates x.canada_rates := hd.canadaRates
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, i) => x.people.length - i.val)
    (inv := fun (filed, gain_at, tc, cps, i) => i.val ≤ x.people.length ∧ filed.length = i.val ∧
      gain_at.length = i.val ∧ tc.length = i.val ∧ cps.length = i.val ∧
      ∀ q : Fin x.people.length, q.val < i.val → ∃ f ga t cp, filed.val[q.val]? = some f ∧
        gain_at.val[q.val]? = some ga ∧ tc.val[q.val]? = some t ∧ cps.val[q.val]? = some cp ∧
        Rep1At x g us ca view caGain q f ga t cp)
  · rintro ⟨filed, gain_at, tc, cps, i⟩ ⟨le, l1, l2, l3, l4, facts⟩
    simp only
    unfold taxes.returns.year1_at_loop1.body
    split
    · have lt : i.val < x.people.length := by scalar_tac
      let P : Fin x.people.length := ⟨i.val, lt⟩
      have room : i.val < Usize.max := by have := x.people.property; simp only [alloc.vec.Vec.length] at lt; omega
      obtain ⟨a, u, c, ug, cg, ha, hu, hc, hug, hcg, rep⟩ := h0 P
      have paidLookup := ha
      obtain ⟨alt, ha⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨ult, hu⟩ := List.getElem?_eq_some_iff.mp hu
      have caLookup := hc
      obtain ⟨clt, hc⟩ := List.getElem?_eq_some_iff.mp hc
      obtain ⟨glt, hug⟩ := List.getElem?_eq_some_iff.mp hug
      obtain ⟨cglt, hcg⟩ := List.getElem?_eq_some_iff.mp hcg
      obtain ⟨t, ht, tw, td, tp, twle, tdle, tple⟩ := htax P
      obtain ⟨tlt, ht⟩ := List.getElem?_eq_some_iff.mp ht
      have plt : i.val < x.people.val.length := lt
      have usFits : total (pairsOf x.paid u.val) (·.1) ≤ 2 ^ 50 := by
        rw [← total_itemsOf (personOr x.people.length P) x.paid u.val (·.1)]
        exact le_trans (by rw [← itemsAs, rep.xsUS]; exact total_items_le _ _ _) (small_paidS hs P)
      have sourceItems := sourceRead P c caLookup
      have sourceB : total (pairsOf x.paid c.val) (·.1) ≤ 2 ^ 50 := by
        rw [← total_itemsOf (personOr x.people.length P) x.paid c.val (·.1), ← itemsAs, sourceItems]
        exact (total_items_le _ _ _).trans (small_paidS hs P)
      obtain ⟨pa, hap, caRange, caRead, caBound⟩ := hpaid P
      have same : pa = a := Option.some.inj (hap.symm.trans paidLookup)
      subst pa
      have caFits : total (pairsOf cad c.val) (·.1) ≤ 2 ^ 50 := by
        rw [← total_itemsOf (personOr x.people.length P) cad c.val (·.1)]
        exact le_trans (by rw [← itemsAs, rep.xsCA]; exact total_items_le _ _ _) caBound
      have sourcePlaced : placed x.paid c := fun cell mem =>
        let h := rep.caPlaced cell mem
        ⟨by rw [← sameLength]; exact h.1, h.2⟩
      have caFits2 : 2 * total (pairsOf cad c.val) (·.1) ≤ big := by omega
      have cgle := boundGain P
      have ugle := usGainS_le (g := g) (us := us) hs P
      have nativeGain : cg.val = caGain P := rep.caGain.trans (gainLaw P).symm
      rw [← nativeGain] at cgle
      rw [← rep.usGain] at ugle
      have caItemsW : ∀ who : Usize → Fin x.people.length,
          total (itemsAs who cad c) (fun e => e.1.amount) ≤ 2 ^ 50 := fun who => by
        rw [itemsAs, total_itemsOf who cad c.val (·.1)]; exact caFits
      have caItems := caItemsW (personOr x.people.length P)
      have caItems' := caItemsW (personOr x.people.val.length P)
      -- The person and their lists.
      step with alloc.vec.Vec.index_usize_spec x.people i plt as ⟨person, person_eq⟩
      have hab : g.abroad P = person.facts.status.resident_in_canada := by rw [person_eq]; exact abroad_eq hd P
      have hm : Stages.married g us P = person.us_view.spouse.isSome := by rw [person_eq]; exact married_eq hv hd P
      step with alloc.vec.Vec.index_usize_spec xs_ca i clt as ⟨xs, xs_eq⟩
      rw [hc] at xs_eq
      subst xs
      step with chosen P i rfl as ⟨toCA, toUS, intoCA, intoUS⟩
      step with alloc.vec.Vec.index_usize_spec xs_us i ult as ⟨v3, v3_eq⟩
      rw [hu] at v3_eq
      subst v3
      -- What the US would tax a non-citizen on.
      step with at_source_spec x i u person (by rw [person_eq]; exact List.getElem?_eq_getElem plt) rep.usPlaced
        (le_trans usFits hb) us.rates hd.usFigures hv.figures as ⟨st, st_w, st_d, st_p⟩
      have asS : ∀ k, Stages.atSource g us (paidS x) P k = CanadaUS.nonCitizenTax us.rates
          person.us_view.spouse.isSome (fromUSPairs x.paid u person.facts.status.resident_in_canada k) :=
        atSource_eq g us (paidS x) P _ x.paid u rep.xsUS _ _ hab hm
      have stle : ∀ k, CanadaUS.nonCitizenTax us.rates person.us_view.spouse.isSome
          (fromUSPairs x.paid u person.facts.status.resident_in_canada k) ≤ 2 * 2 ^ 50 := fun k =>
        le_trans (nonCitizenTax_le _ _ _) (by have := fromUSPairs_le x.paid u person.facts.status.resident_in_canada k; omega)
      have asw : Stages.atSource g us (paidS x) P .wages = st.wages.val := by rw [asS, st_w]
      have asd : Stages.atSource g us (paidS x) P .dividends = st.dividends.val := by rw [asS, st_d]
      have asp : Stages.atSource g us (paidS x) P .pensions = st.pensions.val := by rw [asS, st_p]
      have stw : st.wages.val ≤ 2 * 2 ^ 50 := by rw [st_w]; exact stle _
      have std : st.dividends.val ≤ 2 * 2 ^ 50 := by rw [st_d]; exact stle _
      have stp : st.pensions.val ≤ 2 * 2 ^ 50 := by rw [st_p]; exact stle _
      -- Canada's reading of income arising in the US.
      step with ca_base_at_spec (personOr x.people.length P) cad x.paid g P _ hab c 0#u128 .Canada 0#u128 rep.caPlaced sourcePlaced (by omega) caFits2
        as ⟨fu, fu_eq⟩
      have fule : ∀ k, (income fu).amount k .us ≤ 2 * 2 ^ 50 := fun k => by
        rw [fu_eq]
        refine le_trans (caBaseAt_amount_le _ _ _ _ _ _ _ _ _)
          (le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (caItemsW _)) (le_refl _)) ?_)
        simp
      have cfS : ∀ k, Stages.At.caFromUS g ca view P k = (income fu).amount k .us := fun k => by
        rw [fu_eq, rep.xsCA, sourceItems]
        unfold Stages.At.caFromUS
        rw [hUS]; rfl
      have cfw : Stages.At.caFromUS g ca view P .wages = fu.wages.us.val := cfS _
      have cfd : Stages.At.caFromUS g ca view P .dividends = fu.dividends.us.val := cfS _
      have cfp : Stages.At.caFromUS g ca view P .pensions = fu.pensions.us.val := cfS _
      have fw : fu.wages.us.val ≤ 2 * 2 ^ 50 := fule .wages
      have fd : fu.dividends.us.val ≤ 2 * 2 ^ 50 := fule .dividends
      have fp : fu.pensions.us.val ≤ 2 * 2 ^ 50 := fule .pensions
      -- The US tax.
      step with alloc.vec.Vec.index_usize_spec tax i tlt as ⟨ut, ut_eq⟩
      rw [ht] at ut_eq
      subst ut
      step with intoCA t.wages twle as ⟨twCA, twCA_eq⟩
      step with intoCA t.dividends tdle as ⟨tdCA, tdCA_eq⟩
      step with intoCA t.pensions tple as ⟨tpCA, tpCA_eq⟩
      step with intoCA st.wages (by omega) as ⟨swCA, swCA_eq⟩
      step with intoCA st.dividends (by omega) as ⟨sdCA, sdCA_eq⟩
      step with intoCA st.pensions (by omega) as ⟨spCA, spCA_eq⟩
      have twCAle := smallCA P t.wages.val twle
      have tdCAle := smallCA P t.dividends.val tdle
      have tpCAle := smallCA P t.pensions.val tple
      have swCAle := smallCap P st.wages.val stw
      have sdCAle := smallCap P st.dividends.val std
      have spCAle := smallCap P st.pensions.val stp
      rw [← twCA_eq] at twCAle
      rw [← tdCA_eq] at tdCAle
      rw [← tpCA_eq] at tpCAle
      rw [← swCA_eq] at swCAle
      rw [← sdCA_eq] at sdCAle
      rw [← spCA_eq] at spCAle
      -- s. 20(11).
      step with canada_over_fifteen_spec .Wages fu.wages.us twCA (by omega) as ⟨i1, i1_eq⟩
      step with canada_over_fifteen_spec .Dividends fu.dividends.us tdCA (by omega) as ⟨i2, i2_eq⟩
      step with canada_over_fifteen_spec .Pensions fu.pensions.us tpCA (by omega) as ⟨i3, i3_eq⟩
      have h1 : i1.val ≤ twCA.val := by rw [i1_eq]; exact overFifteen_le _ _ _
      have h2 : i2.val ≤ tdCA.val := by rw [i2_eq]; exact overFifteen_le _ _ _
      have h3 : i3.val ≤ tpCA.val := by rw [i3_eq]; exact overFifteen_le _ _ _
      step as ⟨i4, i4_eq⟩
      step as ⟨i5, i5_eq⟩
      step as ⟨deducted, deducted_eq⟩
      have dedS : Stages.At.deducted g us ca view (usGainS x g us) (input x).carried P = deducted.val := by
        unfold Stages.At.deducted
        simp only [total, Returns.fromUS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        rw [cfw, cfd, cfp, hUS, ← tw, ← td, ← tp, ← twCA_eq, ← tdCA_eq, ← tpCA_eq, deducted_eq, i5_eq, i4_eq, i1_eq, i2_eq, i3_eq]
        rfl
      -- What Canada credits.
      step with canada_non_business_income_tax_spec .Wages fu.wages.us twCA 0#u128 (by omega) as ⟨i6, i6_eq⟩
      step as ⟨i7, i7_eq⟩
      step with canada_non_business_income_tax_spec .Dividends fu.dividends.us tdCA 0#u128 (by omega)
        as ⟨i8, i8_eq⟩
      step as ⟨i9, i9_eq⟩
      step with canada_non_business_income_tax_spec .Pensions fu.pensions.us tpCA 0#u128 (by omega)
        as ⟨i10, i10_eq⟩
      step as ⟨i11, i11_eq⟩
      have crS : ∀ k (r : U128) (y : U128) (f : U128) (tk : U128) (ak : U128) (kk : taxes.Kind), kind kk = k →
          Stages.At.caFromUS g ca view P k = f.val →
          view.toCA P (Stages.usTax g us (paidS x) (usGainS x g us) (input x).carried P k) = tk.val →
          view.toCA P (Stages.atSource g us (paidS x) P k) = ak.val →
          y.val = Canada.nonBusinessIncomeTax (kind kk) f.val tk.val (0#u128).val → r.val = min y.val ak.val →
          Stages.At.creditable g us ca view (usGainS x g us) (input x).carried P k = r.val := by
        intro k r y f tk ak kk hk hf ht ha hy hr
        unfold Stages.At.creditable
        rw [hUS, hf, ht, ha, hr, hy, hk]; rfl
      have crw := crS .wages i7 i6 fu.wages.us twCA swCA .Wages rfl cfw (by rw [← tw, twCA_eq]) (by rw [asw, swCA_eq]) i6_eq i7_eq
      have crd := crS .dividends i9 i8 fu.dividends.us tdCA sdCA .Dividends rfl cfd (by rw [← td, tdCA_eq]) (by rw [asd, sdCA_eq]) i8_eq i9_eq
      have crp := crS .pensions i11 i10 fu.pensions.us tpCA spCA .Pensions rfl cfp (by rw [← tp, tpCA_eq]) (by rw [asp, spCA_eq]) i10_eq i11_eq
      have h7 : i7.val ≤ swCA.val := by rw [i7_eq]; exact Nat.min_le_right _ _
      have h9 : i9.val ≤ sdCA.val := by rw [i9_eq]; exact Nat.min_le_right _ _
      have h11 : i11.val ≤ spCA.val := by rw [i11_eq]; exact Nat.min_le_right _ _
      -- The RRSP.
      step with alloc.vec.Vec.index_usize_spec paid i alt as ⟨v4, v4_eq⟩
      rw [ha] at v4_eq
      subst v4
      step with contributed_to_spec (personOr x.people.length P) cad x.wrappers a .Rrsp caRange
        (by rw [caRead]; exact le_trans caBound hb) 0#usize as ⟨rrsp, rrsp_eq⟩
      have rrspS : rrsp.val = Returns.contributedTo g.wrapper (view.canada P) .rrsp := by
        rw [rrsp_eq, List.drop_zero, hd.wrapper, ← caRead]; rfl
      have rrspLe : rrsp.val ≤ 2 ^ 50 := by
        rw [rrspS]; exact le_trans (contributedTo_le _ _ _) caBound
      -- Canada's income.
      step with alloc.vec.Vec.index_usize_spec ca_gain i cglt as ⟨i12, i12_eq⟩
      rw [hcg] at i12_eq
      subst i12
      have cgb := int_le_of_natAbs cgle
      step with ca_income_spec (personOr x.people.length P) cad c cg deducted rep.caPlaced (le_trans caFits hb)
        (by scalar_tac) as ⟨i13, i13_eq⟩
      have inc := caIncome_small i13 _ _ _ i13_eq caItems cgle
      step as ⟨i14, i14_eq⟩
      step as ⟨i15, i15_eq⟩
      have h15 : i15.val ≤ 2 ^ 50 := by
        rw [i15_eq]; exact le_trans (Canada.deduction_le _ _ _).1 rrspLe
      step with from_us_total_spec ({ wages := fu.wages.us, dividends := fu.dividends.us, pensions := fu.pensions.us } :
        taxes.returns.FromUs) (by simp only; scalar_tac) as ⟨i16, i16_eq⟩
      step as ⟨i17, i17_eq⟩
      step with from_us_total_spec ({ wages := i7, dividends := i9, pensions := i11 } : taxes.returns.FromUs)
        (by simp only; scalar_tac) as ⟨i18, i18_eq⟩
      have mins := small_minimum hv hs P
      rw [← person_eq] at mins
      step with list_sum_spec person.carried.minimum (by scalar_tac) 0#usize as ⟨i19, i19_eq⟩
      rw [List.drop_zero] at i19_eq
      step with claimed_gifts_at_spec cad view.canada hv hd (giftsSmall_of hv hs) hpaid P i rfl as ⟨gs, gs_eq, gsle⟩
      have gfits : total (placesAs (personOr x.people.length P) cad a) giftGain ≤ big := by
        rw [caRead]; exact le_trans (boundGift P) hb
      step with donated_spec (personOr x.people.length P) cad a false caRange gfits 0#usize as ⟨dn, dn_eq⟩
      have dn_eq' : dn.val = Returns.donated (view.canada P) false := by
        rw [dn_eq, List.drop_zero, ← caRead]; rfl
      have dnle : dn.val ≤ 2 ^ 50 := by
        rw [dn_eq']; exact le_trans (donated_le _ _) (boundGift P)
      have incS := incomeSmall_of inc
      have lossS := (small_losses hs P).2.2
      rw [← person_eq] at lossS
      have small0 : ReturnSmall x.canada_rates
          { income := i13, aged := (65#u128 <= i14), rrsp_deduction := i15, foreign := i17, foreign_tax := 0#u128,
            carried := i19, net_capital_losses := person.carried.canada_losses,
            gifts := gs, donated := dn, death_year := decide (¬person.facts.member = true) } :=
        ⟨rs, incS, by show i15.val ≤ big; omega, by show i17.val ≤ big; omega, by show (0#u128).val ≤ big; simp,
          by show i19.val ≤ big; omega, by show person.carried.canada_losses.val ≤ big; simp only [big]; omega,
          by show gs.val ≤ big; omega, by show dn.val ≤ big; omega⟩
      have small1 : ReturnSmall x.canada_rates
          { income := i13, aged := (65#u128 <= i14), rrsp_deduction := i15, foreign := i17, foreign_tax := i18,
            carried := i19, net_capital_losses := person.carried.canada_losses,
            gifts := gs, donated := dn, death_year := decide (¬person.facts.member = true) } :=
        ⟨rs, incS, by show i15.val ≤ big; omega, by show i17.val ≤ big; omega, by show i18.val ≤ big; omega,
          by show i19.val ≤ big; omega, by show person.carried.canada_losses.val ≤ big; simp only [big]; omega,
          by show gs.val ≤ big; omega, by show dn.val ≤ big; omega⟩
      step with canada_return_tax_spec x.canada_rates _ small0 as ⟨b2, b2_eq⟩
      step with canada_return_tax_spec x.canada_rates _ small1 as ⟨af, af_eq⟩
      have b2le : b2.val ≤ 2 ^ 75 := by
        rw [b2_eq]
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, ei, e12, -⟩ := inc
        exact canadaTax_le _ i13 _ rfl ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, ei, e12⟩ dnle
      -- The taxable gain is the inclusion left after carried losses.
      step with canada_capital_spec i13 as ⟨included, included_eq⟩
      step with canada_loss_deduction_spec _ as ⟨loss, loss_eq⟩
      step as ⟨netGain, netGain_eq⟩
      have tcgle : netGain.val ≤ 2 ^ 49 := by
        rw [netGain_eq, included_eq, i13_eq]
        exact le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _)
          (show Canada.taxableCapitalGain cg.val.toNat ≤ 2 ^ 49 by unfold Canada.taxableCapitalGain; omega))
      -- Where the gain arises.
      step with ca_base_at_spec (personOr x.people.length P) cad x.paid g P _ hab c netGain .Canada deducted rep.caPlaced sourcePlaced (by omega) caFits2
        as ⟨i20, i20_eq⟩
      have i20le : ∀ k s, (income i20).amount k s ≤ 2 * 2 ^ 50 + 2 ^ 49 := fun k s => by
        rw [i20_eq]
        exact le_trans (caBaseAt_amount_le _ _ _ _ _ _ _ _ _) (Nat.add_le_add (Nat.mul_le_mul_left 2 (caItemsW _)) tcgle)
      step with us_income_total_spec i20 (usIncomeWithin_of i20 fun k s => le_trans (i20le k s) (by simp [big]))
        as ⟨whole, whole_eq⟩
      have wholeLe : whole.val ≤ 2 * 2 ^ 50 + 2 ^ 49 := by
        rw [whole_eq, i20_eq]
        exact le_trans (caBaseAt_total_le _ _ _ _ _ _ _) (Nat.add_le_add (Nat.mul_le_mul_left 2 (caItemsW _)) tcgle)
      step with alloc.vec.Vec.index_usize_spec us_gain i glt as ⟨i21, i21_eq⟩
      rw [hug] at i21_eq
      subst i21
      have shorts := small_short hs P
      rw [← person_eq] at shorts
      have sgLe := shorts.1
      have slLe := shorts.2
      have ugBounds := int_le_of_natAbs ugle
      step with UScalar.hcast_inBounds_spec .I128 person.us_short_gain (by scalar_tac) as ⟨shortGain, shortGain_eq⟩
      step as ⟨withGain, withGain_eq⟩
      step with UScalar.hcast_inBounds_spec .I128 person.us_short_loss (by scalar_tac) as ⟨shortLoss, shortLoss_eq⟩
      step as ⟨withShort, withShort_eq⟩
      step as ⟨i22, i22_eq⟩
      have := Nat.mul_le_mul b2le (le_trans (Nat.min_le_left netGain.val whole.val) tcgle)
      step with share_spec b2 netGain whole (by scalar_tac) as ⟨i25, i25_eq⟩
      have i25le : i25.val ≤ 2 ^ 75 := by rw [i25_eq]; exact le_trans (share_le _ _ _) b2le
      step with intoUS i25 i25le as ⟨i25USD, i25USD_eq⟩
      have i25USDle := smallUS P i25.val i25le
      rw [← i25USD_eq] at i25USDle
      step with treaty_source_wide_spec person.facts.status.resident_in_canada i22 (.Gains i25USD)
        (fun t' ht' => by simp only [treatyItem, CanadaUS.Item.gains.injEq] at ht'; subst ht'; scalar_tac)
        as ⟨at1, at1_eq⟩
      step with ca_base_at_spec (personOr x.people.length P) cad x.paid g P _ hab c netGain at1 deducted rep.caPlaced sourcePlaced (by omega) caFits2
        as ⟨base, base_eq⟩
      have basele : ∀ k s, (income base).amount k s ≤ 2 * 2 ^ 50 + 2 ^ 49 := fun k s => by
        rw [base_eq]
        exact le_trans (caBaseAt_amount_le _ _ _ _ _ _ _ _ _) (Nat.add_le_add (Nat.mul_le_mul_left 2 (caItemsW _)) tcgle)
      have baseW : usIncomeWithin big base := usIncomeWithin_of base fun k s => le_trans (basele k s) (by simp [big])
      step with us_income_total_spec base baseW as ⟨tot, tot_eq⟩
      have totLe : tot.val ≤ 2 * 2 ^ 50 + 2 ^ 49 := by
        rw [tot_eq, base_eq]
        exact le_trans (caBaseAt_total_le _ _ _ _ _ _ _) (Nat.add_le_add (Nat.mul_le_mul_left 2 (caItemsW _)) tcgle)
      -- The treaty's credits.
      have fitsB : ∀ y : U128, b2.val * min y.val tot.val ≤ U128.max := fun y => by
        have := Nat.mul_le_mul b2le (le_trans (Nat.min_le_right y.val tot.val) totLe)
        scalar_tac
      step with share_spec b2 base.wages.us tot (fitsB _) as ⟨part26, part26_eq⟩
      have part26le : part26.val ≤ 2 ^ 75 := by
        rw [part26_eq]
        exact (share_le _ _ _).trans b2le
      step with intoUS part26 part26le as ⟨i26, i26_converted⟩
      have i26_eq := i26_converted.trans (congrArg (view.toUS P) part26_eq)
      step with share_spec b2 base.dividends.us tot (fitsB _) as ⟨part27, part27_eq⟩
      have part27le : part27.val ≤ 2 ^ 75 := by
        rw [part27_eq]
        exact (share_le _ _ _).trans b2le
      step with intoUS part27 part27le as ⟨i27, i27_converted⟩
      have i27_eq := i27_converted.trans (congrArg (view.toUS P) part27_eq)
      step with share_spec b2 base.pensions.us tot (fitsB _) as ⟨part28, part28_eq⟩
      have part28le : part28.val ≤ 2 ^ 75 := by
        rw [part28_eq]
        exact (share_le _ _ _).trans b2le
      step with intoUS part28 part28le as ⟨i28, i28_converted⟩
      have i28_eq := i28_converted.trans (congrArg (view.toUS P) part28_eq)
      step as ⟨i29, i29_eq⟩
      have fitsC : ∀ y : U128, y.val ≤ 4 * 2 ^ 50 → i29.val * min y.val i18.val ≤ U128.max := fun y hy => by
        have := Nat.mul_le_mul (show i29.val ≤ 2 ^ 75 by rw [i29_eq]; omega)
          (le_trans (Nat.min_le_left y.val i18.val) hy)
        scalar_tac
      step with share_spec i29 i7 i18 (fitsC _ (by omega)) as ⟨part30, part30_eq⟩
      have part30le : part30.val ≤ 2 ^ 75 := by
        rw [part30_eq]
        exact (share_le _ _ _).trans (by omega)
      step with intoUS part30 part30le as ⟨i30, i30_converted⟩
      have i30_eq := i30_converted.trans (congrArg (view.toUS P) part30_eq)
      step with share_spec i29 i9 i18 (fitsC _ (by omega)) as ⟨part31, part31_eq⟩
      have part31le : part31.val ≤ 2 ^ 75 := by
        rw [part31_eq]
        exact (share_le _ _ _).trans (by omega)
      step with intoUS part31 part31le as ⟨i31, i31_converted⟩
      have i31_eq := i31_converted.trans (congrArg (view.toUS P) part31_eq)
      step with share_spec i29 i11 i18 (fitsC _ (by omega)) as ⟨part32, part32_eq⟩
      have part32le : part32.val ≤ 2 ^ 75 := by
        rw [part32_eq]
        exact (share_le _ _ _).trans (by omega)
      step with intoUS part32 part32le as ⟨i32, i32_converted⟩
      have i32_eq := i32_converted.trans (congrArg (view.toUS P) part32_eq)
      step as ⟨i33, i33_eq⟩
      step as ⟨i34, i34_eq⟩
      step as ⟨i35, i35_eq⟩
      step with alloc.vec.Vec.push_spec tc _ (by simp only [alloc.vec.Vec.length] at l3; omega) as ⟨tc1, tc1_eq⟩
      step as ⟨i36, i36_eq⟩
      step as ⟨i37, i37_eq⟩
      step as ⟨i38, i38_eq⟩
      have h36 : i36.val ≤ i26.val := by rw [i36_eq]; exact leftover_le _ _ _ _
      have h37 : i37.val ≤ i27.val := by rw [i37_eq]; exact leftover_le _ _ _ _
      have h38 : i38.val ≤ i28.val := by rw [i38_eq]; exact leftover_le _ _ _ _
      -- The stages, read.
      have ageS : g.age P (input x).year = i14.val := by rw [i14_eq, Given.age, hd.born, person_eq]; rfl
      have i14S : decide (65 ≤ g.age P (input x).year) = decide (65#u128 ≤ i14) := by
        rw [ageS, decide_eq_decide, UScalar.le_equiv]; simp
      have filedS : Stages.At.filed g us ca view (usGainS x g us) caGain (input x).carried P =
          canadaReturn
            { income := i13, aged := (65#u128 <= i14), rrsp_deduction := i15, foreign := i17, foreign_tax := i18,
              carried := i19, net_capital_losses := person.carried.canada_losses,
              gifts := gs, donated := dn, death_year := decide (¬person.facts.member = true) } := by
        unfold Stages.At.filed canadaReturn
        simp only [Canada.Return.mk.injEq]
        refine ⟨?_, i14S, ?_, ?_, ?_, ?_, by rw [person_eq]; rfl, ?_, ?_, trivial, by rw [person_eq, hd.facts]; rfl⟩
        · rw [← rep.xsCA, ← nativeGain, dedS]; exact i13_eq.symm
        · rw [i15_eq, rrspS, person_eq]; rfl
        · rw [i17_eq, i16_eq, dedS]
          simp only [total, Returns.fromUS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [cfw, cfd, cfp]
        · rw [i18_eq]
          simp only [total, Returns.fromUS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [crw, crd, crp]
        · rw [i19_eq, ← mins.2]
        · rw [gs_eq]
        · rw [dn_eq']
      have beforeS : Stages.At.before g us ca view (usGainS x g us) caGain (input x).carried P = b2.val := by
        unfold Stages.At.before
        rw [filedS, hrates, b2_eq]; rfl
      have afterS : Stages.At.after g us ca view (usGainS x g us) caGain (input x).carried P = af.val := by
        unfold Stages.At.after
        rw [filedS, hrates, af_eq]
      have netGainS : Stages.At.netGain g us ca view (usGainS x g us) caGain (input x).carried P = netGain.val := by
        unfold Stages.At.netGain Returns.netCapital
        rw [filedS, netGain_eq, included_eq, loss_eq]
        rfl
      have gainAtS : Stages.At.gainAt g us ca view (usGainS x g us) caGain (input x).carried P =
          source at1 := by
        unfold Stages.At.gainAt
        rw [hUS, beforeS, netGainS, dedS, ← rep.xsCA, ← rep.usGain, hab, at1_eq]
        simp only [treatyItem]
        rw [i25USD_eq, i25_eq, whole_eq, i20_eq, i22_eq]
        have sg := hd.shortGain P
        have sl := hd.shortLoss P
        change (g.usShort (input x).year P).toNat = _ at sg
        change (-(g.usShort (input x).year P)).toNat = _ at sl
        rw [show (input x).usShortGain P = person.us_short_gain.val by rw [person_eq]; rfl] at sg
        rw [show (input x).usShortLoss P = person.us_short_loss.val by rw [person_eq]; rfl] at sl
        have net : withShort.val = ug.val + g.usShort (input x).year P := by
          rw [withShort_eq, withGain_eq, shortGain_eq, shortLoss_eq]
          omega
        rw [net, sourceItems]
        rfl
      have baseS : Stages.At.base g us ca view (usGainS x g us) caGain (input x).carried P = income base := by
        unfold Stages.At.base
        rw [hUS, gainAtS, netGainS, dedS, ← rep.xsCA, base_eq, sourceItems]
      have onS : ∀ k (r y : U128), (income base).amount k .us = y.val → r.val = view.toUS P (share b2.val y.val tot.val) →
          Stages.At.canadaOn g us ca view (usGainS x g us) caGain (input x).carried P k = r.val := by
        intro k r y hy hr
        unfold Stages.At.canadaOn
        rw [beforeS, baseS, hy, hr, tot_eq]
      have onw := onS .wages i26 base.wages.us rfl i26_eq
      have ond := onS .dividends i27 base.dividends.us rfl i27_eq
      have onp := onS .pensions i28 base.pensions.us rfl i28_eq
      have credS : ∀ k (r y : U128), Stages.At.creditable g us ca view (usGainS x g us) (input x).carried P k = y.val →
          r.val = view.toUS P (share i29.val y.val i18.val) →
          Stages.At.credited g us ca view (usGainS x g us) caGain (input x).carried P k = r.val := by
        intro k r y hy hr
        unfold Stages.At.credited
        simp only [total, Returns.fromUS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        rw [beforeS, afterS, hy, crw, crd, crp, hr, i29_eq, i18_eq]
      have cdw := credS .wages i30 i7 crw i30_eq
      have cdd := credS .dividends i31 i9 crd i31_eq
      have cdp := credS .pensions i32 i11 crp i32_eq
      have treatyS : ∀ k (r tk ak on cd : U128),
          Stages.usTax g us (paidS x) (usGainS x g us) (input x).carried P k = tk.val →
          Stages.atSource g us (paidS x) P k = ak.val →
          Stages.At.canadaOn g us ca view (usGainS x g us) caGain (input x).carried P k = on.val →
          Stages.At.credited g us ca view (usGainS x g us) caGain (input x).carried P k = cd.val →
          r.val = CanadaUS.usCredit tk.val ak.val on.val cd.val →
          r.val = Stages.At.treaty g us ca view (usGainS x g us) caGain (input x).carried P k := by
        intro k r tk ak on cd h1 h2 h3 h4 hr
        unfold Stages.At.treaty
        rw [hUS, h1, h2, h3, h4, hr]
      have leftS : ∀ k (r tk ak on cd : U128),
          Stages.usTax g us (paidS x) (usGainS x g us) (input x).carried P k = tk.val →
          Stages.atSource g us (paidS x) P k = ak.val →
          Stages.At.canadaOn g us ca view (usGainS x g us) caGain (input x).carried P k = on.val →
          Stages.At.credited g us ca view (usGainS x g us) caGain (input x).carried P k = cd.val →
          r.val = CanadaUS.leftover tk.val ak.val on.val cd.val →
          r.val = Stages.At.left g us ca view (usGainS x g us) caGain (input x).carried P k := by
        intro k r tk ak on cd h1 h2 h3 h4 hr
        unfold Stages.At.left
        rw [hUS, h1, h2, h3, h4, hr]
      have lw := leftS .wages i36 t.wages st.wages i26 i30 tw.symm asw onw cdw i36_eq
      have ld := leftS .dividends i37 t.dividends st.dividends i27 i31 td.symm asd ond cdd i37_eq
      have lp := leftS .pensions i38 t.pensions st.pensions i28 i32 tp.symm asp onp cdp i38_eq
      -- Canada's tax on each category's income from each source.
      have h27W : i27.val ≤ 2 ^ 75 := by rw [i27_converted]; exact smallUS P _ part27le
      have h28W : i28.val ≤ 2 ^ 75 := by rw [i28_converted]; exact smallUS P _ part28le
      have fitsP : b2.val * (income base).total ≤ U128.max := by
        have := Nat.mul_le_mul b2le (show (income base).total ≤ 2 * 2 ^ 50 + 2 ^ 49 by rw [← tot_eq]; exact totLe)
        scalar_tac
      step with canada_paid_sources_at_spec ({ wages := i36, dividends := i37, pensions := i38 } : taxes.returns.FromUs)
        b2 base .Passive toUS (view.toUS P) (fun a bound => intoUS a (bound.trans b2le)) _ lw ld lp baseW fitsP (by simp only; scalar_tac) as ⟨ps, ps_eq⟩
      step with canada_paid_sources_at_spec ({ wages := i36, dividends := i37, pensions := i38 } : taxes.returns.FromUs)
        b2 base .General toUS (view.toUS P) (fun a bound => intoUS a (bound.trans b2le)) _ lw ld lp baseW fitsP (by simp only; scalar_tac) as ⟨ps1, ps1_eq⟩
      step with alloc.vec.Vec.push_spec cps _ (by simp only [alloc.vec.Vec.length] at l4; omega) as ⟨cps1, cps1_eq⟩
      step with alloc.vec.Vec.push_spec filed _ (by simp only [alloc.vec.Vec.length] at l1; omega) as ⟨filed1, filed1_eq⟩
      step with alloc.vec.Vec.push_spec gain_at _ (by simp only [alloc.vec.Vec.length] at l2; omega)
        as ⟨gain_at1, gain_at1_eq⟩
      step as ⟨i39, i39_eq⟩
      have cpS : baskets { passive := ps, general := ps1 } =
          Stages.At.canadaPaid g us ca view (usGainS x g us) caGain (input x).carried P := by
        funext cat src
        unfold Stages.At.canadaPaid
        rw [beforeS, baseS]
        cases cat
        · exact ps_eq src
        · exact ps1_eq src
      have rep1 : Rep1At x g us ca view caGain P
          { income := i13, aged := (65#u128 <= i14), rrsp_deduction := i15, foreign := i17, foreign_tax := i18,
            carried := i19, net_capital_losses := person.carried.canada_losses,
            gifts := gs, donated := dn, death_year := decide (¬person.facts.member = true) } at1 { wages := i33, dividends := i34, pensions := i35 }
          { passive := ps, general := ps1 } := by
        refine ⟨filedS.symm, small1, by rw [beforeS]; exact b2le, gainAtS.symm,
          treatyS .wages i33 t.wages st.wages i26 i30 tw.symm asw onw cdw i33_eq,
          treatyS .dividends i34 t.dividends st.dividends i27 i31 td.symm asd ond cdd i34_eq,
          treatyS .pensions i35 t.pensions st.pensions i28 i32 tp.symm asp onp cdp i35_eq,
          ⟨?_, ?_, ?_⟩, cpS, fun cat src => ?_⟩
        · show i33.val ≤ _; rw [i33_eq]; exact le_trans (usCredit_le_us _ _ _ _) twle
        · show i34.val ≤ _; rw [i34_eq]; exact le_trans (usCredit_le_us _ _ _ _) tdle
        · show i35.val ≤ _; rw [i35_eq]; exact le_trans (usCredit_le_us _ _ _ _) tple
        · rw [cpS]
          unfold Stages.At.canadaPaid
          rw [beforeS]
          split
          · have each : ∀ k, Stages.At.left g us ca view (usGainS x g us) caGain (input x).carried P k ≤ 2 ^ 75 := by
              intro k
              unfold Stages.At.left Stages.At.canadaOn
              rw [beforeS]
              exact (leftover_le _ _ _ _).trans (smallUS P _ ((share_le _ _ _).trans b2le))
            exact (fromUS_filter_le _ _ cat (each .wages) (each .dividends) (each .pensions)).trans (by decide)
          · exact (smallUS P _ ((share_le _ _ _).trans b2le)).trans (by decide)
      simp only [alloc.vec.Vec.length] at l1 l2 l3 l4
      refine ⟨by omega, ?_, ?_, ?_, ?_, fun r hr => ?_, by omega⟩
      · simp only [alloc.vec.Vec.length, filed1_eq, List.length_append, List.length_singleton]; omega
      · simp only [alloc.vec.Vec.length, gain_at1_eq, List.length_append, List.length_singleton]; omega
      · simp only [alloc.vec.Vec.length, tc1_eq, List.length_append, List.length_singleton]; omega
      · simp only [alloc.vec.Vec.length, cps1_eq, List.length_append, List.length_singleton]; omega
      · by_cases old : r.val < i.val
        · obtain ⟨f', ga', t', cp', e1, e2, e3, e4, e5⟩ := facts r old
          exact ⟨f', ga', t', cp', by rw [getElem?_push_old filed1_eq (by omega), e1],
            by rw [getElem?_push_old gain_at1_eq (by omega), e2], by rw [getElem?_push_old tc1_eq (by omega), e3],
            by rw [getElem?_push_old cps1_eq (by omega), e4], e5⟩
        · have : r = P := Fin.ext (by simp only [P]; omega)
          subst this
          exact ⟨_, _, _, _, getElem?_push_new filed1_eq (by omega), getElem?_push_new gain_at1_eq (by omega),
            getElem?_push_new tc1_eq (by omega), getElem?_push_new cps1_eq (by omega), rep1⟩
    · have all : i.val = x.people.length := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨by omega, by omega, by omega, by omega, fun q => facts q (by omega)⟩
  · refine ⟨by simp, by simp, by simp, by simp, by simp, fun q hq => by simp at hq⟩
set_option maxHeartbeats 4000000 in
theorem year1_loop1_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {paid xs_us xs_ca us_gain ca_gain} (h0 : Tab0 x g us ca paid xs_us xs_ca us_gain ca_gain)
    (tax : alloc.vec.Vec taxes.returns.FromUs)
    (htax : ∀ q : Fin x.people.length, ∃ t, tax.val[q.val]? = some t ∧ RepTax (x := x) (g := g) (us := us) q t) :
    taxes.returns.year1_at_loop1 x.year x.people x.wrappers x.joint x.joint_before x.us_shelters x.canada_shelters
      x.us_figures x.canada_rates x.paid x.paid none (alloc.vec.Vec.len x.people) paid xs_us xs_ca us_gain ca_gain tax
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize ⦃ r =>
      r.1.length = x.people.length ∧ r.2.1.length = x.people.length ∧ r.2.2.1.length = x.people.length ∧
      r.2.2.2.length = x.people.length ∧
      ∀ q : Fin x.people.length, ∃ f ga t cp, r.1.val[q.val]? = some f ∧ r.2.1.val[q.val]? = some ga ∧
        r.2.2.1.val[q.val]? = some t ∧ r.2.2.2.val[q.val]? = some cp ∧ Rep1 x g us ca q f ga t cp ⦄ := by
  apply year1_loop1_at_spec hv hs hd x.paid (Stages.Views.common (paidS x)) rfl (caGainS x g ca)
    (by intro; rfl) rfl none (commonCreditView x) (by intro p a h; exact h)
    (by intro p a bound; change a ≤ 8 * big; omega)
    (by intro p a bound; change a ≤ 4 * 2 ^ 50; omega)
    (small_giftGain hs) (caGainS_le (g := g) (ca := ca) hs) h0 (paidRep_of hs h0) _ tax htax
  intro p c hc
  obtain ⟨-, -, -, -, -, rows⟩ := h0
  obtain ⟨a, u, c', ug, cg, -, -, hc', -, -, rep⟩ := rows p
  have same := Option.some.inj (hc.symm.trans hc')
  subst c'
  exact rep.xsCA

end Setting

/-! ## The tables, every person's -/

section Setting

variable (x : taxes.returns.Input) (g : Given (Fin x.people.length) ℕ)
  (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
  (ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates)

/-- **What the Rust's tables of a year mean**: every table has a row for each
of the `n` people, and the row of person `p` is the specification's stages
of `p` (`Rep0`: their payments, what each country reads of them and each
country's gain, Canada's reading being one the Rust does not keep; `Rep1`: Canada's return as filed, where their gain arises,
the treaty's credits and Canada's tax on each category's income from each
source), with the bounds the returns' lemmas need. -/
structure TablesRepAt (cad : alloc.vec.Vec taxes.Payment) (view : Stages.Views x.people.length)
    (caGain : Fin x.people.length → ℤ) (y : taxes.returns.Year1) : Prop where
  paid_len : y.paid.val.length = x.people.length
  xs_us_len : y.xs_us.val.length = x.people.length
  us_gain_len : y.us_gain.val.length = x.people.length
  ca_gain_len : y.ca_gain.val.length = x.people.length
  filed_len : y.filed.val.length = x.people.length
  gain_at_len : y.gain_at.val.length = x.people.length
  treaty_len : y.treaty.val.length = x.people.length
  canada_paid_len : y.canada_paid.val.length = x.people.length
  first : ∀ p : Fin x.people.length, ∃ c, Rep0At x g us ca cad view.canada p (y.paid.val[p.val]'(by rw [paid_len]; exact p.isLt))
    (y.xs_us.val[p.val]'(by rw [xs_us_len]; exact p.isLt)) c
    (y.us_gain.val[p.val]'(by rw [us_gain_len]; exact p.isLt)) (y.ca_gain.val[p.val]'(by rw [ca_gain_len]; exact p.isLt))
  second : ∀ p : Fin x.people.length, Rep1At x g us ca view caGain p (y.filed.val[p.val]'(by rw [filed_len]; exact p.isLt))
    (y.gain_at.val[p.val]'(by rw [gain_at_len]; exact p.isLt)) (y.treaty.val[p.val]'(by rw [treaty_len]; exact p.isLt))
    (y.canada_paid.val[p.val]'(by rw [canada_paid_len]; exact p.isLt))

abbrev TablesRep := TablesRepAt x g us ca x.paid (Stages.Views.common (paidS x)) (caGainS x g ca)

variable {x g us ca}

theorem currency_reported (hd : (input x).Describes g us ca) (p : Fin x.people.length) :
    ((x.people.val[p.val]'(by simp)).us_currency_gain.val != 0 ||
     (x.people.val[p.val]'(by simp)).us_currency_loss.val != 0) = (g.usCurrency (input x).year p != 0) := by
  have gain : (x.people.val[p.val]'(by simp)).us_currency_gain.val =
      (g.usCurrency (input x).year p).toNat := (hd.currencyGain p).symm
  have loss : (x.people.val[p.val]'(by simp)).us_currency_loss.val =
      (-g.usCurrency (input x).year p).toNat := (hd.currencyLoss p).symm
  rw [gain, loss]
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, Bool.or_eq_true]
  omega

theorem additionalGains_reported (hd : (input x).Describes g us ca) (p : Fin x.people.length) :
    ((x.people.val[p.val]'(by simp)).us_currency_gain.val != 0 ||
     (x.people.val[p.val]'(by simp)).us_currency_loss.val != 0 ||
     (x.people.val[p.val]'(by simp)).us_short_gain.val != 0 ||
     (x.people.val[p.val]'(by simp)).us_short_loss.val != 0) =
      (g.usCurrency (input x).year p != 0 || g.usShort (input x).year p != 0) := by
  have gain : (x.people.val[p.val]'(by simp)).us_short_gain.val =
      (g.usShort (input x).year p).toNat := (hd.shortGain p).symm
  have loss : (x.people.val[p.val]'(by simp)).us_short_loss.val =
      (-g.usShort (input x).year p).toNat := (hd.shortLoss p).symm
  have short : ((x.people.val[p.val]'(by simp)).us_short_gain.val != 0 ||
      (x.people.val[p.val]'(by simp)).us_short_loss.val != 0) = (g.usShort (input x).year p != 0) := by
    rw [gain, loss, Bool.eq_iff_iff]
    simp only [bne_iff_ne, Bool.or_eq_true]
    omega
  rw [Bool.or_assoc, currency_reported hd p, short]

/-- Whom the US files for, as the Rust tests each person. -/
theorem filesAt_eq (hv : InputValid x) (hd : (input x).Describes g us ca)
    {cad paidCA paid xs_us xs_ca us_gain ca_gain} (h0 : Tab0At x g us ca cad paidCA paid xs_us xs_ca us_gain ca_gain)
    (vs : alloc.vec.Vec taxes.Legal) (vs_eq : vs.val = x.people.val.map fun q => if true then q.us_view else q.canada_view)
    (p : Fin x.people.length) :
    filesAt x.people vs paid us_gain true p.val = ((us.view (g.facts p)).taxes &&
      (!(paidS x p).isEmpty || usGainS x g us p != 0 || ((g.facts p).member && (us.view (g.facts p)).spouse.isSome ||
        true && (g.usCurrency (input x).year p != 0 || g.usShort (input x).year p != 0)))) := by
  obtain ⟨-, -, -, -, -, h0⟩ := h0
  obtain ⟨a, u, c, ug, cg, ha, -, -, hug, -, rep⟩ := h0 p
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

/-- **The year's per-person tables are the specification's stages.** -/
theorem year1_at_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    (cad : alloc.vec.Vec taxes.Payment) (view : Stages.Views x.people.length)
    (hUS : view.us = paidS x) (caGain : Fin x.people.length → ℤ)
    (gainLaw : ∀ p, caGain p = ca.taxed g.wrapper ((input x).canadaGains p) - Returns.donated (view.canada p) true)
    (sameLength : cad.length = x.paid.length) (quotes : Option (alloc.vec.Vec taxes.returns.CreditQuotes))
    (chosen : CreditView x view quotes)
    (smallUS : ∀ p a, a ≤ 2 ^ 75 → view.toUS p a ≤ 2 ^ 75)
    (smallCA : ∀ p a, a ≤ 4 * big → view.toCA p a ≤ 8 * big)
    (smallCap : ∀ p a, a ≤ 2 * 2 ^ 50 → view.toCA p a ≤ 4 * 2 ^ 50)
    (boundGift : ∀ p, total (view.canada p) giftGain ≤ 2 ^ 50)
    (boundGain : ∀ p, (caGain p).natAbs ≤ 2 ^ 50)
    (selectCA : ∀ p places, (∀ i ∈ places.val, i.val < x.paid.length) →
      placesAs (personOr x.people.length p) x.paid places = paidS x p →
      placesAs (personOr x.people.length p) cad places = view.canada p)
    (boundPaid : ∀ p, total (view.canada p) (·.amount) ≤ 2 ^ 50)
    (sourceRead : ∀ p c, itemsAs (personOr x.people.length p) cad c = Stages.xsCA g ca view.canada p →
      placed cad c → itemsAs (personOr x.people.length p) x.paid c = Stages.xsCA g ca (paidS x) p) :
    taxes.returns.year1_at x cad quotes ⦃ y => TablesRepAt x g us ca cad view caGain y ∧ PaidRepAt x cad view.canada y.paid ⦄ := by
  unfold taxes.returns.year1_at
  step with year1_loop0_at_spec hv hs hd cad view.canada sameLength selectCA boundGift as ⟨paid, xs_us, xs_ca, us_gain, ca_gain, h0⟩
  have h0' := h0
  obtain ⟨lp, lu, lc, lg, lcg, rows⟩ := h0'
  step with views_spec x.people true as ⟨vs, vs_eq⟩
  have vlen : vs.length = x.people.length := by simp [alloc.vec.Vec.length, vs_eq]
  step with filers_spec x.people vs paid us_gain true (by omega) (by omega) (by omega) as ⟨fl, fl_eq⟩
  have fin : ∀ q ∈ fl.val, q.val < x.people.length := by
    intro q m
    have : q.val ∈ (List.range x.people.length).filter (filesAt x.people vs paid us_gain true) := by
      rw [← fl_eq]; exact List.mem_map_of_mem m
    simpa using (List.mem_filter.mp this).1
  have hfl : fl.val.filterMap (person x.people.length) = Returns.filers g us (paidS x) (usGainS x g us) true :=
    filers_read g us (paidS x) (usGainS x g us) true _ (filesAt_eq hv hd h0 vs vs_eq) fl.val fl_eq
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
  step with us_tax_spec hv hs hd h0 groups hg' hm' as ⟨tax, ltax, htax⟩
  have hpaid : PaidRepAt x cad view.canada paid := by
    intro p
    obtain ⟨a, _, _, _, _, eq, -, -, -, -, rep⟩ := rows p
    exact ⟨a, eq, fun i mem => by rw [sameLength]; exact rep.range i mem,
      selectCA p a rep.range rep.paid, boundPaid p⟩
  have sourced : ∀ p c, xs_ca.val[p.val]? = some c →
      itemsAs (personOr x.people.length p) x.paid c = Stages.xsCA g ca (paidS x) p := by
    intro p c eq
    obtain ⟨a, u, c', ug, cg, -, -, found, -, -, row⟩ := rows p
    have same := Option.some.inj (eq.symm.trans found)
    subst same
    exact sourceRead p c row.xsCA row.caPlaced
  step with year1_loop1_at_spec hv hs hd cad view hUS caGain gainLaw sameLength quotes chosen smallUS smallCA
    smallCap boundGift boundGain h0 hpaid sourced tax htax as ⟨filed, gain_at, tc, cps, l1, l2, l3, l4, rows1⟩
  simp only [alloc.vec.Vec.length] at lp lu lc lg lcg l1 l2 l3 l4
  refine ⟨⟨lp, lu, lg, lcg, l1, l2, l3, l4, fun p => ?_, fun p => ?_⟩, hpaid⟩
  · obtain ⟨a, u, c, ug, cg, ha, hu, -, hug, hcg, rep⟩ := rows p
    obtain ⟨_, ha⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨_, hu⟩ := List.getElem?_eq_some_iff.mp hu
    obtain ⟨_, hug⟩ := List.getElem?_eq_some_iff.mp hug
    obtain ⟨_, hcg⟩ := List.getElem?_eq_some_iff.mp hcg
    simp only [ha, hu, hug, hcg]
    exact ⟨c, rep⟩
  · obtain ⟨f, ga, t, cp, hf, hga, ht, hcp, rep⟩ := rows1 p
    obtain ⟨_, hf⟩ := List.getElem?_eq_some_iff.mp hf
    obtain ⟨_, hga⟩ := List.getElem?_eq_some_iff.mp hga
    obtain ⟨_, ht⟩ := List.getElem?_eq_some_iff.mp ht
    obtain ⟨_, hcp⟩ := List.getElem?_eq_some_iff.mp hcp
    simp only [hf, hga, ht, hcp]
    exact rep

theorem year1_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca) :
    taxes.returns.year1 x ⦃ y => TablesRep x g us ca y ⦄ := by
  unfold taxes.returns.year1
  step with year1_at_spec hv hs hd x.paid (Stages.Views.common (paidS x)) rfl (caGainS x g ca) (by intro; rfl)
    rfl none (commonCreditView x) (by intro p a bound; exact bound)
    (by intro p a bound; change a ≤ 8 * big; omega)
    (by intro p a bound; change a ≤ 4 * 2 ^ 50; omega) (small_giftGain hs) (caGainS_le (g := g) (ca := ca) hs)
    (fun p a _ read => read) (small_paidS hs) (fun p c read _ => read) as ⟨y, rep, _⟩
  exact rep

end Setting

end Merrillfront.Law.RustTaxes
