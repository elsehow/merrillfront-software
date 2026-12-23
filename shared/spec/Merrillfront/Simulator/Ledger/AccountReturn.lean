module

public import Merrillfront.Simulator.Ledger.Closes
public import Merrillfront.Simulator.Ledger.DuesFall
public import Merrillfront.Law.Engine.Proof.AccountAssess

/-!
# The ledger's year, as the engine is given it and as its tax comes back

The shell assesses a year in three calls: `books::ledger::account_year` gives
the engine the ledger's year, every amount deflated once by the year's price
level (`account_year_spec`: the year read is `realYear`); `taxes::account::assess`
assesses it (`RustTaxes.account_assess_spec`); `books::ledger::tax_of` gives
the assessment back as the ledger's tax, the carries out indexed back by the
level (`tax_of_spec`: `taxV`). `year_tax_spec` composes the three.
`estimate_open_spec` is the household's estimate of the open year from such a
tax (`estimateV`).

The two crates each have a translation of the engine's types; `Bridge` reads
Books' copy as the engine's, field for field.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.AccountReturn

open Merrillfront.Law Merrillfront.Law.Engine Merrillfront.Law.RustTaxes

/-! ## Books' copy of the engine's types, read as the engine's -/

namespace Bridge

def vmap {α β : Type} (f : α → β) (v : alloc.vec.Vec α) : alloc.vec.Vec β :=
  alloc.vec.Vec.from (v.val.map f) (by simp)

theorem vmap_val {α β : Type} (f : α → β) (v : alloc.vec.Vec α) : (vmap f v).val = v.val.map f := by
  simp [vmap]

def date (d : books.taxes.Date) : taxes.Date := ⟨d.year, d.month, d.day⟩

def sale (s : books.taxes.returns.sales.Sale) : taxes.returns.sales.Sale :=
  ⟨s.us, s.canada, s.long, s.paid_us, ⟨s.loss_rule.taxable_abroad, s.loss_rule.highest_rate_ppm⟩⟩

def owner (o : books.taxes.account.Owner) : taxes.account.Owner :=
  ⟨date o.born, o.died.map date, o.wages, o.interest, o.dividends, o.parental_ei, o.top_up, o.social_security,
    o.cpp, o.oas, o.governmental, o.us_short, o.us_long, o.canada_gain, o.short_loss, o.long_loss,
    o.canada_loss, o.withheld, o.owing, vmap sale o.sales⟩

def tapered (t : books.taxes.canada.Tapered) : taxes.canada.Tapered := ⟨t.amount, t.start, t.rate⟩

def fraction (f : books.taxes.canada.Fraction) : taxes.canada.Fraction := ⟨f.num, f.den⟩

def part (p : books.taxes.canada.Part) : taxes.canada.Part :=
  ⟨⟨vmap (fun b => ⟨b.width, b.rate⟩) p.schedule.bands, p.schedule.top⟩, p.basic, p.basic_cut, p.basic_from,
    p.basic_width, tapered p.age, p.pension, p.employment, tapered p.reduction, fraction p.other_credit,
    fraction p.eligible_credit, p.gift_rate, p.gift_first⟩

def rates (r : books.taxes.canada.Rates) : taxes.canada.Rates :=
  ⟨r.rrsp_limit, part r.federal, part r.province,
    ⟨r.payroll.exemption, r.payroll.contributory, r.payroll.additional, r.payroll.insurable, r.payroll.base,
      r.payroll.first, r.payroll.second, r.payroll.ei⟩,
    r.oas_threshold, r.minimum_exemption, r.instalment_threshold⟩

def year (y : books.taxes.account.Year) : taxes.account.Year :=
  ⟨y.year, vmap owner y.owners, y.terminal.map date, y.fx, y.per, rates y.canada⟩

def kept (k : taxes.account.Kept) : books.taxes.account.Kept := ⟨k.owing, k.short, k.long, k.canada⟩

/-- The engine's assessment, as Books' copy. -/
def assessment (a : taxes.account.Assessment) : books.taxes.account.Assessment :=
  ⟨a.us, a.canada, a.gains, a.us_base, a.canada_base, vmap kept a.kept⟩

end Bridge

/-! ## The ledger's year, deflated -/

/-- A payout of fine units as real cents in both currencies: deflated once, to
the whole cent, then at the year's rate. -/
def payoutV (fine level fx : ℕ) : Option (ℕ × ℕ) :=
  (Year.deflateU fine level).bind fun real =>
    (convertV (nearest real Year.FINE) fx).map fun cad => (nearest real Year.FINE, cad)

/-- An owner's year in real cents, from their rows of the ledger's year at
the price `level` and the rate `fx`; none if an amount does not deflate within
`u64` or a payout does not convert. -/
def ownerOf (level fx : ℕ) (born : books.taxes.Date) (died : Option books.taxes.Date)
    (pay payouts leave : Array U64 2#usize) (benefits : Array U64 4#usize) (gains : Array I64 3#usize)
    (banks : Array U64 3#usize) (withheld : Array U64 2#usize) (owing : U64)
    (sales : alloc.vec.Vec books.taxes.returns.sales.Sale) : Option AccountOwner := do
  let w0 ← Year.deflateU pay.val[0]!.val level
  let w1 ← Year.deflateU pay.val[1]!.val level
  let interest ← payoutV payouts.val[1]!.val level fx
  let dividends ← payoutV payouts.val[0]!.val level fx
  let parental ← Year.deflateU leave.val[0]!.val level
  let topUp ← Year.deflateU leave.val[1]!.val level
  let social ← Year.deflateU benefits.val[2]!.val level
  let cpp ← Year.deflateU benefits.val[0]!.val level
  let oas ← Year.deflateU benefits.val[1]!.val level
  let governmental ← Year.deflateU benefits.val[3]!.val level
  let usShort ← Year.deflate gains.val[0]!.val level
  let usLong ← Year.deflate gains.val[1]!.val level
  let canadaGain ← Year.deflate gains.val[2]!.val level
  let shortLoss ← Year.deflateU banks.val[0]!.val level
  let longLoss ← Year.deflateU banks.val[1]!.val level
  let canadaLoss ← Year.deflateU banks.val[2]!.val level
  let held ← Year.deflateU withheld.val[1]!.val level
  let owed ← Year.deflateU owing.val level
  some ⟨RustTaxes.date (Bridge.date born), (died.map Bridge.date).map RustTaxes.date, (w0, w1), interest,
    dividends, parental, topUp, social, cpp, oas, governmental, usShort, usLong, canadaGain, shortLoss, longLoss,
    canadaLoss, held, owed, (Bridge.vmap Bridge.sale sales).val.map disposition⟩

/-- Owner `k`'s year in real cents, as the engine reads it. -/
def realOwner (r : books.ledger.Return) (k : ℕ) : Option AccountOwner := do
  let born ← r.born.val[k]?
  let died ← r.died.val[k]?
  let pay ← r.pay.val[k]?
  let payouts ← r.payouts.val[k]?
  let leave ← r.annual.leave.val[k]?
  let benefits ← r.annual.benefits.val[k]?
  let gains ← r.gains.val[k]?
  let banks ← r.banks.val[k]?
  let withheld ← r.annual.withheld.val[k]?
  let owing ← r.owing.val[k]?
  let sales ← r.sales.val[k]?
  ownerOf r.level.val r.fx.val born died pay payouts leave benefits gains banks withheld owing sales

theorem realOwner_at (r : books.ledger.Return) (k : ℕ) (hk : k < 2) :
    realOwner r k = ownerOf r.level.val r.fx.val (r.born.val[k]'(by simpa using hk)) (r.died.val[k]'(by simpa using hk))
      (r.pay.val[k]'(by simpa using hk)) (r.payouts.val[k]'(by simpa using hk))
      (r.annual.leave.val[k]'(by simpa using hk)) (r.annual.benefits.val[k]'(by simpa using hk))
      (r.gains.val[k]'(by simpa using hk)) (r.banks.val[k]'(by simpa using hk))
      (r.annual.withheld.val[k]'(by simpa using hk)) (r.owing.val[k]'(by simpa using hk))
      (r.sales.val[k]'(by simpa using hk)) := by
  have h : ∀ {α : Type} {n : Usize} (a : Array α n), n.val = 2 → k < a.val.length := by
    intro α n a hn; simp [hn, hk]
  unfold realOwner
  rw [List.getElem?_eq_getElem (h _ rfl), List.getElem?_eq_getElem (h _ rfl), List.getElem?_eq_getElem (h _ rfl),
    List.getElem?_eq_getElem (h _ rfl), List.getElem?_eq_getElem (h _ rfl), List.getElem?_eq_getElem (h _ rfl),
    List.getElem?_eq_getElem (h _ rfl), List.getElem?_eq_getElem (h _ rfl), List.getElem?_eq_getElem (h _ rfl),
    List.getElem?_eq_getElem (h _ rfl), List.getElem?_eq_getElem (h _ rfl)]
  rfl

/-- **The ledger's year in real cents**, both owners, at the year's rate over
`RATE`, with Canada's table `canada`. -/
def realYear (r : books.ledger.Return) (canada : books.taxes.canada.Rates) : Option AccountYear := do
  let o0 ← realOwner r 0
  let o1 ← realOwner r 1
  some ⟨r.year.val, [o0, o1], (r.terminal.map Bridge.date).map RustTaxes.date, r.fx.val, books.postings.RATE.val,
    canadaRates (Bridge.rates canada)⟩

/-! ## In Rust -/

theorem real_of_spec (c level : U64) :
    books.ledger.real_of c level ⦃ r => Year.Got (·.val) r (Year.deflateU c.val level.val) ⦄ := by
  unfold books.ledger.real_of
  apply WP.spec_bind (Year.deflate_u_spec c level)
  rintro (_ | v) h
  · simp only [Year.Same, Option.map_none] at h
    simp [WP.spec_ok, Year.Got, ← h]
  · simp only [Year.Same, Option.map_some] at h
    simp [lift, WP.spec_ok, Year.Got, ← h]

theorem real_gain_spec (c : I64) (level : U64) :
    books.ledger.real_gain c level ⦃ r => Year.Got (·.val) r (Year.deflate c.val level.val) ⦄ := by
  unfold books.ledger.real_gain
  apply WP.spec_bind (Year.deflate_spec c level)
  rintro (_ | v) h
  · simp only [Option.map_none] at h
    simp [WP.spec_ok, Year.Got, ← h]
  · simp only [Option.map_some] at h
    simp [lift, WP.spec_ok, Year.Got, ← h]

theorem payout_of_spec (fine level fx : U64) :
    books.ledger.payout_of fine level fx ⦃ r =>
      Year.Got (fun p => (p.1.val, p.2.val)) r (payoutV fine.val level.val fx.val) ⦄ := by
  unfold books.ledger.payout_of
  apply WP.spec_bind (Year.deflate_u_spec fine level)
  rintro (_ | v) h
  · simp only [Year.Same, Option.map_none] at h
    simp [WP.spec_ok, Year.Got, payoutV, ← h]
  · simp only [Year.Same, Option.map_some] at h
    apply WP.spec_bind (Year.whole_spec v)
    intro usd husd
    apply WP.spec_bind (Year.to_cad_spec usd fx)
    rintro (cad | e) hc
    · have hc' := Year.got_ok hc
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, WP.spec_ok]
      simp [Year.Got, payoutV, ← h, ← husd, hc']
    · obtain ⟨rfl, hc'⟩ := Year.got_err hc
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        WP.spec_ok, Year.Got, payoutV, ← h, ← husd, hc']

theorem copy_sales_spec (v : alloc.vec.Vec books.taxes.returns.sales.Sale) :
    books.ledger.copy_sales v ⦃ out => out = v ⦄ := by
  unfold books.ledger.copy_sales books.ledger.copy_sales_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => v.length - i.val)
    (inv := fun (out, i) => i.val ≤ v.length ∧ out.val = v.val.take i.val)
  · rintro ⟨out, i⟩ ⟨le, out_eq⟩
    simp only
    unfold books.ledger.copy_sales_loop.body
    dsimp only
    split
    · have lt : i.val < v.val.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨s, s_eq⟩
      have room : out.val.length < Usize.max := by
        rw [out_eq]; have := v.property; simp only [List.length_take]; scalar_tac
      step with alloc.vec.Vec.push_spec _ _ room as ⟨out1, out1_eq⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [out1_eq, out_eq, i1_eq, List.take_succ_eq_append_getElem lt, s_eq]
    · have all : i.val = v.length := by scalar_tac
      simp only [WP.spec_ok]
      exact alloc.vec.Vec.ext _ _ (by rw [out_eq, all, List.take_of_length_le (by simp [alloc.vec.Vec.length])])
  · simp

/-- What an owner of Books' copy reads as. -/
def ownerRead (o : books.taxes.account.Owner) : AccountOwner := RustTaxes.owner (Bridge.owner o)

theorem ixb {α : Type} [Inhabited α] {n : Usize} (x : Array α n) (u : Usize) (h : u.val < n.val) :
    x.index_usize u = .ok x.val[u.val]! := by
  have : u.val < x.val.length := by simpa using h
  simp only [Array.index_usize, Array.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem this]
  simp [List.getElem?_eq_getElem this]

theorem ixb_spec {α : Type} [Inhabited α] {n : Usize} (x : Array α n) (u : Usize) (h : u.val < n.val) :
    x.index_usize u ⦃ v => v = x.val[u.val]! ⦄ := by
  rw [ixb x u h]; simp

/-- Refused: the step's figure did not fit, and neither does the model's. -/
macro "refused" : tactic => `(tactic| (
  rename_i h
  obtain ⟨he, hn⟩ := Year.got_err h
  subst he
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Err.spec _)
  intro cf hcf
  subst hcf
  refine (?_ : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _
    (core.convert.FromSame books.postings.Fault) (.Err .Range) ⦃ _ ⦄)
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    bind_tc_ok, WP.spec_ok]
  rw [hn]
  trivial))

/-- Taken: the step's figure fits, as the model's does. -/
macro "taken" : tactic => `(tactic| (
  rename_i h
  have hh := Year.got_ok h
  clear h
  rw [hh]
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
  intro cf hcf
  subst hcf
  dsimp only))

/-- One figure of the owner, taken or refused. -/
macro "figure" spec:term : tactic => `(tactic| (
  apply WP.spec_bind ($spec)
  rintro (_ | _) _
  swap
  · refused
  taken))

set_option maxHeartbeats 4000000 in
/-- An owner's year, in Rust, with the dates it keeps: the return's own, as they are. -/
theorem account_owner_dates (r : books.ledger.Return) (i : Usize) (hi : i.val < 2) :
    books.ledger.account_owner r i ⦃ res => Year.Got (fun o => (ownerRead o, o.born, o.died)) res
      ((realOwner r i.val).map (·, r.born.val[i.val]'(by simpa using hi), r.died.val[i.val]'(by simpa using hi))) ⦄ := by
  rw [realOwner_at r i.val hi]
  unfold books.ledger.account_owner ownerOf
  step with Array.index_usize_spec r.gains i (by simpa using hi) as ⟨gains, gains_eq⟩
  step with Array.index_usize_spec r.banks i (by simpa using hi) as ⟨banks, banks_eq⟩
  step with Array.index_usize_spec r.annual.benefits i (by simpa using hi) as ⟨benefits, benefits_eq⟩
  step with Array.index_usize_spec r.annual.leave i (by simpa using hi) as ⟨leave, leave_eq⟩
  step with Array.index_usize_spec r.born i (by simpa using hi) as ⟨born, born_eq⟩
  step with Array.index_usize_spec r.died i (by simpa using hi) as ⟨died, died_eq⟩
  step with Array.index_usize_spec r.pay i (by simpa using hi) as ⟨pay, pay_eq⟩
  subst gains_eq banks_eq benefits_eq leave_eq born_eq died_eq pay_eq
  step with ixb_spec (α := U64) (n := 2#usize) _ 0#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure real_of_spec _ _
  step with ixb_spec (α := U64) (n := 2#usize) _ 1#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure real_of_spec _ _
  step with Array.index_usize_spec r.payouts i (by simpa using hi) as ⟨payouts, payouts_eq⟩
  subst payouts_eq
  step with ixb_spec (α := U64) (n := 2#usize) _ 1#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure payout_of_spec _ _ _
  step with ixb_spec (α := U64) (n := 2#usize) _ 0#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure payout_of_spec _ _ _
  step with ixb_spec (α := U64) (n := 2#usize) _ 0#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure real_of_spec _ _
  step with ixb_spec (α := U64) (n := 2#usize) _ 1#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure real_of_spec _ _
  step with ixb_spec (α := U64) (n := 4#usize) _ 2#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure real_of_spec _ _
  step with ixb_spec (α := U64) (n := 4#usize) _ 0#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure real_of_spec _ _
  step with ixb_spec (α := U64) (n := 4#usize) _ 1#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure real_of_spec _ _
  step with ixb_spec (α := U64) (n := 4#usize) _ 3#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure real_of_spec _ _
  step with ixb_spec (α := I64) (n := 3#usize) _ 0#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure real_gain_spec _ _
  step with ixb_spec (α := I64) (n := 3#usize) _ 1#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure real_gain_spec _ _
  step with ixb_spec (α := I64) (n := 3#usize) _ 2#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure real_gain_spec _ _
  step with ixb_spec (α := U64) (n := 3#usize) _ 0#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure real_of_spec _ _
  step with ixb_spec (α := U64) (n := 3#usize) _ 1#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure real_of_spec _ _
  step with ixb_spec (α := U64) (n := 3#usize) _ 2#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure real_of_spec _ _
  step with Array.index_usize_spec r.annual.withheld i (by simpa using hi) as ⟨withheld, withheld_eq⟩
  subst withheld_eq
  rw [show books.paying.CANADA = 1#usize from Closes.canada_eq]
  step with ixb_spec (α := U64) (n := 2#usize) _ 1#usize (by decide) as ⟨x, x_eq⟩
  subst x_eq
  figure real_of_spec _ _
  step with Array.index_usize_spec r.owing i (by simpa using hi) as ⟨x, x_eq⟩
  subst x_eq
  figure real_of_spec _ _
  step with Array.index_usize_spec r.sales i (by simpa using hi) as ⟨x, x_eq⟩
  subst x_eq
  step with copy_sales_spec _ as ⟨v1, v1_eq⟩
  subst v1_eq
  exact rfl

theorem account_owner_spec (r : books.ledger.Return) (i : Usize) (hi : i.val < 2) :
    books.ledger.account_owner r i ⦃ res => Year.Got ownerRead res (realOwner r i.val) ⦄ := by
  apply WP.spec_mono (account_owner_dates r i hi)
  intro res h
  cases res with
  | Ok o =>
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp (Year.got_ok h)
    rw [hx]
    exact (Prod.mk.inj e).1.symm
  | Err e =>
    obtain ⟨rfl, hn⟩ := Year.got_err h
    rw [Option.map_eq_none_iff.mp hn]
    trivial

/-- What a year of Books' copy reads as. -/
def yearRead (y : books.taxes.account.Year) : AccountYear := accountYear (Bridge.year y)

/-- **The ledger's year as the engine is given it**, in Rust: both owners'
figures deflated once by the year's level, the payouts in both currencies;
refused exactly when an amount does not fit. -/
theorem account_year_spec (r : books.ledger.Return) (ca : books.taxes.canada.Rates) :
    books.ledger.account_year r ca ⦃ res => Year.Got yearRead res (realYear r ca) ⦄ := by
  unfold books.ledger.account_year books.ledger.account_year_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => 2 - i.val)
    (inv := fun (owners, i) => i.val ≤ 2 ∧ owners.val.length = i.val ∧
      ∀ k (h : k < owners.val.length), realOwner r k = some (ownerRead owners.val[k]))
  · rintro ⟨owners, i⟩ ⟨le, len, prev⟩
    simp only
    unfold books.ledger.account_year_loop.body
    split
    · rename_i lt
      have hi : i.val < 2 := by scalar_tac
      apply WP.spec_bind (account_owner_spec r i hi)
      rintro (o | e) h
      · have ho := Year.got_ok h
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        have room : owners.val.length < Usize.max := by scalar_tac
        step with alloc.vec.Vec.push_spec _ _ room as ⟨owners1, owners1_eq⟩
        step as ⟨i1, i1_eq⟩
        refine ⟨by scalar_tac, by rw [owners1_eq]; simp [len, i1_eq], ?_, by scalar_tac⟩
        intro k hk
        have hk' : k < owners.val.length + 1 := by rw [owners1_eq] at hk; simpa using hk
        have get : owners1.val[k] = (owners.val ++ [o])[k]'(by simpa using hk') := by simp only [owners1_eq]
        rw [get]
        by_cases e : k < owners.val.length
        · rw [List.getElem_append_left e]; exact prev k e
        · have : k = i.val := by omega
          subst this
          rw [List.getElem_append_right (by omega)]
          simpa [len] using ho
      · obtain ⟨rfl, hn⟩ := Year.got_err h
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
        rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
        · simp [Year.Got, realYear, ← h0, hn]
        · obtain ⟨o0, ho0⟩ : ∃ o, realOwner r 0 = some o := ⟨_, prev 0 (by omega)⟩
          simp [Year.Got, realYear, ho0, ← h1, hn]
    · have two : i.val = 2 := by scalar_tac
      obtain ⟨o0, o1, ho⟩ : ∃ o0 o1, owners.val = [o0, o1] :=
        List.length_eq_two.mp (by rw [len, two])
      have h0 := prev 0 (by simp [ho])
      have h1 := prev 1 (by simp [ho])
      simp only [ho, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
      simp only [lift]
      simp only [Year.Got, realYear, h0, h1]
      simp [yearRead, accountYear, Bridge.year, Bridge.vmap_val, ho, ownerRead, Option.map_map]
  · simp

/-- **What `account_year` keeps as it is**: a year it returns has Canada's table as given, and its owners the
return's dates of birth and death. (What a date that is no day reads as is lost to `yearRead`; it is not to
this.) -/
theorem account_year_keeps (r : books.ledger.Return) (ca : books.taxes.canada.Rates) :
    books.ledger.account_year r ca ⦃ res => ∀ y, res = .Ok y → y.canada = ca ∧ ∀ o ∈ y.owners.val,
      o.born ∈ r.born.val ∧ o.died ∈ r.died.val ⦄ := by
  unfold books.ledger.account_year books.ledger.account_year_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => 2 - i.val)
    (inv := fun (owners, i) => i.val ≤ 2 ∧ owners.val.length = i.val ∧
      ∀ o ∈ owners.val, o.born ∈ r.born.val ∧ o.died ∈ r.died.val)
  · rintro ⟨owners, i⟩ ⟨le, len, prev⟩
    simp only
    unfold books.ledger.account_year_loop.body
    split
    · rename_i lt
      have hi : i.val < 2 := by scalar_tac
      apply WP.spec_bind (account_owner_dates r i hi)
      rintro (o | e) h
      · obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.mp (Year.got_ok h)
        simp only [Prod.mk.injEq] at e
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        have room : owners.val.length < Usize.max := by scalar_tac
        step with alloc.vec.Vec.push_spec _ _ room as ⟨owners1, owners1_eq⟩
        step as ⟨i1, i1_eq⟩
        refine ⟨by scalar_tac, by rw [owners1_eq]; simp [len, i1_eq], ?_, by scalar_tac⟩
        intro o' ho'
        rw [owners1_eq] at ho'
        rcases List.mem_append.mp ho' with m | m
        · exact prev o' m
        · rw [List.mem_singleton.mp m, ← e.2.1, ← e.2.2]
          exact ⟨List.getElem_mem _, List.getElem_mem _⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    · simp only [lift, bind_ok, WP.spec_ok]
      rintro y ⟨⟩
      exact ⟨rfl, prev⟩
  · simp

/-! ## The assessment back as the ledger's tax -/

/-- The ledger's tax, read: the gains' tax, each country's tax and base, and
each owner's carries out (the Canadian net tax owing; the US short and long
losses and Canada's loss). Countries and owners in the ledger's order. -/
structure TaxFigures where
  gains : ℤ
  due : ℤ × ℤ
  base : ℕ × ℕ
  owing : ℕ × ℕ
  banks : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

def taxRead (t : books.ledger.Tax) : TaxFigures :=
  ⟨t.gains.val, (t.due.val[0]!.val, t.due.val[1]!.val), (t.base.val[0]!.val, t.base.val[1]!.val),
    (t.owing.val[0]!.val, t.owing.val[1]!.val),
    ((t.banks.val[0]!.val[0]!.val, t.banks.val[0]!.val[1]!.val, t.banks.val[0]!.val[2]!.val),
      (t.banks.val[1]!.val[0]!.val, t.banks.val[1]!.val[1]!.val, t.banks.val[1]!.val[2]!.val))⟩

/-- A figure within `i64`. -/
def signedV (c : ℤ) : Option ℤ := if -2 ^ 63 ≤ c ∧ c < 2 ^ 63 then some c else none

/-- A figure within `u64`. -/
def unsignedV (c : ℕ) : Option ℕ := if c ≤ top then some c else none

/-- A carry out of real cents, indexed back to nominal cents by `level`. -/
def carriedV (real level : ℕ) : Option ℕ := (unsignedV real).bind (Year.carryUs · level)

/-- **The assessment as the ledger's tax**: the figures within the ledger's
cents, the carries out of the two owners `k0`, `k1` indexed back by `level`. -/
def taxV (gains us ca : ℤ) (usBase caBase : ℕ) (k0 k1 : ℕ × ℕ × ℕ × ℕ) (level : ℕ) : Option TaxFigures := do
  let g ← signedV gains
  let u ← signedV us
  let c ← signedV ca
  let ub ← unsignedV usBase
  let cb ← unsignedV caBase
  let o0 ← carriedV k0.1 level
  let o1 ← carriedV k1.1 level
  let s0 ← carriedV k0.2.1 level
  let l0 ← carriedV k0.2.2.1 level
  let c0 ← carriedV k0.2.2.2 level
  let s1 ← carriedV k1.2.1 level
  let l1 ← carriedV k1.2.2.1 level
  let c1 ← carriedV k1.2.2.2 level
  some ⟨g, (u, c), (ub, cb), (o0, o1), ((s0, l0, c0), (s1, l1, c1))⟩

theorem signed_spec (c : I128) : books.ledger.signed c ⦃ r => Year.Got (·.val) r (signedV c.val) ⦄ := by
  unfold books.ledger.signed
  have lo : (IScalar.cast .I128 core.num.I64.MIN).val = -2 ^ 63 := by decide
  have hi : (IScalar.cast .I128 core.num.I64.MAX).val = 2 ^ 63 - 1 := by decide
  simp only [lift, bind_ok]
  split
  · simp only [WP.spec_ok, Year.Got, signedV]
    rw [ite_eq_right_iff.mpr (by intro h; scalar_tac)]
    trivial
  · split
    · simp only [WP.spec_ok, Year.Got, signedV]
      rw [ite_eq_right_iff.mpr (by intro h; scalar_tac)]
      trivial
    · simp only [WP.spec_ok, Year.Got, signedV]
      rw [ite_eq_left_iff.mpr (by intro h; exfalso; apply h; constructor <;> scalar_tac)]
      simp only
      have := IScalar.cast_inBounds_spec (src_ty := .I128) .I64 c (by scalar_tac)
      simpa [lift, WP.spec_ok] using this

theorem unsigned_spec (c : U128) : books.ledger.unsigned c ⦃ r => Year.Got (·.val) r (unsignedV c.val) ⦄ := by
  unfold books.ledger.unsigned
  have m : (UScalar.cast .U128 core.num.U64.MAX).val = top := by decide
  simp only [lift, bind_ok]
  split
  · simp only [WP.spec_ok, Year.Got, unsignedV]
    rw [ite_eq_right_iff.mpr (by intro h; scalar_tac)]
    trivial
  · simp only [WP.spec_ok, Year.Got, unsignedV]
    rw [ite_eq_left_iff.mpr (by intro h; exfalso; apply h; scalar_tac)]
    simp only
    have := UScalar.cast_inBounds_spec (src_ty := .U128) .U64 c (by simp only [top] at m; scalar_tac)
    simpa [lift, WP.spec_ok] using this

theorem carried_spec (real : U128) (level : U64) :
    books.ledger.carried real level ⦃ r => Year.Got (·.val) r (carriedV real.val level.val) ⦄ := by
  unfold books.ledger.carried
  apply WP.spec_bind (unsigned_spec real)
  rintro (v | e) h
  · have hv := Year.got_ok h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (Year.carry_us_spec v level)
    intro r hr
    simpa [carriedV, hv] using hr
  · obtain ⟨rfl, hn⟩ := Year.got_err h
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      WP.spec_ok, Year.Got, carriedV, hn]

/-- What an owner of Books' copy keeps, read. -/
def keptB (k : books.taxes.account.Kept) : ℕ × ℕ × ℕ × ℕ := (k.owing.val, k.short.val, k.long.val, k.canada.val)

/-- **The engine's assessment as the ledger's tax**, in Rust: refused exactly
when a figure leaves the ledger's cents. -/
theorem tax_of_spec (a : books.taxes.account.Assessment) (level : U64) (k0 k1 : books.taxes.account.Kept)
    (hk : a.kept.val = [k0, k1]) :
    books.ledger.tax_of a level ⦃ res => Year.Got taxRead res
      (taxV a.gains.val a.us.val a.canada.val a.us_base.val a.canada_base.val (keptB k0) (keptB k1) level.val) ⦄ := by
  unfold books.ledger.tax_of
  step with alloc.vec.Vec.index_usize_spec a.kept 0#usize (by simp [alloc.vec.Vec.length, hk]) as ⟨f, f_eq⟩
  step with alloc.vec.Vec.index_usize_spec a.kept 1#usize (by simp [alloc.vec.Vec.length, hk]) as ⟨s, s_eq⟩
  simp only [hk] at f_eq s_eq
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at f_eq s_eq
  subst f_eq s_eq
  unfold taxV keptB
  dsimp only
  figure signed_spec _
  figure signed_spec _
  figure signed_spec _
  figure unsigned_spec _
  figure unsigned_spec _
  figure carried_spec _ _
  figure carried_spec _ _
  figure carried_spec _ _
  figure carried_spec _ _
  figure carried_spec _ _
  figure carried_spec _ _
  figure carried_spec _ _
  figure carried_spec _ _
  simp only [WP.spec_ok]
  exact rfl

/-! ## The household's estimate of the open year -/

/-- What the instalments demanded toward the open year, unless it is closed. -/
def demandedOf (st : books.ledger.State) : ℕ × ℕ :=
  if st.owing.this.closed.isNone then (st.owing.this.demanded.val[0]!.val, st.owing.this.demanded.val[1]!.val)
  else (0, 0)

/-- **The household's estimate of the open year**, from each country's tax of
it in real cents (`dueUs`, `dueCa`), the two owners' withholding toward each
country (`withheld`), what the instalments demanded toward it unless it is
closed, at the price `level`: what both countries' returns leave after the
withholding, less what was demanded; and each country's footing, the US's
tax and Canada's tax less what was withheld, at least nothing. -/
def estimateV (dueUs dueCa : ℤ) (withheld : List (List ℕ)) (demanded : ℕ × ℕ) (level : ℕ) :
    Option (ℤ × ℕ × ℕ) :=
  (Closes.withheldV withheld).bind fun w =>
    (Closes.leftV dueUs dueCa w.1 w.2 level).bind fun l =>
      (Closes.nominalV dueUs level).bind fun ou =>
        (Closes.nominalV dueCa level).bind fun _ =>
          let total := l.1 - demanded.1 + l.2 - demanded.2
          if -2 ^ 63 ≤ total ∧ total < 2 ^ 63 then some (total, ou.toNat, l.2.toNat) else none

theorem footing_val (law : books.paying.Paying) (owed left : I64) :
    books.ledger.footing law owed left ⦃ r => r.val = (if law.counts_withheld then owed.val else left.val).toNat ⦄ := by
  unfold books.ledger.footing
  cases law.counts_withheld
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    split <;> simp only [WP.spec_ok] <;> scalar_tac
  · simp only [↓reduceIte, bind_ok]
    split <;> simp only [WP.spec_ok] <;> scalar_tac

/-- **The household's estimate of the open year**, in Rust: refused exactly
when a figure leaves the ledger's cents. -/
theorem estimate_open_spec (tax : books.ledger.Tax) (st : books.ledger.State) (level : U64) (du dc : I64)
    (hd : tax.due.val = [du, dc]) :
    books.ledger.estimate_open tax st level ⦃ res =>
      Year.Got (fun e : I64 × Array U64 2#usize => (e.1.val, e.2.val[0]!.val, e.2.val[1]!.val)) res
        (estimateV du.val dc.val (Figures.rowsOf st.annual.withheld) (demandedOf st) level.val) ⦄ := by
  unfold books.ledger.estimate_open estimateV
  figure Closes.withheld_toward_spec _
  rename_i w _
  obtain ⟨wu, wc, hw⟩ := Figures.arr2v w
  simp only [hw, List.getElem!_cons_zero, List.getElem!_cons_succ, Option.bind_some]
  figure Closes.left_of_spec tax w level du dc hd wu wc hw
  rename_i l _
  obtain ⟨lu, lc, hl⟩ := Figures.arr2v l
  simp only [hl, List.getElem!_cons_zero, List.getElem!_cons_succ, Closes.us_eq, Closes.canada_eq,
    Figures.ix0 _ hd, Figures.ix1 _ hd, bind_ok, Option.bind_some]
  figure Closes.nominal_spec _ _
  simp only [Option.bind_some]
  figure Closes.nominal_spec _ _
  simp only [Option.bind_some]
  obtain ⟨dem, hdem, e0, e1, he, hde⟩ : ∃ dem : Array U64 2#usize,
      (if core.option.Option.is_none st.owing.this.closed = true then Result.ok st.owing.this.demanded
        else Result.ok (Array.repeat 2#usize 0#u64)) = .ok dem ∧
      ∃ e0 e1, dem.val = [e0, e1] ∧ (e0.val, e1.val) = demandedOf st := by
    obtain ⟨d0, d1, hdm⟩ := Figures.arr2v st.owing.this.demanded
    unfold demandedOf
    cases hc : st.owing.this.closed
    · exact ⟨_, by simp [core.option.Option.is_none], d0, d1, hdm, by simp [hdm]⟩
    · exact ⟨Array.repeat 2#usize 0#u64, by simp [core.option.Option.is_none], 0#u64, 0#u64, by simp [Array.repeat],
        by simp⟩
  rw [hdem]
  rw [← hde]
  simp only [bind_ok, Figures.ix0 _ hl, Figures.ix1 _ hl, Figures.ix0 _ he, Figures.ix1 _ he, lift,
    DuesFall.of_eq]
  have c1 := Year.i128_of_i64 lu
  have c2 := Year.i128_of_i64 lc
  have c3 := Year.i128_of_u64 e0
  have c4 := Year.i128_of_u64 e1
  step as ⟨i6, i6_eq⟩
  step as ⟨i9, i9_eq⟩
  step as ⟨t, t_eq⟩
  step with ixb_spec (α := I64) (n := 2#usize) _ 0#usize (by decide) as ⟨x, x_eq⟩
  simp only [Array.make] at x_eq
  subst x_eq
  step with footing_val _ _ _ as ⟨f0, f0_eq⟩
  step with ixb_spec (α := I64) (n := 2#usize) _ 1#usize (by decide) as ⟨x, x_eq⟩
  simp only [Array.make] at x_eq
  subst x_eq
  step with footing_val _ _ _ as ⟨f1, f1_eq⟩
  have lo : (IScalar.cast .I128 core.num.I64.MIN).val = -2 ^ 63 := by decide
  have hi : (IScalar.cast .I128 core.num.I64.MAX).val = 2 ^ 63 - 1 := by decide
  have tv : t.val = lu.val - e0.val + lc.val - e1.val := by rw [t_eq, i9_eq, i6_eq, c1, c2, c3, c4]
  simp only [DuesFall.payingOf] at f0_eq f1_eq
  split
  · simp only [WP.spec_ok, Year.Got]
    rw [ite_eq_right_iff.mpr (by intro h; scalar_tac)]
    trivial
  · split
    · simp only [WP.spec_ok, Year.Got]
      rw [ite_eq_right_iff.mpr (by intro h; scalar_tac)]
      trivial
    · simp only [WP.spec_ok, Year.Got]
      rw [ite_eq_left_iff.mpr (by intro h; exfalso; apply h; constructor <;> scalar_tac)]
      have := IScalar.cast_inBounds_spec (src_ty := .I128) .I64 t (by scalar_tac)
      simp only [lift, WP.spec_ok] at this
      simp [this, tv, f0_eq, f1_eq, Array.make]

/-! ## The three calls composed -/

theorem got_some_ok {α β : Type} {f : α → β} {r : core.result.Result α books.postings.Fault} {n : β}
    (h : Year.Got f r (some n)) : ∃ v, r = .Ok v ∧ f v = n := by
  cases r with
  | Ok v => exact ⟨v, rfl, Year.got_ok h |> Option.some.inj |>.symm⟩
  | Err e => exact absurd (Year.got_err h).2 (by simp)

/-- The ledger's tax of a year the engine assessed as `F`, each owner keeping
`K`, at the price `level`. -/
def taxOf (F : ℤ × ℤ × ℤ × ℕ × ℕ) (K : List (ℕ × ℕ × ℕ × ℕ)) (level : ℕ) : Option TaxFigures :=
  taxV F.2.2.1 F.1 F.2.1 F.2.2.2.1 F.2.2.2.2 K[0]! K[1]! level

/-- **The ledger's year, assessed, as the ledger's tax.** For a ledger year
whose amounts deflate (`realYear r ca = some Y`), whose engine year, the one
`account_year` returns, is within the engine's bounds (`fits`, class (a)), and any reading `g ust c` of
`Y.toInput` the household's law describes: `account_year` gives the engine
the year `Y`, `taxes::account::assess` assesses it as the specification
(`AccountYear.assessment`, `AccountYear.kept`), and `tax_of` gives that back
as the ledger's tax (`taxOf`), refused exactly when a figure leaves the
ledger's cents. -/
theorem year_tax_spec (r : books.ledger.Return) (ca : books.taxes.canada.Rates) (us : taxes.us.Figures)
    (fok : figuresOk us) {Y : AccountYear} (hY : realYear r ca = some Y)
    (fits : ∀ y, books.ledger.account_year r ca = .ok (.Ok y) → YearFits (Bridge.year y) ∧ RowsFit (Bridge.year y) ∧
      canadaRatesOk (Bridge.year y).canada)
    {e : Input} (he : Y.toInput (figures us) = e) {g : Given (Fin e.people) ℕ}
    {ust : TaxTreatment e.year (Fin e.people) Wrapper Status US.Rates}
    {c : TaxTreatment e.year (Fin e.people) Wrapper Status Canada.Rates}
    (hs : e.Small) (hd : Y.filing ≠ [] → e.Describes g ust c) :
    ∃ y, books.ledger.account_year r ca = .ok (.Ok y) ∧ yearRead y = Y ∧
    ∃ A, taxes.account.assess (Bridge.year y) us = .ok (some A) ∧
      books.ledger.tax_of (Bridge.assessment A) r.level ⦃ res => Year.Got taxRead res
        (taxOf (Y.assessment (e.assess g ust c) (e.withoutCapital.assess g.withoutShort ust c))
          (Y.kept (e.assess g ust c)) r.level.val) ⦄ := by
  obtain ⟨res, hres, hgot⟩ := ok_of_spec (account_year_spec r ca)
  rw [hY] at hgot
  obtain ⟨y, rfl, hy⟩ := got_some_ok hgot
  obtain ⟨yf, rf, cok⟩ := fits y hres
  have he' : (accountYear (Bridge.year y)).toInput (figures us) = e := by rw [← he, ← hy]; rfl
  obtain ⟨o, ho, A, rfl, hk, hf⟩ := ok_of_spec (account_assess_spec (Bridge.year y) us yf rf fok cok he' hs (by rw [show accountYear (Bridge.year y) = Y from hy]; exact hd))
  refine ⟨y, hres, hy, A, ho, ?_⟩
  have two : Y.owners.length = 2 := by
    simp only [realYear] at hY
    revert hY
    cases realOwner r 0 <;> cases realOwner r 1 <;> simp
    intro h; rw [← h]; rfl
  have klen : A.kept.val.length = 2 := by
    have := congrArg List.length hk
    simp only [List.length_map, AccountYear.kept, List.length_range] at this
    rw [this, ← two, ← hy]; rfl
  obtain ⟨k0, k1, hkv⟩ := List.length_eq_two.mp klen
  have hkb : (Bridge.assessment A).kept.val = [Bridge.kept k0, Bridge.kept k1] := by
    simp [Bridge.assessment, Bridge.vmap_val, hkv]
  apply WP.spec_mono (tax_of_spec (Bridge.assessment A) r.level _ _ hkb)
  intro res' h'
  rw [hkv] at hk
  rw [← hy]
  unfold yearRead
  rw [← hf, ← hk]
  simpa [taxOf, Bridge.assessment, keptB, keptRead, Bridge.kept] using h'

end Merrillfront.Simulator.Ledger.AccountReturn
