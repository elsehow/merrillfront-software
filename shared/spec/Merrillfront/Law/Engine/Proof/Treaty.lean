module

public import Merrillfront.Law.Engine.Proof.Reading
public import Merrillfront.Law.US.StockSales

/-!
# The Rust treaty

What the translated Rust of `treaty.rs` computes, read as
`Treaty/CanadaUS.lean` says: comparing benefits and items (`same_benefit`,
`same_item`), an item's kind, whether the US may tax a non-citizen on it
(`us_may_tax`), whether the US's own rules source it at home (`at_home`, with
`us.rs`'s `sale_at_home`), where it arises (`source`), a nonresident alien's
filing, the tax the US would charge a non-citizen on a list of items
(`non_citizen_tax`, through `fixed_from` and `wages_from`), how a benefit is
included, and the ordering of the two credits (`us_credit`, `leftover`).

**Overflow.** Comparing, choosing and subtracting need nothing. `sale_at_home`
multiplies the tax Canada charges on a gain by ten, so it, `at_home` and
`source` assume that tax at most `big`. `non_citizen_tax` takes rates of
gross amounts and sums them, and assumes the items' grosses sum to at most
`big`; the US figures' rates are assumed at most 100% (`figuresOk`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-! ## Comparing benefits and items -/

@[step]
theorem same_benefit_spec (a b : taxes.treaty.Benefit) :
    taxes.treaty.same_benefit a b ⦃ r => r = decide (benefit a = benefit b) ⦄ := by
  cases a <;> cases b <;> simp [taxes.treaty.same_benefit, benefit]

@[step]
theorem same_item_spec (a b : taxes.treaty.Item) :
    taxes.treaty.same_item a b ⦃ r => r = decide (treatyItem a = treatyItem b) ⦄ := by
  cases a <;> cases b <;> simp [taxes.treaty.same_item, treatyItem]
  case Wages.Wages | Pensions.Pensions => split <;> simp_all
  case Gains.Gains => exact UScalar.eq_equiv _ _
  case Benefits.Benefits => exact same_benefit_spec _ _

@[step]
theorem kind_spec (i : taxes.treaty.Item) : taxes.treaty.kind i ⦃ r => kind r = (treatyItem i).kind ⦄ := by
  cases i <;> simp [taxes.treaty.kind, kind, treatyItem, CanadaUS.Item.kind]

/-! ## Where an item arises -/

@[step]
theorem us_may_tax_spec (gross : U128) (i : taxes.treaty.Item) :
    taxes.treaty.us_may_tax gross i ⦃ r => r = CanadaUS.usMayTax gross.val (treatyItem i) ⦄ := by
  cases i <;> simp [taxes.treaty.us_may_tax, treatyItem, CanadaUS.usMayTax]
  rename_i inUS brief
  cases inUS <;> simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Bool.false_and, Bool.true_and]
  split <;> simp_all

/-- **Whether a sale's gain arises at home is the specification's**, for a
tax paid at most `big`. -/
@[step]
theorem treaty_sale_at_home_spec (usPerson homeAbroad : Bool) (gain paid : U128) (fits : paid.val ≤ big) :
    taxes.us.sale_at_home usPerson homeAbroad gain paid ⦃ r => r = US.saleAtHome usPerson homeAbroad gain.val paid.val ⦄ := by
  unfold taxes.us.sale_at_home
  have : 10 * paid.val ≤ U128.max := by simp only [big] at fits; scalar_tac
  cases homeAbroad <;> cases usPerson <;> simp [US.saleAtHome]
  step as ⟨i, i_eq⟩
  simp [i_eq]

/-- **Whether the US's own rules source an item at home is the
specification's**, for a gain on which Canada's tax is at most `big`. -/
@[step]
theorem at_home_spec (homeAbroad : Bool) (gross : U128) (i : taxes.treaty.Item)
    (fits : ∀ t, treatyItem i = .gains t → t ≤ big) :
    taxes.treaty.at_home homeAbroad gross i ⦃ r => r = CanadaUS.atHome homeAbroad gross.val (treatyItem i) ⦄ := by
  cases i with
  | Gains t =>
    simp only [taxes.treaty.at_home, treatyItem, CanadaUS.atHome]
    exact treaty_sale_at_home_spec _ _ _ _ (fits t.val rfl)
  | Benefits b => cases b <;> simp [taxes.treaty.at_home, treatyItem, CanadaUS.atHome, benefit]
  | _ => simp [taxes.treaty.at_home, treatyItem, CanadaUS.atHome]

/-- **Where an item arises is the specification's**, for a gain on which
Canada's tax is at most `big`. -/
@[step]
theorem treaty_source_spec (homeAbroad : Bool) (gross : U128) (i : taxes.treaty.Item)
    (fits : ∀ t, treatyItem i = .gains t → t ≤ big) :
    taxes.treaty.source homeAbroad gross i ⦃ r => source r = CanadaUS.source homeAbroad gross.val (treatyItem i) ⦄ := by
  unfold taxes.treaty.source
  step as ⟨b, b_eq⟩
  split
  · simp_all [CanadaUS.source, source]
  · step as ⟨h, h_eq⟩
    split <;> simp_all [CanadaUS.source, source]

/-! ## Source and capital limitation for portfolio stock -/

theorem stock_gain_spec (abroad : Bool) (gain paid : U128) (fits : paid.val ≤ big) :
    taxes.treaty.source abroad gain (.Gains paid)
      ⦃ r => source r = CanadaUS.source abroad gain.val (.gains paid.val) ⦄ :=
  treaty_source_spec abroad gain (.Gains paid) (by simpa [treatyItem] using fits)

@[step]
theorem stock_loss_spec (abroad taxable : Bool) (highest : U32) :
    taxes.returns.foreign_stock_loss abroad taxable highest
      ⦃ r => r = StockSales.foreignLoss abroad taxable highest.val ⦄ := by
  cases abroad <;> cases taxable <;>
    simp [taxes.returns.foreign_stock_loss, StockSales.foreignLoss]

@[step]
theorem stock_reduction_spec (gains foreignLosses domesticLoss : U128) :
    taxes.returns.stock_reduction gains foreignLosses domesticLoss
      ⦃ r => r.val = StockSales.reduction gains.val foreignLosses.val domesticLoss.val ⦄ := by
  unfold taxes.returns.stock_reduction
  step as ⟨net, h⟩
  step as ⟨cut, hc⟩
  rw [hc, h]
  rfl

@[step]
theorem canadian_part_spec (admitted canada total : U128)
    (fits : admitted.val * min canada.val total.val ≤ U128.max) :
    taxes.returns.canadian_part admitted canada total
      ⦃ r => r.val = share admitted.val canada.val total.val ⦄ :=
  share_spec admitted canada total fits

/-! ## What a non-citizen would owe -/

@[step]
theorem nonresident_filing_spec (married : Bool) :
    taxes.treaty.nonresident_filing married ⦃ r => filing r = US.nonresidentFiling married ⦄ := by
  cases married <;> simp [taxes.treaty.nonresident_filing, filing, US.nonresidentFiling]

/-- The fixed-rate tax on one item the US may tax a non-citizen on, as
`CanadaUS.nonCitizenTax` figures it. -/
def treatyFixedOn : ℕ × CanadaUS.Item → ℕ
  | (gross, .dividends _) | (gross, .pensions _ true) =>
    min (CanadaUS.fixedRate.of gross) (CanadaUS.dividendCap.of gross)
  | (gross, .pensions _ false) => CanadaUS.fixedRate.of gross
  | _ => 0

/-- The wages of one item the US may tax a non-citizen on, as
`CanadaUS.nonCitizenTax` sums them. -/
def treatyWagesOn : ℕ × CanadaUS.Item → ℕ
  | (gross, .wages ..) => gross
  | _ => 0

theorem nonCitizenTax_eq (rates : US.Rates) (married : Bool) (items : List (ℕ × CanadaUS.Item)) :
    CanadaUS.nonCitizenTax rates married items =
      ((items.filter fun x => CanadaUS.usMayTax x.1 x.2).map treatyFixedOn).sum +
        (rates.ordinary (US.nonresidentFiling married)).tax
          ((items.filter fun x => CanadaUS.usMayTax x.1 x.2).map treatyWagesOn).sum := by
  rfl

theorem treatyFixedOn_le (x : ℕ × CanadaUS.Item) : treatyFixedOn x ≤ x.1 := by
  rcases x with ⟨g, _ | _ | _ | _ | ⟨_, _ | _⟩ | _⟩ <;>
    simp [treatyFixedOn, Rate.of_eq, CanadaUS.fixedRate, CanadaUS.dividendCap] <;> omega

theorem treatyWagesOn_le (x : ℕ × CanadaUS.Item) : treatyWagesOn x ≤ x.1 := by
  rcases x with ⟨g, _ | _ | _ | _ | _ | _⟩ <;> simp [treatyWagesOn]

/-- What is summed of the items the US may tax is at most their grosses. -/
theorem sum_filter_map_le (f : ℕ × CanadaUS.Item → ℕ) (le : ∀ x, f x ≤ x.1) (p : ℕ × CanadaUS.Item → Bool) :
    ∀ l : List (ℕ × CanadaUS.Item), ((l.filter p).map f).sum ≤ (l.map Prod.fst).sum
  | [] => by simp
  | x :: l => by
    have := sum_filter_map_le f le p l
    have := le x
    rw [List.filter_cons]
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega

/-- The Rust list of items from the `i`th on, read. -/
theorem drop_items (items : alloc.vec.Vec (U128 × taxes.treaty.Item)) (i : ℕ) (lt : i < items.length) :
    items.val.drop i = items.val[i]'(by simpa using lt) :: items.val.drop (i + 1) :=
  List.drop_eq_getElem_cons (by simpa using lt)

theorem gross_sum_drop (items : alloc.vec.Vec (U128 × taxes.treaty.Item)) (i : ℕ) :
    ((items.val.drop i).map fun x => x.1.val).sum ≤ (items.val.map fun x => x.1.val).sum := by
  rw [List.map_drop]
  have := List.sum_take_add_sum_drop (items.val.map fun x => x.1.val) i
  omega

/-- **The fixed-rate tax on the items from the `i`th on is the
specification's**, the items' grosses summing to at most `big`. -/
@[step]
theorem fixed_from_spec (items : alloc.vec.Vec (U128 × taxes.treaty.Item))
    (fits : (items.val.map fun x => x.1.val).sum ≤ big) :
    ∀ i : Usize, taxes.treaty.fixed_from items i ⦃ r => r.val =
      ((((items.val.drop i.val).map fun x => (x.1.val, treatyItem x.2)).filter
        fun x => CanadaUS.usMayTax x.1 x.2).map treatyFixedOn).sum ⦄ := by
  intro i
  induction h : items.length - i.val generalizing i with
  | zero =>
    rw [taxes.treaty.fixed_from]
    have : ¬ i < alloc.vec.Vec.len items := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : items.val.drop i.val = [] := by simp; scalar_tac
    simp [this]
  | succ n ih =>
    rw [taxes.treaty.fixed_from]
    have lt : i.val < items.length := by omega
    have : i < alloc.vec.Vec.len items := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨gross, item, x_eq⟩
    have drop := drop_items items i.val lt
    rw [← x_eq] at drop
    have gsum : gross.val + ((items.val.drop (i.val + 1)).map fun x => x.1.val).sum ≤ big := by
      have := gross_sum_drop items i.val
      rw [drop] at this
      simp only [List.map_cons, List.sum_cons] at this
      omega
    have gb : gross.val ≤ big := by omega
    step as ⟨b, b_eq⟩
    apply WP.spec_bind (Pₘ := fun here => here.val = if b then treatyFixedOn (gross.val, treatyItem item) else 0)
    · have : 300000 * gross.val ≤ U128.max := by simp only [big] at gb; scalar_tac
      have : 150000 * gross.val ≤ U128.max := by simp only [big] at gb; scalar_tac
      split
      · cases item with
        | Dividends _ =>
          step as ⟨p, p_eq⟩
          step as ⟨q, q_eq⟩
          step as ⟨m, m_eq⟩
          simp [m_eq, p_eq, q_eq, treatyFixedOn, treatyItem, Rate.of_eq, CanadaUS.fixedRate, CanadaUS.dividendCap]
        | Pensions _ periodic =>
          cases periodic
          · simp only [Bool.false_eq_true, ↓reduceIte]
            step as ⟨p, p_eq⟩
            simp [p_eq, treatyFixedOn, treatyItem, Rate.of_eq, CanadaUS.fixedRate]
          · simp only [↓reduceIte]
            step as ⟨p, p_eq⟩
            step as ⟨q, q_eq⟩
            step as ⟨m, m_eq⟩
            simp [m_eq, p_eq, q_eq, treatyFixedOn, treatyItem, Rate.of_eq, CanadaUS.fixedRate,
              CanadaUS.dividendCap]
        | _ => simp [treatyFixedOn, treatyItem]
      · simp_all
    · intro here here_eq
      step as ⟨i1, i1_eq⟩
      step with ih i1 (by scalar_tac) as ⟨rest, rest_eq⟩
      have rest_le : rest.val ≤ ((items.val.drop (i.val + 1)).map fun x => x.1.val).sum := by
        rw [rest_eq, i1_eq]
        refine (sum_filter_map_le _ treatyFixedOn_le _ _).trans (le_of_eq ?_)
        simp [Function.comp_def]
      have here_le : here.val ≤ gross.val := by
        rw [here_eq]; split
        · exact treatyFixedOn_le _
        · omega
      step as ⟨r, r_eq⟩
      · simp only [big] at gsum; scalar_tac
      rw [r_eq, here_eq, rest_eq, i1_eq, drop]
      simp only [List.map_cons, List.filter_cons, ← b_eq]
      split <;> simp_all

/-- **The wages the US may tax a non-citizen on, from the `i`th item on, are
the specification's**, the items' grosses summing to at most `big`. -/
@[step]
theorem wages_from_spec (items : alloc.vec.Vec (U128 × taxes.treaty.Item))
    (fits : (items.val.map fun x => x.1.val).sum ≤ big) :
    ∀ i : Usize, taxes.treaty.wages_from items i ⦃ r => r.val =
      ((((items.val.drop i.val).map fun x => (x.1.val, treatyItem x.2)).filter
        fun x => CanadaUS.usMayTax x.1 x.2).map treatyWagesOn).sum ⦄ := by
  intro i
  induction h : items.length - i.val generalizing i with
  | zero =>
    rw [taxes.treaty.wages_from]
    have : ¬ i < alloc.vec.Vec.len items := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : items.val.drop i.val = [] := by simp; scalar_tac
    simp [this]
  | succ n ih =>
    rw [taxes.treaty.wages_from]
    have lt : i.val < items.length := by omega
    have : i < alloc.vec.Vec.len items := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨gross, item, x_eq⟩
    have drop := drop_items items i.val lt
    rw [← x_eq] at drop
    have gsum : gross.val + ((items.val.drop (i.val + 1)).map fun x => x.1.val).sum ≤ big := by
      have := gross_sum_drop items i.val
      rw [drop] at this
      simp only [List.map_cons, List.sum_cons] at this
      omega
    step as ⟨b, b_eq⟩
    apply WP.spec_bind (Pₘ := fun here => here.val = if b then treatyWagesOn (gross.val, treatyItem item) else 0)
    · split
      · cases item <;> simp [treatyWagesOn, treatyItem]
      · simp_all
    · intro here here_eq
      step as ⟨i1, i1_eq⟩
      step with ih i1 (by scalar_tac) as ⟨rest, rest_eq⟩
      have rest_le : rest.val ≤ ((items.val.drop (i.val + 1)).map fun x => x.1.val).sum := by
        rw [rest_eq, i1_eq]
        refine (sum_filter_map_le _ treatyWagesOn_le _ _).trans (le_of_eq ?_)
        simp [Function.comp_def]
      have here_le : here.val ≤ gross.val := by
        rw [here_eq]; split
        · exact treatyWagesOn_le _
        · omega
      step as ⟨r, r_eq⟩
      · simp only [big] at gsum; scalar_tac
      rw [r_eq, here_eq, rest_eq, i1_eq, drop]
      simp only [List.map_cons, List.filter_cons, ← b_eq]
      split <;> simp_all

theorem filed_ok {α : Type} (x : taxes.us.PerFiling α) (f : taxes.us.Filing) :
    taxes.us.filed x f = .ok (perFiling id x (filing f)) := by
  cases f <;> rfl

theorem schedule_perFiling (x : taxes.us.PerFiling taxes.schedule.Schedule) (f : US.Filing) :
    schedule (perFiling id x f) = perFiling schedule x f := by
  cases f <;> rfl

/-- **What the US would tax a non-citizen on their items is the
specification's**, for any rates whose figures are the Rust figures' reading,
every rate at most 100% and the items' grosses summing to at most `big`. -/
@[step]
theorem non_citizen_tax_spec (y : taxes.us.Figures) (married : Bool)
    (items : alloc.vec.Vec (U128 × taxes.treaty.Item)) (y' : US.Rates) (same : y'.toFigures = figures y)
    (ok : figuresOk y) (fits : (items.val.map fun x => x.1.val).sum ≤ big) :
    taxes.treaty.non_citizen_tax y married items ⦃ r =>
      r.val = CanadaUS.nonCitizenTax y' married (items.val.map fun (g, i) => (g.val, treatyItem i)) ⦄ := by
  unfold taxes.treaty.non_citizen_tax
  step with fixed_from_spec items fits 0#usize as ⟨fx, fx_eq⟩
  step as ⟨f, f_eq⟩
  simp only [filed_ok, bind_ok]
  step with wages_from_spec items fits 0#usize as ⟨w, w_eq⟩
  have sok : scheduleOk (perFiling id y.ordinary (filing f)) := (ok.1 _).1
  have wle : w.val ≤ big := by
    rw [w_eq]
    refine (sum_filter_map_le _ treatyWagesOn_le _ _).trans ?_
    simp only [List.drop_zero, List.map_map]
    exact le_of_eq_of_le (by simp [Function.comp_def]) fits
  have fle : fx.val ≤ big := by
    rw [fx_eq]
    refine (sum_filter_map_le _ treatyFixedOn_le _ _).trans ?_
    simp only [List.drop_zero, List.map_map]
    exact le_of_eq_of_le (by simp [Function.comp_def]) fits
  step with tax_spec _ w sok (by simp only [big] at wle; scalar_tac) as ⟨t, t_eq⟩
  have tle : t.val ≤ w.val := by
    have := Schedule.tax_raise (schedule (perFiling id y.ordinary (filing f))) 0 w.val
    rw [Nat.zero_add, Schedule.tax_zero, Nat.zero_add] at this
    rw [t_eq]; exact this
  step as ⟨r, r_eq⟩
  · simp only [big] at wle fle; scalar_tac
  have ord : y'.ordinary (US.nonresidentFiling married) = schedule (perFiling id y.ordinary (filing f)) := by
    rw [f_eq, schedule_perFiling, show y'.ordinary = y'.toFigures.ordinary from rfl, same]
    rfl
  rw [r_eq, fx_eq, t_eq, w_eq, nonCitizenTax_eq, ord]
  simp only [List.drop_zero]

/-! ## Benefits and the credits -/

@[step]
theorem benefit_spec (residentInCanada : Bool) (b : taxes.treaty.Benefit) :
    taxes.treaty.benefit residentInCanada b ⦃ r => included r = CanadaUS.benefit residentInCanada (benefit b) ⦄ := by
  cases b <;> cases residentInCanada <;> simp [taxes.treaty.benefit, included, CanadaUS.benefit, benefit]

@[step]
theorem us_credit_spec (usTax atSource canada credited : U128) :
    taxes.treaty.us_credit usTax atSource canada credited ⦃ r =>
      r.val = CanadaUS.usCredit usTax.val atSource.val canada.val credited.val ⦄ := by
  unfold taxes.treaty.us_credit
  step*
  simp_all [CanadaUS.usCredit]

@[step]
theorem leftover_spec (usTax atSource canada credited : U128) :
    taxes.treaty.leftover usTax atSource canada credited ⦃ r =>
      r.val = CanadaUS.leftover usTax.val atSource.val canada.val credited.val ⦄ := by
  unfold taxes.treaty.leftover
  step*
  simp_all [CanadaUS.leftover]

end Merrillfront.Law.RustTaxes
