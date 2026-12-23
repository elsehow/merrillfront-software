module

public import Merrillfront.Law.Engine.Proof.Reading
public import Merrillfront.Law.Canada.AtRate

/-!
# The Rust converts Canada's figures as the specification does

`taxes::currency::canada_at` reads Canada's figures, in Canadian cents, at a
quote of `num` over `den` US cents a Canadian cent (`Canada.Rates.at`): each
amount to the nearest cent, a half to the even one, each width the difference
of its two ends converted, every rate and fraction as it is
(`canada_at_spec`). The quote is positive and every amount it multiplies,
times its numerator, fits 128 bits (`AtFits`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-! ## Rounding -/

@[step]
theorem currency_nearest_spec (n d : U128) (pos : 0 < d.val) :
    taxes.currency.nearest n d ⦃ r => r.val = nearest n.val d.val ⦄ := by
  unfold taxes.currency.nearest
  split
  · scalar_tac
  step with U128.div_spec n pos.ne' as ⟨q, hq⟩
  step with U128.rem_spec n pos.ne' as ⟨r, hr⟩
  have small : r.val < d.val := hr ▸ Nat.mod_lt _ pos
  step with U128.sub_spec small.le as ⟨gap, hg, _⟩
  have room (positive : 0 < r.val) : q.val + 1 ≤ U128.max := by
    have := Nat.mod_add_div n.val d.val
    have := Nat.mul_le_mul_right (n.val / d.val) pos
    have : n.val ≤ U128.max := by scalar_tac
    omega
  simp only [nearest, ← hq, ← hr]
  split
  · have g : gap.val < r.val := by scalar_tac
    have := room (by omega)
    step as ⟨z, hz⟩
    simp [hz, show 2 * r.val > d.val by omega]
  · have g : r.val ≤ gap.val := by scalar_tac
    split
    · have eq : r.val = gap.val := by subst gap; rfl
      step with U128.rem_spec q (y := 2#u128) (by scalar_tac) as ⟨odd, parity⟩
      change odd.val = q.val % 2 at parity
      split
      · have := room (by omega)
        step as ⟨z, hz⟩
        have : odd.val = 1 := by subst odd; rfl
        simp [hz, show 2 * r.val = d.val by omega, ← parity, this]
      · have : odd.val ≠ 1 := fun h => (by assumption : odd ≠ 1#u128) (UScalar.eq_of_val_eq h)
        simp [show 2 * r.val = d.val by omega, ← parity, this]
    · have : r.val ≠ gap.val := by scalar_tac
      simp [show ¬2 * r.val > d.val by omega, show 2 * r.val ≠ d.val by omega]

/-- An amount whose product with the quote's numerator fits 128 bits. -/
def fitsAt (num c : ℕ) : Prop := c * num ≤ U128.max

theorem fitsAt_le {num c : ℕ} (pos : 0 < num) (h : fitsAt num c) : c ≤ U128.max :=
  le_trans (Nat.le_mul_of_pos_right c pos) h

theorem fitsAt_mono {num c e : ℕ} (le : e ≤ c) (h : fitsAt num c) : fitsAt num e :=
  le_trans (Nat.mul_le_mul_right num le) h

@[step]
theorem at_rate_spec (c num den : U128) (pos : 0 < den.val) (fits : fitsAt num.val c.val) :
    taxes.currency.at_rate c num den ⦃ r => r.val = Canada.atRate num.val den.val c.val ⦄ := by
  unfold taxes.currency.at_rate
  unfold fitsAt at fits
  step as ⟨p, hp⟩
  step as ⟨r, hr⟩
  rw [hr, hp]; rfl

@[step]
theorem width_at_spec (start width num den : U128) (npos : 0 < num.val) (pos : 0 < den.val)
    (fits : fitsAt num.val (start.val + width.val)) :
    taxes.currency.width_at start width num den ⦃ r =>
      r.val = Canada.widthAt num.val den.val start.val width.val ⦄ := by
  unfold taxes.currency.width_at
  have := fitsAt_le npos fits
  step as ⟨e, he⟩
  step with at_rate_spec e num den pos (he ▸ fits) as ⟨a, ha⟩
  step with at_rate_spec start num den pos (fitsAt_mono (by omega) fits) as ⟨b, hb⟩
  step as ⟨r, hr⟩
  rw [hr, ha, hb, he]; rfl

/-! ## A schedule -/

theorem bandsAt_append (num den start : ℕ) (xs : List Band) (b : Band) :
    Canada.bandsAt num den start (xs ++ [b]) =
      Canada.bandsAt num den start xs ++ [⟨Canada.widthAt num den (start + (xs.map (·.width)).sum) b.width, b.rate⟩] := by
  induction xs generalizing start with
  | nil => simp [Canada.bandsAt]
  | cons x rest ih => simp [Canada.bandsAt, ih, Nat.add_assoc]

/-- The widths of a Rust schedule's bands, added up. -/
def widths (s : taxes.schedule.Schedule) : ℕ := (s.bands.val.map (·.width.val)).sum

theorem schedule_at_loop_spec (s : taxes.schedule.Schedule) (num den : U128) (npos : 0 < num.val)
    (pos : 0 < den.val) (fits : fitsAt num.val (widths s)) :
    taxes.currency.schedule_at_loop s num den (alloc.vec.Vec.new taxes.schedule.Band) 0#u128 0#usize ⦃ res =>
      res.2.val.map band = Canada.bandsAt num.val den.val 0 (s.bands.val.map band) ∧ res.1 = s.top ∧
        res.2.val.map (·.rate) = s.bands.val.map (·.rate) ⦄ := by
  have total_le : ∀ i, ((s.bands.val.take i).map (·.width.val)).sum ≤ widths s := by
    intro i
    have := List.sum_take_add_sum_drop (s.bands.val.map (·.width.val)) i
    rw [← List.map_take] at this
    unfold widths
    omega
  unfold taxes.currency.schedule_at_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => s.bands.length - i.val)
    (inv := fun (out, start, i) => i.val ≤ s.bands.length ∧
      out.val.map band = Canada.bandsAt num.val den.val 0 ((s.bands.val.take i.val).map band) ∧
      out.val.map (·.rate) = (s.bands.val.take i.val).map (·.rate) ∧
      start.val = ((s.bands.val.take i.val).map (·.width.val)).sum)
  · rintro ⟨out, start, i⟩ ⟨le, out_eq, rates_eq, start_eq⟩
    simp only
    unfold taxes.currency.schedule_at_loop.body
    dsimp only
    split
    · have lt : i.val < s.bands.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨b, b_eq⟩
      have lt' : i.val < s.bands.val.length := by simpa only [alloc.vec.Vec.length] using lt
      have through : ((s.bands.val.take (i.val + 1)).map (·.width.val)).sum = start.val + b.width.val := by
        rw [List.take_succ_eq_append_getElem lt', List.map_append, List.sum_append, ← start_eq, b_eq]
        simp
      have fit : fitsAt num.val (start.val + b.width.val) :=
        fitsAt_mono (through ▸ total_le (i.val + 1)) fits
      step with width_at_spec start b.width num den npos pos fit as ⟨w, hw⟩
      have room : out.val.length < Usize.max := by
        have := s.bands.property
        have := congrArg List.length rates_eq
        simp only [List.length_map, List.length_take] at this
        omega
      step with alloc.vec.Vec.push_spec _ _ room as ⟨out1, out1_eq⟩
      have := fitsAt_le npos fit
      step as ⟨start1, start1_eq⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, ?_, ?_, ?_, by omega⟩
      · rw [out1_eq, i1_eq, List.take_succ_eq_append_getElem lt', List.map_append, List.map_append, out_eq,
          List.map_singleton, List.map_singleton, bandsAt_append, ← b_eq]
        have start_eq' : start.val = (List.take i.val (List.map ((fun x => x.width) ∘ band) s.bands.val)).sum := by
          rw [start_eq, ← List.map_take]; rfl
        simp [band, hw]
        rw [← start_eq']
      · rw [out1_eq, i1_eq, List.take_succ_eq_append_getElem lt']
        simp [rates_eq, b_eq]
        rw [List.take_succ_eq_append_getElem (by simpa using lt')]
        simp
      · rw [start1_eq, i1_eq, through]
    · have all : s.bands.val.length ≤ i.val := by simp only [alloc.vec.Vec.length] at *; scalar_tac
      rw [List.take_of_length_le all] at out_eq rates_eq
      simp only [WP.spec_ok]
      exact ⟨out_eq, by trivial, rates_eq⟩
  · simp [Canada.bandsAt]

theorem schedule_at_spec (s : taxes.schedule.Schedule) (num den : U128) (npos : 0 < num.val) (pos : 0 < den.val)
    (fits : fitsAt num.val (widths s)) :
    taxes.currency.schedule_at s num den ⦃ out =>
      schedule out = Canada.scheduleAt num.val den.val (schedule s) ∧ out.top = s.top ∧
        out.bands.val.map (·.rate) = s.bands.val.map (·.rate) ⦄ := by
  unfold taxes.currency.schedule_at
  step with schedule_at_loop_spec s num den npos pos fits as ⟨top, out, out_eq, top_eq, rates_eq⟩
  refine ⟨?_, top_eq, rates_eq⟩
  simp [schedule, Canada.scheduleAt, out_eq, top_eq]

/-- Every rate of a Rust schedule converted is as it was. -/
theorem scheduleOk_of_rates {s out : taxes.schedule.Schedule} (top : out.top = s.top)
    (rates : out.bands.val.map (·.rate) = s.bands.val.map (·.rate)) (ok : scheduleOk s) : scheduleOk out := by
  refine ⟨fun b mem => ?_, top ▸ ok.2⟩
  have : b.rate ∈ s.bands.val.map (·.rate) := rates ▸ List.mem_map_of_mem mem
  obtain ⟨c, mem', eq⟩ := List.mem_map.mp this
  exact eq ▸ ok.1 c mem'

/-! ## A part, the contributions and the figures -/

/-- What a part's conversion multiplies fits. -/
def PartFits (num : ℕ) (p : taxes.canada.Part) : Prop :=
  fitsAt num (widths p.schedule) ∧ fitsAt num p.basic.val ∧ fitsAt num p.basic_cut.val ∧
    fitsAt num (p.basic_from.val + p.basic_width.val) ∧ fitsAt num p.age.amount.val ∧
    fitsAt num p.age.start.val ∧ fitsAt num p.pension.val ∧ fitsAt num p.employment.val ∧
    fitsAt num p.reduction.amount.val ∧ fitsAt num p.reduction.start.val ∧ fitsAt num p.gift_first.val

/-- **What `canada_at` multiplies fits**: each amount of Canada's figures, the
widths of each schedule added up, and each width with where it starts, times
the quote's numerator, within 128 bits. -/
def AtFits (num : ℕ) (r : taxes.canada.Rates) : Prop :=
  fitsAt num r.rrsp_limit.val ∧ PartFits num r.federal ∧ PartFits num r.province ∧
    fitsAt num (r.payroll.exemption.val + r.payroll.contributory.val + r.payroll.additional.val) ∧
    fitsAt num r.payroll.insurable.val ∧ fitsAt num r.oas_threshold.val ∧
    fitsAt num r.minimum_exemption.val ∧ fitsAt num r.instalment_threshold.val

theorem fitsAt_max {num a b : ℕ} (ha : fitsAt num a) (hb : fitsAt num b) : fitsAt num (max a b) := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem tapered_at_spec (t : taxes.canada.Tapered) (num den : U128) (pos : 0 < den.val)
    (fa : fitsAt num.val t.amount.val) (fs : fitsAt num.val t.start.val) :
    taxes.currency.tapered_at t num den ⦃ out =>
      tapered out = (tapered t).at num.val den.val ∧ out.rate = t.rate ⦄ := by
  unfold taxes.currency.tapered_at
  step with at_rate_spec t.amount num den pos fa as ⟨a, ha⟩
  step with at_rate_spec t.start num den pos fs as ⟨b, hb⟩
  simp [tapered, Canada.Tapered.at, ha, hb]

theorem part_at_spec (p : taxes.canada.Part) (num den : U128) (npos : 0 < num.val) (pos : 0 < den.val)
    (fits : PartFits num.val p) :
    taxes.currency.part_at p num den ⦃ out => part out = (part p).at num.val den.val ∧ (partOk p → partOk out) ⦄ := by
  obtain ⟨fw, fb, fc, ff, faa, fas, fp, fe, fra, frs, fg⟩ := fits
  unfold taxes.currency.part_at
  step with schedule_at_spec p.schedule num den npos pos fw as ⟨s, hs, htop, hrates⟩
  step with at_rate_spec p.basic num den pos fb as ⟨b, hb⟩
  step as ⟨c0, hc0⟩
  have fc' : fitsAt num.val (c0.val + p.basic_cut.val) :=
    fitsAt_mono (by rw [hc0]; omega) (fitsAt_max fb fc)
  step with width_at_spec c0 p.basic_cut num den npos pos fc' as ⟨c, hc⟩
  step with at_rate_spec p.basic_from num den pos (fitsAt_mono (by omega) ff) as ⟨f, hf⟩
  step with width_at_spec p.basic_from p.basic_width num den npos pos ff as ⟨w, hw⟩
  step with tapered_at_spec p.age num den pos faa fas as ⟨a, ha, har⟩
  step with at_rate_spec p.pension num den pos fp as ⟨pn, hpn⟩
  step with at_rate_spec p.employment num den pos fe as ⟨e, he⟩
  step with tapered_at_spec p.reduction num den pos fra frs as ⟨rd, hrd, hrdr⟩
  step with at_rate_spec p.gift_first num den pos fg as ⟨g, hg⟩
  refine ⟨?_, fun ok => ?_⟩
  · simp only [part, Canada.Part.at, hs, hb, hc, hc0, hf, hw, ha, hpn, he, hrd, hg]
  · obtain ⟨sok, age, red, oc, ec, gift⟩ := ok
    exact ⟨scheduleOk_of_rates htop hrates sok, har ▸ age, hrdr ▸ red, oc, ec, gift⟩

theorem payroll_at_spec (p : taxes.canada.Payroll) (num den : U128) (npos : 0 < num.val) (pos : 0 < den.val)
    (fs : fitsAt num.val (p.exemption.val + p.contributory.val + p.additional.val))
    (fi : fitsAt num.val p.insurable.val) :
    taxes.currency.payroll_at p num den ⦃ out =>
      payroll out = (payroll p).at num.val den.val ∧ out.base = p.base ∧ out.first = p.first ∧
        out.second = p.second ∧ out.ei = p.ei ⦄ := by
  unfold taxes.currency.payroll_at
  have := fitsAt_le npos fs
  step with at_rate_spec p.exemption num den pos (fitsAt_mono (by omega) fs) as ⟨e, he⟩
  step with width_at_spec p.exemption p.contributory num den npos pos (fitsAt_mono (by omega) fs) as ⟨c, hc⟩
  step as ⟨ec, hec⟩
  step with width_at_spec ec p.additional num den npos pos (by rw [hec]; exact fs) as ⟨a, ha⟩
  step with at_rate_spec p.insurable num den pos fi as ⟨n, hn⟩
  simp only [payroll, Canada.Payroll.at, he, hc, ha, hec, hn]

/-- **Canada's figures at a quote, as the specification converts them**, and
every rate and fraction as it was. -/
theorem canada_at_spec (r : taxes.canada.Rates) (num den : U128) (npos : 0 < num.val) (pos : 0 < den.val)
    (fits : AtFits num.val r) :
    taxes.currency.canada_at r num den ⦃ out =>
      canadaRates out = (canadaRates r).at num.val den.val ∧ (canadaRatesOk r → canadaRatesOk out) ⦄ := by
  obtain ⟨fr, ff, fp, fs, fi, fo, fm, ft⟩ := fits
  unfold taxes.currency.canada_at
  step with at_rate_spec r.rrsp_limit num den pos fr as ⟨a, ha⟩
  step with part_at_spec r.federal num den npos pos ff as ⟨f, hf, fok⟩
  step with part_at_spec r.province num den npos pos fp as ⟨v, hv, vok⟩
  step with payroll_at_spec r.payroll num den npos pos fs fi as ⟨y, hy, hb, h1, h2, he⟩
  step with at_rate_spec r.oas_threshold num den pos fo as ⟨o, ho⟩
  step with at_rate_spec r.minimum_exemption num den pos fm as ⟨m, hm⟩
  step with at_rate_spec r.instalment_threshold num den pos ft as ⟨t, ht⟩
  refine ⟨?_, fun ok => ?_⟩
  · simp only [canadaRates, Canada.Rates.at, ha, hf, hv, hy, ho, hm, ht]
  · obtain ⟨okf, okv, b, f1, f2, e⟩ := ok
    exact ⟨fok okf, vok okv, hb ▸ b, h1 ▸ f1, h2 ▸ f2, he ▸ e⟩

end Merrillfront.Law.RustTaxes
