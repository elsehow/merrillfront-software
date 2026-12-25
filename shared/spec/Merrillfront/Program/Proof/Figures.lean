module

public import Merrillfront.Program.Figures
public import Merrillfront.Program.Proof.Note
public import Merrillfront.Law.Engine.Returned.Currency

/-! # A year's figures are the page's

Whatever `figures.rs` returns for a year is `indexed`, at the prices the household has seen. -/

@[expose] public section

namespace Domain.Tax.Proof
open Aeneas.Std Merrillfront.Law Merrillfront.Law.RustTaxes.Returned household

variable {f : Facts} {g : household.Facts} {r : household.Household} {h : Household}

/-- A price the Rust reads is that of the page's market at the end of the year. -/
theorem price_is {year : U32} {x : Usize} {n : U128} (is : Is f r h) (told : Told g f) (run : law.price r g year x = .ok n) :
    f.first ≤ year.val ∧ (Facts.prices h year.val).sell (asset x.val) = price n := by
  revert run; unfold law.price; back'; rintro ⟨i, hi, _, rfl, y, hy, run⟩
  rw [size] at hy
  have now := (is.years i.val).prices
  rw [hy, Option.getD_some, told.first, show g.first.val + i.val = year.val by omega] at now
  refine ⟨by rw [told.first]; omega, ?_⟩
  unfold Facts.prices
  revert now run; generalize (h.history.filter (·.month / 12 = year.val)).getLast? = last
  cases y.prices <;> back <;> intro run now <;> cases now
  · exact is.sell _ _ run
  · exact ‹Prices _ _› _ _ run

namespace Figures
open Merrillfront (Band Schedule Rate)
open Merrillfront.Law.Canada (atRate widthAt bandsAt scheduleAt)
open Currency (nearest_ canada_at)

variable {l bc : figures.Level} {a b n : U128}

/-! ## One amount -/

/-- What a level's prices are to those its amounts were set at. -/
def grown (l : figures.Level) : ℚ := l.prices.val / 1000000

/-- What a row of a table says for a year, in cents. -/
def said (year : ℕ) (a b : U128) : ℕ := 100 * if year ≤ 2026 then a.val else b.val

theorem indexed_ {m : ℕ} (run : figures.indexed l a b = .ok n) (same : said l.year.val a b = m) : n.val = atRate (grown l) m := by
  revert run; unfold figures.indexed figures.ENACTED; back
  rintro ⟨d, hd, i, hi, run⟩
  have : d.val = if l.year.val ≤ 2026 then a.val else b.val := by grind
  rw [nearest_ run, hi, atRate, grown, ← same, said, ← this]; congr 1; push_cast; norm_num; ring

/-- What lies between two amounts. -/
theorem width_ {a' b' low high w : U128} {start width : ℕ} (hl : figures.indexed l a b = .ok low) (hh : figures.indexed l a' b' = .ok high) (between : high.val = w.val + low.val)
    (starts : said l.year.val a b = start) (ends : said l.year.val a' b' = start + width) : w.val = widthAt (grown l) start width := by
  have := indexed_ hl starts; have := indexed_ hh ends; rw [widthAt]; omega

theorem fixed_ (run : figures.fixed a = .ok n) : n.val = a.val * 100 := by
  revert run; unfold figures.fixed; back; exact id

theorem rate_ {R : Rate} (run : figures.rate a = .ok n) (same : R.millionths = a.val * 100) : RustTaxes.rate n = R := by
  revert run; unfold figures.rate; back; intro run
  obtain ⟨m, le⟩ := R; obtain rfl : m = n.val := same.trans run.symm
  simp [RustTaxes.rate, le]

theorem nothing (x : ℚ) : atRate x 0 = 0 := by simp [atRate, Merrillfront.rounded, Merrillfront.nearest]

/-! ## A schedule -/

/-- The bands from `start` up are the table's, each of whose rows says where a band ends and its rate. -/
def Fits (year : ℕ) : ℕ → List (U128 × U128 × U128) → List Band → Prop
  | _, [], [] => True
  | start, (a, b, r) :: rows, band :: bands => start + band.width = said year a b ∧ band.rate.millionths = r.val * 100 ∧ Fits year (said year a b) rows bands
  | _, _, _ => False

theorem schedule_ {t : Slice (U128 × U128 × U128)} {s : taxes.schedule.Schedule} {S : Schedule} (run : figures.schedule l t a = .ok s)
    (fits : Fits l.year.val 0 t.val S.bands) (top : S.top.millionths = a.val * 100) : RustTaxes.schedule s = scheduleAt (grown l) S := by
  revert run; unfold figures.schedule; back; rintro ⟨out, run, u, hu, rfl⟩
  have := list_loop t.val (·.2.2.val) (fun x rows y => ∀ start bands, x.2.1.val = atRate (grown l) start → Fits l.year.val start rows bands →
      y.val.map RustTaxes.band = x.1.val.map RustTaxes.band ++ bandsAt (grown l) start bands) (by
    rintro ⟨out, low, i⟩ o; unfold figures.schedule_loop.body; back'
    rintro (⟨-, a, b, r, row, high, hh, w, hw, u, hu, out', ho, k, hk, rfl⟩ | ⟨lt, rfl⟩)
    · refine ⟨a, b, r, row, hk, fun rows y ih start bands at_ fits => ?_⟩
      cases bands with
      | nil => exact fits.elim
      | cons band bands =>
        obtain ⟨ends, rate, fits⟩ := fits
        have hh := indexed_ hh rfl
        have hw : w.val = widthAt (grown l) start band.width := by rw [widthAt, ends, ← hh, ← at_]; omega
        rw [ih _ _ hh fits, ho]; simp [bandsAt, RustTaxes.band, hw, ends, rate_ hu rate]
    · refine ⟨by simpa using lt, fun start bands _ fits => ?_⟩
      cases bands with
      | nil => simp [bandsAt]
      | cons => exact fits.elim) run 0 S.bands (nothing _).symm (by simpa using fits)
  simp [RustTaxes.schedule, scheduleAt, rate_ hu top, this]

/-! ## The tables are the statutes' -/

/-- The tables say what is enacted, in either year. -/
macro "tables" : tactic => `(tactic| (unfold enacted; split <;> rename_i early <;> simp [early, Fits, said, Array.to_slice, Array.make, nothing, widthAt, RustTaxes.fraction,
  US.rates2026, US.rates2027, US.joint2026, US.joint2027, US.separate2026, US.separate2027, US.single2026, US.single2027, US.capitalGainRates, US.minimumRates, US.pct,
  Canada.rates2026, Canada.rates2027, Canada.federal2026, Canada.federal2027, Canada.bc2026, Canada.bc2027, Canada.federal2026Schedule, Canada.federal2027Schedule,
  Canada.bc2026Schedule, Canada.bc2027Schedule, Canada.federal29From, Canada.federal33From, Canada.payroll2026, Canada.payroll2027, Canada.Payroll.inForce, Canada.pct,
  Canada.Part.at, Canada.Tapered.at, Canada.Payroll.at]))

theorem american_ {o : taxes.us.Figures} (run : figures.american l = .ok o) :
    RustTaxes.figures o = (american (grown l) (enacted l.year.val).1).inForce ⟨l.year.val⟩ := by
  revert run; unfold figures.american figures.exemption; back'
  rintro ⟨_, rfl, s1, h1, _, rfl, s2, h2, _, rfl, s3, h3, _, rfl, s4, h4, _, rfl, s5, h5, _, rfl, s6, h6, i1, a1, i2, a2, i3, a3, i4, a4, i5, a5,
    i6, a6, i7, a7, _, rfl, i8, a8, i9, a9, _, rfl, i10, a10, _, rfl, i11, a11, _, rfl, s7, h7, _, rfl, s8, h8, _, rfl, s9, h9, i12, a12, i13, a13, i14, a14,
    i15, a15, i16, a16, i17, a17, rfl⟩
  have senior : (enacted l.year.val).1.senior = 600000 := by tables
  have : US.Rates.inForce ⟨l.year.val⟩ (american (grown l) (enacted l.year.val).1) = { american (grown l) (enacted l.year.val).1 with senior := i5.val } := by
    unfold US.Rates.inForce US.seniorThrough; split <;> simp [american, senior] <;> grind [fixed_]
  rw [this]
  refine (US.Rates.mk.injEq ..).mpr ⟨funext fun f => ?_, funext fun f => ?_, funext fun f => ?_, funext fun f => ?_, rfl, funext fun f => ?_, rate_ (R := (enacted l.year.val).1.phaseOut) a11 (by tables), funext fun f => ?_,
    (US.Limits.mk.injEq ..).mpr ⟨indexed_ a12 ?_, indexed_ a13 ?_, indexed_ a14 ?_, indexed_ a15 ?_, indexed_ a16 ?_, indexed_ a17 ?_⟩⟩
  · cases f <;> [refine schedule_ h1 ?_ ?_; refine schedule_ h2 ?_ ?_; refine schedule_ h3 ?_ ?_] <;> tables
  · cases f <;> [refine schedule_ h4 ?_ ?_; refine schedule_ h5 ?_ ?_; refine schedule_ h6 ?_ ?_] <;> tables
  · cases f <;> [refine indexed_ a1 ?_; refine indexed_ a2 ?_; refine indexed_ a2 ?_] <;> tables
  · cases f <;> [refine indexed_ a3 ?_; refine indexed_ a3 ?_; refine indexed_ a4 ?_] <;> tables
  · cases f <;> refine (US.Exemption.mk.injEq ..).mpr ⟨?_, ?_⟩ <;>
      [refine indexed_ a6 ?_; refine indexed_ a7 ?_; refine indexed_ a8 ?_; refine indexed_ a9 ?_; refine indexed_ a10 ?_; refine indexed_ a9 ?_] <;> tables
  · cases f <;> [refine schedule_ h7 ?_ ?_; refine schedule_ h8 ?_ ?_; refine schedule_ h9 ?_ ?_] <;> tables
  all_goals tables

theorem canadian_ {o : taxes.canada.Rates} (same : bc.year = l.year) (run : figures.canadian l bc = .ok o) :
    RustTaxes.canadaRates o = canadian (grown l) (grown bc) (enacted l.year.val).2 := by
  revert run; unfold figures.canadian figures.tapered; back'
  rintro ⟨a1, h1, a2, h2, a3, h3, a4, h4, a5, h5, _, rfl, s1, hs1, a6, h6, a7, h7, a8, h8, a9, h9, a10, h10, _, ⟨a11, h11, rfl⟩, a12, h12, a13, h13, _, ⟨a14, h14, rfl⟩,
    a15, h15, a16, h16, _, rfl, s2, hs2, b1, k1, b2, k2, b3, k3, _, ⟨b4, k4, rfl⟩, b5, k5, b6, k6, b7, k7, _, ⟨b8, k8, rfl⟩, b9, k9,
    c1, q1, c2, q2, c3, q3, c4, q4, c5, q5, c6, q6, c7, q7, c8, q8, c9, q9, c10, q10, c11, q11, rfl⟩
  have ceiling := indexed_ (m := (enacted l.year.val).2.payroll.exemption + (enacted l.year.val).2.payroll.contributory) h4 (by tables)
  have exempt : c1.val = (enacted l.year.val).2.payroll.exemption := (fixed_ q1).trans (by tables)
  have base : RustTaxes.rate c6 = (enacted l.year.val).2.payroll.base := by rcases q6 with ⟨_, q⟩ | ⟨_, q⟩ <;> refine rate_ q ?_ <;> tables <;> omega
  have ei : RustTaxes.rate c9 = (enacted l.year.val).2.payroll.ei := by rcases q9 with ⟨_, q⟩ | ⟨_, q⟩ <;> refine rate_ q ?_ <;> tables <;> omega
  refine (Canada.Rates.mk.injEq ..).mpr ⟨indexed_ h5 ?_,
    (Canada.Part.mk.injEq ..).mpr ⟨schedule_ hs1 ?_ ?_, indexed_ h3 ?_, width_ h6 h3 h7 ?_ ?_, indexed_ h1 ?_, width_ h1 h2 h8 ?_ ?_,
      (Canada.Tapered.mk.injEq ..).mpr ⟨indexed_ h9 ?_, indexed_ h10 ?_, rate_ h11 ?_⟩, (fixed_ h12).trans ?_, indexed_ h13 ?_,
      (Canada.Tapered.mk.injEq ..).mpr ⟨?_, ?_, rate_ h14 ?_⟩, ?_, ?_, rate_ h15 ?_, (fixed_ h16).trans ?_⟩,
    (Canada.Part.mk.injEq ..).mpr ⟨schedule_ hs2 ?_ ?_, indexed_ k1 ?_, ?_, ?_, ?_,
      (Canada.Tapered.mk.injEq ..).mpr ⟨indexed_ k2 ?_, indexed_ k3 ?_, rate_ k4 ?_⟩, (fixed_ k5).trans ?_, ?_,
      (Canada.Tapered.mk.injEq ..).mpr ⟨indexed_ k6 ?_, indexed_ k7 ?_, rate_ k8 ?_⟩, ?_, ?_, rate_ k9 ?_, (fixed_ h16).trans ?_⟩,
    (Canada.Payroll.mk.injEq ..).mpr ⟨exempt, Nat.eq_sub_of_add_eq (by rw [← ceiling, ← exempt, q2]), width_ h4 q3 q4 ?_ ?_, indexed_ q5 ?_, base, rate_ q7 ?_, rate_ q8 ?_, ei⟩,
    indexed_ q10 ?_, indexed_ h1 ?_, (fixed_ q11).trans ?_⟩
  all_goals try rw [same]
  all_goals tables

/-! ## The year's prices -/

section Prices
variable (is : Is f r h) (told : Told g f)
include is told

/-- What living costs in a country, in its own currency. -/
def cost (h : Household) (c : household.Country) (year : ℕ) : ℚ :=
  let price := fun x => (Facts.prices h year).sell (asset x)
  match c with
  | .Us => price 2
  | .Canada => price 3 / price 1

/-- What a level says costs have grown, they have. -/
theorem level_ {c : household.Country} {set year : U32} (run : figures.level r g c set year = .ok l) :
    l.year = year ∧ grown l = growth (cost h c) set.val year.val := by
  have at_ {year : U32} {x : Usize} {n : U128} (run : law.price r g year x = .ok n) : (Facts.prices h year.val).sell (asset x.val) = price n := (price_is is told run).2
  have whole : (10 : ℚ) ^ 12 ≠ 0 := by norm_num
  revert run; unfold figures.level growth; back'
  rintro (⟨le, rfl⟩ | ⟨lt, now, before, ends, i, hi, p, run, rfl⟩)
  · exact ⟨rfl, by simp [grown, le]⟩
  · refine ⟨rfl, ?_⟩
    rw [ite_eq_right lt, grown, nearest_ run, hi]; congr 3
    revert ends; unfold cost; cases c <;> back'
    · rintro ⟨a, ha, b, hb, rfl, rfl⟩
      have ha := at_ ha; have hb := at_ hb; rw [figures.US_PRICES] at ha hb
      change _ = (Facts.prices h year.val).sell (asset 2) / (Facts.prices h set.val).sell (asset 2) * 1000000
      erw [ha, hb]; rw [price, price, div_div_div_cancel_right₀ whole]; push_cast; ring
    · rintro ⟨a, ha, b, hb, _, e₁, c, hc, d, hd, _, e₂, rfl, rfl⟩
      have ha := at_ ha; have hb := at_ hb; have hc := at_ hc; have hd := at_ hd; rw [figures.CANADIAN_PRICES] at ha hc; rw [LOONIE] at hb hd
      change _ = (Facts.prices h year.val).sell (asset 3) / (Facts.prices h year.val).sell (asset 1) / ((Facts.prices h set.val).sell (asset 3) / (Facts.prices h set.val).sell (asset 1)) * 1000000
      erw [ha, hb, hc, hd]; rw [price, price, price, price, div_div_div_cancel_right₀ whole, div_div_div_cancel_right₀ whole, div_div_div_eq, e₁, e₂]; push_cast; ring

/-- **Whatever Rust returns for a year's figures are the page's.** -/
theorem figures_is {year : U32} {o : taxes.us.Figures × taxes.canada.Rates} (run : figures.figures r g year = .ok o) :
    indexed (asset 1) (asset 2) (asset 3) year.val (Facts.prices h) = ⟨RustTaxes.figures o.1, RustTaxes.canadaRates o.2⟩ := by
  revert run; unfold figures.figures; back'
  rintro ⟨_, -, _, -, federal, hf, bc, hb, rates, hr, us, hu, a, ha, p, hp, c, hc, rfl⟩
  obtain ⟨y₁, g₁⟩ := level_ is told hf; obtain ⟨y₂, g₂⟩ := level_ is told hb; obtain ⟨y₃, g₃⟩ := level_ is told hu
  have us := american_ ha; have canada := canadian_ (y₂.trans y₁.symm) hr
  rw [canada_at hc, us, canada, g₁, g₂, g₃, y₁, y₃]
  have loonie : (Facts.prices h year.val).sell (asset 1) = p.val / SCALE.val := by
    have := (price_is is told hp).2; rw [LOONIE] at this; rw [SCALE]; exact this.trans (by rw [price]; norm_num)
  rw [← loonie, figures.ENACTED, figures.FROZEN]; rfl
end Prices

/-- A year's figures follow from the prices up to that year, if the first is no later than the last enacted. -/
theorem near {x y z : Asset} {first year : ℕ} {P Q : ℕ → Market} (begun : first ≤ year) (early : first ≤ 2027) (same : ∀ y, first ≤ y → y ≤ year → P y = Q y) :
    indexed x y z year P = indexed x y z year Q := by
  have (set : ℕ) (late : 2027 ≤ set) (past : ¬year ≤ set) : P set = Q set := same set (by omega) (by omega)
  have a := this 2027 le_rfl; have b := this 2030 (by omega)
  simp only [indexed, growth, same year begun le_rfl]
  by_cases h : year ≤ 2027 <;> by_cases h' : year ≤ 2030 <;> simp [*]

end Figures
end Domain.Tax.Proof
