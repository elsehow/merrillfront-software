module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# US foreign tax credit loss accounts

IRC §904(f), (g) and Treas. Reg. §1.904(g)-3(d)–(h), for a qualified year
that takes the foreign tax credit and uses the ordinary 50% recapture limits.
The inputs are taxable amounts after carryovers and the required §904(b)
adjustments. There are three foreign categories: passive, general and one
separate treaty-resourced category. There is at most one current foreign loss
category. Amounts are exact rationals, before any return rounding.

1. A separate limitation loss (SLL) first offsets the other foreign categories
   in proportion to their income (Treas. Reg. §1.904(f)-7, §1.904(g)-3(d)(1)).
   Opposite SLL accounts for the same pair are netted. The remaining loss
   offsets US income and creates an overall foreign loss (OFL) account to that
   extent (§1.904(f)-1(d), §1.904(g)-3(d)(2)).
2. A US loss next offsets remaining foreign income pro rata, adding to overall
   domestic loss (ODL) accounts by the categories reduced (§1.904(g)-1(d),
   §1.904(g)-3(e)).
3. OFL recapture recharacterizes foreign income as US income, in proportion to
   each account's potential recapture: its balance capped by income in its own
   category. The combined amount is capped at half of all remaining foreign
   income (§1.904(f)-2(c)(1), §1.904(g)-3(f)).
4. SLL recapture uses the foreign income remaining after OFL recapture, in
   proportion to the balances owed by each loss category. Foreign taxes retain
   their original category (§1.904(f)-8(a), (b), §1.904(g)-3(g)).
5. ODL recapture recharacterizes US income as foreign income in proportion to
   the ODL balances. Its 50% limit uses the US income left after loss allocation,
   before the OFL recharacterization (§1.904(g)-2, §1.904(g)-3(h)).

The model does not determine the sources, the status of a credit or a treaty
claim, a §904(b) adjustment, carryovers, the ultimate FTC limit, or the tax
assigned to each category. Unabsorbed losses are shown without determining
their treatment. The model excludes the accelerated OFL election and the
§904(g)(5) election for qualifying pre-2018 unused domestic losses. Other
categories, multiple current foreign loss categories, and the special
disposition, transition and consolidation rules are also outside its scope.
-/

@[expose] public section

namespace Merrillfront.Law.US.LossAccounts

inductive Basket where
  | passive | general | resourced
  deriving DecidableEq, Repr

/-- Foreign amounts by separate limitation. -/
structure Amounts where
  passive : ℚ := 0
  general : ℚ := 0
  resourced : ℚ := 0
  deriving DecidableEq, Repr

namespace Amounts

def total (a : Amounts) : ℚ := a.passive + a.general + a.resourced

def Nonnegative (a : Amounts) : Prop := 0 ≤ a.passive ∧ 0 ≤ a.general ∧ 0 ≤ a.resourced

def get (a : Amounts) : Basket → ℚ
  | .passive => a.passive
  | .general => a.general
  | .resourced => a.resourced

def single (basket : Basket) (amount : ℚ) : Amounts :=
  match basket with
  | .passive => { passive := amount }
  | .general => { general := amount }
  | .resourced => { resourced := amount }

def zip (f : ℚ → ℚ → ℚ) (a b : Amounts) : Amounts :=
  ⟨f a.passive b.passive, f a.general b.general, f a.resourced b.resourced⟩

def add := zip (· + ·)

def sub := zip (· - ·)

def scale (factor : ℚ) (a : Amounts) : Amounts :=
  ⟨factor * a.passive, factor * a.general, factor * a.resourced⟩

/-- Take up to `limit` from available amounts in the proportions of the
available amounts. A zero denominator yields zero in every category. -/
def take (limit : ℚ) (available : Amounts) : Amounts :=
  available.scale (min limit available.total / available.total)

theorem take_get (limit : ℚ) (available : Amounts) (basket : Basket) :
    (available.take limit).get basket =
      (min limit available.total / available.total) * available.get basket := by
  cases basket <;> rfl

@[simp] theorem single_total (basket : Basket) (amount : ℚ) :
    (single basket amount).total = amount := by
  cases basket <;> simp [single, total]

@[simp] theorem add_total (a b : Amounts) : (a.add b).total = a.total + b.total := by
  simp [add, zip, total]
  ring

@[simp] theorem sub_total (a b : Amounts) : (a.sub b).total = a.total - b.total := by
  simp [sub, zip, total]
  ring

@[simp] theorem scale_total (factor : ℚ) (a : Amounts) :
    (a.scale factor).total = factor * a.total := by
  simp [scale, total]
  ring

/-- Pro rata allocation uses exactly the lesser of the limit and the pool. -/
theorem take_total (limit : ℚ) (available : Amounts) (limit_nonnegative : 0 ≤ limit) :
    (take limit available).total = min limit available.total := by
  rw [take, scale_total]
  by_cases zero : available.total = 0
  · simp [zero, min_eq_right limit_nonnegative]
  · exact div_mul_cancel₀ _ zero

/-- Every part stays within the amount available for that category. -/
theorem take_bounds (limit : ℚ) (available : Amounts) (limit_nonnegative : 0 ≤ limit)
    (nonnegative : available.Nonnegative) (basket : Basket) :
    0 ≤ (take limit available).get basket ∧ (take limit available).get basket ≤ available.get basket := by
  rcases nonnegative with ⟨passive, general, resourced⟩
  have total_nonnegative : 0 ≤ available.total := by unfold total; linarith
  have factor_nonnegative : 0 ≤ min limit available.total / available.total :=
    div_nonneg (le_min limit_nonnegative total_nonnegative) total_nonnegative
  have factor_le_one : min limit available.total / available.total ≤ 1 := by
    rcases total_nonnegative.eq_or_lt with zero | positive
    · simp [← zero]
    · exact (div_le_one positive).2 (min_le_right _ _)
  have weight_nonnegative : 0 ≤ available.get basket := by cases basket <;> assumption
  rw [take_get]
  exact ⟨mul_nonneg factor_nonnegative weight_nonnegative,
    mul_le_of_le_one_left weight_nonnegative factor_le_one⟩

theorem total_nonnegative (a : Amounts) (nonnegative : a.Nonnegative) : 0 ≤ a.total := by
  rcases nonnegative with ⟨passive, general, resourced⟩
  unfold total
  linarith

theorem sub_take_nonnegative (available : Amounts) (limit : ℚ)
    (limit_nonnegative : 0 ≤ limit) (available_nonnegative : available.Nonnegative) :
    (available.sub (available.take limit)).Nonnegative := by
  exact ⟨sub_nonneg.mpr (take_bounds limit available limit_nonnegative available_nonnegative .passive).2,
    sub_nonneg.mpr (take_bounds limit available limit_nonnegative available_nonnegative .general).2,
    sub_nonneg.mpr (take_bounds limit available limit_nonnegative available_nonnegative .resourced).2⟩

end Amounts

/-- Gross transfers, one row per loss category and one column per destination. -/
structure Transfers where
  passive : Amounts := {}
  general : Amounts := {}
  resourced : Amounts := {}
  deriving DecidableEq, Repr

namespace Transfers

def single (source : Basket) (a : Amounts) : Transfers :=
  match source with
  | .passive => { passive := a }
  | .general => { general := a }
  | .resourced => { resourced := a }

def going (t : Transfers) : Amounts := ⟨t.passive.total, t.general.total, t.resourced.total⟩

def arriving (t : Transfers) : Amounts := t.passive.add (t.general.add t.resourced)

/-- SLL recapture moves equal amounts out of original and into destination
categories. Incoming amounts do not become a new source for recapture. -/
def recharacterize (t : Transfers) (income : Amounts) : Amounts :=
  (income.sub t.going).add t.arriving

@[simp] theorem arriving_total (t : Transfers) : t.arriving.total = t.going.total := by
  rw [arriving, Amounts.add_total, Amounts.add_total, ← add_assoc]
  rfl

@[simp] theorem single_going_total (source : Basket) (a : Amounts) :
    (single source a).going.total = a.total := by
  cases source <;> simp [single, going, Amounts.total]

@[simp] theorem recharacterize_total (t : Transfers) (income : Amounts) :
    (t.recharacterize income).total = income.total := by
  simp [recharacterize]

end Transfers

/-- Net SLL accounts by category pair. A positive entry is an account of the
first category with respect to the second. A negative entry reverses that
relationship. The signed representation performs the offsetting-account
netting in §1.904(g)-3(d)(1) and §1.904(f)-7(e)(2). -/
structure Separate where
  passiveGeneral : ℚ := 0
  passiveResourced : ℚ := 0
  generalResourced : ℚ := 0
  deriving DecidableEq, Repr

namespace Separate

/-- The nonnegative balances owed by one category, excluding the category itself. -/
def balances (s : Separate) : Basket → Amounts
  | .passive => { general := max 0 s.passiveGeneral, resourced := max 0 s.passiveResourced }
  | .general => { passive := max 0 (-s.passiveGeneral), resourced := max 0 s.generalResourced }
  | .resourced => { passive := max 0 (-s.passiveResourced), general := max 0 (-s.generalResourced) }

def add (s : Separate) (t : Transfers) : Separate :=
  ⟨s.passiveGeneral + t.passive.general - t.general.passive,
   s.passiveResourced + t.passive.resourced - t.resourced.passive,
   s.generalResourced + t.general.resourced - t.resourced.general⟩

def subtract (s : Separate) (t : Transfers) : Separate :=
  ⟨s.passiveGeneral - t.passive.general + t.general.passive,
   s.passiveResourced - t.passive.resourced + t.resourced.passive,
   s.generalResourced - t.general.resourced + t.resourced.general⟩

/-- Source rows use the same post-OFL income snapshot. -/
def recapture (s : Separate) (income : Amounts) : Transfers :=
  ⟨(s.balances .passive).take income.passive,
   (s.balances .general).take income.general,
   (s.balances .resourced).take income.resourced⟩

end Separate

/-- Opening and closing OFL and ODL balances represent nonnegative amounts.
The signs in the separate accounts encode the direction of their balances. -/
structure Accounts where
  separate : Separate := {}
  overallForeign : Amounts := {}
  overallDomestic : Amounts := {}
  deriving DecidableEq, Repr

/-- Input after §1.904(g)-3(b) and (c). The category with a current loss, if
any, has no positive income. `us` is signed. -/
structure AdjustedIncome where
  foreign : Amounts
  us : ℚ
  lossCategory : Basket := .passive
  foreignLoss : ℚ := 0
  foreignNonnegative : foreign.Nonnegative
  lossNonnegative : 0 ≤ foreignLoss := by decide
  sameCategory : foreignLoss = 0 ∨ foreign.get lossCategory = 0 := by decide

structure Allocation where
  foreign : Amounts
  us : ℚ
  separate : Transfers
  overallForeign : Amounts
  overallDomestic : Amounts
  unusedForeign : ℚ
  unusedUS : ℚ
  deriving DecidableEq, Repr

/-- Steps 3 and 4. US-source loss uses only the foreign income left after
current foreign loss allocation. Only amounts actually used add to accounts. -/
def allocate (i : AdjustedIncome) : Allocation :=
  let againstForeign := i.foreign.take i.foreignLoss
  let afterSLL := i.foreign.sub againstForeign
  let usIncome := max 0 i.us
  let usLoss := max 0 (-i.us)
  let againstUS := min (i.foreignLoss - againstForeign.total) usIncome
  let domestic := afterSLL.take usLoss
  ⟨afterSLL.sub domestic, usIncome - againstUS,
   Transfers.single i.lossCategory againstForeign, Amounts.single i.lossCategory againstUS, domestic,
   i.foreignLoss - againstForeign.total - againstUS, usLoss - domestic.total⟩

/-- A current foreign loss makes no transfer to its own category. -/
theorem allocate_no_self_transfer (i : AdjustedIncome) :
    (allocate i).separate.passive.passive = 0 ∧ (allocate i).separate.general.general = 0 ∧
      (allocate i).separate.resourced.resourced = 0 := by
  have own : (i.foreign.take i.foreignLoss).get i.lossCategory = 0 := by
    rw [Amounts.take_get]
    rcases i.sameCategory with no_loss | no_income
    · simp [no_loss, min_eq_left (i.foreign.total_nonnegative i.foreignNonnegative)]
    · simp [no_income]
  cases category : i.lossCategory <;>
    simpa [allocate, Transfers.single, Amounts.get, category] using own

/-- Every current loss is either absorbed exactly once or left unused. -/
theorem allocate_loss_conserved (i : AdjustedIncome) :
    (i.foreignLoss = (allocate i).separate.going.total +
      (allocate i).overallForeign.total + (allocate i).unusedForeign) ∧
    (max 0 (-i.us) = (allocate i).overallDomestic.total + (allocate i).unusedUS) := by
  constructor <;> simp [allocate]

/-- The current loss amounts used are exactly the reduction in positive income. -/
theorem allocate_income_conserved (i : AdjustedIncome) :
    (allocate i).foreign.total + (allocate i).us + (allocate i).separate.going.total +
      (allocate i).overallForeign.total + (allocate i).overallDomestic.total =
      i.foreign.total + max 0 i.us := by
  simp only [allocate, Amounts.sub_total, Transfers.single_going_total, Amounts.single_total]
  ring

theorem allocate_nonnegative (i : AdjustedIncome) :
    (allocate i).foreign.Nonnegative ∧ 0 ≤ (allocate i).us := by
  have remaining := i.foreign.sub_take_nonnegative i.foreignLoss i.lossNonnegative i.foreignNonnegative
  exact ⟨Amounts.sub_take_nonnegative _ _ (le_max_left _ _) remaining,
    sub_nonneg.mpr (min_le_right _ _)⟩

structure Result where
  foreign : Amounts
  us : ℚ
  accounts : Accounts
  allocation : Allocation
  separateRecapture : Transfers
  overallForeignRecapture : Amounts
  overallDomesticRecapture : Amounts
  deriving DecidableEq, Repr

/-- Steps 3 through 7 in order, at the ordinary recapture percentages. -/
def year (opening : Accounts) (i : AdjustedIncome) : Result :=
  let a := allocate i
  let ofl := opening.overallForeign.add a.overallForeign
  let oflUsed := (Amounts.zip min ofl a.foreign).take (a.foreign.total / 2)
  let afterOFL := a.foreign.sub oflUsed
  let sll := opening.separate.add a.separate
  let sllUsed := sll.recapture afterOFL
  let afterSLL := sllUsed.recharacterize afterOFL
  let odl := opening.overallDomestic.add a.overallDomestic
  let odlUsed := odl.take (a.us / 2)
  ⟨afterSLL.add odlUsed, a.us + oflUsed.total - odlUsed.total,
   ⟨sll.subtract sllUsed, ofl.sub oflUsed, odl.sub odlUsed⟩, a, sllUsed, oflUsed, odlUsed⟩

/-- Recapture moves income among categories and the US without changing the
income left after current loss allocation. -/
theorem year_recapture_conserves_income (opening : Accounts) (i : AdjustedIncome) :
    (year opening i).foreign.total + (year opening i).us = (allocate i).foreign.total + (allocate i).us := by
  simp only [year, Amounts.add_total, Transfers.recharacterize_total, Amounts.sub_total]
  ring

/-- Every addition to or reduction of an overall loss account is paired with an
allocation or recapture. The equality holds for all three categories together. -/
theorem year_overall_accounts_conserved (opening : Accounts) (i : AdjustedIncome) :
    ((year opening i).accounts.overallForeign.total + (year opening i).overallForeignRecapture.total =
      opening.overallForeign.total + (allocate i).overallForeign.total) ∧
    ((year opening i).accounts.overallDomestic.total + (year opening i).overallDomesticRecapture.total =
      opening.overallDomestic.total + (allocate i).overallDomestic.total) := by
  simp [year]

/-- Each 50% limit uses the appropriate post-allocation base. The ODL base
excludes foreign income recharacterized at the earlier OFL step. -/
theorem year_recapture_caps (opening : Accounts) (i : AdjustedIncome) :
    (year opening i).overallForeignRecapture.total ≤ (allocate i).foreign.total / 2 ∧
    (year opening i).overallDomesticRecapture.total ≤ (allocate i).us / 2 := by
  have ⟨foreign, us⟩ := allocate_nonnegative i
  constructor
  · have half_nonnegative : 0 ≤ (allocate i).foreign.total / 2 :=
      div_nonneg ((allocate i).foreign.total_nonnegative foreign) (by norm_num)
    simp only [year, Amounts.take_total _ _ half_nonnegative, min_le_left]
  · have half_nonnegative : 0 ≤ (allocate i).us / 2 := div_nonneg us (by norm_num)
    simp only [year, Amounts.take_total _ _ half_nonnegative, min_le_left]

/-- Each SLL pair retains the net of its old balance, current allocations and
recapture. Opposite flows cancel within a pair. -/
theorem year_separate_accounts_conserved (opening : Accounts) (i : AdjustedIncome) :
    (year opening i).accounts.separate.add (year opening i).separateRecapture =
      opening.separate.add (allocate i).separate := by
  simp only [year, Separate.add, Separate.subtract]
  congr 1 <;> ring

/-! ## Examples in exact amounts -/

private def passiveLossYear : AdjustedIncome where
  foreign := ⟨0, 80000, 4000⟩
  us := 20000
  foreignLoss := 10000
  foreignNonnegative := by norm_num [Amounts.Nonnegative]
  lossNonnegative := by decide +kernel
  sameCategory := Or.inr rfl

private def passiveRecoveryYear : AdjustedIncome where
  foreign := ⟨6000, 80000, 4000⟩
  us := 0
  foreignNonnegative := by norm_num [Amounts.Nonnegative]

/-- Passive loss reduces general and treaty-resourced income under different
limitations. Exact shares precede any rounding to cents. -/
example : (year {} passiveLossYear).accounts.separate = ⟨200000 / 21, 10000 / 21, 0⟩ := by
  decide +kernel

example : (year (year {} passiveLossYear).accounts passiveRecoveryYear).foreign =
    ⟨0, 600000 / 7, 30000 / 7⟩ := by decide +kernel

private def generalLossYear : AdjustedIncome where
  foreign := ⟨5000, 0, 0⟩
  us := 100000
  lossCategory := .general
  foreignLoss := 30000
  foreignNonnegative := by norm_num [Amounts.Nonnegative]
  lossNonnegative := by decide +kernel
  sameCategory := Or.inr rfl

private def generalRecoveryYear : AdjustedIncome where
  foreign := ⟨5000, 40000, 0⟩
  us := 60000
  foreignNonnegative := by norm_num [Amounts.Nonnegative]

example : (year {} generalLossYear).accounts =
    ⟨⟨-5000, 0, 0⟩, ⟨0, 25000, 0⟩, {}⟩ := by decide +kernel

/-- The $22,500 OFL recapture comes before the $5,000 SLL recapture. -/
example : let r := year (year {} generalLossYear).accounts generalRecoveryYear
    r.foreign = ⟨10000, 12500, 0⟩ ∧ r.us = 82500 ∧ r.accounts.overallForeign.general = 2500 := by
  decide +kernel

private def domesticLossYear : AdjustedIncome where
  foreign := ⟨0, 90000, 10000⟩
  us := -20000
  foreignNonnegative := by norm_num [Amounts.Nonnegative]

private def domesticRecoveryYear : AdjustedIncome where
  foreign := {}
  us := 30000
  foreignNonnegative := by norm_num [Amounts.Nonnegative]

example : (year {} domesticLossYear).accounts.overallDomestic = ⟨0, 18000, 2000⟩ := by decide +kernel

/-- The statutory half of US income is allocated 90:10, like the balances. -/
example : let r := year (year {} domesticLossYear).accounts domesticRecoveryYear
    r.foreign = ⟨0, 13500, 1500⟩ ∧ r.us = 15000 ∧ r.accounts.overallDomestic = ⟨0, 4500, 500⟩ := by
  decide +kernel

private def simultaneousLossYear : AdjustedIncome where
  foreign := ⟨0, 400, 0⟩
  us := -100
  foreignLoss := 300
  foreignNonnegative := by norm_num [Amounts.Nonnegative]
  lossNonnegative := by decide
  sameCategory := Or.inr rfl

/-- Arithmetic of Treas. Reg. §1.904(g)-3(k)(5) after its carryover step.
The US loss uses only the $100 left after the passive loss. -/
example : (year {} simultaneousLossYear).accounts = ⟨⟨300, 0, 0⟩, {}, ⟨0, 100, 0⟩⟩ := by
  decide +kernel

private def nettingYear : AdjustedIncome where
  foreign := ⟨0, 400, 0⟩
  us := 600
  foreignLoss := 100
  foreignNonnegative := by norm_num [Amounts.Nonnegative]
  lossNonnegative := by decide +kernel
  sameCategory := Or.inr rfl

/-- Arithmetic of Treas. Reg. §1.904(g)-3(k)(6), using the general coordinate
for the example's foreign branch category. The new $100 SLL nets against the
opposite $200 balance. ODL recapture uses $600, not the $750 after OFL. -/
example : let r := year ⟨⟨-200, 0, 0⟩, ⟨0, 200, 0⟩, ⟨400, 0, 0⟩⟩ nettingYear
    r.foreign = ⟨400, 50, 0⟩ ∧ r.us = 450 ∧ r.accounts = ⟨{}, ⟨0, 50, 0⟩, ⟨100, 0, 0⟩⟩ := by
  decide +kernel

end Merrillfront.Law.US.LossAccounts
