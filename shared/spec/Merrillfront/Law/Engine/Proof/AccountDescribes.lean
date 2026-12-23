module

public import Merrillfront.Law.Engine.Proof.AccountAssess

/-!
# What the forecast's household gives the ledger's year

The engine's people for the ledger's year are its filers
(`AccountYear.toInput`). What the household gives them (`AccountYear.given`)
is the input's facts, dates of birth, wrappers, gifts and short-term nets, and
the household's election to file jointly, which is given once for the run.

**Filing jointly.** The ledger files jointly for the year when both owners
file (`joint`), and for the year before when both file or one of them died in
it (`jointBefore`). Of an election that files jointly exactly in the years
before which no owner died (`JointWhileBoth`), the first is the year's
(`joint_eq`), and the second the year before's whenever someone files
(`jointBefore_eq`). When nobody files they can differ: one owner died two
years before and the other the year before (deaths in 2028 and 2029, the year
2030); the ledger's `jointBefore` is then true and the election's false. Such
a year assesses nothing whatever the household gives
(`account_assess_spec`), so it needs no description.
-/

@[expose] public section

namespace Merrillfront.Law.Engine

namespace AccountYear

variable (y : AccountYear)

/-- Whether no owner died in a year before `Y`. -/
def bothBefore (Y : ℕ) : Bool := y.owners.all fun o => o.died.all (Y ≤ ·.year)

/-- **The household's election to file jointly, as the ledger reads it**:
jointly in exactly the years before which no owner of the ledger's year died. -/
def JointWhileBoth (joint : TaxYear → Bool) : Prop := ∀ Y : TaxYear, joint Y = y.bothBefore Y.year

/-- **What the forecast's household gives the ledger's year**: the facts,
dates of birth, wrappers and gifts of its input, the household's election to
file jointly `joint`, and each filer's short-term net. -/
def given (us : US.Figures) (joint : TaxYear → Bool) : Given (Fin (y.toInput us).people) ℕ :=
  { facts := (y.toInput us).facts, born := (y.toInput us).born, wrapper := (y.toInput us).wrapper, joint,
    claims := (y.toInput us).claims, usShort := fun _ p => (y.filers[p.val]'(by
      have := p.isLt; simp only [toInput] at this; exact this)).usShort }

theorem filing_nil (two : y.owners.length = 2) : y.filing = [] ↔ y.filers = [] := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp two
  simp only [filing, filers, hab, List.length_cons, List.length_nil, List.filter_cons, List.filter_nil]
  simp only [show List.range (0 + 1 + 1) = [0, 1] from rfl, List.filter_cons, List.filter_nil]
  have f0 : y.filesAt 0 = y.files a := by simp [filesAt, hab]
  have f1 : y.filesAt 1 = y.files b := by simp [filesAt, hab]
  rw [f0, f1]
  cases y.files a <;> cases y.files b <;> simp

/-- The ledger files the year jointly exactly when no owner died before it. -/
theorem joint_eq (us : US.Figures) (two : y.owners.length = 2) :
    (y.toInput us).joint = y.bothBefore y.year := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp two
  have e : y.bothBefore y.year = (y.files a && y.files b) := by simp [bothBefore, hab, files]
  rw [e]
  simp only [toInput, filers, hab, List.filter_cons, List.filter_nil]
  cases y.files a <;> cases y.files b <;> simp

/-- **The ledger's `jointBefore` is the year before's election whenever someone
files.** -/
theorem jointBefore_eq (us : US.Figures) (two : y.owners.length = 2) (someone : y.filers ≠ []) :
    (y.toInput us).jointBefore = y.bothBefore (y.year - 1) := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp two
  simp only [filers, hab, List.filter_cons, List.filter_nil] at someone
  simp only [toInput, filers, bothBefore, hab, List.filter_cons, List.filter_nil]
  unfold files at someone ⊢
  cases ha : a.died <;> cases hb : b.died <;> simp only [ha, hb, Option.all_none, Option.all_some] at someone ⊢ <;> split_ifs at someone ⊢ <;> simp_all <;>
    (try rw [← Bool.decide_or, ← Bool.decide_and, decide_eq_decide]) <;> omega

/-- **The forecast's household describes the ledger's year** whenever someone
files: of an election to file jointly in exactly the years before which no
owner died, and a US and Canadian law of the year with the input's figures and
shelters that read each filer as the input does. -/
theorem describes (us : US.Figures) (two : y.owners.length = 2) (someone : y.filers ≠ [])
    {joint : TaxYear → Bool} (hj : y.JointWhileBoth joint)
    {ust : TaxTreatment (y.toInput us).year (Fin (y.toInput us).people) Wrapper Status US.Rates}
    {ca : TaxTreatment (y.toInput us).year (Fin (y.toInput us).people) Wrapper Status Canada.Rates}
    (hus : ust.rates.toFigures = us) (hca : ca.rates = y.canada.at y.fx y.per)
    (hush : ust.shelters = usShelters) (hcash : ca.shelters = canadaShelters)
    (husv : ∀ p, ust.view ((y.toInput us).facts p) = (y.toInput us).usView p)
    (hcav : ∀ p, ca.view ((y.toInput us).facts p) = (y.toInput us).canadaView p) :
    (y.toInput us).Describes (y.given us joint) ust ca where
  facts := rfl
  born := rfl
  wrapper := rfl
  joint := by rw [joint_eq y us two]; exact hj _
  jointBefore := by rw [jointBefore_eq y us two someone]; exact hj _
  claims := rfl
  currencyLoss _ := rfl
  currencyGain _ := rfl
  shortGain _ := rfl
  shortLoss _ := rfl
  usFigures := hus
  canadaRates := hca
  usShelters := hush
  canadaShelters := hcash
  usView := husv
  canadaView := hcav

end AccountYear

end Merrillfront.Law.Engine
