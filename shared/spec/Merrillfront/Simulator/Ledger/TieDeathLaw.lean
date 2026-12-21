module

public import Merrillfront.Law.US
public import Merrillfront.Law.Canada

/-!
# The law's facts the death's tie takes, for the 2026 treatments

`Tie.death_keeps_lotsCorr_month` takes three facts about the law, true of the treatments the ledger is
written for and not of every treatment:

* `nodeem`: the US never deems a sale at a death (IRC §1014(a): `US.atDeath` is a step-up, whoever died
  and whoever survives);
* `nostep`: Canada never steps up at a death (ITA s. 70(5), 70(6): `Canada.atDeath` is a rollover or a
  deemed sale);
* `counts`: Canada counts each owner's shares of a block as their own (ITA s. 70(5)(a):
  `Canada.counts` is the owners unchanged).

The month tie is generic in `law`. Here the three are proved of the 2026 treatments (`US.y2026`,
`Canada.y2026`) and of any later year's treatment assumed from them (`TaxTreatment.assume` keeps every
rule), and, for a driver that instantiates the tie, of any law whose two countries' death rules are these
(`death_law_facts`).
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Tie

open Merrillfront Merrillfront.Law

/-- **The US never deems a sale at a death**, whoever died and whoever survives. -/
theorem us_atDeath_ne_deemSale (st : Status) (sp : Option Status) : US.atDeath st sp ≠ .deemSale := by
  simp [US.atDeath]

/-- **Canada never steps up at a death**: the share rolls over or is deemed sold. -/
theorem canada_atDeath_ne_stepUp (st : Status) (sp : Option Status) : Canada.atDeath st sp ≠ .stepUp := by
  unfold Canada.atDeath
  split <;> simp

/-- **Canada counts a block as its owners hold it.** -/
theorem canada_counts_owners {Person : Type} (holding : Holding Person) (owners : Ownership Person)
    (died : Person) (surv : Option (Person × Status)) : Canada.counts holding owners died surv = owners :=
  rfl

variable {Person : Type} [DecidableEq Person]

/-- The US's 2026 treatment, and any later year's assumed from it, has `US.atDeath` as its rule. -/
theorem us_y2026_atDeath : (US.y2026 (Person := Person)).atDeath = US.atDeath := rfl

theorem us_assumed_atDeath (later : TaxYear) (assumption : String) :
    ((US.y2026 (Person := Person)).assume later assumption).atDeath = US.atDeath := rfl

/-- Canada's 2026 treatment, and any later year's assumed from it, has `Canada.atDeath` and
`Canada.counts` as its rules. -/
theorem canada_y2026_atDeath : (Canada.y2026 (Person := Person)).atDeath = Canada.atDeath := rfl

theorem canada_assumed_atDeath (later : TaxYear) (assumption : String) :
    ((Canada.y2026 (Person := Person)).assume later assumption).atDeath = Canada.atDeath := rfl

theorem canada_y2026_counts : (Canada.y2026 (Person := Person)).counts = Canada.counts := rfl

theorem canada_assumed_counts (later : TaxYear) (assumption : String) :
    ((Canada.y2026 (Person := Person)).assume later assumption).counts = Canada.counts := rfl

omit [DecidableEq Person] in
/-- **The three facts, for a law whose death rules are the 2026 ones.** For any law whose US treatment
has the US's rule at a death and whose Canadian treatment has Canada's rule and Canada's counting (the
2026 treatments and every year assumed from them: `us_y2026_atDeath` to `canada_assumed_counts`), the US
deems no sale, Canada steps nothing up, and Canada counts a block as its owners hold it: the hypotheses
`nodeem`, `nostep` and `counts` of `death_keeps_lotsCorr_month`, for every decedent. -/
theorem death_law_facts {J W : Type} {Rates : J → Type} {year : TaxYear}
    (law : Laws J Person W Status Rates year) (us canada : J)
    (hus : (law us).atDeath = US.atDeath) (hca : (law canada).atDeath = Canada.atDeath)
    (hcc : (law canada).counts = Canada.counts) :
    (∀ st sp, (law us).atDeath st sp ≠ .deemSale) ∧ (∀ st sp, (law canada).atDeath st sp ≠ .stepUp) ∧
      ∀ holding owners died surv, (law canada).counts holding owners died surv = owners :=
  ⟨fun st sp => by rw [hus]; exact us_atDeath_ne_deemSale st sp,
    fun st sp => by rw [hca]; exact canada_atDeath_ne_stepUp st sp,
    fun holding owners died surv => by rw [hcc]; rfl⟩

end Merrillfront.Simulator.Ledger.Tie
