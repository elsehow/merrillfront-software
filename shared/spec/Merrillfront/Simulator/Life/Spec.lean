module

public import Merrillfront.Simulator.Death.Spec

/-!
# A life event on the household

A life event (`LifeEvent`, `Law/Life.lean`) is a person, a day and what
happened: a birth, death, marriage or change of status. On the household
(`Household.live`), a death runs on the books (`Household.die`); then
everyone's facts are as the event leaves them (`LifeEvent.apply`). A birth
makes the person a member, who can then inherit (`Household.heirsOf`); a
marriage makes the two each other's spouse, who then survives the other
(`Household.survivor`) and whose acquisitions count against the other's loss
(`Matching.ofSpouses`).

What is proved, for every event, every treatment and every household
(`live_spec`):

1. **A death makes every country apply its own rule, at its legal moment.**
   Each country's rule runs on the shares it counts as the dead person's,
   reading the facts as they stand at its legal moment of the death:
   immediately before it, or as it leaves them (`Household.factsAt`,
   `TaxTreatment.moment`): on a survivor's, which stay theirs
   (`TaxTreatment.atDeathOn`), and then on the dead person's as each block
   passes at their cost. Then the holdings pass. Every country does, whether or not it taxes the person:
   whoever acquires the shares takes the cost the rule gives, and a country
   taxes nothing of the record of someone it does not tax
   (`TaxTreatment.taxedOf`).
2. **Only a death changes the books**: any other event runs nothing.
3. **Nothing else changes.** The facts are as the event leaves them; the
   heirs, the plan, every wrapper, and the losses and
   acquisitions to be matched are as they were; and the register records exactly the gains the history
   reports.
-/

@[expose] public section

namespace Merrillfront.Household

variable {Jurisdiction Person Account Security Wrapper Status Item Carry : Type} {Rates : Jurisdiction → Type} [DecidableEq Person] [DecidableEq Account]
  [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] [FinEnum Jurisdiction] [FinEnum Person]
  [FinEnum Account] {year : TaxYear}

/-- **The life event `e` on the household**, under `law`, each lot valued at
its security's quote on the day, each country counting the value in its own currency at the day's rate (`exchange`): a death runs on the books (`die`), and then
everyone's facts are as `e` leaves them. Never refused. -/
def live (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (quote : Date → Security → ℕ) (exchange : Date → Jurisdiction → ℕ → ℕ) (e : LifeEvent Person Status) :
    Household Jurisdiction Person Account Security Wrapper Status Item Carry × List (Books.Op Jurisdiction Person Account Security) :=
  let books := if e.kind = .died then (h.die law (quote e.date) (exchange e.date) e.date e.person).getD (h, []) else (h, [])
  ({ books.1 with facts := e.apply h.facts, spouse_other := e.apply_spouse_ne h.facts h.spouse_other }, books.2)

/-- **What a life event does, for every treatment.** At a death, every
country applies its own rule to the shares it counts as the dead person's,
reading the facts at its legal moment of the death (`rules`, `factsAt`), and
the shares pass, each country steps up, the blocks stepped up whole are held from the inherited start,
and the holdings pass (`die_ops`); any other event runs
nothing on the books. The register records exactly the gains the history
reports. Nothing else changes: the facts are as the event leaves them, and
the heirs, every wrapper, and the losses and acquisitions to be matched are as
they were. -/
theorem live_spec (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (quote : Date → Security → ℕ) (exchange : Date → Jurisdiction → ℕ → ℕ) (e : LifeEvent Person Status) :
    let lived := h.live law quote exchange e
    (e.kind = .died → ∃ a c, lived.2 =
        ((((h.firstPasses law (h.death e.person)).map (·.1) ++
          (h.rules law (h.death e.person) (quote e.date) (exchange e.date) a).map (·.1)) ++
          (h.lastPasses law (h.death e.person)).map (·.1)) ++
          (h.steps law (h.death e.person) (quote e.date) (exchange e.date) c).map (·.1)) ++
        (h.holds law (h.death e.person) e.date ++ [h.retitling (h.death e.person)])) ∧ (e.kind ≠ .died → lived.2 = []) ∧
      Books.Recorded h.books lived.1.books h.register lived.1.register lived.2 ∧
      lived.1.facts = e.apply h.facts ∧ lived.1.heirs = h.heirs ∧ lived.1.plan = h.plan ∧
      lived.1.books.holdings.wrapper = h.books.holdings.wrapper ∧
      lived.1.register.losses = h.register.losses ∧ lived.1.register.acquisitions = h.register.acquisitions := by
  intro lived
  by_cases died : e.kind = .died
  · obtain ⟨after, ops, is, recorded, -, -, wrapper, -, heirs, forbidden, losses, acquisitions⟩ :=
      h.die_spec law (quote e.date) (exchange e.date) e.date e.person
    have : lived = ({ after with facts := e.apply h.facts, spouse_other := e.apply_spouse_ne h.facts h.spouse_other },
        ops) := by simp [lived, live, died, is]
    rw [this]
    exact ⟨fun _ => h.die_ops law (quote e.date) (exchange e.date) e.date e.person is, fun no => absurd died no, recorded, rfl, heirs, forbidden,
      wrapper, losses, acquisitions⟩
  · have : lived = ({ h with facts := e.apply h.facts, spouse_other := e.apply_spouse_ne h.facts h.spouse_other },
        []) := by simp [lived, live, died]
    rw [this]
    exact ⟨fun yes => absurd yes died, fun _ => rfl, Books.Recorded.of_run h.register rfl fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A life event sells nothing**: every member's sales are as they were. -/
theorem live_sold (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (quote : Date → Security → ℕ)
    (exchange : Date → Jurisdiction → ℕ → ℕ) (e : LifeEvent Person Status) :
    (h.live law quote exchange e).1.register.sold = h.register.sold := by
  unfold live
  by_cases died : e.kind = .died
  · simp only [died, ↓reduceIte]
    cases is : h.die law (quote e.date) (exchange e.date) e.date e.person with
    | none => rfl
    | some x => exact h.dieWith_sold law _ _ _ _ is
  · simp only [died, ↓reduceIte]

end Merrillfront.Household
