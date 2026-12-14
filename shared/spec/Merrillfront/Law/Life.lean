module

public import Merrillfront.Core.Time.Spec

/-!
# A person's facts, and the life events that change them

What a run knows of each person at a moment (`Facts`): whether they are a
member of the household, whom they married, and what each country's law reads
of them besides (`status`: for the US and Canada, citizenship, residence and
an election, `Law/Facts.lean`). Each country's treatment reads them
(`Law/Treatment.lean`), and only a life event changes them.

* `Life`: what a life event is: a birth, death, marriage or change of status.
* `LifeEvent`: who, when and what. No one marries themselves.
* `LifeEvent.apply`: everyone's facts after an event. A birth makes the person
  a member, a death ends their membership, and a marriage makes the two each
  other's spouse. A change of status replaces only the named person's status.

A person's facts at the start of a month are the opening's, changed by every
life event before it in turn (`Simulator/Step/Spec.lean`, `step_household`).
A death changes the household's books too (`Simulator/Death/Spec.lean`).

What is proved, for every event and all facts:

1. **Only a person's own change of status can change their status.**
   An event leaves everyone outside it unaffected (`apply_other`, `apply_status`).
2. **No one becomes their own spouse** (`apply_spouse_ne`).
-/

@[expose] public section

namespace Merrillfront

/-- What a run knows of a person at a moment. `Status` is what each country's
law reads of a person besides: the treatments' business. -/
structure Facts (Person Status : Type) where
  /-- A member of the household: there when the run opens, or born since, and
  not dead. -/
  member : Bool
  /-- Whom they married, if anyone, alive or not, or the partner they live
  with as married, which their status may say (`Law.Status.commonLaw`). -/
  spouse : Option Person
  /-- What each country's law reads of them besides, given. -/
  status : Status

/-- What a life event is. -/
inductive Life (Person Status : Type) where
  | born
  | died
  | married (spouse : Person)
  /-- The facts in force from this event, supplied by the scenario. -/
  | changed (next : Status)
deriving DecidableEq, Repr

/-- Recognizing a death never requires comparing two people's statuses. -/
instance Life.decidableDied {Person Status : Type} (kind : Life Person Status) : Decidable (kind = .died) := by
  cases kind <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

/-- A life event: who, on what day, and what. No one marries themselves. -/
structure LifeEvent (Person Status : Type) where
  person : Person
  date : Date
  kind : Life Person Status
  not_self : kind ≠ .married person := by decide

/-- Everyone's facts after `person`'s life event of kind `kind`. -/
def Life.apply {Person Status : Type} [DecidableEq Person] (kind : Life Person Status) (person : Person)
    (facts : Person → Facts Person Status) (p : Person) : Facts Person Status :=
  match kind with
  | .born => if p = person then { facts p with member := true } else facts p
  | .died => if p = person then { facts p with member := false } else facts p
  | .married spouse =>
    if p = person then { facts p with spouse := some spouse }
    else if p = spouse then { facts p with spouse := some person } else facts p
  | .changed next => if p = person then { facts p with status := next } else facts p

namespace LifeEvent

variable {Person Status : Type} [DecidableEq Person]

/-- Everyone's facts after `e`: a birth makes the person a member and a death
ends their membership. A marriage sets the spouses and a status event
updates just the named person. -/
def apply (e : LifeEvent Person Status) (facts : Person → Facts Person Status) : Person → Facts Person Status :=
  e.kind.apply e.person facts

/-- **An event changes only its own people's facts**: the person's, and at a
marriage the spouse's. -/
theorem apply_other (e : LifeEvent Person Status) (facts : Person → Facts Person Status) (p : Person)
    (other : p ≠ e.person) (notSpouse : ∀ spouse, e.kind = .married spouse → p ≠ spouse) :
    e.apply facts p = facts p := by
  unfold apply Life.apply
  split
  · simp [other]
  · simp [other]
  · rename_i spouse is
    simp [other, notSpouse spouse is]
  · simp [other]

/-- The named person's change of status takes effect immediately. -/
theorem apply_status (e : LifeEvent Person Status) (facts : Person → Facts Person Status) (p : Person) :
    (e.apply facts p).status = match e.kind with
      | .changed next => if p = e.person then next else (facts p).status
      | _ => (facts p).status := by
  cases h : e.kind <;> simp only [apply, Life.apply, h] <;> split_ifs <;> rfl

/-- **No one becomes their own spouse.** -/
theorem apply_spouse_ne (e : LifeEvent Person Status) (facts : Person → Facts Person Status)
    (other : ∀ p, (facts p).spouse ≠ some p) (p : Person) : (e.apply facts p).spouse ≠ some p := by
  have self := e.not_self
  unfold apply Life.apply
  split
  · split <;> simp [other]
  · split <;> simp [other]
  · rename_i spouse is
    split
    · rename_i same; subst same
      intro eq; simp only [Option.some.injEq] at eq; subst eq; exact self is
    · split
      · rename_i _ same; subst same; simpa using Ne.symm ‹p ≠ e.person›
      · exact other p
  · split <;> exact other p

end LifeEvent

end Merrillfront
