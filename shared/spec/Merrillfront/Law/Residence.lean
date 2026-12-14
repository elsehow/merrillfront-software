module

public import Merrillfront.Law.US.Taxpayers
public import Merrillfront.Law.Canada.Taxpayers

/-!
# Who is taxed after a change of status

A scenario supplies the status in force from the day of a change. The two
countries read it independently. Residence in Canada matters to Canada.
US citizenship or an effective election with a spouse matters to the US.
The conditions for either country's view are in its Taxpayers module.

These are views at an instant. They do not determine the part of a year's
income taxable on migration or book a deemed sale on departure.
-/

@[expose] public section

namespace Merrillfront.Law

variable {Person : Type} [DecidableEq Person] (facts : Person → Facts Person Status)
  (p : Person) (day : Date)

/-- A single person's new status, effective on the event date. -/
def statusChange (p : Person) (day : Date) (next : Status) : LifeEvent Person Status :=
  ⟨p, day, .changed next, by simp⟩

theorem after_change (next : Status) :
    (statusChange p day next).apply facts p = { facts p with status := next } := by
  simp [statusChange, LifeEvent.apply, Life.apply]

/-- A move alone changes neither US liability nor either country's spouse. -/
theorem after_move (resident : Bool) :
    let event := statusChange p day { (facts p).status with residentInCanada := resident }
    let now := event.apply facts p
    Canada.view now = ⟨resident, (facts p).spouse⟩ ∧ US.view now = US.view (facts p) := by
  simp only [after_change]
  exact ⟨rfl, rfl⟩

/-- A new US citizen is taxed by the US even if still resident in Canada. -/
theorem after_naturalization :
    let event := statusChange p day { (facts p).status with usCitizen := true }
    let now := event.apply facts p
    (US.view now).taxes = true ∧ Canada.view now = Canada.view (facts p) := by
  simp only [after_change]
  exact ⟨rfl, rfl⟩

/-- Read an election or its termination under §6013(g) or (h). The household
supplies whether the election is in force. A common-law partner alone cannot
satisfy the spouse condition in the US view. -/
theorem after_election (elected : Bool) :
    let event := statusChange p day { (facts p).status with electsUSResidence := elected }
    let now := event.apply facts p
    (US.view now).taxes = ((facts p).status.usCitizen || elected && (US.view (facts p)).spouse.isSome) ∧
      Canada.view now = Canada.view (facts p) := by
  simp only [after_change]
  exact ⟨rfl, rfl⟩

end Merrillfront.Law
