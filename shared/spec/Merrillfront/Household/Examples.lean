module

public import Merrillfront.Household.Spec
public import Merrillfront.Law.US
public import Merrillfront.Law.Canada
public import Merrillfront.Core.Cast
public import Merrillfront.Law.Returns

/-!
# An invented household

Two US citizens resident in Canada and their two children, with checking, a
brokerage, an RRSP and a TFSA, described once (`house`), with books kept by
the US and by Canada under their 2026 law. Each `example` is a small claim
that Lean checks when the file builds. `Simulator/Death/Examples.lean` runs
the same household through its deaths, and `Simulator/Step/Examples.lean`
through four months.
-/

@[expose] public section

namespace Merrillfront.HouseholdExamples

open Merrillfront Merrillfront.Law Merrillfront.Cast

/-! ## A household

Ada and Ben, US citizens resident in Canada, and their children Cy and Di,
of the invented cast (`Core/Cast.lean`). Checking and a brokerage are ordinary accounts, which Ada and Ben hold jointly
with right of survivorship; the RRSP is Ada's and the TFSA Ben's. The
household's holdings are kept once, and each country keeps a record of each
member: the US a basis per lot, Canada a cost per pool. -/

/-- The household's accounts, in order, so a death can visit every one. -/
inductive Acct where
  | checking
  | brokerage
  | rrsp
  | tfsa
deriving DecidableEq, Repr

instance : FinEnum Acct := FinEnum.ofList [.checking, .brokerage, .rrsp, .tfsa] (by intro a; cases a <;> simp)

/-- What the household's accounts can hold. -/
inductive Fund where
  | index
  | bond
  | dividend
  | growth
deriving DecidableEq, Repr

/-- The countries that keep records of the household. -/
inductive Country where
  | us
  | canada
deriving DecidableEq, Repr

instance : FinEnum Country := FinEnum.ofList [.us, .canada] (by intro c; cases c <;> simp)

/-- The shape of each country's rates: the US's §1 schedules, and Canada's
federal and BC amounts. -/
abbrev Rates : Country → Type
  | .us => US.Rates
  | .canada => Canada.Rates

/-- The household, as these examples keep it: payments described by `Item`,
and what each person carries between years' returns, `Law.Carry`. -/
abbrev House := Household Country Person Acct Fund Wrapper Status Item (Person → Carry Acct)

/-- Each country's law for 2026. -/
def law2026 : Laws Country Person Wrapper Status Rates 2026
  | .us => US.y2026
  | .canada => Canada.y2026

/-- Who owns each account, and what each furnished toward it. Checking is held
equally. The brokerage is a quarter Ada's and three quarters Ben's. The RRSP
is Ada's, and the TFSA Ben's. -/
def owned : Acct → Ownership Person
  | .checking => ⟨[(.ada, 1), (.ben, 1)], by decide, by decide⟩
  | .brokerage => ⟨[(.ada, 1), (.ben, 3)], by decide, by decide⟩
  | .rrsp => ⟨[(.ada, 1)], by decide, by decide⟩
  | .tfsa => ⟨[(.ben, 1)], by decide, by decide⟩

/-- How each is held: checking and the brokerage jointly with right of
survivorship, the RRSP and the TFSA each by its one owner. -/
def held : Acct → Holding Person
  | .checking => .joint (owned .checking) (by decide)
  | .brokerage => .joint (owned .brokerage) (by decide)
  | account => .inCommon (owned account)

/-- How each account is registered: checking and the brokerage are ordinary
accounts. -/
def wrapperOf : Acct → Wrapper
  | .checking | .brokerage => .ordinary
  | .rrsp => .rrsp
  | .tfsa => .tfsa

/-- The children inherit equally. -/
def children : Ownership Person := ⟨[(.cy, 1), (.di, 1)], by decide, by decide⟩

/-- Everyone is a US citizen resident in Canada, and no one's legal
representative elects out of a rollover. -/
def inCanada : Person → Status := fun _ => usCitizenInCanada

/-- The household with each person's `status`, its accounts held as `holding`
and holding `cash`, and no shares yet: each country keeps its records as its
2026 law pools. Everyone but Eve, not yet born, is a member; Ada and Ben are
married if `married` says so. Ada's and Ben's heirs are their children; Cy's
are his sisters Di and Eve, and Di's and Eve's are Cy. -/
def household (status : Person → Status) (holding : Acct → Holding Person) (cash : Acct → ℕ)
    (married : Bool := true) : House where
  facts person := ⟨person ≠ .eve, if married then Cast.spouse person else none, status person⟩
  heirs
    | .ada | .ben => children
    | .cy => ⟨[(.di, 1), (.eve, 1)], by decide, by decide⟩
    | .di | .eve => .sole .cy
  spouse_other := by intro person; cases person <;> cases married <;> simp [Cast.spouse]
  books := .opening wrapperOf holding cash fun j => (law2026 j).pools
  register := .empty
  carried _ := .none

/-- The household as it is: everyone in Canada, Ada and Ben married, the
accounts held as above. -/
def house : House := household inCanada held fun _ => 0

/-! ### What cannot be written down -/

/-- Ownership that names a member twice, gives everyone no weight, or names no
one. -/
example : ¬ ∃ o : Ownership Person, o.owners = [(.ada, 1), (.ada, 1)] := by
  rintro ⟨⟨owners, once, _⟩, rfl⟩
  simp at once

example : ¬ ∃ o : Ownership Person, o.owners = [(.ada, 0), (.ben, 0)] := by
  rintro ⟨⟨owners, _, some⟩, rfl⟩
  simp at some

example : ¬ ∃ o : Ownership Person, o.owners = [] := by
  rintro ⟨⟨owners, _, some⟩, rfl⟩
  simp at some

/-- A joint holding with one owner. -/
example : ¬ ∃ (o : Ownership Person) (_ : 2 ≤ o.members.length), o.owners = [(.ada, 1)] := by
  rintro ⟨⟨owners, _, _⟩, several, rfl⟩
  simp [Ownership.members] at several

/-- A household in which a member is their own heir. -/
example : ¬ ∃ h : House, h.heirs .cy = children := by
  rintro ⟨h, own⟩
  exact h.heirs_alive .cy (own ▸ by decide)

end Merrillfront.HouseholdExamples
