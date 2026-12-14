module

public import Mathlib.Data.FinEnum

/-!
# The invented cast

Everyone the invented examples involve, in one type, so every examples file
tells of the same people: Ada and Ben, spouses; their children Cy and Di; and
Eve, a child not yet born when a plan begins. A run's people are a type fixed
for the run, so a child born during it is in the type from the start; which of
them are the household's members is the household's to say. Each example says
which of them it needs, and what they are to each other there. None of them
exists.

Official examples keep the people their publications name.
-/

@[expose] public section

namespace Merrillfront.Cast

/-- Everyone the invented examples involve. -/
inductive Person where
  | ada
  | ben
  | cy
  | di
  | eve
deriving DecidableEq, Repr

instance : FinEnum Person := FinEnum.ofList [.ada, .ben, .cy, .di, .eve] (by intro p; cases p <;> simp)

/-- Whom each has married: Ada and Ben each other, and no one else anyone. -/
def spouse : Person → Option Person
  | .ada => some .ben
  | .ben => some .ada
  | _ => none

end Merrillfront.Cast
