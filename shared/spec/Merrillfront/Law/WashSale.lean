module

public import Merrillfront.Core.Time.Spec

/-!
# When a country bars a loss on shares sold

The rule both countries share for a sale at a loss: a wash sale (IRC §1091)
and a superficial loss (ITA s. 54). A country bars the loss of a sale when
the household acquires the same security, or one the country counts as
identical, within the country's days before or after the sale (`Bars`). Each
country's days are its own (`Law/US/WashSale.lean`,
`Law/Canada/SuperficialLoss.lean`).

A month refuses a basket that has a loss barred, so nothing here says what
becomes of a barred loss: none is ever realized. A lot whose cost holds one
from before the plan begins arrives with that cost.

It bars more than either law does, never less:

* whoever in the household acquires counts, in whatever account: the
  taxpayer, and each spouse for the other (Pub. 550; s. 251.1(1)(a));
* an acquisition counts whether or not its shares are still held when the
  period ends, which Canada asks (s. 54(b));
* the rest of the purchase that the shares sold came from counts too.
-/

@[expose] public section

namespace Merrillfront

/-- An acquisition of `bought` on `acquired` bars the loss of `sold`, sold on
`on`, in a country whose period is `days` before and after a sale and which
counts as identical what `identical` says. A security is always identical to
itself (s. 54(a): "is, or is identical to"). -/
def Bars {Security : Type} (days : ℕ) (identical : Security → Security → Bool) (sold : Security) (on : Date)
    (bought : Security) (acquired : Date) : Prop :=
  on.within days acquired ∧ (bought = sold ∨ identical sold bought = true)

instance {Security : Type} [DecidableEq Security] (days : ℕ) (identical : Security → Security → Bool)
    (sold : Security) (on : Date) (bought : Security) (acquired : Date) :
    Decidable (Bars days identical sold on bought acquired) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Merrillfront
