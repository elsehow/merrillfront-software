module

public import Merrillfront.Law.Facts

/-!
# A lot's basis, in the US

Whether the US averages the basis of identical shares: it does not. Each lot
keeps its own basis, and a sale's basis is that of the shares sold, so the
US's records are keyed by lot (`Key.of`). From official guidance, not the
statute text: IRS Pub. 550 (2025), "Basis of Investment Property",
"Identifying stock or bonds sold": "If you can adequately identify the shares
of stock or the bonds you sold, their basis is the cost or other basis of the
particular shares", and, where they cannot be identified, "Except for certain
mutual fund shares, discussed later, you cannot use the average price per
share to figure gain or loss on the sale of the shares." §1012, which Pub.
550 applies, says only that basis is cost.

**Not encoded:** the election to use the average basis of mutual fund shares
(Pub. 550, "Choosing average basis for mutual fund shares"), and which lot a
sale takes when the shares are not identified (first in, first out): the
books are told which lot each sale takes.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **The US keeps a basis for each lot**, in every account: it pools no
identical shares (Pub. 550, "Identifying stock or bonds sold"). -/
def pools : Wrapper → Bool := fun _ => false

/-- Pub. 550: "you cannot use the average price per share", whatever the
account. -/
example : pools .ordinary = false ∧ pools .tfsa = false := by decide

end Merrillfront.Law.US
