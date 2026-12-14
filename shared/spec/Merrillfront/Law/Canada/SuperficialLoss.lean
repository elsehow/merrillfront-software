module

public import Merrillfront.Law.WashSale

/-!
# Superficial losses, in Canada

What makes a loss superficial in Canada, encoded from the statute text: ITA
s. 54 "superficial loss" (a) and (b) (the period, what is acquired, and by
whom, and what must be owned when the period ends), s. 40(2)(g)(i) (the loss
is nil to the extent it is superficial) and s. 53(1)(f) (it is added to the
adjusted cost base of the substituted property). Each definition cites the
paragraph it encodes. `Law/README.md` lists the open points and what is not
encoded.

What is given, not worked out: which properties are identical
(`Matching.identical`; s. 248(12) for debt obligations). Who is affiliated
with whom (s. 251.1(1)(a): a spouse or common-law partner) is read from each
person's facts, from which `Matching.ofSpouses` says whose acquisitions
count.

## Examples

The examples are from the statute text, and name the paragraph they apply.
The CRA publishes no worked example with numbers: T4037 (Rev. 25), Chapter 5,
"Superficial loss", states the rule in words. Its words are checked beside
the statute's here and in `Simulator/Register/Examples.lean`, which runs the
rule on the books.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- **How Canada matches a loss, from s. 54 "superficial loss".** (a): "during
the period that begins 30 days before and ends 30 days after the
disposition, the taxpayer or a person affiliated with the taxpayer acquires a
property ... that is, or is identical to, the particular property"; (b): "at
the end of that period, the taxpayer or a person affiliated with the taxpayer
owns or had a right to acquire the substituted property". So a match is
decided once the period has ended, with the shares still held then.

What follows from a match is `Books.matchOp`, the same for every treatment: s.
40(2)(g)(i) makes the loss nil to the extent it is superficial, which the
books take as realizing it back, and s. 53(1)(f) adds it to the adjusted cost
base of the substituted property of whoever acquired it ("because of the
acquisition by the taxpayer of the property, a superficial loss of any
taxpayer"), so a spouse's acquisition takes it too. An account Canada
shelters has no cost base to take it, so there it is denied.

**Open:** "to the extent that it is a superficial loss" (40(2)(g)) does not
say how the extent is measured when fewer identical shares are acquired, or
still owned at the end, than were sold. The spec matches share by share, in
the order of the sales and then of the acquisitions, each acquired share at
most once, as Treas. Reg. §1.1091-1 does for the US, and counts an
acquisition only as far as its own shares are still held at the end. Neither
the statute nor T4037 gives an order, says whether one acquisition can make
two losses superficial, or whether identical shares held at the end but
acquired before the period count; the archived bulletin IT-387R2 was not
collected.

**Not encoded:** the dispositions s. 54(c) to (h) except: the spec's deemed
dispositions at a death (s. 70) are not sales, so never make a superficial
loss (54(c)), and a household's sales are none of the others; a right to
acquire as identical property (54(i)); 53(1)(f)(ii), which needs dividends on
shares (s. 112(3)). -/
def replacing : Replacing := ⟨30, true⟩

/-! ## Examples, from the statute text -/

/-- s. 54(a): a property acquired from 30 days before the disposition to 30
days after is in the period; one acquired 31 days before is not. A
disposition on March 31, 2026, decided after its period, on May 1. -/
example : replacing.replaces (Date.mk 2026 3 31) (Date.mk 2026 3 1) (Date.mk 2026 5 1) ∧
    replacing.replaces (Date.mk 2026 3 31) (Date.mk 2026 4 30) (Date.mk 2026 5 1) ∧
    ¬ replacing.replaces (Date.mk 2026 3 31) (Date.mk 2026 2 28) (Date.mk 2026 5 1) := by
  decide

/-- s. 54(b): what is owned "at the end of that period" decides it, so nothing
is decided until the period has ended. It ends on April 30, 2026, 30 days
after the disposition, and is decided on May 1. T4037 says the same:
"still owns ... the substituted property 30 calendar days after the sale". -/
example : (replacing.periodEnd (Date.mk 2026 3 31)) = Date.mk 2026 4 30 ∧
    ¬ replacing.replaces (Date.mk 2026 3 31) (Date.mk 2026 4 2) (Date.mk 2026 4 30) ∧
    replacing.replaces (Date.mk 2026 3 31) (Date.mk 2026 4 2) (Date.mk 2026 5 1) := by
  decide

end Merrillfront.Law.Canada
