module

public import Merrillfront.Law.Facts

/-!
# Superficial losses, in Canada

ITA s. 54 "superficial loss" (a): the days before and after a disposition at
a loss in which acquiring identical property bars it. Which properties are
identical is given, not worked out (s. 248(12) for debt obligations).
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- **ITA s. 54 "superficial loss" (a).** "during the period that begins 30
days before and ends 30 days after the disposition, the taxpayer or a person
affiliated with the taxpayer acquires a property ... that is, or is identical
to, the particular property". Paragraph (b), that the property is still owned
when the period ends, is not asked.

**Not encoded:** the dispositions s. 54(c) to (h) except, which a household's
sales are none of; a right to acquire as identical property (54(i)). -/
def replacing : ℕ := 30

end Merrillfront.Law.Canada
