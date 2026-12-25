module

public import Merrillfront.Law.Facts

/-!
# Wash sales, in the US

IRC §1091(a): the days before and after a sale at a loss in which acquiring
"substantially identical" securities bars it. Which securities are
substantially identical is given, not worked out.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **IRC §1091(a).** "within a period beginning 30 days before the date of
such sale or disposition and ending 30 days after such date, the taxpayer has
acquired ... substantially identical stock or securities": 30 days either
side.

**Not encoded:** the exception for a dealer in stock or securities (§1091(a);
Treas. Reg. §1.1091-1(a)), as a household is not one; contracts and options
to acquire (§1091(a), (f); §1.1091-1(f)); short sales and securities futures
contracts (§1091(e); §1.1091-1(g)). -/
def replacing : ℕ := 30

end Merrillfront.Law.US
