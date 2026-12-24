module

public import Merrillfront.Law.WashSale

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

/-- §1091(a): an acquisition 30 days before the sale, or 30 days after, is in
the period; 31 days either side is not. A sale on March 31, 2026. -/
example : let bars := Bars replacing (fun _ _ => false) () (Date.mk 2026 3 31) ()
    bars (Date.mk 2026 3 1) ∧ bars (Date.mk 2026 4 30) ∧ ¬ bars (Date.mk 2026 2 28) ∧ ¬ bars (Date.mk 2026 5 1) := by
  decide

end Merrillfront.Law.US
