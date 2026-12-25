module

public import Merrillfront.Law.Extracted.Taxes
public import Merrillfront.Law.US.Paying
public import Merrillfront.Law.Canada.Paying

/-!
# The months the Rust has tax paid in are the law's

`paying.rs`: the instalments, their shares, the balance, and whether tax held back counts toward them.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes.Returned.Paying

/-- A country's, by its index. -/
theorem of_ {c : Usize} {p : taxes.paying.Paying} (run : taxes.paying.of c = .ok p) : let law := if c.val = 0 then US.paying else Canada.paying
    p.instalments.val.map (fun i => (i.day.next, i.day.month.val, i.share.val)) = law.instalments.map (fun (d, r) => (d.next, d.month, r.millionths)) ∧
      p.due.next = law.due.next ∧ p.due.month.val = law.due.month ∧ p.counts_withheld = law.countsWithheld := by
  have : c = taxes.paying.US ↔ c.val = 0 := by rw [UScalar.eq_equiv, taxes.paying.US]; rfl
  unfold taxes.paying.of taxes.paying.quarter at run
  by_cases h : c.val = 0 <;> simp [this, h] at run <;> subst run <;> simp [h, Array.make, US.paying, Canada.paying, US.pct, Canada.pct]

end Merrillfront.Law.RustTaxes.Returned.Paying
