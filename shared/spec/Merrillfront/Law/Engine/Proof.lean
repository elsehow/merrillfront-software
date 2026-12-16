module

public import Merrillfront.Law.Engine.Contract
public import Merrillfront.Law.Engine.Proof.CanadaClaims
public import Merrillfront.Law.Engine.Proof.USElections
public import Merrillfront.Law.Engine.Proof.Year
public import Merrillfront.Law.Engine.Proof.Basis
public import Merrillfront.Law.Engine.Proof.Sales
public import Merrillfront.Law.Engine.Proof.SalesAnnual
public import Merrillfront.Law.Engine.Proof.SalesAllocation

/-!
# The Rust tax engine meets the specification

`Law/Extracted/Taxes.lean` is the Aeneas translation of `taxes/src/returns.rs`
and the modules it calls. The files under `Proof/` prove each of its functions
does what the specification's does; this one packages them as a `TaxImpl`
(`Contract.lean`).

**What is proved** (`taxImpl`): the Rust input is read field for field
(`RustTaxes.input`), and means something exactly when it is valid
(`RustTaxes.InputValid`: rates at most 100%, dates that are days, every person
it names among the people, each carryover ten years long, the minimum
tax's seven and the gifts' five, every gain above `i128`'s least). For a valid input that is
small enough (`Engine.Input.Small`), and every household and law of the year
it describes (`Engine.Input.Describes`), `taxes.returns.assess` finishes
without panicking, and its result reads exactly (`RustTaxes.OutputValid`:
every person it names among the people, every list as long as the reading
expects, no member's year clamped) as the year the specification assesses
(`Engine.Input.assess`): its returns in both countries (`Returns.of`), the
refund of the year before's US tax, the bases of the next year's
instalments, and what each person carries out (`RustTaxes.assess_spec`).

The sale-aware common-unit and native projections also have annual filing
theorems. They read the disposition summaries, source assignments, treaty
credits, and Canadian payments from the prepared rows, and prove that the
group allocator applies the modeled weights before filing. Their preparation
contract assumes a successful per-person pass and specifies the payment
model and bounds needed by allocation and filing.

**What it relies on**: the Aeneas model of Rust's integers, vectors and loops
(`Aeneas.Std`), and the translation being faithful to the Rust; Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`); nothing else.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.Engine

open Classical in
/-- **The Rust tax engine, as an implementation of the specification's.** -/
noncomputable def taxImpl : TaxImpl taxes.returns.Input taxes.returns.Assessed where
  run := taxes.returns.assess
  input x := if RustTaxes.InputValid x then some (RustTaxes.input x) else none
  output e a := if RustTaxes.OutputValid e.people a then some (RustTaxes.assessed e.people a) else none
  meets x e hx hs g us ca hd := by
    by_cases hv : RustTaxes.InputValid x
    · simp only [hv, ↓reduceIte, Option.some.injEq] at hx
      subst hx
      apply WP.spec_mono (RustTaxes.assess_spec hv hs hd)
      rintro a ⟨h1, h2⟩
      show (if RustTaxes.OutputValid x.people.length a then some (RustTaxes.assessed x.people.length a) else none) =
        some ((RustTaxes.input x).assess g us ca)
      simp only [h2, ↓reduceIte]
      exact congrArg some h1
    · simp [hv] at hx

end Merrillfront.Law.Engine
