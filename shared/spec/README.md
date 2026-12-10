# Lean specification of the core types

A first, deliberately small specification of Merrillfront's simplest types in
[Lean 4](https://lean-lang.org): jurisdictions, account types and accounts. It
says what those types mean and proves a few facts about them. It does not
cover tax rules, simulation or scoring.

Everything here is invented or transcribed from reviewed source. The example
household does not exist.

## Build

```sh
cd shared/spec
lake build
```

`lean-toolchain` pins Lean 4.36.0; `elan` installs it on first use. There are
no other dependencies, so a clean build takes a few seconds. A successful
build means every theorem and example in the spec was checked. A false claim
fails the build.

`python3 tools/check.py` does not build the spec yet. Adding it would make a
Lean toolchain a prerequisite of the development gate on every machine.

## Reading order

| File | What it shows |
| --- | --- |
| `Merrillfront/Jurisdiction.lean` | Enumerations, two functions on them, and the simplest kind of proof: split into cases, compute each. |
| `Merrillfront/AccountType.lean` | Four classifiers that live in four different Rust files, and theorems tying them together. Also where a proposition (`Prop`) meets a computed answer (`Bool`). |
| `Merrillfront/Account.lean` | Types that are well formed by construction: a value that breaks a rule cannot be built. Two updates, and a theorem saying which ones are accepted. |
| `Merrillfront/Implementation.lean` | The `Impl` pattern from the NFA exercise at its smallest: a structure that an implementation can only fill in by supplying proofs. |
| `Merrillfront/Examples.lean` | An invented household, used the way unit tests are used. |

Open a file in an editor with Lean support and put the cursor inside a `by`
block to see what is left to prove at that point.

## Well formed by construction

`Account.lean` has no "is this account valid?" property. Each type carries
proofs of its own rules as fields, so building a value means proving its
rules, and Lean does that automatically for concrete values:

* a `ContributionShare` is a fraction from 0 to 1;
* `Owners` has at least one member and lists nobody twice;
* a split `TaxAttribution` lists nobody twice and its shares sum to exactly 1;
* an `Account` does not close before it opens.

So "this update keeps the account valid" is the update's return type, not a
theorem. What a type cannot say is which inputs an update accepts: a `close`
that refused every date would still type-check. `Account.close_isSome_iff`
closes that gap.

## Where the spec and the Rust differ

The spec is the statement of intent. Where the existing Rust differs, that is
a note about the Rust.

The first two files follow the Rust enums and four of its classifiers variant
for variant, and name the Rust source in comments. `Jurisdiction.country`,
`Jurisdiction.federal`, `TaxJurisdiction.toJurisdiction` and every theorem
have no Rust counterpart.

The account rules are stricter than the Rust. The account projection in
`shared/crates/portfolio/src/projection.rs` currently accepts:

* a `Closed` event dated before the account opened;
* an account, or a retitling, with no legal owners;
* contribution shares that sum to within 0.000001 of 1, where the spec asks
  for exactly 1.

The spec does not yet say what a second `Closed` event or a `Retitled` event
after closing should do. The Rust accepts both. The event fold below has to
decide.

Three simplifications: dates are day numbers, sets are lists without repeats,
and identifiers are type parameters.

## What this does not establish

Nothing here is connected to the Rust yet. If a Rust `match` changes, this
spec keeps building. The theorems are facts about the spec; they become facts
about an implementation only when a proof links the two.

A proved spec is not model validation. These theorems say the definitions are
consistent with each other, not that they are the right tax treatment.

## Where this goes

1. **The event fold.** Specify the account projection itself: replaying
   `Opened`, `Closed` and `Retitled` events into a map of accounts. Its
   return type already says every account it produces is valid; the theorems
   say which logs it accepts. This is the first piece where the specification
   is shorter than the implementation.
2. **Link one Rust function.** Translate `shared/crates/domain` into Lean with
   Charon and Aeneas, as the NFA exercise did, and build an
   `AccountTypeImpl` whose representation is the translated Rust enum. From
   then on a change to the Rust that breaks a classifier breaks the proof.
   This adds Aeneas and Mathlib as dependencies.
3. **Then widen.** Money and lots, where the specifications get much shorter
   than the code: a sale cannot realize more than the lot holds, basis is
   conserved across a transfer, and so on.
