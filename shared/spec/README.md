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
| `Merrillfront/Account.lean` | A record, a statement of which records make sense, and proofs that two operations keep them that way. |
| `Merrillfront/Implementation.lean` | The `Impl` pattern from the NFA exercise at its smallest: a structure that an implementation can only fill in by supplying proofs. |
| `Merrillfront/Examples.lean` | An invented household, used the way unit tests are used. |

Open a file in an editor with Lean support and put the cursor inside a `by`
block to see what is left to prove at that point.

## What is transcribed and what is new

Transcribed from the Rust, variant for variant: `Country`, `UsState`,
`CaProvince`, `Jurisdiction`, `TaxJurisdiction`, `AccountType`,
`TaxAttribution`, `Account`, `Currency`, and the four classifiers
`IsTaxable`, `IsUnrestrictedFunding`, `dividendTax` and `drainTier`. Each
names its Rust source in a comment.

New in the spec, with no Rust counterpart: `Jurisdiction.country`,
`Jurisdiction.federal`, `TaxJurisdiction.toJurisdiction`, `Account.WellFormed`,
`TaxAttribution.WellFormed`, and every theorem.

Three simplifications:

* Dates are day numbers. The spec only compares them.
* Sets and maps are lists; `WellFormed` rules out repeated members.
* Identifiers are type parameters. The spec never looks inside an id.

## What this does not establish

Nothing here is connected to the Rust yet. The transcriptions were made by
reading the source. If a Rust `match` changes, this spec keeps building and
quietly stops describing the code. The theorems are facts about the
transcription, and they are facts about the Rust only while the two agree.

A proved spec is not model validation. These theorems say the definitions are
consistent with each other, not that they are the right tax treatment.

## Questions the spec raised

Writing `Account.WellFormed` meant deciding things the Rust leaves open. The
account projection in `shared/crates/portfolio/src/projection.rs` currently
accepts all of these:

* a `Closed` event dated before the account opened;
* a second `Closed` event, which overwrites the first closing date;
* a `Retitled` event after the account closed;
* an account, or a retitling, with no legal owners.

The spec proposes two rules: an account has at least one owner, and it does
not close before it opens. Those are proposals for the owner to accept or
change, not descriptions of current behaviour. The spec takes no position on
the second and third bullets.

Two smaller observations:

* Contribution shares must sum to exactly 1 in the spec. The Rust accepts a
  sum within 0.000001 of 1.
* `taxable` is defined twice in the Rust with the same body, and the
  three-variant tax jurisdiction enum is kept identical in two crates by a
  comment. The spec has one definition of each.

## Where this goes

1. **The event fold.** Specify the account projection itself: replaying
   `Opened`, `Closed` and `Retitled` events into a map of accounts, with the
   theorem that every reachable account is well formed. This is the first
   piece where the specification is shorter than the implementation.
2. **Link one Rust function.** Translate `shared/crates/domain` into Lean with
   Charon and Aeneas, as the NFA exercise did, and build an
   `AccountTypeImpl` whose representation is the translated Rust enum. From
   then on a change to the Rust that breaks a classifier breaks the proof.
   This adds Aeneas and Mathlib as dependencies.
3. **Then widen.** Money and lots, where the specifications get much shorter
   than the code: a sale cannot realize more than the lot holds, basis is
   conserved across a transfer, and so on.
