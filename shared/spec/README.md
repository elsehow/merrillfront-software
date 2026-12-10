# Lean specification

A specification of Merrillfront in [Lean 4](https://lean-lang.org), kept as
small as the theorems allow: a definition stays only if a theorem we care
about uses it. Everything here is invented; the example household does not
exist.

The spec is the statement of intent. Rust is to be written against it, not
the other way round.

## Build

```sh
cd shared/spec
lake exe cache get   # once: download prebuilt Mathlib instead of compiling it
lake build
```

`lean-toolchain` pins Lean 4.36.0; `elan` installs it on first use. Two
dependencies are pinned in `lake-manifest.json`: Mathlib, for finite sums
(`∑`) and the `ℕ` notation, and the Aeneas library, the Lean model of Rust
that translated code is written in. A successful build means every theorem
and example was checked. A false claim fails the build.

To regenerate the translated Rust after editing `rust/src/lib.rs`:

```sh
sh rust/extract.sh
```

That needs the `charon` and `aeneas` binaries built from the pinned Aeneas
commit, unpacked at `~/.local/aeneas` or wherever `AENEAS_HOME` points, plus
the Rust nightly named in that bundle's `rust-toolchain` file. The build
itself does not need them: the translation is checked in.

`python3 tools/check.py` does not build the spec yet. Adding it would make a
Lean toolchain and a Mathlib download prerequisites of the development gate.

Each file starts with `module` and `@[expose] public section`. That is
boilerplate this version of Mathlib expects; it says nothing about the ledger.

## What is proved

`Merrillfront/Ledger/Spec.lean` is a cash ledger: accounts hold cents, and a
deposit, a withdrawal or a transfer moves them.

| Claim | Where |
| --- | --- |
| Total cash changes only by what crosses the household's boundary. A transfer never changes it. | `total_deposit`, `total_withdraw`, `total_transfer` |
| An operation is refused exactly when the account it draws on is short. | `withdraw_isSome`, `transfer_isSome` |
| No balance is ever negative. | No theorem: balances are natural numbers, so a negative one cannot be written down. |

The second row matters as much as the first. A ledger that refused every
operation would conserve cash perfectly.

The claims are per operation. Conservation over a sequence follows by applying
them one step at a time; the spec does not state it separately.

`Merrillfront/Ledger/Examples.lean` runs an invented household through a month.

## The Rust that meets it

| File | What it is |
| --- | --- |
| `rust/src/lib.rs` | A ledger in Rust: a `Vec<u64>` of balances, an account named by its index. |
| `Merrillfront/Extracted/Ledger.lean` | That Rust, translated to Lean by Charon and Aeneas. Generated; do not edit. |
| `Merrillfront/Ledger/Contract.lean` | `LedgerImpl`: what any implementation must supply and prove. It names no representation. |
| `Merrillfront/Ledger/Proof.lean` | The proof that the translated Rust is a `LedgerImpl`. |

The contract says each Rust function, run on the Rust form of a spec ledger,
finishes without panicking and returns the Rust form of what the spec
returns. It accepts and refuses exactly when the spec does. So everything
proved about the spec holds for this Rust, and the Rust can be rewritten
freely: if the proof still goes through, it still meets the spec.

Two conditions come with it. The household's total must fit in a `u64`,
because Rust's integers are bounded and the spec's are not. And the proof is
about what Aeneas says the Rust means, so it trusts Charon and Aeneas to
translate faithfully.

## What this does not establish

The Rust proved here is the small ledger in `rust/`. The production code in
`shared/crates` is not connected to the spec.

A proved spec is not model validation. Conservation says no money is invented
or lost, not that any amount is the right one.

## What is left out, on purpose

* **Shares, lots and prices.** Cash only.
* **Opening and closing accounts.** The set of accounts is fixed.
* **An event log.** Operations are functions on balances; there is no record
  of what happened.
* **Currencies.** One unit, whole cents.
* **Who owns an account, its tax wrapper, its jurisdiction.** None of it
  affects conservation. An earlier draft specified these; it is in this
  branch's history at commit `5d5c1d1` for when a theorem needs them.

## What to prove next

In order of value against the cost of stating it:

1. **The ledger conserves value.** Done for cash. Next: shares, so that a sale
   cannot exceed its lot and a purchase turns cash into shares at a price.
2. **Basis is conserved.** Realized gain plus remaining basis equals proceeds
   minus cost, whatever order lots are sold in. A wash sale moves a loss into
   the replacement lot. A spousal rollover leaves Canadian cost base unchanged.
3. **Tax functions are well behaved.** Zero at zero, never decreasing in
   income, and an extra dollar earned never costs more than a dollar.
   Attributed shares of an account's income sum to all of it.
4. **Funding respects policy.** A withdrawal never touches a reserved account,
   and pays the amount asked or reports the shortfall.
5. **Rebalancer output is feasible.** Trades are budget-neutral, never sell
   more than is held, and stay inside permitted accounts.

Not worth attempting in Lean: bit-for-bit agreement of floating-point fast
paths, statistical claims about simulation output, and whether the tax rules
encoded are the law.
