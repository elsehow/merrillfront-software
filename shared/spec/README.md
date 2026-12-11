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

`Merrillfront/Ledger/Spec.lean` is a ledger of cash and lots. Accounts hold
cents and lots; a lot is some shares that arrived together and their basis:
what was paid for them, or what a rule says it is if they were not bought. A lot always has shares: `Lot` carries a proof that it
does, so an empty one cannot be written down. A deposit, a withdrawal or a
transfer moves cash. A receipt takes in a lot that was not bought: inherited,
given, or moved in from elsewhere. A purchase pays cash and then receives a
lot whose basis is what was paid. A sale sells shares out of one lot and
reports their basis.

| Claim | Where |
| --- | --- |
| Total cash changes only by the amount deposited, withdrawn, paid or received. A transfer or a receipt of a lot never changes it. | `totalCash_deposit`, `_withdraw`, `_transfer`, `_receive`, `_buy`, `_sell` |
| Basis enters through a receipt, and equals the basis stated, or through a purchase, and equals the cash paid. So a purchase leaves cash plus basis unchanged. | `totalBasis_receive`, `totalBasis_buy`, `buy_conserves` |
| Basis leaves only through a sale and equals the basis that sale reports. Rounding loses none of it. | `totalBasis_sell` |
| A receipt or a purchase adds exactly its shares; a sale removes exactly the shares sold. | `totalShares_receive`, `totalShares_buy`, `totalShares_sell` |
| Moving cash never touches a lot. | `lots_deposit`, `lots_withdraw`, `lots_transfer` |
| An operation is refused exactly when the cash or the shares are not there. | `withdraw_isSome`, `transfer_isSome`, `receive_isSome`, `buy_isSome`, `sell_isSome` |
| Nothing held is ever negative, and no lot is empty. | No theorem: neither can be written down. |

The acceptance row matters as much as the others. A ledger that refused every
operation would conserve everything perfectly.

The claims are per operation. Conservation over a sequence follows by applying
them one step at a time; the spec does not state it separately.

Two choices in the spec are worth knowing:

* **Rounding.** Selling part of a lot reports that proportion of its basis,
  rounded down to a cent, and the lot keeps whatever the sale did not take.
  Rounding each side on its own would lose a cent now and then.
* **A lot keeps its number.** Each account has one slot per lot it ever took
  in, in order, holding what is left of it: a lot, or nothing once it is all
  sold. A sale names the slot, so selling one out never renumbers the others.
* **A receipt's basis is given, not worked out.** Which rule sets it (stepped
  up at death, carried over from a giver or a spouse) is outside the ledger.
  The ledger proves only that the basis stated is the basis recorded.

`Merrillfront/Ledger/Examples.lean` runs an invented household through a
month, two purchases and two sales.

## The Rust that meets it

| File | What it is |
| --- | --- |
| `rust/src/lib.rs` | The ledger in Rust: cash in a `Vec<u64>`, a `Vec<Option<Lot>>` of purchases per account, an account named by its index. |
| `Merrillfront/Extracted/Ledger.lean` | That Rust, translated to Lean by Charon and Aeneas. Generated; do not edit. |
| `Merrillfront/Ledger/Contract.lean` | `LedgerImpl`: what any implementation must supply and prove. It names no representation. |
| `Merrillfront/Ledger/Proof.lean` | The proof that the translated Rust is a `LedgerImpl`. |

The contract has the implementer say when a Rust ledger stands for a spec
ledger. Each Rust function, run on a ledger that stands for a spec ledger,
must finish without panicking and return one that stands for what the spec
returns. It accepts and refuses exactly when the spec does, and a sale reports
the same basis. The empty ledger must be representable, so the claims are not
empty. Everything proved about the spec therefore holds for this Rust, and the
Rust can be rewritten freely: if the proof still goes through, it still meets
the spec.

Conditions come with it, because Rust's integers are bounded and the spec's
are not. Deposits, transfers and sales need the household's cash to fit in a
`u64` afterwards. A receipt or a purchase needs the account to have fewer
slots than a `usize` can count. And the proof is about what Aeneas says the Rust means, so
it trusts Charon and Aeneas to translate faithfully.

## How the production code compares

`shared/crates/portfolio/tests/spec_ledger_agreement.rs` feeds the same
invented operations to the proved ledger and to the production
`HoldingsProjection`, and compares them after every step: which operations
each accepts, every account's cash, every lot's shares and basis, and the
basis of each sale. Run it with `cargo test -p portfolio --test
spec_ledger_agreement` from `shared/`.

This is a test, not a proof. It covers the sequences it generates, on amounts
where the two models can be compared exactly: whole cents, whole shares, and
purchases that cost a whole number of cents per share. The projection gives a
lot a basis per share and the spec gives it one total, so outside those
amounts the two round differently and the test says nothing.

On those amounts the two agree.

They did not at first. The comparison found the projection accepting things
the spec refuses, and the projection was changed to refuse them too:

| The projection used to accept | What happened |
| --- | --- |
| A purchase the account cannot pay for | The account's cash went negative. |
| A purchase of no shares | A lot with nothing in it was recorded. |
| A sale of no shares | Nothing changed. |
| A negative amount, quantity or price | A negative withdrawal added cash; a sale of a negative number of shares added shares and took cash. |

The last row is outside the comparison, because the spec's amounts cannot be
negative; it has its own test. Before the change, the whole workspace suite
was run with each of these cases logged. Only the `portfolio` crate's own
fixtures reached any of them, by buying without contributing first.

That run used invented inputs. An event log written before the change could
still hold one of these events, and the projection would now refuse to replay
it. Nothing here checks for that.

The projection has no event for a lot that was not bought, so `receive` is not
part of the comparison. Read, not tested: the plan loader seeds an opening
position as a contribution followed by purchases, and sizes the contribution
so that the account's `balance` ends up equal to the market value of its lots.
So `balance` in the projection is not only cash, which the spec's `cash` is.

## What this does not establish

The Rust proved here is the small ledger in `rust/`. The production code in
`shared/crates` is compared with it by test, not proved against it.

A proved spec is not model validation. Conservation says no money is invented
or lost, not that any amount is the right one.

## What is left out, on purpose

* **What a lot is a lot of.** A lot does not name its fund, so share totals
  add across funds. Nothing proved so far depends on telling them apart.
* **Prices.** A purchase and a sale are told the cash amount; the spec does
  not know where it came from.
* **Moving lots between accounts.** Only cash transfers. A lot can arrive from
  outside the household, but not move within it.
* **A basis that depends on the outcome.** A lot has one basis. A US gift whose
  basis for a loss differs from its basis for a gain cannot be recorded.
* **Opening and closing accounts.** The set of accounts is fixed.
* **An event log.** Operations are functions on the ledger; there is no record
  of what happened.
* **Currencies.** One unit, whole cents.
* **Who owns an account, its tax wrapper, its jurisdiction.** None of it
  affects conservation. An earlier draft specified these; it is in this
  branch's history at commit `5d5c1d1` for when a theorem needs them.

## What to prove next

In order of value against the cost of stating it:

1. **The ledger conserves value.** Done for cash, shares and basis.
2. **Basis is conserved.** Done per operation, including lots received with a
   stated basis. Still to state: the rules that set that basis, and realized gain
   over a whole history equals proceeds minus cost, whatever order lots are
   sold in. A wash sale moves a loss into the replacement lot. A spousal
   rollover leaves Canadian cost base unchanged.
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
