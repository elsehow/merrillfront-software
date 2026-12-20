module

public import Merrillfront.Simulator.Ledger.LotsSellLoop
public import Merrillfront.Simulator.Ledger.LotsSellTail
public import Merrillfront.Simulator.Ledger.LotsReading

/-!
# The sale of the sleeve's lots, as the code does it

`lots::sell` raises cash from the sleeve: it sells lots from the end of the ticket list, each in its
pool's shard, until the units that raise the cash are sold, or all of them. `sell_spec` says what
that does to the shard books. Each lot sold is two operations of its shard's books, a sale that pays
the lot's part of the cash into its holding and a sweep that takes the same cash out again (a shard
holds no cash), so the scripts consist of those two kinds, in pairs. The cash returned is the worth
of all the units sold, rounded once for the whole sleeve, across its pools; the lots' proceeds add
up to exactly it. The rows and tallies the tax code reads are stated from what each lot's sale
changed, for each owner and country. The rows ask for no room: an owner's rows after the sale are
those before with the rows of the lots sold, cut at what a vector holds, which no machine reaches.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Aeneas.Std.Result Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
open Merrillfront.Simulator.Ledger.Year

variable {W : Type}

/-- A sale's script is of the kinds the household's reading of a sale takes: sells, and withdrawals
that sweep what the sells paid. -/
theorem SoldKind.reads {i : ℕ} {op : Books.Op (Fin 2) ℕ Acct ℕ} (kind : SoldKind i op) :
    Reading.SaleKind i op := by
  rcases kind with ⟨_, _, _, _, -, rfl⟩ | ⟨_, _, -, rfl⟩ <;> trivial

/-- **The sale of the sleeve's lots.** Under the invariant, when the caller's test of long holding
answers for every day (`long`), the call returns, and there are shard books `bm` and lots `sold`, in
the order sold across the shards, with:
the shards standing for `bm`, reached from the books before by the scripts of the lots sold, which
consist of sales and their sweeps (`SoldKind`); the invariant again, as many shards, the same pool
for purchases, and every holding titled as it was; the units sold and the cash those of
`LotsContract.sell`, the cash rounded once for the whole sleeve and the lots' proceeds adding up to
exactly it, each lot paid its part after the units sold before it; and the year's rows and tallies
those of what each lot's sale changed for each owner in each country (`changeRow`), at an exchange
rate that is not zero, the rows cut at what a vector holds. -/
theorem sell_spec {T : Type} (TermsInst : books.lots.Terms T) {index : books.lots.Index}
    {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs)
    (cents quote fx : U64) (full : Bool) (terms : T) (gains : Array (Array I64 3#usize) 2#usize)
    (rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize)
    (long : ∀ day, ∃ b, TermsInst.long terms day = .ok b) :
    books.lots.sell saleBook poolBook TermsInst index shards cents quote fx full terms gains rows ⦃ out =>
      ∃ (bm : ℕ → RustSpecBooks 2 W) (sold : List Sold),
        Walk SoldKind out.2.2.1 bs bm (scriptOf sold) (changesOf sold) ∧
        LotsInv out.2.1 out.2.2.1 bm ∧ out.2.2.1.length = shards.length ∧
        out.2.1.purchase_pool = index.purchase_pool ∧
        (∀ i, (bm i).holdings.holding = (bs i).holdings.holding) ∧
        (sold.map (·.shares)).sum = lotsSold full (sleeveTotal bs shards.length) cents.val quote.val ∧
        sleeveTotal bm shards.length =
          sleeveTotal bs shards.length - lotsSold full (sleeveTotal bs shards.length) cents.val quote.val ∧
        out.1.val = lotsWorth (lotsSold full (sleeveTotal bs shards.length) cents.val quote.val) quote.val ∧
        (sold.map (·.proceeds)).sum = out.1.val ∧
        sold.map (·.proceeds) = saleParts (partPaid quote.val) 0 (sold.map fun s => (0, s.shares)) ∧
        (∀ s ∈ sold, s.ticket ∈ index.lots.val ∧ TermsInst.long terms s.ticket.metadata.day = .ok s.long) ∧
        (fx.val ≠ 0 →
          ∀ k, rowsOf out.2.2.2.2 k =
            (rowsOf rows k ++ sold.flatMap fun s => rowsFor fx.val s.changes k).take Usize.max) ∧
        (fx.val ≠ 0 → ∀ i j, cell out.2.2.2.1 i j =
          sold.foldl (fun f s => saleCells fx.val (if s.long then 1 else 0) s.changes f) (cell gains) i j) ⦄ := by
  rw [sell_eq]
  step with units_to_raise_spec as ⟨o, ho⟩
  refine WP.spec_bind
    (Pₘ := fun asked : U64 => asked.val = (unitsToRaiseV cents.val quote.val).getD top) ?_ ?_
  · cases o with
    | none =>
      exact (WP.spec_ok _).mpr (by rw [← ho, Option.map_none, Option.getD_none, max_val, top_eq])
    | some u => exact (WP.spec_ok _).mpr (by rw [← ho]; rfl)
  intro asked askedEq
  step with total_units_spec inv as ⟨held, heldEq⟩
  step with liquidate_sale TermsInst inv asked quote fx full terms gains rows long as
    ⟨left, records1, active1, effects, bm, sold, st, ef, paid, le, whole, limited⟩
  apply WP.spec_mono (sellTail_spec TermsInst inv cents asked held quote fx full terms gains rows
    askedEq heldEq st ef paid le whole limited)
  intro out post
  exact ⟨bm, sold, post⟩

end Merrillfront.Simulator.Ledger.Lots
