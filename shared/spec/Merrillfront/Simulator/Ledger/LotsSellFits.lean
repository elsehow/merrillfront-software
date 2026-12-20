module

public import Merrillfront.Simulator.Ledger.LotsSellState
public import Merrillfront.Simulator.Ledger.LotsSellRows
public import Merrillfront.Simulator.Ledger.LotsRefresh

/-!
# The range a sale of the sleeve's lots needs, and the observer's side of its state

`lots::sell` returns whenever the caller's test of long holding answers and the year's sale rows have
room for one row for every lot held. While it runs, its observer keeps the cache of the index reading
the books as the sales leave them, and collects the rows and tallies of the lots sold.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Aeneas.Std.Result Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
open Merrillfront.Simulator.Ledger.Year

variable {W : Type}

/-- **The range a sale needs.** -/
structure SellFits {T : Type} (TermsInst : books.lots.Terms T) (terms : T) (index : books.lots.Index)
    (rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) : Prop where
  /-- The caller's test of whether a lot was held long answers for every day. -/
  long : ∀ day, ∃ b, TermsInst.long terms day = .ok b
  /-- Each owner's sale rows have room for one more row for every lot held. -/
  room : ∀ k, k < 2 → (rowsOf rows k).length + index.lots.val.length ≤ Usize.max

/-- The rows one lot's sale gives owner `k`: one row, unless it is zero. -/
def rowsFor (fx : ℕ) (ch : Fin 2 → ℕ → Change) (k : ℕ) : List (List ℤ) :=
  if changeRow fx ch k = (0, 0) then [] else [[(changeRow fx ch k).1, (changeRow fx ch k).2]]

/-- Every one of the first `n` tickets names the lot it named before the sale, untouched. -/
def Whole (index : books.lots.Index) (bs bm : ℕ → RustSpecBooks 2 W) (n : ℕ) : Prop :=
  ∀ t ∈ index.lots.val.take n,
    ((bm (t.pool.val / 8)).holdings.lots (Acct.of t.holding))[t.slot.val]? =
      ((bs (t.pool.val / 8)).holdings.lots (Acct.of t.holding))[t.slot.val]?

/-- The observer's state while the sale runs, when the lots `sold` are sold and the books are `bm`:
its cache reads those books, and its rows and tallies are those the caller gave with the rows of the
lots sold after them, in the order sold. The rows are stated from what each sale changed at an
exchange rate that is not zero: at a zero rate the code prices a part's Canadian proceeds at the
largest amount, which the changes of an owner the lot does not name would not show. -/
structure SaleEff {T : Type} (TermsInst : books.lots.Terms T) (index : books.lots.Index)
    (bs : ℕ → RustSpecBooks 2 W) (fx : U64) (terms : T) (gains : Array (Array I64 3#usize) 2#usize)
    (rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) (n : ℕ) (bm : ℕ → RustSpecBooks 2 W)
    (sold : List Sold) (eff : books.lots.Effects T) : Prop where
  rate : eff.fx = fx
  test : eff.terms = terms
  pools : eff.pools.val.length = index.pools.val.length
  /-- The cached entries and totals are the books'. -/
  cache : CacheAt { index with pools := eff.pools, totals := eff.totals } (poolEntry bm)
  /-- Each owner's rows: the caller's, then one for each lot sold whose row is not zero. -/
  collected : fx.val ≠ 0 →
    ∀ k, rowsOf eff.rows k = rowsOf rows k ++ sold.flatMap fun s => rowsFor fx.val s.changes k
  /-- The tallies: the caller's, with each lot sold recorded in turn. -/
  tallied : fx.val ≠ 0 → ∀ i j, cell eff.gains i j =
    sold.foldl (fun f s => saleCells fx.val (if s.long then 1 else 0) s.changes f) (cell gains) i j
  /-- Each lot sold is a ticket of the sleeve, with the caller's answer on how long it was held. -/
  longs : ∀ s ∈ sold, s.ticket ∈ index.lots.val ∧ TermsInst.long terms s.ticket.metadata.day = .ok s.long
  /-- While no kept lot has been sold in part, the rows have room for a row for each of them. -/
  room : Whole index bs bm n → ∀ k, k < 2 → (rowsOf eff.rows k).length + n ≤ Usize.max

end Merrillfront.Simulator.Ledger.Lots
