module

public import Merrillfront.Simulator.Ledger.LotsSellState
public import Merrillfront.Simulator.Ledger.LotsSellRows
public import Merrillfront.Simulator.Ledger.LotsRefresh

/-!
# The observer's side of a sale's state

A sale of the lots returns whenever the caller's test of long holding answers. While it runs, its
observer keeps the cache of the index reading the books as the sales leave them, and collects the rows and
tallies of the lots sold. The rows ask for no room: an owner's rows are the caller's with those of the
lots sold, cut at what a vector holds, which no machine reaches.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Aeneas.Std.Result Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
open Merrillfront.Simulator.Ledger.Year

variable {W : Type}

/-- The rows of term `t` one lot's sale, recorded under `term`, gives owner `k`: one row of its term,
unless it is zero. -/
def rowsFor (fx term : ℕ) (ch : Fin 2 → ℕ → Change) (k t : ℕ) : List (List ℤ) :=
  if t = term then
    if changeRow fx ch k = (0, 0) then [] else [[(changeRow fx ch k).1, (changeRow fx ch k).2]]
  else []

/-- The observer's state while the sale runs, when the lots `sold` are sold and the books are `bm`:
its cache reads those books, and its rows and tallies are those the caller gave with the rows of the
lots sold after them, in the order sold, the rows cut at what a vector holds. The rows are stated
from what each sale changed at an exchange rate that is not zero: at a zero rate the code prices a
part's Canadian proceeds at the largest amount, which the changes of an owner the lot does not name
would not show. -/
structure SaleEff {T : Type} (TermsInst : books.lots.Terms T) (index : books.lots.Index)
    (fx : U64) (terms : T) (gains : Array (Array I64 3#usize) 2#usize)
    (rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize) (bm : ℕ → RustSpecBooks 2 W)
    (sold : List Sold) (eff : books.lots.Effects T) : Prop where
  rate : eff.fx = fx
  test : eff.terms = terms
  pools : eff.pools.val.length = index.pools.val.length
  /-- The cached entries and totals are the books'. -/
  cache : CacheAt { index with pools := eff.pools, totals := eff.totals } (poolEntry bm)
  /-- Each owner's rows of each term: the caller's, then one for each lot sold of the term whose row is
  not zero, cut at what a vector holds. -/
  collected : fx.val ≠ 0 →
    ∀ k t, rowsOf eff.rows k t = (rowsOf rows k t ++
      sold.flatMap fun s => rowsFor fx.val (if s.long then 1 else 0) s.changes k t).take Usize.max
  /-- The tallies: the caller's, with each lot sold recorded in turn. -/
  tallied : fx.val ≠ 0 → ∀ i j, cell eff.gains i j =
    sold.foldl (fun f s => saleCells fx.val (if s.long then 1 else 0) s.changes f) (cell gains) i j
  /-- Each lot sold is a ticket of the sleeve, with the caller's answer on how long it was held. -/
  longs : ∀ s ∈ sold, s.ticket ∈ index.lots.val ∧ TermsInst.long terms s.ticket.metadata.day = .ok s.long

end Merrillfront.Simulator.Ledger.Lots
