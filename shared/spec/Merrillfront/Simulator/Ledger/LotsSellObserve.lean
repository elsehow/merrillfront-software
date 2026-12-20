module

public import Merrillfront.Simulator.Ledger.LotsSellFits

/-!
# One call of the sale's observer

After each lot sold, the sale's observer does three things with the books as the sale left them: it
refreshes the cached entry of the lot's pool and the totals, it asks the caller whether the lot was
held long, and it records the lot's rows and tallies from the receipt. This file says what one such
call returns: a cache that reads the books after the sale, and the caller's rows and tallies with
those of the lot sold.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Aeneas.Std.Result Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
open Merrillfront.Simulator.Ledger.Year

variable {W : Type}

/-- The observer's call is a refresh of the ticket's pool in the index whose cache the observer
carries, then the caller's answer on whether the lot was held long, then the loop over the
receipt. -/
theorem observe_eq {T : Type} (TermsInst : books.lots.Terms T) (index : books.lots.Index)
    (eff : books.lots.Effects T) (records : Slice books.Books) (t : books.lots.Ticket books.lots.Scheduling)
    (sold : books.Sale) :
    books.lots.Effects.Insts.BooksLotsObserveSTicketSchedulingSaleClause0_Receipt.observe
        saleBook poolBook TermsInst eff records t sold = (do
      let cached ←
        books.lots.refresh poolBook { index with pools := eff.pools, totals := eff.totals } records t.pool
      let b ← TermsInst.long eff.terms t.metadata.day
      let (gains, rows) ←
        books.lots.Effects.Insts.BooksLotsObserveSTicketSchedulingSaleClause0_Receipt.observe_loop
          eff.fx eff.gains eff.rows sold (if b then 1#usize else 0#usize) 0#usize
      ok { eff with pools := cached.pools, totals := cached.totals, gains := gains, rows := rows }) := by
  unfold books.lots.Effects.Insts.BooksLotsObserveSTicketSchedulingSaleClause0_Receipt.observe books.lots.refresh
  rw [Aeneas.Std.bind_assoc]
  refine congrArg _ (funext ?_)
  rintro ⟨entries, back⟩
  simp only [uncurry_apply_pair]
  rw [Aeneas.Std.bind_assoc]
  refine congrArg _ (funext ?_)
  rintro ⟨entries', totals'⟩
  simp only [uncurry_apply_pair, bind_ok]
  refine congrArg _ (funext fun b => ?_)
  cases b <;> simp

/-- The term a sale is recorded under: 1 for a lot held long, 0 for any other. -/
private theorem term_val (b : Bool) : (if b then 1#usize else 0#usize).val = if b then 1 else 0 := by
  cases b <;> simp

/-- **One call of the sale's observer**, after a lot of pool `t.pool` was sold: the cache reads the
books after the sale (`bm'`), and the lot's rows and tallies are recorded from what the sale changed. -/
theorem observe_step {T : Type} (TermsInst : books.lots.Terms T) {index : books.lots.Index}
    {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs)
    (eff : books.lots.Effects T) (after : Slice books.Books) (bm bm' : ℕ → RustSpecBooks 2 W)
    (t : books.lots.Ticket books.lots.Scheduling) (receipt : books.Sale) (changes : Fin 2 → ℕ → Change)
    (cache : CacheAt { index with pools := eff.pools, totals := eff.totals } (poolEntry bm))
    (pools : eff.pools.val.length = index.pools.val.length)
    (ok' : ∀ i raw, after.val[i]? = some raw → ShardOk raw (bm' i))
    (len : after.length = shards.length)
    (inside : t.pool.val < index.pools.val.length)
    (same : ∀ q o, q ≠ t.pool.val → poolEntry bm' q o = poolEntry bm q o)
    (shrink : ∀ p o, sharesIn (poolEntry bm' p o) ≤ sharesIn (poolEntry bs p o) ∧
      basisIn (poolEntry bm' p o) ≤ basisIn (poolEntry bs p o))
    (long : ∃ b, TermsInst.long eff.terms t.metadata.day = .ok b)
    (reports : SaleReports (parts receipt.proceeds) (receipt.costs.val.map parts) changes)
    (once : ((parts receipt.proceeds).map (·.1)).Nodup)
    (people : ∀ x ∈ parts receipt.proceeds, x.1 < 2)
    (samePeople : ∀ c ∈ receipt.costs.val, (parts c).map (·.1) = (parts receipt.proceeds).map (·.1))
    (room : ∀ k, k < 2 → (rowsOf eff.rows k).length < Usize.max) :
    books.lots.Effects.Insts.BooksLotsObserveSTicketSchedulingSaleClause0_Receipt.observe
        saleBook poolBook TermsInst eff after t receipt ⦃ eff' =>
      eff'.fx = eff.fx ∧ eff'.terms = eff.terms ∧ eff'.pools.val.length = eff.pools.val.length ∧
      CacheAt { index with pools := eff'.pools, totals := eff'.totals } (poolEntry bm') ∧
      (∀ k, k < 2 → (rowsOf eff'.rows k).length ≤ (rowsOf eff.rows k).length + 1) ∧
      ∃ b, TermsInst.long eff.terms t.metadata.day = .ok b ∧
        (eff.fx.val ≠ 0 → ∀ k, rowsOf eff'.rows k = rowsOf eff.rows k ++ rowsFor eff.fx.val changes k) ∧
        (eff.fx.val ≠ 0 → ∀ i j, cell eff'.gains i j =
          saleCells eff.fx.val (if b then 1 else 0) changes (cell eff.gains) i j) ⦄ := by
  obtain ⟨b, answer⟩ := long
  have two : receipt.costs.val.length = 2 := by simpa using reports.1
  have inside' : t.pool.val < eff.pools.val.length := by rw [pools]; exact inside
  have routed : ∀ p, p < eff.pools.val.length → p / 8 < after.length := fun p lt => by
    rw [len]
    exact inv.routed p (pools ▸ lt)
  have fits : ∀ o, o < 2 →
      ∑ p : Fin eff.pools.val.length, sharesIn (poolEntry bm' p o) ≤ U64.max ∧
        ∑ p : Fin eff.pools.val.length, basisIn (poolEntry bm' p o) ≤ U64.max := by
    intro o lt
    have { cache := before, .. } := inv
    have units := before.units o lt
    have cost := before.cost o lt
    rw [← pools] at units cost
    exact ⟨le_trans (Finset.sum_le_sum fun p _ => (shrink p o).1) (by rw [← units]; scalar_tac),
      le_trans (Finset.sum_le_sum fun p _ => (shrink p o).2) (by rw [← cost]; scalar_tac)⟩
  rw [observe_eq TermsInst index]
  step with refresh_spec_at { index with pools := eff.pools, totals := eff.totals } after bm' (poolEntry bm)
    (poolEntry bm') t.pool cache ok' routed inside' same (fun _ => rfl) (fun o lt => (fits o lt).1)
    (fun o lt => (fits o lt).2) as ⟨cached, _, _, _, kept, cache'⟩
  rw [answer, bind_ok]
  step with observe_loop_spec eff.fx eff.gains eff.rows receipt (if b then 1#usize else 0#usize)
    (by rw [term_val]; split <;> omega) two people (fun c mem => samePeople c mem ▸ once)
    (fun k lt => by have one := parts_of_one once k; have space := room k lt; omega) as ⟨gains, rows, cells, grown⟩
  refine ⟨kept, ⟨cache'.entries, cache'.units, cache'.cost⟩, fun k _ => ?_, fun ne k => ?_, fun ne i j => ?_⟩
  · have fewer := (List.monotone_filter_right (parts receipt.proceeds)
      (p := fun x => x.1 = k ∧ partRow eff.fx.val receipt x ≠ (0, 0)) (q := fun x => x.1 = k)
      fun _ keep => decide_eq_true (of_decide_eq_true keep).1).length_le
    have one := parts_of_one once k
    rw [grown k, List.length_append, List.length_map]
    omega
  · rw [grown k, rows_of_changes reports once samePeople k (Or.inr ne), rowsFor]
  · rw [cells i j, cells_of_changes reports once samePeople ne, term_val]

end Merrillfront.Simulator.Ledger.Lots
