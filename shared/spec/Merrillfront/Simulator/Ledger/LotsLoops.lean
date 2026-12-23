module

public import Merrillfront.Simulator.Ledger.LotsTickets

/-!
# The two loops over a death's tickets

Each ticket is visited once, in list order. After the first `i` tickets the books are `bm`, reached
from the books before the death by the scripts `e`; the lots of those tickets, and no others, are
passed; the ticket vector differs from the index's only in the cost and day of visited tickets.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Aeneas.Std.Result Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

variable {W : Type} {D : Target}

/-- The lot a ticket stands for: its shard, holding and slot. -/
def tripleOf (t : books.lots.Ticket books.lots.Scheduling) : ℕ × Acct × ℕ :=
  (t.pool.val / 8, Acct.of t.holding, t.slot.val)

/-- The lots of the first `i` tickets of a list. -/
def Done (L : List (books.lots.Ticket books.lots.Scheduling)) (i : ℕ) : Set (ℕ × Acct × ℕ) :=
  {x | ∃ j, j < i ∧ ∃ t, L[j]? = some t ∧ x = tripleOf t}

theorem done_succ {L : List (books.lots.Ticket books.lots.Scheduling)} {i : ℕ}
    {t : books.lots.Ticket books.lots.Scheduling} (h : L[i]? = some t) :
    Done L (i + 1) = insert (tripleOf t) (Done L i) := by
  ext x
  simp only [Done, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨j, hj, u, hu, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact Or.inr ⟨j, hj, u, hu, rfl⟩
    · rw [h] at hu; cases hu; exact Or.inl rfl
  · rintro (rfl | ⟨j, hj, u, hu, rfl⟩)
    · exact ⟨i, by omega, t, h, rfl⟩
    · exact ⟨j, by omega, u, hu, rfl⟩

/-- No lot has two tickets, so the ticket about to be visited is not among those visited. -/
theorem triple_notin {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {i : ℕ} {t : books.lots.Ticket books.lots.Scheduling}
    (h : index.lots.val[i]? = some t) : tripleOf t ∉ Done index.lots.val i := by
  rintro ⟨j, hj, u, hu, he⟩
  obtain ⟨hi, ht'⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨hju, hu'⟩ := List.getElem?_eq_some_iff.mp hu
  have := List.pairwise_iff_getElem.mp inv.distinct j i hju hi hj
  rw [hu', ht'] at this
  simp only [tripleOf, Prod.mk.injEq, Acct.of, Fin.mk.injEq] at he
  omega

/-- The state of a loop over the tickets, after the first `i`. -/
structure TickState (index : books.lots.Index) (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W)
    (died heir : Usize) (steps : Array (Option books.lots.Step) 3#usize) (D : Target)
    (v2 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling))
    (recs : Slice books.Books) (i : ℕ) (k0 : ℕ → Fin 2 → ℕ → Change) (bm : ℕ → RustSpecBooks 2 W)
    (e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)) (k : ℕ → Fin 2 → ℕ → Change) : Prop where
  bi : BooksInv shards bs died.val heir.val index.pools.val.length D (Done index.lots.val i) recs bm e k
  le : i ≤ index.lots.val.length
  len : v2.val.length = index.lots.val.length
  rest : ∀ j, i ≤ j → v2.val[j]? = index.lots.val[j]?
  fields : ∀ (j : ℕ) (t : books.lots.Ticket books.lots.Scheduling), index.lots.val[j]? = some t → ∃ t' : books.lots.Ticket books.lots.Scheduling,
    v2.val[j]? = some t' ∧ t'.holding = t.holding ∧ t'.slot = t.slot ∧ t'.pool = t.pool ∧
      t'.metadata.entered = t.metadata.entered ∧
      t'.metadata.day.val = if j < i then restarted (stepOf steps (Acct.of t.holding)) t.metadata.day.val
        else t.metadata.day.val
  gain : ∀ n, (k n 1 died.val).gain = (k0 n 1 died.val).gain

/-- **One visit** moves the state from ticket `i` to ticket `i + 1`. -/
theorem tick_step {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {died heir : Usize} (hd : died.val < 2) (hheir : heir.val = 1 - died.val)
    {quote fx : U64} (fits : PassFits index shards.length bs died.val quote.val fx.val)
    (steps : Array (Option books.lots.Step) 3#usize)
    (hU : ∀ n a s, D.lot n a s = lotCost (bs n) heir.val died.val quote.val a s (stepShare steps a))
    {v2 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)} {recs : Slice books.Books}
    {bm : ℕ → RustSpecBooks 2 W} {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)}
    {k k0 : ℕ → Fin 2 → ℕ → Change} {i : Usize}
    (st : TickState index shards bs died heir steps D v2 recs i.val k0 bm e k) (hi : i.val < index.lots.val.length)
    {t : books.lots.Ticket books.lots.Scheduling} (hv : v2.val[i.val]? = some t) :
    tickBody died steps quote heir v2 recs i t ⦃ out =>
      ∃ bm' e' k', TickState index shards bs died heir steps D out.1 out.2 (i.val + 1) k0 bm' e' k' ⦄ := by
  have ht : index.lots.val[i.val]? = some t := by rw [← st.rest i.val le_rfl]; exact hv
  have ht' : t ∈ index.lots.val := List.mem_of_getElem? ht
  refine WP.spec_mono (tickBody_spec inv hd hheir fits steps hU st.bi v2 i t hv ht' (triple_notin inv ht)) ?_
  rintro ⟨v', r'⟩ ⟨bm', e', k', bi', hg, lenv, others, t', ht2, h1, h2, h3, h4, h5⟩
  refine ⟨bm', e', k', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [done_succ ht]; exact bi'
  · omega
  · exact lenv.trans st.len
  · intro j hj
    exact (others j (by omega)).trans (st.rest j (by omega))
  · intro j u hu
    by_cases hji : j = i.val
    · subst hji
      rw [ht] at hu; cases hu
      exact ⟨t', ht2, h1, h2, h3, h4, by simp [h5]⟩
    · obtain ⟨u', hu', r1, r2, r3, r4, r5⟩ := st.fields j u hu
      refine ⟨u', (others j hji).trans hu', r1, r2, r3, r4, ?_⟩
      rw [r5]
      by_cases lt : j < i.val
      · simp [lt, show j < i.val + 1 by omega]
      · simp [lt, show ¬ j < i.val + 1 by omega]
  · intro n; exact (hg n).trans (st.gain n)

/-- The state before any ticket is visited. -/
theorem TickState.start {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    {died heir : Usize} {steps : Array (Option books.lots.Step) 3#usize} {recs : Slice books.Books} {bm : ℕ → RustSpecBooks 2 W}
    {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k : ℕ → Fin 2 → ℕ → Change}
    (bi : BooksInv shards bs died.val heir.val index.pools.val.length D ∅ recs bm e k) :
    TickState index shards bs died heir steps D index.lots recs 0 k bm e k := by
  have none : Done index.lots.val 0 = ∅ := by
    ext x
    simp [Done]
  exact ⟨none ▸ bi, Nat.zero_le _, rfl, fun _ _ => rfl, fun _ t h => ⟨t, h, rfl, rfl, rfl, rfl, by simp⟩,
    fun _ => rfl⟩

/-- **Every ticket after the walk is a ticket of the index, its day restarted** as its holding's step
says (`restarted`). -/
theorem TickState.mem_restarted {index : books.lots.Index} {shards : Slice books.Books}
    {bs : ℕ → RustSpecBooks 2 W} {died heir : Usize} {steps : Array (Option books.lots.Step) 3#usize}
    {v2 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)} {recs : Slice books.Books}
    {bm : ℕ → RustSpecBooks 2 W} {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k k0 : ℕ → Fin 2 → ℕ → Change}
    (st : TickState index shards bs died heir steps D v2 recs index.lots.val.length k0 bm e k) :
    ∀ t' ∈ v2.val, ∃ t ∈ index.lots.val, t'.holding = t.holding ∧ t'.slot = t.slot ∧ t'.pool = t.pool ∧
      t'.metadata.day.val = restarted (stepOf steps (Acct.of t.holding)) t.metadata.day.val := by
  intro t' mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  have hj' : j < index.lots.val.length := by rw [← st.len]; exact hj
  obtain ⟨u, hu, h1, h2, h3, -, h5⟩ := st.fields j (index.lots.val[j]) (List.getElem?_eq_getElem hj')
  rw [List.getElem?_eq_getElem hj] at hu
  cases hu
  exact ⟨_, List.getElem_mem hj', h1, h2, h3, by rw [h5]; simp [hj']⟩

/-- **The first loop over the tickets** (after a deemed sale: the tickets are the index's). -/
theorem pass_loop1_spec {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {died heir : Usize} (hd : died.val < 2) (hheir : heir.val = 1 - died.val)
    {quote fx : U64} (fits : PassFits index shards.length bs died.val quote.val fx.val)
    (steps : Array (Option books.lots.Step) 3#usize)
    (hU : ∀ n a s, D.lot n a s = lotCost (bs n) heir.val died.val quote.val a s (stepShare steps a))
    {recs : Slice books.Books}
    {bm : ℕ → RustSpecBooks 2 W} {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k : ℕ → Fin 2 → ℕ → Change}
    (bi : BooksInv shards bs died.val heir.val index.pools.val.length D ∅ recs bm e k) :
    books.lots.pass_loop1 inheritBook index.lots recs died steps quote heir 0#usize ⦃ out =>
      ∃ bm' e' k', TickState index shards bs died heir steps D out.1 out.2 index.lots.val.length k bm' e' k' ⦄ := by
  unfold books.lots.pass_loop1
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling) × Slice books.Books × Usize) =>
      index.lots.val.length - x.2.2.val)
    (inv := fun (x : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling) × Slice books.Books × Usize) =>
      ∃ bm' e' k', TickState index shards bs died heir steps D x.1 x.2.1 x.2.2.val k bm' e' k')
  · rintro ⟨v2, r2, i⟩ ⟨bm', e', k', st⟩
    dsimp only at st ⊢
    rw [body_eq_tickBody]
    dsimp only
    split
    · rename_i lt
      have lt' : i.val < v2.val.length := by
        simpa [alloc.vec.Vec.len] using (UScalar.lt_equiv _ _).mp lt
      have hi : i.val < index.lots.val.length := by rw [← st.len]; exact lt'
      step with alloc.vec.Vec.index_usize_spec v2 i (by simpa using lt') as ⟨t, ht⟩
      have hv : v2.val[i.val]? = some t := by rw [ht]; exact List.getElem?_eq_getElem lt'
      step with tick_step inv hd hheir fits steps hU st hi hv as ⟨v', r', bm2, e2, k2, st2⟩
      step as ⟨i3, hi3⟩
      refine ⟨⟨bm2, e2, k2, ?_⟩, ?_⟩
      · rw [hi3]; exact st2
      · rw [hi3]; omega
    · rename_i nlt
      have : ¬ i.val < v2.val.length := by
        simpa [alloc.vec.Vec.len] using fun h => nlt ((UScalar.lt_equiv _ _).mpr h)
      have := st.len
      have := st.le
      refine (WP.spec_ok _).mpr ⟨bm', e', k', ?_⟩
      have hh : i.val = index.lots.val.length := by omega
      rw [← hh]; exact st
  · exact ⟨bm, e, k, TickState.start bi⟩

/-- **The ticket loop of the pass without a deemed sale**: the same walk, over the index itself. -/
theorem pass_loop3_spec {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {died heir : Usize} (hd : died.val < 2) (hheir : heir.val = 1 - died.val)
    {quote fx : U64} (fits : PassFits index shards.length bs died.val quote.val fx.val)
    (steps : Array (Option books.lots.Step) 3#usize)
    (hU : ∀ n a s, D.lot n a s = lotCost (bs n) heir.val died.val quote.val a s (stepShare steps a))
    {recs : Slice books.Books}
    {bm : ℕ → RustSpecBooks 2 W} {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k : ℕ → Fin 2 → ℕ → Change}
    (bi : BooksInv shards bs died.val heir.val index.pools.val.length D ∅ recs bm e k) :
    books.lots.pass_loop3 inheritBook index recs died steps quote heir 0#usize ⦃ out =>
      out.2.1 = index.pools ∧ out.2.2.1 = index.totals ∧ out.2.2.2.1 = index.purchase_pool ∧
        out.2.2.2.2.1 = index.received ∧
        ∃ bm' e' k', TickState index shards bs died heir steps D out.1 out.2.2.2.2.2 index.lots.val.length k bm' e' k' ⦄ := by
  unfold books.lots.pass_loop3
  apply loop.spec_decr_nat
    (measure := fun (x : books.lots.Index × Slice books.Books × Usize) => index.lots.val.length - x.2.2.val)
    (inv := fun (x : books.lots.Index × Slice books.Books × Usize) =>
      ∃ v2 bm' e' k', x.1 = { index with lots := v2 } ∧
        TickState index shards bs died heir steps D v2 x.2.1 x.2.2.val k bm' e' k')
  · rintro ⟨idx, r2, i⟩ ⟨v2, bm', e', k', rfl, st⟩
    dsimp only at st ⊢
    rw [body3_eq_tickBody]
    dsimp only
    split
    · rename_i lt
      have lt' : i.val < v2.val.length := by
        simpa [alloc.vec.Vec.len] using (UScalar.lt_equiv _ _).mp lt
      have hi : i.val < index.lots.val.length := by rw [← st.len]; exact lt'
      step with alloc.vec.Vec.index_usize_spec v2 i (by simpa using lt') as ⟨t, ht⟩
      have hv : v2.val[i.val]? = some t := by rw [ht]; exact List.getElem?_eq_getElem lt'
      step with tick_step inv hd hheir fits steps hU st hi hv as ⟨v', r', bm2, e2, k2, st2⟩
      step as ⟨i3, hi3⟩
      refine ⟨⟨v', bm2, e2, k2, rfl, ?_⟩, ?_⟩
      · rw [hi3]; exact st2
      · rw [hi3]; omega
    · rename_i nlt
      have : ¬ i.val < v2.val.length := by
        simpa [alloc.vec.Vec.len] using fun h => nlt ((UScalar.lt_equiv _ _).mpr h)
      have := st.len
      have := st.le
      have hh : i.val = index.lots.val.length := by omega
      refine (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, bm', e', k', ?_⟩
      rw [← hh]; exact st
  · exact ⟨index.lots, bm, e, k, rfl, TickState.start bi⟩

end Merrillfront.Simulator.Ledger.Lots
