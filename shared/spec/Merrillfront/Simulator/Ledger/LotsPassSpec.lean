module

public import Merrillfront.Simulator.Ledger.LotsPassFinal

/-!
# The death's passing of the sleeve's lots

`lots::pass`: the decedent's part of every lot goes to the heir, at a deemed sale of the Canadian
pools when the death calls for one; the purchase holding is retitled to the heir; the tickets are
sorted and the cache refreshed. The specification: the real shards stand for books reached from
the books before by a script whose ledger gains add up exactly to the gain returned, and the
sleeve's invariant holds again.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Aeneas.Std.Result Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

variable {W : Type}

/-- What the passing does once its tickets are visited. -/
def passTail (heir : Usize) (v2 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling))
    (v1 : alloc.vec.Vec (Array (U64 × U64) 2#usize)) (a : Array (U64 × U64) 2#usize)
    (i : Usize) (i1 : U64) (records2 : Slice books.Books) (gain : I64) :
    Result (I64 × books.lots.Index × Slice books.Books) := do
  let purchase ← books.lots.shard i
  let (t, index_mut_back) ← Slice.index_mut_usize records2 purchase
  let t1 ← inheritBook.retitle_to t books.lots.PURCHASE_HOLDING heir
  let v3 ← books.lots.sort_lots v2
  let s := index_mut_back t1
  let (v4, v5, a1, i2, i3) ←
    books.lots.pass_loop2 poolBook
      { lots := v3, pools := v1, totals := a, purchase_pool := i, received := i1 } s 0#usize
  ok (gain, { lots := v4, pools := v5, totals := a1, purchase_pool := i2, received := i3 }, s)

theorem pass_eq (index : books.lots.Index) (records : Slice books.Books) (died : Usize)
    (steps : Array (Option books.lots.Step) 3#usize) (ds : Bool) (quote fx : U64) :
    books.lots.pass inheritBook poolBook index records died steps ds quote fx = (do
      let heir ← 1#usize - died
      if ds then do
        let (v, v1, a, i, i1, records1, gain) ←
          books.lots.pass_loop0 inheritBook index records died quote fx 0#i64 0#usize
        let (v2, records2) ← books.lots.pass_loop1 inheritBook v records1 died steps quote heir 0#usize
        passTail heir v2 v1 a i i1 records2 gain
      else do
        let (v, v1, a, i, i1, records1) ←
          books.lots.pass_loop3 inheritBook index records died steps quote heir 0#usize
        passTail heir v v1 a i i1 records1 0#i64) := by
  unfold books.lots.pass passTail
  rfl

/-- Retitling changes the holding of each account and nothing else. -/
theorem retitle_frame (b : RustSpecBooks 2 W) (h : Acct → Holding ℕ) :
    (b.retitle h).holdings.lots = b.holdings.lots ∧ (b.retitle h).records = b.records ∧
      (b.retitle h).holdings.cash = b.holdings.cash := ⟨rfl, rfl, rfl⟩

/-- **The end of the passing**, with what it keeps: the purchase pool, and the retitled purchase holding. Retitle the purchase holding to the heir, sort the tickets, refresh the
cache. -/
theorem passTail_spec' {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {died heir : Usize} (hd : died.val < 2) (hheir : heir.val = 1 - died.val)
    {quote fx : U64} (fits : PassFits index shards.length bs died.val quote.val fx.val) {D : Target} {F : ℕ → ℕ}
    (hF : ∑ p ∈ Finset.range index.pools.val.length, F p ≤
      ∑ p ∈ Finset.range index.pools.val.length, deemedAt index died.val quote.val fx.val p)
    (hDF : ∀ p, p < index.pools.val.length →
      D.pool p ≤ pairC (bs (p / 8)) 1 heir.val died.val (.pool p) + F p)
    {v2 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)} {recs : Slice books.Books}
    {bm : ℕ → RustSpecBooks 2 W} {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k k0 : ℕ → Fin 2 → ℕ → Change}
    {steps : Array (Option books.lots.Step) 3#usize}
    (st : TickState index shards bs died heir steps D v2 recs index.lots.val.length k0 bm e k) (gain : I64)
    (hgain : gain.val = ∑ i ∈ Finset.range shards.length, (k0 i 1 died.val).gain) :
    passTail heir v2 index.pools index.totals index.purchase_pool index.received recs gain ⦃ out =>
      ∃ bm' e' k', Walk Kind out.2.2 bs bm' e' k' ∧ LotsInv out.2.1 out.2.2 bm' ∧
        out.1.val = ∑ i ∈ Finset.range shards.length, (k' i 1 died.val).gain ∧
        (∀ i, (bm' i).holdings.cash = (bs i).holdings.cash) ∧ out.2.2.length = shards.length ∧
        out.2.1.purchase_pool = index.purchase_pool ∧
        (bm' (index.purchase_pool.val / 8)).holdings.holding (Acct.of books.lots.PURCHASE_HOLDING) =
          Holding.inCommon (sole heir.val) ∧
        Passed shards.length bs bm' died.val heir.val D ∧
        (∀ t' ∈ out.2.1.lots.val, ∃ t ∈ index.lots.val, t'.holding = t.holding ∧ t'.slot = t.slot ∧
          t'.pool = t.pool ∧
          t'.metadata.day.val = restarted (stepOf steps (Acct.of t.holding)) t.metadata.day.val) ∧
        out.1 = gain ⦄ := by
  unfold passTail
  have hh : heir.val < 2 := by omega
  have purchase := inv.purchase
  have routed := inv.routed _ purchase
  step with shard_spec index.purchase_pool as ⟨pi, hpi⟩
  have prt : pi.val < recs.length := by rw [st.bi.len]; omega
  step with Slice.index_mut_usize_spec recs pi prt as ⟨t, back, ht, hback⟩
  have rawAt : recs.val[pi.val]? = some t := by
    rw [ht]; exact List.getElem?_eq_getElem prt
  have okn := st.bi.walk.1 pi.val t rawAt
  have lt2 : books.lots.PURCHASE_HOLDING.val < t.accounts.length := by
    have o := okn.opened
    rw [purchase_eq]
    simp at o ⊢
    omega
  simp only [inheritBook]
  step with retitle_to_spec okn.represents books.lots.PURCHASE_HOLDING heir lt2 hh as ⟨t1, hacc1, hrep1⟩
  have hne : heir.val ≠ died.val := by omega
  have okb := shardOk_retitle okn (Acct.of books.lots.PURCHASE_HOLDING) heir.val hh hrep1 hacc1
  have run : (bm pi.val).run [.retitle (Function.update (bm pi.val).holdings.holding
      (Acct.of books.lots.PURCHASE_HOLDING) (Holding.inCommon (sole heir.val)))] =
      some ((bm pi.val).retitle (Function.update (bm pi.val).holdings.holding
        (Acct.of books.lots.PURCHASE_HOLDING) (Holding.inCommon (sole heir.val))), 0) := by
    simp [Books.run, Books.step, change_add_zero]
  have hlt : pi.val < recs.val.length := prt
  have ok' := ok_set st.bi.walk.1 pi t1 _ okb hlt
  have w := walk_step st.bi.walk pi.val _ _ _ run
    ⟨(bm pi.val).holdings.holding, Acct.of books.lots.PURCHASE_HOLDING, heir.val, hh, rfl⟩ ok'
  have hbm' : ∀ n, ((Function.update bm pi.val ((bm pi.val).retitle (Function.update (bm pi.val).holdings.holding
      (Acct.of books.lots.PURCHASE_HOLDING) (Holding.inCommon (sole heir.val))))) n).holdings.lots =
        (bm n).holdings.lots ∧ ((Function.update bm pi.val ((bm pi.val).retitle (Function.update
      (bm pi.val).holdings.holding (Acct.of books.lots.PURCHASE_HOLDING) (Holding.inCommon (sole heir.val))))) n).records
        = (bm n).records := fun n => by
    by_cases hn : n = pi.val
    · subst hn; simp only [Function.update_self]; exact ⟨rfl, rfl⟩
    · simp [Function.update_of_ne hn]
  have nodup : (v2.val.map (·.metadata.entered.val)).Nodup := by
    rw [entered_map st.len st.same]; exact inv.entered.1
  step with sort_lots_spec v2 nodup as ⟨v3, hperm, hsorted⟩
  have hne' : heir.val ≠ died.val := hne
  have fsums := final_sums inv hd hh hne fits F hF _ (walk_pairs st.bi hDF _ hbm')
  have recsLen : (recs.set pi t1).length = shards.length := by rw [Slice.set_length]; exact st.bi.len
  have okfin : ∀ i raw, (recs.set pi t1).val[i]? = some raw → ShardOk raw (Function.update bm pi.val
      ((bm pi.val).retitle (Function.update (bm pi.val).holdings.holding
      (Acct.of books.lots.PURCHASE_HOLDING) (Holding.inCommon (sole heir.val)))) i) := ok'
  have cache0 : CacheAt { index with lots := v3 } (poolEntry bs) :=
    ⟨inv.cache.entries, inv.cache.units, inv.cache.cost⟩
  subst hback
  step with refresh_all_spec { index with lots := v3 } (recs.set pi t1) _ (poolEntry bs) cache0 okfin
    (fun p hp => by rw [recsLen]; exact inv.routed p hp) fsums.1 as ⟨v4, v5, a1, i2, i3, hv4, hi2, hi3, hlen5, hcache⟩
  subst hv4 hi2 hi3
  refine ⟨_, _, _, w, ?_, ?_, ?_, recsLen, rfl, ?_, passed_final inv hne st.bi _ hbm',
    fun t' ht' => st.mem_restarted t' (hperm.subset ht')⟩
  · exact lotsInv_final inv hd hheir fits hF hDF st _ hbm' recsLen okfin v4 hperm hsorted v5 a1 hlen5 hcache
  · have hpk : pi.val < shards.length := by rw [← st.bi.len]; exact prt
    show gain.val = ∑ i ∈ Finset.range shards.length, ((Function.update k pi.val (k pi.val + 0) i) 1 died.val).gain
    rw [sum_gain_update _ _ hpk k 0 died.val, hgain]
    have : ((0 : Fin 2 → ℕ → Change) 1 died.val).gain = 0 := rfl
    rw [this, add_zero]
    exact Finset.sum_congr rfl fun i _ => (st.gain i).symm
  · intro i
    by_cases hn : i = pi.val
    · subst hn
      simp only [Function.update_self]
      exact (st.bi.frame pi.val).1
    · simp only [Function.update_of_ne hn]
      exact (st.bi.frame i).1
  · have hpi' : pi.val = index.purchase_pool.val / 8 := by simpa using hpi
    rw [← hpi']
    simp [Books.retitle]

/-- **The end of the passing**: retitle the purchase holding to the heir, sort the tickets, refresh the
cache. -/
theorem passTail_spec {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {died heir : Usize} (hd : died.val < 2) (hheir : heir.val = 1 - died.val)
    {quote fx : U64} (fits : PassFits index shards.length bs died.val quote.val fx.val) {D : Target} {F : ℕ → ℕ}
    (hF : ∑ p ∈ Finset.range index.pools.val.length, F p ≤
      ∑ p ∈ Finset.range index.pools.val.length, deemedAt index died.val quote.val fx.val p)
    (hDF : ∀ p, p < index.pools.val.length →
      D.pool p ≤ pairC (bs (p / 8)) 1 heir.val died.val (.pool p) + F p)
    {v2 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)} {recs : Slice books.Books}
    {bm : ℕ → RustSpecBooks 2 W} {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k k0 : ℕ → Fin 2 → ℕ → Change}
    {steps : Array (Option books.lots.Step) 3#usize}
    (st : TickState index shards bs died heir steps D v2 recs index.lots.val.length k0 bm e k) (gain : I64)
    (hgain : gain.val = ∑ i ∈ Finset.range shards.length, (k0 i 1 died.val).gain) :
    passTail heir v2 index.pools index.totals index.purchase_pool index.received recs gain ⦃ out =>
      ∃ bm' e' k', Walk Kind out.2.2 bs bm' e' k' ∧ LotsInv out.2.1 out.2.2 bm' ∧
        out.1.val = ∑ i ∈ Finset.range shards.length, (k' i 1 died.val).gain ∧
        (∀ i, (bm' i).holdings.cash = (bs i).holdings.cash) ∧ out.2.2.length = shards.length ⦄ := by
  refine WP.spec_mono (passTail_spec' inv hd hheir fits hF hDF st gain hgain) fun out ⟨bm', e', k', w, li, hg, hc, hl, _, _⟩ => ?_
  exact ⟨bm', e', k', w, li, hg, hc, hl⟩

/-- **Where a death's passing leaves the costs of a sleeve**, from the books before it, `bs`: the two
owners' Canadian cost of a pool is the heir's and the decedent's, or, at a deemed sale (`ds`) of a pool
the decedent holds part of, the heir's and the value the decedent's units are deemed sold for; the
heir's US cost of a lot is the two owners', stepped up by the share its holding's step gives
(`lotCost`). -/
def passTarget (index : books.lots.Index) (bs : ℕ → RustSpecBooks 2 W)
    (steps : Array (Option books.lots.Step) 3#usize) (ds : Bool) (died heir quote fx : ℕ) : Target where
  pool p := if ds then deemedCost index bs died heir quote fx p else pairC (bs (p / 8)) 1 heir died (.pool p)
  lot n a s := lotCost (bs n) heir died quote a s (stepShare steps a)

/-- **The death's passing of the sleeve's lots, with what it keeps** (`lots::pass`): the purchase pool is the same, and the purchase holding of its shard is held in common by the heir alone. Within the household bound `PassFits`
states, the real shards afterwards stand for books reached from the books before the death by a script
of specification operations (the deemed sale of the decedent's pools when `ds`, the passing of every
lot to the heir with the step-ups the holdings call for, the retitle of the purchase holding); the
gain returned is exactly the sum of the gains the script realized for the decedent in the pooling
country; cash is unchanged; and the sleeve's invariant holds again. -/
theorem pass_spec' {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) (died : Usize) (hd : died.val < 2)
    (steps : Array (Option books.lots.Step) 3#usize) (ds : Bool) (quote fx : U64)
    (fits : PassFits index shards.length bs died.val quote.val fx.val) :
    books.lots.pass inheritBook poolBook index shards died steps ds quote fx ⦃ out =>
      ∃ bm e k, Walk Kind out.2.2 bs bm e k ∧ LotsInv out.2.1 out.2.2 bm ∧
        out.1.val = ∑ i ∈ Finset.range shards.length, (k i 1 died.val).gain ∧
        (∀ i, (bm i).holdings.cash = (bs i).holdings.cash) ∧ out.2.2.length = shards.length ∧
        out.2.1.purchase_pool = index.purchase_pool ∧
        (bm (index.purchase_pool.val / 8)).holdings.holding (Acct.of books.lots.PURCHASE_HOLDING) =
          Holding.inCommon (sole (1 - died.val)) ∧
        Passed shards.length bs bm died.val (1 - died.val)
          (passTarget index bs steps ds died.val (1 - died.val) quote.val fx.val) ∧
        (∀ t' ∈ out.2.1.lots.val, ∃ t ∈ index.lots.val, t'.holding = t.holding ∧ t'.slot = t.slot ∧
          t'.pool = t.pool ∧
          t'.metadata.day.val = restarted (stepOf steps (Acct.of t.holding)) t.metadata.day.val) ∧
        out.1.val = if ds then ∑ p ∈ Finset.range index.pools.val.length,
          deemDelta index died.val (deemValue index died.val quote.val fx.val) p else 0 ⦄ := by
  rw [pass_eq]
  have d1 : died.val ≤ 1 := by omega
  step as ⟨heir, hheir⟩
  have hheir' : heir.val = 1 - died.val := by simpa using hheir
  have hh : heir.val < 2 := by omega
  have hne : heir.val ≠ died.val := by omega
  cases ds
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have bi0 := BooksInv.start_plain inv hd hh hne fits
      (D := passTarget index bs steps false died.val heir.val quote.val fx.val) (fun _ => rfl)
    step with pass_loop3_spec inv hd hheir' fits steps (fun _ _ _ => rfl) bi0 as
      ⟨v, v1, a, i, i1, records1, hv1, ha, hi, hi1, bm, e, k, st⟩
    subst hv1 ha hi hi1
    refine WP.spec_mono (passTail_spec' inv hd hheir' fits (F := fun _ => 0) (by simp) (fun _ _ => le_rfl)
        st 0#i64 (by simp))
      fun out ⟨bm', e', k', w, li, hg, hc, hl, hp, hho, hpassed, hdays, hout⟩ =>
        ⟨bm', e', k', w, li, hg, hc, hl, hp, by rw [hho, hheir'], by rw [← hheir']; exact hpassed, hdays,
          by rw [hout]; rfl⟩
  · simp only [↓reduceIte]
    obtain ⟨hV, hfit, hrange, hsum⟩ := PassFits.deem inv hd fits
    step with deem_loop_frame index shards bs inv died hd quote fx _ hV hfit hrange hsum as
      ⟨v, v1, a, i, i1, records1, gain, bk, e0, k0, wk, hlen, hhold, same, dm, hgain, hsumg, hv, hv1, ha, hi, hi1⟩
    subst hv hv1 ha hi hi1
    have bi0 := BooksInv.start_deemed inv hd hh hne fits wk hlen hhold same dm
      (D := passTarget index bs steps true died.val heir.val quote.val fx.val) (fun _ => rfl)
    step with pass_loop1_spec inv hd hheir' fits steps (fun _ _ _ => rfl) bi0 as ⟨v2, records2, bm, e, k, st⟩
    refine WP.spec_mono (passTail_spec' inv hd hheir' fits (F := deemedAt index died.val quote.val fx.val) le_rfl
        (deemedCost_le index bs died.val heir.val quote.val fx.val) st gain (hgain.trans hsumg.symm))
      fun out ⟨bm', e', k', w, li, hg, hc, hl, hp, hho, hpassed, hdays, hout⟩ =>
        ⟨bm', e', k', w, li, hg, hc, hl, hp, by rw [hho, hheir'], by rw [← hheir']; exact hpassed, hdays,
          by rw [hout, hgain]⟩

/-- **The death's passing of the sleeve's lots** (`lots::pass`). Within the household bound `PassFits`
states, the real shards afterwards stand for books reached from the books before the death by a script
of specification operations (the deemed sale of the decedent's pools when `ds`, the passing of every
lot to the heir with the step-ups the holdings call for, the retitle of the purchase holding); the
gain returned is exactly the sum of the gains the script realized for the decedent in the pooling
country; cash is unchanged; and the sleeve's invariant holds again. -/
theorem pass_spec {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) (died : Usize) (hd : died.val < 2)
    (steps : Array (Option books.lots.Step) 3#usize) (ds : Bool) (quote fx : U64)
    (fits : PassFits index shards.length bs died.val quote.val fx.val) :
    books.lots.pass inheritBook poolBook index shards died steps ds quote fx ⦃ out =>
      ∃ bm e k, Walk Kind out.2.2 bs bm e k ∧ LotsInv out.2.1 out.2.2 bm ∧
        out.1.val = ∑ i ∈ Finset.range shards.length, (k i 1 died.val).gain ∧
        (∀ i, (bm i).holdings.cash = (bs i).holdings.cash) ∧ out.2.2.length = shards.length ⦄ := by
  refine WP.spec_mono (pass_spec' inv died hd steps ds quote fx fits) fun out ⟨bm, e, k, w, li, hg, hc, hl, _, _⟩ => ?_
  exact ⟨bm, e, k, w, li, hg, hc, hl⟩

end Merrillfront.Simulator.Ledger.Lots
