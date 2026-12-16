module

public import Merrillfront.Core.Books.Proof.Trades

/-!
# The Rust books' rules that set cost, and what they read

Deferring a loss into an entry, giving shares a value as their cost, and
reading the shares of a slot, a person's part of them, and an entry.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.RustBooks

variable {J : ℕ} {W : Type}

/-- Changing only the records keeps the books represented. -/
theorem represents_records {r : books.Books} {b b' : RustSpecBooks J W} (rep : Represents J r b)
    (holdings : b'.holdings = b.holdings) (pools : b'.pools = b.pools)
    (records : alloc.vec.Vec (alloc.vec.Vec books.Record)) (records_rep : RecordsRep records b'.records) :
    Represents J { r with records } b' := by
  refine ⟨fun a past => holdings ▸ rep.1 a past, fun a acc found => ?_, records_rep⟩
  have := rep.2.1 a acc found
  exact account_same this pools (by rw [holdings]) (by rw [holdings]) (by rw [holdings]) (by rw [holdings])

theorem withRecord_records (b : RustSpecBooks J W) (j : Fin J) (m : ℕ) (r : Record (Key Acct ℕ)) (same) :
    (b.withRecord j m r same).records = Function.update b.records j (Function.update (b.records j) m r) := rfl

theorem defer_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (j : Fin J) (c acquirer : Usize)
    (at_j : c.val = j.val) (k : books.Key) (amount : U64) (seller : ℕ)
    (fits : basisIn ((b.records j acquirer.val).get (key k)) + amount.val ≤ U64.max) :
    books.Books.defer r c acquirer k amount ⦃ out => out.2.accounts = r.accounts ∧
      InPlace (Represents J) r ((b.defer j seller acquirer.val (key k) amount.val).map (·.1)) out ⦄ := by
  obtain ⟨lt, persons⟩ := country_at rep.2.2 c j at_j
  unfold books.Books.defer
  step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨pv, pv_eq⟩
  subst pv_eq
  split
  · have lt_p : acquirer.val < (r.records.val[c.val]).length := by scalar_tac
    step with alloc.vec.Vec.index_usize_spec _ _ lt_p as ⟨v, v_eq⟩
    have v_rep : RecordRep v (b.records j acquirer.val) := by
      have := persons acquirer.val
      rw [List.getElem?_eq_getElem lt_p] at this
      simpa [v_eq] using this
    step with get_spec v k _ v_rep as ⟨found, found_eq⟩
    cases is_held : (b.records j acquirer.val).get (key k) with
    | none =>
      have := got_none found_eq is_held
      subst this
      have refused : b.defer j seller acquirer.val (key k) amount.val = none := by
        unfold Books.defer
        split
        · rfl
        · rename_i r' deferred; simp [Record.defer, is_held] at deferred
      simp [refused]
    | some held =>
      obtain ⟨e, rfl, same_shares, same_cost⟩ := got_some found_eq is_held
      simp only [is_held, basisIn, Option.elim_some] at fits
      simp only
      step as ⟨sum, sum_eq⟩
      step with alloc.vec.Vec.index_mut_usize_spec _ _ lt as ⟨v3, back, v3_eq, back_eq⟩
      subst v3_eq back_eq
      step with alloc.vec.Vec.index_mut_usize_spec _ _ lt_p as ⟨v2, back1, v2_eq, back1_eq⟩
      subst back1_eq
      have same_v : v2 = v := by rw [v2_eq, v_eq]
      rw [same_v]
      step with replace_spec v k (some { e with cost := sum }) _ v_rep (some { held with basis := held.basis + amount.val })
        (by simp [rheld, RustBooks.held, sum_eq, same_shares, same_cost]) (fun _ => .inl (by simp [is_held]))
        (keyFits_of_held v_rep _ (by simp [is_held])) as ⟨w, w_rep⟩
      have deferred : (b.records j acquirer.val).defer (key k) amount.val
          = some ((b.records j acquirer.val).set (key k) (some { held with basis := held.basis + amount.val })) := by
        simp [Record.defer, is_held]
      have accepted : ∃ b' changes, b.defer j seller acquirer.val (key k) amount.val = some (b', changes) ∧
          b'.holdings = b.holdings ∧ b'.pools = b.pools ∧ b'.records = Function.update b.records j
            (Function.update (b.records j) acquirer.val
              ((b.records j acquirer.val).set (key k) (some { held with basis := held.basis + amount.val }))) := by
        unfold Books.defer
        split
        · rename_i none; rw [deferred] at none; cases none
        · rename_i r' deferred'
          rw [deferred] at deferred'
          cases deferred'
          exact ⟨_, _, rfl, rfl, rfl, rfl⟩
      obtain ⟨b', changes, accepted, holdings, pools, records⟩ := accepted
      simp only [accepted, Option.map_some, InPlace, true_and]
      have := records_set rep.2.2 c j at_j _ _ (persons_set persons acquirer lt_p w _ w_rep)
      rw [← records] at this
      exact represents_records rep holdings pools _ this
  · have past : (r.records.val[c.val]).length ≤ acquirer.val := by scalar_tac
    have empty : (b.records j acquirer.val).entries = [] := by
      have := persons acquirer.val
      rwa [List.getElem?_eq_none (by simpa using past)] at this
    have refused : b.defer j seller acquirer.val (key k) amount.val = none := by
      unfold Books.defer
      split
      · rfl
      · rename_i r' deferred; simp [Record.defer, Record.get, empty, Record.find] at deferred
    simp [refused]

theorem rebase_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (j : Fin J)
    (c member : Usize) (at_j : c.val = j.val) (k : books.Key) (shares value : U64)
    (fits : basisIn ((b.records j member.val).get (key k)) + value.val ≤ U64.max) :
    books.Books.rebase r c member k shares value ⦃ out => out.2.accounts = r.accounts ∧
      InPlaceReporting (Represents J) (fun (c : U64) (c' : ℕ) => c.val = c') r
        (b.rebase j member.val (key k) shares.val value.val) out ⦄ := by
  obtain ⟨lt, persons⟩ := country_at rep.2.2 c j at_j
  have refused_of : (b.records j member.val).rebase (key k) shares.val value.val = none →
      b.rebase j member.val (key k) shares.val value.val = none := by
    intro none; unfold Books.rebase; split
    · rfl
    · rename_i r' cost rebased; rw [none] at rebased; cases rebased
  unfold books.Books.rebase
  split
  · have pos : 0 < shares.val := by scalar_tac
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨pv, pv_eq⟩
    subst pv_eq
    split
    · have lt_p : member.val < (r.records.val[c.val]).length := by scalar_tac
      step with alloc.vec.Vec.index_mut_usize_spec _ _ lt as ⟨pv, back, pv_eq, back_eq⟩
      subst pv_eq back_eq
      step with alloc.vec.Vec.index_mut_usize_spec _ _ lt_p as ⟨v, back1, v_eq, back1_eq⟩
      subst back1_eq
      have v_rep : RecordRep v (b.records j member.val) := by
        have := persons member.val
        rw [List.getElem?_eq_getElem lt_p] at this
        simpa [v_eq] using this
      step with take_spec v k shares _ v_rep as ⟨res, w, res_rel⟩
      cases took : (b.records j member.val).take (key k) shares.val with
      | none =>
        rw [took] at res_rel
        cases res with
        | some _ => exact res_rel.elim
        | none =>
          simp only [TakeRel] at res_rel
          subst res_rel v_eq
          have : b.rebase j member.val (key k) shares.val value.val = none :=
            refused_of (by simp [Record.rebase, pos, took])
          simp [this, set_back]
      | some result =>
        obtain ⟨r', cost'⟩ := result
        rw [took] at res_rel
        cases res with
        | none => exact res_rel.elim
        | some cost =>
          obtain ⟨w_rep, cost_eq⟩ := res_rel
          obtain ⟨held, found, -, enough, -, r'_eq⟩ := Record.take_accepted _ _ _ _ _ took
          obtain ⟨held_shares, -⟩ := get_fits v_rep _ held found
          have key_fits := keyFits_of_held v_rep (key k) (by simp [found])
          have room : PoolRoom r' (key k) := by
            intro pool
            by_cases some_left : shares.val < held.shares
            · left; simp [r'_eq, Record.get_set, Lot.less, some_left]
            · right
              have less_none : held.less shares.val = none := by simp [Lot.less, some_left]
              have pooled_found : (poolsOf (b.records j member.val)).get (key k) = some held := by
                rw [poolsOf_get]; simp [pool, found]
              have shorter : (poolsOf (b.records j member.val)).entries.length ≤ Usize.max := by
                rw [← length_rep v_rep.1]; exact v.pools.property
              have : ((poolsOf (b.records j member.val)).entries.filter (·.1 ≠ key k)).length
                  < (poolsOf (b.records j member.val)).entries.length := by
                apply List.length_filter_lt_length_iff_exists.mpr
                obtain ⟨x, mem, is⟩ := find_some_mem (key k) _ held pooled_found
                exact ⟨x, mem, by simp [is]⟩
              have eq := poolsOf_set (b.records j member.val) (key k) none
              simp only [pool, ↓reduceIte] at eq
              rw [r'_eq, less_none, eq]
              simp only [Record.set, Option.toList_none, List.map_nil, List.append_nil]
              omega
          have put_fits : sharesIn (r'.get (key k)) + shares.val ≤ U64.max ∧
              basisIn (r'.get (key k)) + value.val ≤ U64.max := by
            have less_shares := held.shares_less shares.val enough
            have less_basis := held.basis_less shares.val enough
            simp only [r'_eq, Record.get_set, ↓reduceIte]
            simp only [found, basisIn, Option.elim_some] at fits
            simp only [sharesIn, basisIn] at less_shares less_basis ⊢
            omega
          simp only
          step with alloc.vec.Vec.index_mut_usize_spec (r.records.set c ((r.records.val[c.val]).set member w)) c
            (by simpa using lt) as ⟨v4, back2, v4_eq, back2_eq⟩
          subst back2_eq
          have v4_is : v4 = (r.records.val[c.val]).set member w := by
            rw [v4_eq]; simp
          subst v4_is
          step with alloc.vec.Vec.index_mut_usize_spec ((r.records.val[c.val]).set member w) member
            (by simpa using lt_p) as ⟨v5, back3, v5_eq, back3_eq⟩
          subst back3_eq
          have w_is : v5 = w := by simp [v5_eq]
          rw [w_is]
          step with put_spec w k shares value r' w_rep pos put_fits room key_fits as ⟨w', w'_rep⟩
          have rebased : (b.records j member.val).rebase (key k) shares.val value.val
              = some (r'.put (key k) ⟨shares.val, value.val, pos⟩, cost') := by
            simp [Record.rebase, pos, took]
          have accepted : ∃ b', b.rebase j member.val (key k) shares.val value.val = some (b', cost') ∧
              b'.holdings = b.holdings ∧ b'.pools = b.pools ∧ b'.records = Function.update b.records j
                (Function.update (b.records j) member.val (r'.put (key k) ⟨shares.val, value.val, pos⟩)) := by
            unfold Books.rebase
            split
            · rename_i none; rw [rebased] at none; cases none
            · rename_i r'' cost'' rebased'
              rw [rebased] at rebased'
              cases rebased'
              exact ⟨_, rfl, rfl, rfl, rfl⟩
          obtain ⟨b', accepted, holdings, pools, records⟩ := accepted
          simp only [accepted, InPlaceReporting]
          refine ⟨⟨_, rfl, cost_eq⟩, ?_⟩
          have := records_set rep.2.2 c j at_j _ _ (persons_set persons member lt_p w' _ w'_rep)
          rw [← records] at this
          have twice : (r.records.set c ((r.records.val[c.val]).set member w)).set c
              (((r.records.val[c.val]).set member w).set member w')
              = r.records.set c ((r.records.val[c.val]).set member w') := by
            apply alloc.vec.Vec.ext
            simp only [alloc.vec.Vec.set_val_eq, List.set_set]
            congr 1
            apply alloc.vec.Vec.ext
            simp [List.set_set]
          rw [twice]
          exact represents_records rep holdings pools _ this
    · have past : (r.records.val[c.val]).length ≤ member.val := by scalar_tac
      have empty : (b.records j member.val).entries = [] := by
        have := persons member.val
        rwa [List.getElem?_eq_none (by simpa using past)] at this
      have : b.rebase j member.val (key k) shares.val value.val = none :=
        refused_of (by simp [Record.rebase, Record.take, Record.get, empty, Record.find])
      simp [this]
  · have : ¬ 0 < shares.val := by scalar_tac
    have : b.rebase j member.val (key k) shares.val value.val = none :=
      refused_of (by simp [Record.rebase, this])
    simp [this]

/-! ## Reading the books -/

theorem getD_join {α : Type} (l : List (Option α)) (i : ℕ) : l.getD i none = (l[i]?).join := by
  rw [List.getD_eq_getElem?_getD]
  cases l[i]? <;> simp

theorem shares_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (a slot : Usize)
    (lt : a.val < r.accounts.length) :
    books.Books.shares r a slot
      ⦃ s => s.val = ((b.holdings.lots (Acct.of a)).getD slot.val none).elim 0 Block.shares ⦄ := by
  have slots := (account_at rep a lt).2.2.2.2
  unfold books.Books.shares
  step with held_spec a slot lt as ⟨o, o_eq⟩
  have slot_rel := held_rel slots slot.val
  rw [← o_eq, ← getD_join] at slot_rel
  cases o with
  | none =>
    cases found : (b.holdings.lots (Acct.of a)).getD slot.val none with
    | none => simp
    | some _ => rw [found] at slot_rel; exact slot_rel.elim
  | some held =>
    cases found : (b.holdings.lots (Acct.of a)).getD slot.val none with
    | none => rw [found] at slot_rel; exact slot_rel.elim
    | some spec_held =>
      rw [found] at slot_rel
      obtain ⟨-, -, owners_rep⟩ := slot_rel
      obtain ⟨-, small, -, -⟩ := owners_small owners_rep
      step with total_spec held.owners small as ⟨t, t_eq⟩
      rw [t_eq, owners_rep.1]
      rfl

theorem owner_shares_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (a slot person : Usize)
    (lt : a.val < r.accounts.length) :
    books.Books.owner_shares r a slot person
      ⦃ s => s.val = ((b.holdings.lots (Acct.of a)).getD slot.val none).elim 0 (·.owners.weightOf person.val) ⦄ := by
  have slots := (account_at rep a lt).2.2.2.2
  unfold books.Books.owner_shares
  step with held_spec a slot lt as ⟨o, o_eq⟩
  have slot_rel := held_rel slots slot.val
  rw [← o_eq, ← getD_join] at slot_rel
  cases o with
  | none =>
    cases found : (b.holdings.lots (Acct.of a)).getD slot.val none with
    | none => simp
    | some _ => rw [found] at slot_rel; exact slot_rel.elim
  | some held =>
    cases found : (b.holdings.lots (Acct.of a)).getD slot.val none with
    | none => rw [found] at slot_rel; exact slot_rel.elim
    | some spec_held =>
      rw [found] at slot_rel
      obtain ⟨-, -, owners_rep⟩ := slot_rel
      obtain ⟨-, small, -, -⟩ := owners_small owners_rep
      step with amount_of_spec person held.owners small as ⟨t, t_eq⟩
      rw [t_eq, owners_rep.1]
      rfl

theorem entry_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (j : Fin J)
    (c person : Usize) (at_j : c.val = j.val) (k : books.Key) :
    books.Books.entry r c person k ⦃ e => e.1.val = sharesIn ((b.records j person.val).get (key k)) ∧
      e.2.val = basisIn ((b.records j person.val).get (key k)) ⦄ := by
  obtain ⟨lt, persons⟩ := country_at rep.2.2 c j at_j
  unfold books.Books.entry
  step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨pv, pv_eq⟩
  subst pv_eq
  split
  · have lt_p : person.val < (r.records.val[c.val]).length := by scalar_tac
    step with alloc.vec.Vec.index_usize_spec _ _ lt_p as ⟨v, v_eq⟩
    have v_rep : RecordRep v (b.records j person.val) := by
      have := persons person.val
      rw [List.getElem?_eq_getElem lt_p] at this
      simpa [v_eq] using this
    step with get_spec v k _ v_rep as ⟨found, found_eq⟩
    cases is_held : (b.records j person.val).get (key k) with
    | none =>
      have := got_none found_eq is_held
      subst this
      simp [sharesIn, basisIn]
    | some held =>
      obtain ⟨e, rfl, same_shares, same_cost⟩ := got_some found_eq is_held
      simp [sharesIn, basisIn, same_shares, same_cost]
  · have past : (r.records.val[c.val]).length ≤ person.val := by scalar_tac
    have empty : (b.records j person.val).entries = [] := by
      have := persons person.val
      rwa [List.getElem?_eq_none (by simpa using past)] at this
    simp [Record.get, empty, Record.find, sharesIn, basisIn]

theorem countries_spec (r : books.Books) : books.Books.countries r ⦃ n => n.val = r.records.length ⦄ := by
  simp [books.Books.countries]

theorem accounts_spec (r : books.Books) : books.Books.impl.accounts r ⦃ n => n.val = r.accounts.length ⦄ := by
  simp [books.Books.impl.accounts]

end Merrillfront.RustBooks
