module

public import Merrillfront.Core.Books.Proof.Books

/-!
# The Rust books' accounts do what the specification's do

Opening an account, retitling it, moving cash in, out and between accounts,
and reading what an account holds.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.RustBooks

variable {J : ℕ} {W : Type}

theorem account_at {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (a : Usize)
    (lt : a.val < r.accounts.length) : AccountRep J (r.accounts.val[a.val]'lt) b (Acct.of a) :=
  rep.2.1 a _ (List.getElem?_eq_getElem lt)

/-- Books that differ from others only in one account. -/
def SameElsewhere (b b' : RustSpecBooks J W) (a : Acct) : Prop :=
  b'.pools = b.pools ∧ ∀ a', a' ≠ a → b'.holdings.cash a' = b.holdings.cash a' ∧
    b'.holdings.holding a' = b.holdings.holding a' ∧ b'.holdings.wrapper a' = b.holdings.wrapper a' ∧
    b'.holdings.lots a' = b.holdings.lots a'

theorem account_same {acc : books.Account} {b b' : RustSpecBooks J W} {a : Acct} (rep : AccountRep J acc b a)
    (pools : b'.pools = b.pools) (cash : b'.holdings.cash a = b.holdings.cash a)
    (holding : b'.holdings.holding a = b.holdings.holding a) (wrapper : b'.holdings.wrapper a = b.holdings.wrapper a)
    (lots : b'.holdings.lots a = b.holdings.lots a) : AccountRep J acc b' a := by
  obtain ⟨c, o, len, pooled, slots⟩ := rep
  exact ⟨cash ▸ c, holding ▸ o, len, fun j => by rw [pools, wrapper]; exact pooled j, lots ▸ slots⟩

/-- An account whose cash alone changed, in books whose account changed in
its cash alone. -/
theorem account_cash {acc : books.Account} {b b' : RustSpecBooks J W} {a : Acct} (rep : AccountRep J acc b a)
    (cash : U64) (cash_eq : cash.val = b'.holdings.cash a) (pools : b'.pools = b.pools)
    (holding : b'.holdings.holding a = b.holdings.holding a) (wrapper : b'.holdings.wrapper a = b.holdings.wrapper a)
    (lots : b'.holdings.lots a = b.holdings.lots a) : AccountRep J { acc with cash } b' a := by
  obtain ⟨-, o, len, pooled, slots⟩ := rep
  exact ⟨cash_eq, holding ▸ o, len, fun j => by rw [pools, wrapper]; exact pooled j, lots ▸ slots⟩

/-- Changing one opened account, and the records, keeps the books
represented. -/
theorem represents_set {r : books.Books} {b b' : RustSpecBooks J W} (rep : Represents J r b) (a : Usize)
    (lt : a.val < r.accounts.length) (acc : books.Account) (same : SameElsewhere b b' (Acct.of a))
    (acc_rep : AccountRep J acc b' (Acct.of a)) (records : alloc.vec.Vec (alloc.vec.Vec books.Record))
    (records_rep : RecordsRep records b'.records) :
    Represents J { accounts := r.accounts.set a acc, records } b' := by
  refine ⟨fun a' past => ?_, fun a' acc' found => ?_, records_rep⟩
  · have other : a' ≠ Acct.of a := fun e => by
      subst e
      have := lt
      simp only [alloc.vec.Vec.length] at this
      simp [Acct.of] at past
      omega
    obtain ⟨cash, -, -, lots⟩ := same.2 a' other
    simp only [alloc.vec.Vec.set_val_eq, List.length_set] at past
    rw [cash, lots]
    exact rep.1 a' past
  · simp only [alloc.vec.Vec.set_val_eq] at found
    by_cases at_a : a' = a
    · subst at_a
      rw [List.getElem?_set_self lt] at found
      cases found
      exact acc_rep
    · have ne : a.val ≠ a'.val := fun e => at_a ((UScalar.eq_equiv _ _).mpr e.symm)
      rw [List.getElem?_set_ne ne] at found
      have other : Acct.of a' ≠ Acct.of a := fun e => at_a (acct_inj.mp e)
      obtain ⟨cash, holding, wrapper, lots⟩ := same.2 _ other
      exact account_same (rep.2.1 a' acc' found) same.1 cash holding wrapper lots

/-! ## Reading an account -/

theorem cash_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (a : Usize)
    (lt : a.val < r.accounts.length) : books.Books.cash r a ⦃ c => c.val = b.holdings.cash (Acct.of a) ⦄ := by
  unfold books.Books.cash
  step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨acc, acc_eq⟩
  subst acc_eq
  exact (account_at rep a lt).1

theorem slots_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (a : Usize)
    (lt : a.val < r.accounts.length) :
    books.Books.slots r a ⦃ s => s.val = (b.holdings.lots (Acct.of a)).length ⦄ := by
  unfold books.Books.slots
  step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨acc, acc_eq⟩
  subst acc_eq
  simpa using (account_at rep a lt).2.2.2.2.length_eq

theorem pooled_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (j : Fin J) (c a : Usize)
    (at_j : c.val = j.val) (lt : a.val < r.accounts.length) :
    books.Books.pooled r c a ⦃ p => p = b.pools j (b.holdings.wrapper (Acct.of a)) ⦄ := by
  unfold books.Books.pooled
  step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨acc, acc_eq⟩
  subst acc_eq
  have pooled := (account_at rep a lt).2.2.2.1 j
  have lt_c : c.val < (r.accounts.val[a.val]).pooled.length := by
    have := (account_at rep a lt).2.2.1
    simp only [alloc.vec.Vec.length]; omega
  step with alloc.vec.Vec.index_usize_spec _ _ lt_c as ⟨p, p_eq⟩
  have found : (r.accounts.val[a.val]).pooled.val[c.val]? = some p := by
    rw [p_eq]; exact List.getElem?_eq_getElem _
  rw [at_j, pooled] at found
  exact (Option.some.inj found).symm

/-! ## Cash -/

theorem deposit_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (a : Usize)
    (lt : a.val < r.accounts.length) (amount : U64) (fits : b.holdings.cash (Acct.of a) + amount.val ≤ U64.max) :
    books.Books.deposit r a amount ⦃ out => out.accounts.length = r.accounts.length ∧
      Represents J out (b.deposit (Acct.of a) amount.val) ⦄ := by
  have acc_rep := account_at rep a lt
  unfold books.Books.deposit
  step with alloc.vec.Vec.index_mut_usize_spec _ _ lt as ⟨acc, back, acc_eq, back_eq⟩
  subst acc_eq back_eq
  have := acc_rep.1
  step as ⟨sum, sum_eq⟩
  refine ⟨by simp, represents_set (b' := b.deposit (Acct.of a) amount.val) rep a lt _ ⟨rfl, fun a' other => ?_⟩ ?_ _
    rep.2.2⟩
  · simp [Books.deposit, Holdings.deposit, Function.update_of_ne other]
  · obtain ⟨c, o, len, pooled, slots⟩ := acc_rep
    exact ⟨by simp [Books.deposit, Holdings.deposit, sum_eq, c], o, len, pooled, slots⟩

theorem withdraw_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (a : Usize)
    (lt : a.val < r.accounts.length) (amount : U64) :
    books.Books.withdraw r a amount ⦃ out => out.2.accounts.length = r.accounts.length ∧
      InPlace (Represents J) r (b.withdraw (Acct.of a) amount.val) out ⦄ := by
  have acc_rep := account_at rep a lt
  unfold books.Books.withdraw
  step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨acc, acc_eq⟩
  subst acc_eq
  have held := acc_rep.1
  split
  · have enough : amount.val ≤ b.holdings.cash (Acct.of a) := by scalar_tac
    obtain ⟨after, drawn⟩ := Option.isSome_iff_exists.mp ((b.withdraw_isSome (Acct.of a) amount.val).mpr enough)
    obtain ⟨drawn', pools, records⟩ := Books.withdraw_accepted b after (Acct.of a) amount.val drawn
    obtain ⟨-, holdings⟩ := Holdings.withdraw_accepted _ _ _ _ drawn'
    step with alloc.vec.Vec.index_mut_usize_spec _ _ lt as ⟨acc, back, acc_eq, back_eq⟩
    subst acc_eq back_eq
    step as ⟨rest, rest_eq⟩
    rw [drawn]
    refine ⟨by simp, rfl, represents_set (b' := after) rep a lt _ ⟨pools, fun a' other => ?_⟩ ?_ _
      (records ▸ rep.2.2)⟩
    · simp [holdings, Function.update_of_ne other]
    · exact account_cash acc_rep rest (by simp [rest_eq, held, holdings]) pools (by simp [holdings])
        (by simp [holdings]) (by simp [holdings])
  · have short : ¬ amount.val ≤ b.holdings.cash (Acct.of a) := by scalar_tac
    have refused : b.withdraw (Acct.of a) amount.val = none := by
      rw [← Option.not_isSome_iff_eq_none, Books.withdraw_isSome]; exact short
    simp [refused]

theorem transfer_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (source target : Usize)
    (lt_s : source.val < r.accounts.length) (lt_t : target.val < r.accounts.length) (amount : U64)
    (fits : b.holdings.cash (Acct.of target) + amount.val ≤ U64.max) :
    books.Books.transfer r source target amount ⦃ out => out.2.accounts.length = r.accounts.length ∧
      InPlace (Represents J) r (b.transfer (Acct.of source) (Acct.of target) amount.val) out ⦄ := by
  unfold books.Books.transfer
  step with withdraw_spec rep source lt_s amount as ⟨accepted, mid, mid_length, agree⟩
  cases drawn : b.withdraw (Acct.of source) amount.val with
  | none =>
    simp only [drawn, InPlace] at agree
    obtain ⟨rfl, rfl⟩ := agree
    simp [Books.transfer, drawn]
  | some paid =>
    simp only [drawn, InPlace] at agree
    obtain ⟨rfl, paid_rep⟩ := agree
    obtain ⟨drawn', -, -⟩ := Books.withdraw_accepted b paid _ _ drawn
    obtain ⟨-, holdings⟩ := Holdings.withdraw_accepted _ _ _ _ drawn'
    have le : paid.holdings.cash (Acct.of target) ≤ b.holdings.cash (Acct.of target) := by
      rw [holdings]
      by_cases same : Acct.of target = Acct.of source
      · rw [same]; simp
      · simp [Function.update_of_ne same]
    simp only [↓reduceIte]
    step with deposit_spec paid_rep target (mid_length ▸ lt_t) amount (by omega) as ⟨out, out_length, out_rep⟩
    refine ⟨by rw [out_length, mid_length], ?_⟩
    simp [Books.transfer, drawn, out_rep]

theorem retitle_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (a : Usize)
    (lt : a.val < r.accounts.length) (owners : alloc.vec.Vec books.Part) (holding : Holding ℕ)
    (same : parts owners = holding.ownership.owners) (small : holding.ownership.Small) :
    books.Books.retitle r a owners ⦃ out => out.accounts.length = r.accounts.length ∧
      Represents J out (b.retitle (Function.update b.holdings.holding (Acct.of a) holding)) ⦄ := by
  have acc_rep := account_at rep a lt
  unfold books.Books.retitle
  step with alloc.vec.Vec.index_mut_usize_spec _ _ lt as ⟨acc, back, acc_eq, back_eq⟩
  subst acc_eq back_eq
  refine ⟨by simp, represents_set (b' := b.retitle (Function.update b.holdings.holding (Acct.of a) holding))
    rep a lt _ ⟨rfl, fun a' other => ?_⟩ ?_ _ rep.2.2⟩
  · simp [Books.retitle, Function.update_of_ne other]
  · obtain ⟨c, -, len, pooled, slots⟩ := acc_rep
    refine ⟨c, ?_, len, pooled, slots⟩
    simp only [Books.retitle, Function.update_self]
    exact ⟨same, by simpa [amounts] using small.1, small.2⟩

theorem push_getElem? {α : Type} (v : alloc.vec.Vec α) (x : α) (w : alloc.vec.Vec α) (pushed : w.val = v.val ++ [x])
    (i : ℕ) : w.val[i]? = if i < v.val.length then v.val[i]? else if i = v.val.length then some x else none := by
  rw [pushed]
  split
  · exact List.getElem?_append_left ‹_›
  · rw [List.getElem?_append_right (by omega)]
    split
    · subst ‹i = v.val.length›; simp
    · rw [List.getElem?_eq_none]; simp; omega

theorem openAccount_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b)
    (room : r.accounts.length < Usize.max) (pooled : alloc.vec.Vec Bool) (owners : alloc.vec.Vec books.Part)
    (wrapper : W) (holding : Holding ℕ) (flags : pooled.val = List.ofFn (fun j => b.pools j wrapper))
    (same : parts owners = holding.ownership.owners) (small : holding.ownership.Small) :
    books.Books.open_account r pooled owners ⦃ a out => a.val = r.accounts.length ∧
      out.accounts.length = r.accounts.length + 1 ∧
      ∃ empty, Represents J out (b.open (Acct.of a) wrapper holding empty) ⦄ := by
  unfold books.Books.open_account
  step with alloc.vec.Vec.push_spec _ _ (by simpa using room) as ⟨accounts, accounts_eq⟩
  have index : (Acct.of r.accounts.len).val = r.accounts.val.length := by simp [Acct.of]
  have unopened := rep.1 (Acct.of r.accounts.len) (by rw [index])
  refine ⟨by simp, by simp [alloc.vec.Vec.length, accounts_eq], unopened.2, ?_, fun a acc found => ?_, rep.2.2⟩
  · intro a past
    rw [accounts_eq] at past
    simp only [List.length_append, List.length_singleton] at past
    exact rep.1 a (by omega)
  · rw [push_getElem? r.accounts _ accounts accounts_eq] at found
    split at found
    · have other : Acct.of a ≠ Acct.of r.accounts.len := by
        intro e
        have := congrArg Fin.val e
        rw [show (Acct.of a).val = a.val from rfl, index] at this
        omega
      have := rep.2.1 a acc found
      exact account_same this rfl (by rfl) (by simp [Books.open, Function.update_of_ne other])
        (by simp [Books.open, Function.update_of_ne other]) rfl
    · split at found
      · cases found
        have at_new : Acct.of a = Acct.of r.accounts.len := by
          apply Fin.ext; rw [index]; show a.val = _; omega
        rw [at_new]
        refine ⟨by simpa [Books.open] using unopened.1.symm, ?_, ?_, fun j => ?_, ?_⟩
        · simp only [Books.open, Function.update_self]
          exact ⟨same, by simpa [amounts] using small.1, small.2⟩
        · simp [flags]
        · simp [Books.open, flags]
        · simp [Books.open, unopened.2]
      · cases found

theorem new_spec (countries : Usize) (fits : countries.val = J) (wrapper : Acct → W) (holding : Acct → Holding ℕ)
    (pools : Fin J → W → Bool) :
    books.Books.new countries ⦃ r => r.accounts.length = 0 ∧
      Represents J r (Books.opening wrapper holding (fun _ => 0) pools) ⦄ := by
  have loop : books.Books.new_loop countries (alloc.vec.Vec.new (alloc.vec.Vec books.Record)) 0#usize
      ⦃ records => records.val = List.replicate countries.val (alloc.vec.Vec.new books.Record) ⦄ := by
    unfold books.Books.new_loop
    apply loop.spec_decr_nat
      (measure := fun (x : alloc.vec.Vec (alloc.vec.Vec books.Record) × Usize) => countries.val - x.2.val)
      (inv := fun (x : alloc.vec.Vec (alloc.vec.Vec books.Record) × Usize) => x.2.val ≤ countries.val ∧
        x.1.val = List.replicate x.2.val (alloc.vec.Vec.new books.Record))
    · rintro ⟨records, c⟩ ⟨le, eq⟩
      simp only
      unfold books.Books.new_loop.body
      split
      · have room : records.val.length < Usize.max := by
          rw [eq]; simp; scalar_tac
        step with alloc.vec.Vec.push_spec _ _ room as ⟨records1, records1_eq⟩
        step as ⟨c1, c1_eq⟩
        refine ⟨by scalar_tac, by rw [records1_eq, eq, c1_eq, List.replicate_succ'], by scalar_tac⟩
      · have : c.val = countries.val := by scalar_tac
        simp only [WP.spec_ok]
        rw [eq, this]
    · simp
  unfold books.Books.new
  step with loop as ⟨records, records_eq⟩
  refine ⟨by simp, fun a _ => ⟨rfl, rfl⟩, fun a acc found => by simp at found, ?_, ?_⟩
  · simp [records_eq, fits]
  · intro j pv found
    simp only [records_eq, List.getElem?_replicate] at found
    split at found
    · cases found
      intro p
      simp [Books.opening, Record.empty]
    · cases found

end Merrillfront.RustBooks
