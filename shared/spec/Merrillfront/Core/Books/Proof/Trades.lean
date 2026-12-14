module

public import Merrillfront.Core.Books.Proof.Accounts

/-!
# The Rust books' trades do what the specification's do

Acquiring a block, taking shares out of one to sell or split them, and
passing a dead owner's shares, each in the holdings and then country by
country in the records.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.RustBooks

variable {J : ℕ} {W : Type}

/-- The records with each country before the `c`th done, and the others as they
were. -/
def mixed (R new : SpecRecords J) (c : ℕ) : SpecRecords J := fun j => if j.val < c then new j else R j

theorem mixed_zero (R new : SpecRecords J) : mixed R new 0 = R := by
  funext j; simp [mixed]

theorem mixed_all (R new : SpecRecords J) : mixed R new J = new := by
  funext j; simp [mixed, j.isLt]

theorem mixed_succ (R new : SpecRecords J) (j : Fin J) :
    Function.update (mixed R new j.val) j (new j) = mixed R new (j.val + 1) := by
  funext j'
  by_cases same : j' = j
  · subst same; simp [mixed]
  · have : j'.val ≠ j.val := fun e => same (Fin.ext e)
    simp only [Function.update_of_ne same, mixed]
    split <;> split <;> first | rfl | omega

theorem mixed_at (R new : SpecRecords J) (c : ℕ) (j : Fin J) (at_j : j.val = c) : mixed R new c j = R j := by
  subst at_j; simp [mixed]

/-- What an account says of the countries that pool in it. -/
def PooledRep (J : ℕ) (acc : books.Account) (b : RustSpecBooks J W) (a : Acct) : Prop :=
  acc.pooled.val.length = J ∧ ∀ j : Fin J, acc.pooled.val[j.val]? = some (b.pools j (b.holdings.wrapper a))

theorem key_of_spec (r : books.Books) (b : RustSpecBooks J W) (a : Usize) (lt : a.val < r.accounts.length)
    (acc_rep : PooledRep J (r.accounts.val[a.val]'lt) b (Acct.of a)) (c : Usize) (j : Fin J) (at_j : c.val = j.val)
    (slot security : Usize) :
    books.Books.key_of r c a slot security
      ⦃ k => key k = b.keyOf (Acct.of a) slot.val security.val j ⦄ := by
  unfold books.Books.key_of
  step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨acc, acc_eq⟩
  subst acc_eq
  have pooled := acc_rep.2 j
  have lt_c : c.val < (r.accounts.val[a.val]).pooled.length := by
    have := acc_rep.1
    simp only [alloc.vec.Vec.length]; omega
  step with alloc.vec.Vec.index_usize_spec _ _ lt_c as ⟨p, p_eq⟩
  have found : (r.accounts.val[a.val]).pooled.val[c.val]? = some p := by
    rw [p_eq]; exact List.getElem?_eq_getElem _
  rw [at_j, pooled] at found
  cases found
  split <;> simp_all [key, Books.keyOf, Key.of]

/-- The key of a lot in an account and slot Rust can count past is one Rust
can count past. -/
theorem keyFits_keyOf (b : RustSpecBooks J W) (a : Acct) (slot security : ℕ) (j : Fin J)
    (a_lt : a.val < Usize.max) (slot_lt : slot < Usize.max) : KeyFits (b.keyOf a slot security j) := by
  unfold Books.keyOf Key.of
  split
  · trivial
  · exact ⟨a_lt, slot_lt⟩

/-- An account Rust has opened is one it can count past. -/
theorem acct_lt {r : books.Books} (a : Usize) (lt : a.val < r.accounts.length) : (Acct.of a).val < Usize.max := by
  have := r.accounts.property
  simp only [Acct.of, alloc.vec.Vec.length] at lt ⊢
  omega

/-! ## Acquiring -/

/-- What an accepted acquisition left: the holdings', and each owner's part
entering their records. -/
theorem acquire_fields (b : RustSpecBooks J W) (a : Acct) (security : ℕ) (acquired : Date) (shares paid : ℕ)
    (cost : Fin J → ℕ) (pos : 0 < shares) (after : Holdings ℕ Acct ℕ W)
    (bought : b.holdings.acquire a security acquired shares paid = some after) :
    ∃ b' changes, b.acquire a security acquired shares paid cost = some (b', changes) ∧ b'.holdings = after ∧
      b'.pools = b.pools ∧ b'.records = Books.enter b.records (b.keyOf a (b.holdings.lots a).length security)
        (b.holdings.block a security acquired shares pos).owners.weightOf
        (fun j member => (b.holdings.block a security acquired shares pos).owners.partOf (cost j) member) := by
  unfold Books.acquire
  simp only [pos, ↓reduceDIte]
  split
  · rename_i none; rw [bought] at none; cases none
  · rename_i after' bought'
    rw [bought] at bought'
    cases bought'
    exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem acquire_loop_spec (self0 : books.Books) (b : RustSpecBooks J W) (a : Usize)
    (lt : a.val < self0.accounts.length) (pooled : PooledRep J (self0.accounts.val[a.val]'lt) b (Acct.of a))
    (R : SpecRecords J) (rep : RecordsRep self0.records R) (security : Usize) (costs : alloc.vec.Vec U64)
    (cost : Fin J → ℕ) (costs_eq : costs.val.map (·.val) = List.ofFn cost) (owners : alloc.vec.Vec books.Part)
    (once : ((parts owners).map (·.1)).Nodup) (pos : 0 < amounts (parts owners))
    (small : amounts (parts owners) ≤ U64.max) (below : ∀ x ∈ parts owners, x.1 < Usize.max) (slot : Usize)
    (fits : ∀ j, ∀ x ∈ parts owners, 0 < x.2 → Fits (R j x.1) (b.keyOf (Acct.of a) slot.val security.val j) x.2
      (Ownership.amountOf x.1 (divideList (parts owners) (cost j)))) :
    books.Books.acquire_loop self0 a security costs owners slot 0#usize ⦃ accounts records =>
      accounts = self0.accounts ∧ RecordsRep records fun j m =>
        enterOne (R j) m (b.keyOf (Acct.of a) slot.val security.val j) (Ownership.amountOf m (parts owners))
          (Ownership.amountOf m (divideList (parts owners) (cost j))) ⦄ := by
  have costs_length : costs.val.length = J := by simpa using congrArg List.length costs_eq
  unfold books.Books.acquire_loop
  apply loop.spec_decr_nat (measure := fun (_, c) => J - c.val)
    (inv := fun (self, c) => c.val ≤ J ∧ self.accounts = self0.accounts ∧ RecordsRep self.records (mixed R
      (fun j m => enterOne (R j) m (b.keyOf (Acct.of a) slot.val security.val j) (Ownership.amountOf m (parts owners))
        (Ownership.amountOf m (divideList (parts owners) (cost j)))) c.val))
  · rintro ⟨self, c⟩ ⟨le, accounts, self_rep⟩
    simp only
    unfold books.Books.acquire_loop.body
    dsimp only
    split
    · have lt_c : c.val < J := by have := self_rep.1; scalar_tac
      let j : Fin J := ⟨c.val, lt_c⟩
      have lt' : a.val < self.accounts.length := by rw [accounts]; exact lt
      have pooled' : PooledRep J (self.accounts.val[a.val]'lt') b (Acct.of a) := by
        simp only [accounts]; exact pooled
      step with key_of_spec self b a lt' pooled' c j rfl slot security as ⟨k, k_eq⟩
      have lt_k : c.val < costs.length := by simp only [alloc.vec.Vec.length]; omega
      step with alloc.vec.Vec.index_usize_spec _ _ lt_k as ⟨amount, amount_eq⟩
      have amount_is : amount.val = cost j := by
        have := congrArg (·[c.val]?) costs_eq
        simp only [List.getElem?_map, List.getElem?_ofFn] at this
        rw [List.getElem?_eq_getElem (by simpa [costs_length] using lt_c)] at this
        simp only [Option.map_some] at this
        rw [amount_eq]
        simpa [lt_c, j] using this
      step with divide_spec owners amount pos small as ⟨ps, ps_eq⟩
      rw [amount_is] at ps_eq
      have people : (parts ps).map (·.1) = (parts owners).map (·.1) := by rw [ps_eq, divideList_fst]
      step with enter_all_spec self _ self_rep c j rfl k owners ps once people below
        (fun x mem pos => by rw [mixed_at _ _ c.val j rfl, k_eq, ps_eq]; exact fits j x mem pos) as ⟨out, out_accounts, out_rep⟩
      step as ⟨c1, c1_eq⟩
      refine ⟨by omega, out_accounts.trans accounts, ?_, by omega⟩
      rw [mixed_at _ _ c.val j rfl, k_eq, ps_eq] at out_rep
      rw [c1_eq]
      have := mixed_succ R (fun j m => enterOne (R j) m (b.keyOf (Acct.of a) slot.val security.val j)
        (Ownership.amountOf m (parts owners)) (Ownership.amountOf m (divideList (parts owners) (cost j)))) j
      exact this ▸ out_rep
    · have all : c.val = J := by have := self_rep.1; scalar_tac
      simp only [WP.spec_ok]
      refine ⟨accounts, ?_⟩
      rw [all, mixed_all] at self_rep
      exact self_rep
  · refine ⟨by simp, rfl, ?_⟩
    rw [show (0#usize).val = 0 from rfl, mixed_zero]
    exact rep

theorem owners_small {v : alloc.vec.Vec books.Part} {o : Ownership ℕ} (rep : OwnersRep v o) :
    0 < amounts (parts v) ∧ amounts (parts v) ≤ U64.max ∧ ((parts v).map (·.1)).Nodup ∧
      ∀ x ∈ parts v, x.1 < Usize.max := by
  obtain ⟨same, small, below⟩ := rep
  rw [same]
  exact ⟨o.someWeight, small, o.once, below⟩

/-- Shares divided among an ownership keep its people. -/
theorem divided_small (o : Ownership ℕ) (amount : ℕ) (pos : 0 < amount) (fits : amount ≤ U64.max)
    (below : ∀ x ∈ o.owners, x.1 < Usize.max) :
    0 < amounts (divideList o.owners amount) ∧ amounts (divideList o.owners amount) ≤ U64.max ∧
      ((divideList o.owners amount).map (·.1)).Nodup ∧ ∀ x ∈ divideList o.owners amount, x.1 < Usize.max := by
  have total := amounts_divideList o.owners amount o.someWeight
  refine ⟨by omega, by omega, by rw [divideList_fst]; exact o.once, fun x mem => ?_⟩
  have : x.1 ∈ (divideList o.owners amount).map (·.1) := List.mem_map_of_mem mem
  rw [divideList_fst] at this
  obtain ⟨y, mem', is⟩ := List.mem_map.mp this
  exact is ▸ below y mem'

theorem le_amounts (l : List (ℕ × ℕ)) (x : ℕ × ℕ) (mem : x ∈ l) : x.2 ≤ amounts l :=
  List.le_sum_of_mem (List.mem_map_of_mem mem)

theorem acquire_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (a : Usize)
    (lt : a.val < r.accounts.length) (security : Usize) (acquired : Date) (day shares paid : U64)
    (costs : alloc.vec.Vec U64) (cost : Fin J → ℕ) (room : (b.holdings.lots (Acct.of a)).length < Usize.max)
    (day_eq : day.val = acquired.days) (costs_eq : costs.val.map (·.val) = List.ofFn cost)
    (rooms : ∀ j member, (b.records j member).Room
      (b.keyOf (Acct.of a) (b.holdings.lots (Acct.of a)).length security.val j) shares.val (cost j)) :
    books.Books.acquire r a security day shares paid costs ⦃ out => out.2.accounts.length = r.accounts.length ∧
      InPlace (Represents J) r ((b.acquire (Acct.of a) security.val acquired shares.val paid.val cost).map (·.1)) out ⦄ := by
  have acc_rep := account_at rep a lt
  obtain ⟨held_cash, owners_rep, pooled_len, pooled, slots⟩ := acc_rep
  unfold books.Books.acquire
  split
  · have pos : 0 < shares.val := by scalar_tac
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨acc, acc_eq⟩
    subst acc_eq
    split
    · have enough : paid.val ≤ b.holdings.cash (Acct.of a) := by scalar_tac
      obtain ⟨after, bought⟩ := Option.isSome_iff_exists.mp
        ((b.holdings.acquire_isSome (Acct.of a) security.val acquired shares.val paid.val).mpr ⟨pos, enough⟩)
      obtain ⟨b', changes, accepted, holdings, pools, records⟩ :=
        acquire_fields b (Acct.of a) security.val acquired shares.val paid.val cost pos after bought
      obtain ⟨pos', paidFor, withdrawn, after_eq⟩ := Holdings.acquire_accepted _ _ _ _ _ _ _ bought
      obtain ⟨-, paidFor_eq⟩ := Holdings.withdraw_accepted _ _ _ _ withdrawn
      have b'_holdings : b'.holdings = { b.holdings with
          cash := Function.update b.holdings.cash (Acct.of a) (b.holdings.cash (Acct.of a) - paid.val),
          lots := Function.update b.holdings.lots (Acct.of a) (b.holdings.lots (Acct.of a)
            ++ [some (b.holdings.block (Acct.of a) security.val acquired shares.val pos)]) } := by
        rw [holdings, after_eq, paidFor_eq]; rfl
      step with alloc.vec.Vec.index_mut_usize_spec _ _ lt as ⟨acc, back, acc_eq, back_eq⟩
      subst acc_eq back_eq
      step as ⟨rest, rest_eq⟩
      have lt' : a.val < (r.accounts.set a { r.accounts.val[a.val] with cash := rest }).length := by simpa using lt
      step with alloc.vec.Vec.index_usize_spec _ _ lt' as ⟨acc2, acc2_eq⟩
      simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self] at acc2_eq
      subst acc2_eq
      obtain ⟨o_pos, o_small, o_once, o_below⟩ := owners_small owners_rep
      step with divide_spec _ shares o_pos o_small as ⟨owners, owners_eq⟩
      rw [owners_rep.1] at owners_eq
      obtain ⟨b_pos, b_small, b_once, b_below⟩ := divided_small (b.holdings.holding (Acct.of a)).ownership shares.val
        pos (by scalar_tac) owners_rep.2.2
      rw [← owners_eq] at b_pos b_small b_once b_below
      have slot_eq : (r.accounts.val[a.val]).lots.len.val = (b.holdings.lots (Acct.of a)).length := by
        simpa using slots.length_eq
      have pooled' : PooledRep J ((r.accounts.set a { r.accounts.val[a.val] with cash := rest }).val[a.val]'lt') b
          (Acct.of a) := by
        simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self]; exact ⟨pooled_len, pooled⟩
      have shares_total : amounts (parts owners) = shares.val := by
        rw [owners_eq]; exact amounts_divideList _ _ (b.holdings.holding (Acct.of a)).ownership.someWeight
      step with acquire_loop_spec { r with accounts := r.accounts.set a { r.accounts.val[a.val] with cash := rest } } b
        a lt' pooled' b.records rep.2.2 security costs cost costs_eq owners b_once b_pos b_small b_below
        (r.accounts.val[a.val]).lots.len (fun j x mem pos => by
          obtain ⟨s_fit, c_fit, length⟩ := rooms j x.1
          rw [slot_eq]
          have := le_amounts _ x mem
          have := Ownership.amountOf_le_sum x.1 (divideList (parts owners) (cost j))
          have := amounts_divideList (parts owners) (cost j) b_pos
          simp only [amounts] at *
          exact ⟨by omega, by omega, .inr length, keyFits_keyOf b _ _ _ j (acct_lt a lt) room⟩)
        as ⟨accounts, records', accounts_eq, records_rep⟩
      subst accounts_eq
      step with alloc.vec.Vec.index_mut_usize_spec _ _ lt' as ⟨acc3, back3, acc3_eq, back3_eq⟩
      simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self] at acc3_eq
      subst acc3_eq back3_eq
      have room' : (r.accounts.val[a.val]).lots.val.length < Usize.max := by
        rw [← slots.length_eq] at room; exact room
      step with alloc.vec.Vec.push_spec _ _ room' as ⟨lots, lots_eq⟩
      simp only [accepted, Option.map_some, InPlace, true_and]
      refine ⟨by simp, ?_⟩
      have accounts_set : (r.accounts.set a { r.accounts.val[a.val] with cash := rest }).set a
          { r.accounts.val[a.val] with cash := rest, lots := lots }
          = r.accounts.set a { r.accounts.val[a.val] with cash := rest, lots := lots } := by
        apply alloc.vec.Vec.ext; simp
      rw [accounts_set]
      have b'_lots : b'.holdings.lots (Acct.of a)
          = b.holdings.lots (Acct.of a) ++ [some (b.holdings.block (Acct.of a) security.val acquired shares.val pos)] := by
        rw [b'_holdings]; simp
      refine represents_set (b' := b') rep a lt _ ⟨pools, fun a' other => ?_⟩ ?_ records' ?_
      · rw [b'_holdings]
        simp [Function.update_of_ne other]
      · refine ⟨?_, ?_, pooled_len, fun j => ?_, ?_⟩
        · rw [b'_holdings]; simp [rest_eq, held_cash]
        · rw [b'_holdings]; exact owners_rep
        · rw [pools, b'_holdings]; exact pooled j
        · rw [b'_lots, lots_eq]
          refine List.rel_append slots (List.Forall₂.cons ?_ List.Forall₂.nil)
          refine ⟨rfl, day_eq, ?_, ?_, ?_⟩
          · simp [Holdings.block, Ownership.apportion, owners_eq, divide_eq]
          · simp only [Holdings.block, Ownership.apportion]; rw [← divide_eq, ← owners_eq] at *; exact b_small
          · simp only [Holdings.block, Ownership.apportion]; rw [← divide_eq, ← owners_eq] at *; exact b_below
      · rw [records]
        convert records_rep using 1
        funext j m
        simp [Books.enter, enterOne, Holdings.block, Ownership.weightOf, Ownership.partOf, Ownership.apportion,
          divide_eq, owners_eq, Books.keyOf, slot_eq]
        rfl
    · have short : ¬ paid.val ≤ b.holdings.cash (Acct.of a) := by scalar_tac
      have refused : b.acquire (Acct.of a) security.val acquired shares.val paid.val cost = none := by
        rw [← Option.not_isSome_iff_eq_none, Books.acquire_isSome]; exact fun h => short h.2
      simp [refused]
  · have : ¬ 0 < shares.val := by scalar_tac
    have refused : b.acquire (Acct.of a) security.val acquired shares.val paid.val cost = none := by
      rw [← Option.not_isSome_iff_eq_none, Books.acquire_isSome]; exact fun h => this h.1
    simp [refused]

/-! ## Taking shares out of a block -/

theorem held_spec {r : books.Books} (a slot : Usize) (lt : a.val < r.accounts.length) :
    books.Books.held r a slot ⦃ o => o = ((r.accounts.val[a.val]).lots.val[slot.val]?).join ⦄ := by
  unfold books.Books.held
  step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨acc, acc_eq⟩
  subst acc_eq
  split
  · have lt_s : slot.val < (r.accounts.val[a.val]).lots.length := by scalar_tac
    step with alloc.vec.Vec.index_usize_spec _ _ lt_s as ⟨o, o_eq⟩
    rw [List.getElem?_eq_getElem lt_s, ← o_eq]
    cases o <;> simp
  · have : (r.accounts.val[a.val]).lots.val.length ≤ slot.val := by scalar_tac
    simp [List.getElem?_eq_none this]

theorem forall₂_set {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ (i : ℕ) (x : α) (y : β), R x y →
      List.Forall₂ R (l₁.set i x) (l₂.set i y)
  | _, _, .nil, _, _, _, _ => .nil
  | _, _, .cons _ rest, 0, _, _, rel => .cons rel rest
  | _, _, .cons head rest, i + 1, x, y, rel => .cons head (forall₂_set rest i x y rel)

/-- What is left of an ownership once some is taken out keeps its people and
weighs no more. -/
theorem less_small (o : Ownership ℕ) (amount : ℕ) (lt : amount < amounts o.owners)
    (fits : amounts o.owners ≤ U64.max) (below : ∀ x ∈ o.owners, x.1 < Usize.max) :
    amounts (lessList o.owners amount) ≤ U64.max ∧ ∀ x ∈ lessList o.owners amount, x.1 < Usize.max := by
  have each := o.parts_le amount lt.le
  have total := Ownership.sum_takeEach each
  have keys := Ownership.keys_takeEach each
  refine ⟨?_, fun x mem => ?_⟩
  · simp only [amounts, lessList] at *
    have : o.shares.parts amount = Shares.divide amount (o.owners.map (·.2)).sum 0 (o.owners.map (·.2)) := rfl
    rw [this] at total
    omega
  · have : x.1 ∈ (lessList o.owners amount).map (·.1) := List.mem_map_of_mem mem
    simp only [lessList] at this
    have same : Shares.divide amount (amounts o.owners) 0 (o.owners.map (·.2)) = o.shares.parts amount := rfl
    rw [same, keys] at this
    obtain ⟨y, mem', is⟩ := List.mem_map.mp this
    exact is ▸ below y mem'

theorem take_out_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (a slot : Usize)
    (lt : a.val < r.accounts.length) (shares : U64) :
    books.Books.take_out r a slot shares ⦃ res out =>
      match b.holdings.takeOut (Acct.of a) slot.val shares.val with
      | some (h', taken) => ∃ blk, res = some blk ∧ BlockRep blk taken ∧ out.records = r.records ∧
          ∃ left, out.accounts = r.accounts.set a { r.accounts.val[a.val] with lots := left } ∧
            List.Forall₂ SlotRep left.val (h'.lots (Acct.of a)) ∧ h'.lots (Acct.of a) = (b.holdings.lots (Acct.of a)).set
              slot.val ((b.holdings.lots (Acct.of a)).getD slot.val none |>.bind (·.less shares.val)) ∧
            h'.cash = b.holdings.cash ∧ h'.wrapper = b.holdings.wrapper ∧ h'.holding = b.holdings.holding ∧
            ∀ a', a' ≠ Acct.of a → h'.lots a' = b.holdings.lots a'
      | none => res = none ∧ out = r ⦄ := by
  have acc_rep := account_at rep a lt
  have slots := acc_rep.2.2.2.2
  unfold books.Books.take_out
  step with held_spec a slot lt as ⟨o, o_eq⟩
  have slot_rel : SlotRep o (((b.holdings.lots (Acct.of a))[slot.val]?).join) := by
    rw [o_eq]
    rcases Nat.lt_or_ge slot.val (r.accounts.val[a.val]).lots.val.length with in_range | past
    · have spec_range : slot.val < (b.holdings.lots (Acct.of a)).length := slots.length_eq ▸ in_range
      rw [List.getElem?_eq_getElem in_range, List.getElem?_eq_getElem spec_range]
      have := slots.get in_range spec_range
      cases h1 : (r.accounts.val[a.val]).lots.val[slot.val] <;>
        cases h2 : (b.holdings.lots (Acct.of a))[slot.val] <;> simp_all [SlotRep]
    · rw [List.getElem?_eq_none past, List.getElem?_eq_none (slots.length_eq ▸ past)]
      simp [SlotRep]
  cases o with
  | none =>
    have empty : ∀ held, (b.holdings.lots (Acct.of a))[slot.val]? ≠ some (some held) := by
      intro held found
      rw [found] at slot_rel
      exact slot_rel
    have refused : b.holdings.takeOut (Acct.of a) slot.val shares.val = none := by
      rw [← Option.not_isSome_iff_eq_none, Holdings.takeOut_isSome]
      exact fun ⟨held, found, _⟩ => empty held found
    simp [refused]
  | some held =>
    obtain ⟨spec_held, spec_found⟩ : ∃ spec_held, (b.holdings.lots (Acct.of a))[slot.val]? = some (some spec_held) := by
      cases found : (b.holdings.lots (Acct.of a))[slot.val]? with
      | none => rw [found] at slot_rel; exact slot_rel.elim
      | some s => cases s with
        | none => rw [found] at slot_rel; exact slot_rel.elim
        | some s => exact ⟨s, rfl⟩
    rw [spec_found] at slot_rel
    obtain ⟨sec_eq, day_eq, owners_rep⟩ := slot_rel
    obtain ⟨o_pos, o_small, o_once, o_below⟩ := owners_small owners_rep
    simp only
    by_cases some_shares : 0 < shares.val
    · have : 0#u64 < shares := by scalar_tac
      simp only [this, ↓reduceIte]
      step with total_spec _ o_small as ⟨total, total_eq⟩
      rw [owners_rep.1] at total_eq
      by_cases enough : shares.val ≤ spec_held.shares
      · have : shares ≤ total := by
          have : spec_held.shares = amounts spec_held.owners.owners := rfl
          scalar_tac
        simp only [this, ↓reduceIte]
        step with divide_spec _ shares o_pos o_small as ⟨taken, taken_eq⟩
        step with less_spec _ shares o_pos o_small as ⟨left, left_eq⟩
        rw [owners_rep.1] at taken_eq left_eq
        have amounts_eq : spec_held.shares = amounts spec_held.owners.owners := rfl
        have left_rel : SlotRep (left.map fun owners => { held with owners }) (spec_held.less shares.val) := by
          have less := less_eq spec_held.owners shares.val
          by_cases some_left : shares.val < amounts spec_held.owners.owners
          · simp only [some_left, ↓reduceIte] at left_eq less
            obtain ⟨lv, rfl, lv_eq⟩ := Option.map_eq_some_iff.mp left_eq
            obtain ⟨o', is, o'_eq⟩ := Option.map_eq_some_iff.mp less
            have less_some : spec_held.less shares.val = some { spec_held with owners := o' } := by
              simp [Block.less, is]
            rw [less_some]
            obtain ⟨l_small, l_below⟩ := less_small spec_held.owners shares.val some_left owners_rep.2.1
              owners_rep.2.2
            rw [← o'_eq] at l_small l_below
            show BlockRep _ _
            exact ⟨sec_eq, day_eq, lv_eq.trans o'_eq.symm, l_small, l_below⟩
          · simp only [some_left, ↓reduceIte] at left_eq less
            have : left = none := by simpa using left_eq
            subst this
            have less_none : spec_held.less shares.val = none := by
              simp [Block.less, Option.map_eq_none_iff.mp less]
            simp [less_none, SlotRep]
        have lt_s : slot.val < (r.accounts.val[a.val]).lots.length := by
          by_contra past
          simp only [alloc.vec.Vec.length, not_lt] at past
          simp [List.getElem?_eq_none past] at o_eq
        have accepted : 0 < shares.val ∧ shares.val ≤ spec_held.shares := ⟨some_shares, enough⟩
        obtain ⟨d_pos, d_small, d_once, d_below⟩ := divided_small spec_held.owners shares.val some_shares
          (by scalar_tac) owners_rep.2.2
        split <;> simp only [Option.map_none, Option.map_some] at left_rel
        all_goals
          step with alloc.vec.Vec.index_mut_usize_spec _ _ lt as ⟨acc, back, acc_eq, back_eq⟩
          subst acc_eq back_eq
          step with alloc.vec.Vec.index_mut_usize_spec _ _ lt_s as ⟨_, back1, _, back1_eq⟩
          subst back1_eq
          simp only [Holdings.takeOut, spec_found, accepted, and_self, ↓reduceDIte]
          refine ⟨_, rfl, ⟨sec_eq, day_eq, ?_, d_small, d_below⟩, _, rfl, ?_, ?_, trivial, trivial, trivial, ?_⟩
          · simpa [Block.taken, Ownership.apportion, divide_eq] using taken_eq
          · simp only [Function.update_self, alloc.vec.Vec.set_val_eq]
            exact forall₂_set slots slot.val _ _ left_rel
          · simp [spec_found]
          · intro a' other
            simp [Function.update_of_ne other]
      · have : ¬ shares ≤ total := by
          have : spec_held.shares = amounts spec_held.owners.owners := rfl
          scalar_tac
        simp only [this, ↓reduceIte]
        have refused : b.holdings.takeOut (Acct.of a) slot.val shares.val = none := by
          simp [Holdings.takeOut, spec_found, enough]
        simp [refused]
    · have : ¬ 0#u64 < shares := by scalar_tac
      simp only [this, ↓reduceIte]
      have refused : b.holdings.takeOut (Acct.of a) slot.val shares.val = none := by
        simp [Holdings.takeOut, spec_found, some_shares]
      simp [refused]

/-! ## Selling -/

theorem amountOf_map (l : List (ℕ × ℕ)) (once : (l.map (·.1)).Nodup) (g : ℕ → ℕ → ℕ) (zero : ∀ m, g m 0 = 0)
    (m : ℕ) : Ownership.amountOf m (l.map fun x => (x.1, g x.1 x.2)) = g m (Ownership.amountOf m l) := by
  induction l with
  | nil => simp [Ownership.amountOf, zero]
  | cons x rest ih =>
    obtain ⟨absent, rest_once⟩ := List.nodup_cons.mp once
    simp only [List.map_cons, Ownership.amountOf_cons, ih rest_once]
    by_cases here : x.1 = m
    · subst here
      rw [Ownership.amountOf_eq_zero _ _ absent, zero]
      simp
    · simp [here]

theorem sell_loop_spec (self0 : books.Books) (b : RustSpecBooks J W) (a : Usize)
    (lt : a.val < self0.accounts.length) (pooled : PooledRep J (self0.accounts.val[a.val]'lt) b (Acct.of a))
    (R : SpecRecords J) (rep : RecordsRep self0.records R) (slot : Usize) (taken : books.Block)
    (once : ((parts taken.owners).map (·.1)).Nodup) :
    books.Books.sell_loop self0 a slot taken (alloc.vec.Vec.new (alloc.vec.Vec books.Part)) 0#usize
      ⦃ out => out.1 = self0.accounts ∧ out.2.2.1 = taken ∧
        RecordsRep out.2.1 (fun j m => (leaveOne (R j) m (b.keyOf (Acct.of a) slot.val taken.security.val j)
          (Ownership.amountOf m (parts taken.owners))).1) ∧
        out.2.2.2.val.length = J ∧ ∀ (j : Fin J) cv, out.2.2.2.val[j.val]? = some cv →
          parts cv = (parts taken.owners).map fun x =>
            (x.1, (leaveOne (R j) x.1 (b.keyOf (Acct.of a) slot.val taken.security.val j) x.2).2) ⦄ := by
  unfold books.Books.sell_loop
  apply loop.spec_decr_nat (measure := fun (_, _, c) => J - c.val)
    (inv := fun (self, costs, c) => c.val ≤ J ∧ self.accounts = self0.accounts ∧
      RecordsRep self.records (mixed R (fun j m => (leaveOne (R j) m (b.keyOf (Acct.of a) slot.val taken.security.val j)
          (Ownership.amountOf m (parts taken.owners))).1) c.val) ∧
      costs.val.length = c.val ∧ ∀ (j : Fin J) cv, costs.val[j.val]? = some cv →
          parts cv = (parts taken.owners).map fun x =>
            (x.1, (leaveOne (R j) x.1 (b.keyOf (Acct.of a) slot.val taken.security.val j) x.2).2))
  · rintro ⟨self, costs, c⟩ ⟨le, accounts, self_rep, length, costs_eq⟩
    simp only
    unfold books.Books.sell_loop.body
    dsimp only
    split
    · have lt_c : c.val < J := by have := self_rep.1; scalar_tac
      let j : Fin J := ⟨c.val, lt_c⟩
      have lt' : a.val < self.accounts.length := by rw [accounts]; exact lt
      have pooled' : PooledRep J (self.accounts.val[a.val]'lt') b (Acct.of a) := by
        simp only [accounts]; exact pooled
      step with key_of_spec self b a lt' pooled' c j rfl slot taken.security as ⟨k, k_eq⟩
      step with leave_all_spec self _ self_rep c j rfl k taken.owners once as ⟨given, out, out_accounts, out_rep, given_eq⟩
      have room : costs.val.length < Usize.max := by
        have h1 := self_rep.1
        have h2 := self.records.property
        omega
      step with alloc.vec.Vec.push_spec _ _ room as ⟨costs1, costs1_eq⟩
      step as ⟨c1, c1_eq⟩
      rw [mixed_at _ _ c.val j rfl, k_eq] at out_rep given_eq
      refine ⟨by omega, out_accounts.trans accounts, ?_, by simp [costs1_eq, length, c1_eq], fun j' cv found => ?_,
        by omega⟩
      · rw [c1_eq]
        have := mixed_succ R (fun j m => (leaveOne (R j) m (b.keyOf (Acct.of a) slot.val taken.security.val j)
          (Ownership.amountOf m (parts taken.owners))).1) j
        exact this ▸ out_rep
      · rw [costs1_eq] at found
        by_cases earlier : j'.val < c.val
        · rw [List.getElem?_append_left (by omega)] at found
          exact costs_eq j' cv found
        · rw [List.getElem?_append_right (by omega)] at found
          have zero : j'.val - costs.val.length = 0 := by
            cases h : j'.val - costs.val.length with
            | zero => rfl
            | succ n => simp [h] at found
          have at_j : j' = j := Fin.ext (by show j'.val = c.val; omega)
          subst at_j
          rw [length, show j.val - c.val = 0 from Nat.sub_self c.val] at found
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          rw [← found]
          exact given_eq
    · have all : c.val = J := by have := self_rep.1; scalar_tac
      simp only [WP.spec_ok]
      refine ⟨accounts, trivial, ?_, by omega, costs_eq⟩
      rw [all, mixed_all] at self_rep
      exact self_rep
  · refine ⟨by simp, rfl, ?_, by simp, fun j cv found => by simp at found⟩
    rw [show (0#usize).val = 0 from rfl, mixed_zero]
    exact rep

theorem sell_fields (b : RustSpecBooks J W) (a : Acct) (slot shares proceeds : ℕ) (h' : Holdings ℕ Acct ℕ W)
    (taken : Block ℕ ℕ) (took : b.holdings.takeOut a slot shares = some (h', taken)) :
    ∃ b', b.sell a slot shares proceeds = some (b', fun j m =>
        { gain := (taken.owners.partOf proceeds m : ℤ)
            - (leaveOne (b.records j) m (b.keyOf a slot taken.security j) (taken.owners.weightOf m)).2,
          left := taken.owners.partOf proceeds m }) ∧
      b'.holdings = h'.deposit a proceeds ∧ b'.pools = b.pools ∧
      b'.records = fun j m => (leaveOne (b.records j) m (b.keyOf a slot taken.security j) (taken.owners.weightOf m)).1 := by
  unfold Books.sell
  split
  · rename_i none; simp [Holdings.sell, took] at none
  · rename_i after' taken' sold
    simp only [Holdings.sell, took, Option.map_some, Option.some.injEq, Prod.mk.injEq] at sold
    obtain ⟨rfl, rfl⟩ := sold
    exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem sell_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (a slot : Usize)
    (lt : a.val < r.accounts.length) (shares proceeds : U64)
    (fits : b.holdings.cash (Acct.of a) + proceeds.val ≤ U64.max) :
    books.Books.sell r a slot shares proceeds ⦃ out => out.2.accounts.length = r.accounts.length ∧
      InPlaceReporting (Represents J) (fun (s : books.Sale) changes =>
          SaleReports (parts s.proceeds) (s.costs.val.map parts) changes) r
        (b.sell (Acct.of a) slot.val shares.val proceeds.val) out ⦄ := by
  have acc_rep := account_at rep a lt
  obtain ⟨held_cash, owners_rep, pooled_len, pooled, slots⟩ := acc_rep
  unfold books.Books.sell
  step with take_out_spec rep a slot lt shares as ⟨res, mid, mid_rel⟩
  cases took : b.holdings.takeOut (Acct.of a) slot.val shares.val with
  | none =>
    rw [took] at mid_rel
    obtain ⟨rfl, rfl⟩ := mid_rel
    have refused : b.sell (Acct.of a) slot.val shares.val proceeds.val = none := by
      rw [← Option.not_isSome_iff_eq_none, Books.sell_isSome, ← Holdings.takeOut_isSome, took]
      simp
    simp [refused]
  | some result =>
    obtain ⟨h', spec_taken⟩ := result
    rw [took] at mid_rel
    obtain ⟨taken, rfl, taken_rep, records_eq, left, accounts_eq, left_rel, -, cash_eq, wrapper_eq, holding_eq,
      others⟩ := mid_rel
    obtain ⟨b', sold, b'_holdings, b'_pools, b'_records⟩ :=
      sell_fields b (Acct.of a) slot.val shares.val proceeds.val h' spec_taken took
    obtain ⟨t_pos, t_small, t_once, t_below⟩ := owners_small taken_rep.2.2
    simp only
    have lt' : a.val < mid.accounts.length := by rw [accounts_eq]; simpa using lt
    have acc_mid : mid.accounts.val[a.val]'lt' = { r.accounts.val[a.val] with lots := left } := by
      simp [accounts_eq]
    step with alloc.vec.Vec.index_mut_usize_spec _ _ lt' as ⟨acc, back, acc_eq, back_eq⟩
    subst acc_eq back_eq
    have : (mid.accounts.val[a.val]).cash.val + proceeds.val ≤ U64.max := by
      rw [acc_mid]; simpa [held_cash] using fits
    step as ⟨sum, sum_eq⟩
    have lt'' : a.val < (mid.accounts.set a { mid.accounts.val[a.val] with cash := sum }).length := by simpa using lt'
    have pooled' : PooledRep J ((mid.accounts.set a { mid.accounts.val[a.val] with cash := sum }).val[a.val]'lt'') b
        (Acct.of a) := by
      simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self, acc_mid]; exact ⟨pooled_len, pooled⟩
    step with sell_loop_spec { mid with accounts := mid.accounts.set a { mid.accounts.val[a.val] with cash := sum } } b
      a lt'' pooled' b.records (records_eq ▸ rep.2.2) slot taken t_once
      as ⟨accs, recs, taken1, costs, accs_eq, taken1_eq, recs_rep, costs_length, costs_eq⟩
    rw [taken1_eq]
    step with divide_spec taken.owners proceeds t_pos t_small as ⟨ps, ps_eq⟩
    have weight : ∀ m, spec_taken.owners.weightOf m = Ownership.amountOf m (parts taken.owners) := by
      intro m; rw [taken_rep.2.2.1]; rfl
    simp only [sold, InPlaceReporting]
    refine ⟨by simp [accs_eq, accounts_eq], ⟨_, rfl, ⟨by simpa using costs_length, fun j m => ?_⟩⟩, ?_⟩
    · -- What the sale reports.
      have part_of : spec_taken.owners.partOf proceeds.val m = Ownership.amountOf m (parts ps) := by
        rw [ps_eq, taken_rep.2.2.1]; rfl
      have lt_j : j.val < costs.val.length := by rw [costs_length]; exact j.isLt
      have given := costs_eq j _ (List.getElem?_eq_getElem lt_j)
      have cost_of : (List.map parts costs.val).getD j.val [] = parts (costs.val[j.val]'lt_j) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt_j]
      beta_reduce
      rw [cost_of, given, amountOf_map _ t_once (fun m s => (leaveOne (b.records j) m
        (b.keyOf (Acct.of a) slot.val taken.security.val j) s).2) (fun m => by rw [leaveOne_zero]), part_of, weight,
        taken_rep.1]
    · -- The books after.
      have accounts_set : (mid.accounts.set a { mid.accounts.val[a.val] with cash := sum })
          = r.accounts.set a { r.accounts.val[a.val] with lots := left, cash := sum } := by
        apply alloc.vec.Vec.ext; simp [accounts_eq]
      rw [accs_eq, accounts_set]
      refine represents_set (b' := b') rep a lt _ ⟨b'_pools, fun a' other => ?_⟩ ?_ recs ?_
      · rw [b'_holdings]
        simp [Holdings.deposit, Function.update_of_ne other, cash_eq, wrapper_eq, holding_eq, others a' other]
      · refine ⟨?_, ?_, pooled_len, fun j => ?_, ?_⟩
        · rw [b'_holdings]; simp [Holdings.deposit, sum_eq, acc_mid, held_cash, cash_eq]
        · rw [b'_holdings]; simp only [Holdings.deposit, holding_eq]; exact owners_rep
        · rw [b'_pools, b'_holdings]; simp only [Holdings.deposit, wrapper_eq]; exact pooled j
        · rw [b'_holdings]; exact left_rel
      · rw [b'_records]
        convert recs_rep using 1
        funext j m
        rw [taken_rep.1, weight]

/-! ## Splitting -/

theorem leaveOne_cost_le (f : ℕ → Record (Key Acct ℕ)) (p : ℕ) (k : Key Acct ℕ) (s : ℕ) :
    (leaveOne f p k s).2 ≤ basisIn ((f p).get k) := by
  unfold leaveOne
  cases took : (f p).take k s with
  | none => simp
  | some result =>
    obtain ⟨r', c⟩ := result
    obtain ⟨held, found, -, enough, rfl, -⟩ := Record.take_accepted _ _ _ _ _ took
    simp [found, basisIn, held.basisOf_le s enough]

/-- Moving shares from one key to another fits wherever a record has room for
all it holds under the first key to come in under the second. -/
theorem move_fits (f : ℕ → Record (Key Acct ℕ)) (p : ℕ) (old new : Key Acct ℕ) (s : ℕ)
    (enough : s ≤ sharesIn ((f p).get old))
    (room : (f p).Room new (sharesIn ((f p).get old)) (basisIn ((f p).get old))) (key_fits : KeyFits new) :
    Fits (leaveOne f p old s).1 new s (leaveOne f p old s).2 := by
  obtain ⟨le_shares, le_cost, le_length⟩ := leaveOne_le f p old new s
  have := leaveOne_cost_le f p old s
  obtain ⟨s_room, c_room, l_room⟩ := room
  exact ⟨by omega, by omega, .inr (by omega), key_fits⟩

theorem split_loop_spec (self0 : books.Books) (b : RustSpecBooks J W) (a : Usize)
    (lt : a.val < self0.accounts.length) (pooled : PooledRep J (self0.accounts.val[a.val]'lt) b (Acct.of a))
    (R : SpecRecords J) (rep : RecordsRep self0.records R) (slot next : Usize) (taken : books.Block)
    (once : ((parts taken.owners).map (·.1)).Nodup) (below : ∀ x ∈ parts taken.owners, x.1 < Usize.max)
    (fits : ∀ j, ∀ x ∈ parts taken.owners, 0 < x.2 →
      Fits (leaveOne (R j) x.1 (b.keyOf (Acct.of a) slot.val taken.security.val j) x.2).1
        (b.keyOf (Acct.of a) next.val taken.security.val j) x.2
        (leaveOne (R j) x.1 (b.keyOf (Acct.of a) slot.val taken.security.val j) x.2).2) :
    books.Books.split_loop self0 a slot taken next 0#usize ⦃ accounts records taken' =>
      accounts = self0.accounts ∧ taken' = taken ∧ RecordsRep records fun j m =>
        enterOne (fun m => (leaveOne (R j) m (b.keyOf (Acct.of a) slot.val taken.security.val j)
            (Ownership.amountOf m (parts taken.owners))).1) m (b.keyOf (Acct.of a) next.val taken.security.val j)
          (Ownership.amountOf m (parts taken.owners))
          (leaveOne (R j) m (b.keyOf (Acct.of a) slot.val taken.security.val j)
            (Ownership.amountOf m (parts taken.owners))).2 ⦄ := by
  unfold books.Books.split_loop
  apply loop.spec_decr_nat (measure := fun (_, c) => J - c.val)
    (inv := fun (self, c) => c.val ≤ J ∧ self.accounts = self0.accounts ∧ RecordsRep self.records (mixed R
      (fun j m => enterOne (fun m => (leaveOne (R j) m (b.keyOf (Acct.of a) slot.val taken.security.val j)
            (Ownership.amountOf m (parts taken.owners))).1) m (b.keyOf (Acct.of a) next.val taken.security.val j)
          (Ownership.amountOf m (parts taken.owners))
          (leaveOne (R j) m (b.keyOf (Acct.of a) slot.val taken.security.val j)
            (Ownership.amountOf m (parts taken.owners))).2) c.val))
  · rintro ⟨self, c⟩ ⟨le, accounts, self_rep⟩
    simp only
    unfold books.Books.split_loop.body
    dsimp only
    split
    · have lt_c : c.val < J := by have := self_rep.1; scalar_tac
      let j : Fin J := ⟨c.val, lt_c⟩
      have lt' : a.val < self.accounts.length := by rw [accounts]; exact lt
      have pooled' : PooledRep J (self.accounts.val[a.val]'lt') b (Acct.of a) := by
        simp only [accounts]; exact pooled
      step with key_of_spec self b a lt' pooled' c j rfl slot taken.security as ⟨old, old_eq⟩
      step with key_of_spec self b a lt' pooled' c j rfl next taken.security as ⟨new, new_eq⟩
      step with move_all_spec self _ self_rep c j rfl old new taken.owners once below
        (fun x mem pos => by rw [mixed_at _ _ c.val j rfl, old_eq, new_eq]; exact fits j x mem pos)
        as ⟨out, out_accounts, out_rep⟩
      step as ⟨c1, c1_eq⟩
      refine ⟨by omega, out_accounts.trans accounts, ?_, by omega⟩
      rw [mixed_at _ _ c.val j rfl, old_eq, new_eq] at out_rep
      rw [c1_eq]
      have := mixed_succ R (fun j m => enterOne (fun m => (leaveOne (R j) m
          (b.keyOf (Acct.of a) slot.val taken.security.val j) (Ownership.amountOf m (parts taken.owners))).1) m
        (b.keyOf (Acct.of a) next.val taken.security.val j) (Ownership.amountOf m (parts taken.owners))
        (leaveOne (R j) m (b.keyOf (Acct.of a) slot.val taken.security.val j)
          (Ownership.amountOf m (parts taken.owners))).2) j
      exact this ▸ out_rep
    · have all : c.val = J := by have := self_rep.1; scalar_tac
      simp only [WP.spec_ok]
      refine ⟨accounts, rfl, ?_⟩
      rw [all, mixed_all] at self_rep
      exact self_rep
  · refine ⟨by simp, rfl, ?_⟩
    rw [show (0#usize).val = 0 from rfl, mixed_zero]
    exact rep

theorem split_fields (b : RustSpecBooks J W) (a : Acct) (slot shares : ℕ) (h' : Holdings ℕ Acct ℕ W)
    (taken : Block ℕ ℕ) (took : b.holdings.takeOut a slot shares = some (h', taken)) :
    ∃ b', b.split a slot shares = some b' ∧ b'.holdings = h'.addBlock a taken ∧ b'.pools = b.pools ∧
      b'.records = Books.enter
        (fun j m => (leaveOne (b.records j) m (b.keyOf a slot taken.security j) (taken.owners.weightOf m)).1)
        (b.keyOf a (b.holdings.lots a).length taken.security) taken.owners.weightOf
        (fun j m => (leaveOne (b.records j) m (b.keyOf a slot taken.security j) (taken.owners.weightOf m)).2) := by
  unfold Books.split
  split
  · rename_i none; simp [Holdings.split, took] at none
  · rename_i after' taken' moved
    simp only [Holdings.split, took, Option.map_some, Option.some.injEq, Prod.mk.injEq] at moved
    obtain ⟨rfl, rfl⟩ := moved
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Each owner's part of shares taken out of a block is no more than their
record holds under the block's key. -/
theorem taken_le (b : RustSpecBooks J W) (a : Acct) (slot shares : ℕ) (held : Block ℕ ℕ)
    (found : (b.holdings.lots a)[slot]? = some (some held)) (pos : 0 < shares) (enough : shares ≤ held.shares)
    (j : Fin J) (m : ℕ) :
    (held.taken shares pos).owners.weightOf m ≤ sharesIn ((b.records j m).get (b.keyOf a slot held.security j)) := by
  have := (Ownership.partOf_le held.owners shares enough m).trans (b.block_le a slot held found j m)
  simpa [Block.taken, Ownership.weightOf_apportion, Record.sharesAt] using this

theorem split_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (a slot : Usize)
    (lt : a.val < r.accounts.length) (shares : U64) (room : (b.holdings.lots (Acct.of a)).length < Usize.max)
    (rooms : ∀ held, (b.holdings.lots (Acct.of a))[slot.val]? = some (some held) → ∀ j member,
      (b.records j member).Room (b.keyOf (Acct.of a) (b.holdings.lots (Acct.of a)).length held.security j)
        (sharesIn ((b.records j member).get (b.keyOf (Acct.of a) slot.val held.security j)))
        (basisIn ((b.records j member).get (b.keyOf (Acct.of a) slot.val held.security j)))) :
    books.Books.split r a slot shares ⦃ out => out.2.accounts.length = r.accounts.length ∧
      InPlace (Represents J) r (b.split (Acct.of a) slot.val shares.val) out ⦄ := by
  have acc_rep := account_at rep a lt
  obtain ⟨held_cash, owners_rep, pooled_len, pooled, slots⟩ := acc_rep
  unfold books.Books.split
  step with take_out_spec rep a slot lt shares as ⟨res, mid, mid_rel⟩
  cases took : b.holdings.takeOut (Acct.of a) slot.val shares.val with
  | none =>
    rw [took] at mid_rel
    obtain ⟨rfl, rfl⟩ := mid_rel
    have refused : b.split (Acct.of a) slot.val shares.val = none := by
      rw [← Option.not_isSome_iff_eq_none, Books.split_isSome, ← Holdings.takeOut_isSome, took]
      simp
    simp [refused]
  | some result =>
    obtain ⟨h', spec_taken⟩ := result
    rw [took] at mid_rel
    obtain ⟨taken, rfl, taken_rep, records_eq, left, accounts_eq, left_rel, lots_eq, cash_eq, wrapper_eq, holding_eq,
      others⟩ := mid_rel
    obtain ⟨b', moved, b'_holdings, b'_pools, b'_records⟩ :=
      split_fields b (Acct.of a) slot.val shares.val h' spec_taken took
    obtain ⟨held, pos, found, enough, taken_eq, -⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
    obtain ⟨t_pos, t_small, t_once, t_below⟩ := owners_small taken_rep.2.2
    have security : taken.security.val = held.security := by rw [taken_rep.1, taken_eq]; rfl
    simp only
    have lt' : a.val < mid.accounts.length := by rw [accounts_eq]; simpa using lt
    have acc_mid : mid.accounts.val[a.val]'lt' = { r.accounts.val[a.val] with lots := left } := by
      simp [accounts_eq]
    step with alloc.vec.Vec.index_usize_spec _ _ lt' as ⟨acc, acc_eq⟩
    rw [acc_mid] at acc_eq
    subst acc_eq
    have next_eq : left.len.val = (b.holdings.lots (Acct.of a)).length := by
      have := left_rel.length_eq
      rw [lots_eq, List.length_set] at this
      simpa using this
    have pooled' : PooledRep J (mid.accounts.val[a.val]'lt') b (Acct.of a) := by
      rw [acc_mid]; exact ⟨pooled_len, pooled⟩
    have weight : ∀ m, spec_taken.owners.weightOf m = Ownership.amountOf m (parts taken.owners) := by
      intro m; rw [taken_rep.2.2.1]; rfl
    step with split_loop_spec mid b a lt' pooled' b.records (records_eq ▸ rep.2.2) slot left.len taken t_once t_below
      (fun j x mem _ => by
        rw [next_eq, security]
        apply move_fits
        · have := taken_le b (Acct.of a) slot.val shares.val held found pos enough j x.1
          rw [← taken_eq, weight, amountOf_nodup_mem _ t_once x mem] at this
          exact this
        · exact rooms held found j x.1
        · exact keyFits_keyOf b _ _ _ j (acct_lt a lt) room)
      as ⟨accs, recs, taken1, accs_eq, taken1_eq, recs_rep⟩
    rw [taken1_eq]
    have lt'' : a.val < accs.length := by rw [accs_eq]; exact lt'
    step with alloc.vec.Vec.index_mut_usize_spec _ _ lt'' as ⟨acc3, back3, acc3_eq, back3_eq⟩
    simp only [accs_eq, acc_mid] at acc3_eq
    subst acc3_eq back3_eq
    have room' : left.val.length < Usize.max := by
      have := left_rel.length_eq
      rw [lots_eq, List.length_set] at this
      rw [this]; exact room
    step with alloc.vec.Vec.push_spec _ _ room' as ⟨lots, lots_eq'⟩
    simp only [moved, InPlace, true_and]
    refine ⟨by simp [accs_eq, accounts_eq], ?_⟩
    have accounts_set : accs.set a { r.accounts.val[a.val] with lots := lots }
        = r.accounts.set a { r.accounts.val[a.val] with lots := lots } := by
      apply alloc.vec.Vec.ext; simp [accs_eq, accounts_eq]
    rw [accounts_set]
    refine represents_set (b' := b') rep a lt _ ⟨b'_pools, fun a' other => ?_⟩ ?_ recs ?_
    · rw [b'_holdings]
      simp [Holdings.addBlock, Function.update_of_ne other, cash_eq, wrapper_eq, holding_eq, others a' other]
    · refine ⟨?_, ?_, pooled_len, fun j => ?_, ?_⟩
      · rw [b'_holdings]; simp [Holdings.addBlock, held_cash, cash_eq]
      · rw [b'_holdings]; simp only [Holdings.addBlock, holding_eq]; exact owners_rep
      · rw [b'_pools, b'_holdings]; simp only [Holdings.addBlock, wrapper_eq]; exact pooled j
      · rw [b'_holdings]
        simp only [Holdings.addBlock, Function.update_self, lots_eq']
        exact List.rel_append left_rel (List.Forall₂.cons taken_rep List.Forall₂.nil)
    · rw [b'_records]
      convert recs_rep using 1
      funext j m
      simp only [Books.enter, enterOne, Books.keyOf, weight, taken_rep.1, next_eq]

/-! ## Passing a block at a death -/

/-- What a dead owner's shares carry to their successors (`Valued.carry`),
where `reached` and `value` are what a valuation gives, or none. -/
theorem carry_spec (cost shares reached value : U64) (v : Option Valued)
    (reached_eq : reached.val = v.elim 0 (·.shares)) (value_eq : value.val = v.elim 0 (·.value))
    (fits : cost.val + value.val ≤ U64.max) :
    books.carry cost shares reached value ⦃ c => c.val = Valued.carry v shares.val cost.val ⦄ := by
  unfold books.carry
  cases v with
  | none =>
    simp only [Option.elim] at reached_eq
    have : ¬ (0#u64 < reached) := by scalar_tac
    simp [this, Valued.carry]
  | some v =>
    simp only [Option.elim] at reached_eq value_eq
    have := v.some
    have pos : 0#u64 < reached := by scalar_tac
    simp only [pos, ↓reduceIte]
    split
    · have le : reached.val ≤ shares.val := by scalar_tac
      step with portion_spec cost reached shares (by omega) le as ⟨p, p_eq⟩
      have p_le : p.val ≤ cost.val := by
        rw [p_eq]
        exact Nat.div_le_of_le_mul (Nat.mul_comm shares.val cost.val ▸ Nat.mul_le_mul_left _ le)
      step as ⟨d, d_eq⟩
      step as ⟨c, c_eq⟩
      simp only [Valued.carry, ← reached_eq, le, ↓reduceIte]
      omega
    · have : ¬ v.shares ≤ shares.val := by scalar_tac
      simp [Valued.carry, this]

/-- A country's entry in a vector of amounts that lists `f` of each. -/
theorem val_of_ofFn (v : alloc.vec.Vec U64) (f : Fin J → ℕ) (eq : v.val.map (·.val) = List.ofFn f) (j : Fin J)
    (lt : j.val < v.val.length) : (v.val[j.val]'lt).val = f j := by
  have := congrArg (·[j.val]?) eq
  simp only [List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, List.getElem?_ofFn, j.isLt,
    ↓reduceDIte, Option.some.injEq] at this
  exact this

theorem pass_loop_spec (self0 : books.Books) (b : RustSpecBooks J W) (a : Usize)
    (lt : a.val < self0.accounts.length) (pooled : PooledRep J (self0.accounts.val[a.val]'lt) b (Acct.of a))
    (R : SpecRecords J) (rep : RecordsRep self0.records R) (slot died security : Usize) (dying : U64)
    (reached values : alloc.vec.Vec U64) (valued : Fin J → Option Valued)
    (reached_eq : reached.val.map (·.val) = List.ofFn fun j => (valued j).elim 0 (·.shares))
    (values_eq : values.val.map (·.val) = List.ofFn fun j => (valued j).elim 0 (·.value))
    (ps : alloc.vec.Vec books.Part) (once : ((parts ps).map (·.1)).Nodup) (pos : 0 < amounts (parts ps))
    (small : amounts (parts ps) ≤ U64.max) (below : ∀ x ∈ parts ps, x.1 < Usize.max)
    (carry_fits : ∀ j, (leaveOne (R j) died.val (b.keyOf (Acct.of a) slot.val security.val j) dying.val).2
      + (valued j).elim 0 (·.value) ≤ U64.max)
    (fits : ∀ j, ∀ x ∈ parts ps, 0 < x.2 →
      Fits (Function.update (R j) died.val (leaveOne (R j) died.val
          (b.keyOf (Acct.of a) slot.val security.val j) dying.val).1 x.1)
        (b.keyOf (Acct.of a) slot.val security.val j) x.2
        (Ownership.amountOf x.1 (divideList (parts ps) (Valued.carry (valued j) dying.val (leaveOne (R j) died.val
          (b.keyOf (Acct.of a) slot.val security.val j) dying.val).2)))) :
    books.Books.pass_loop self0 a slot died reached values security dying ps 0#usize ⦃ accounts records =>
      accounts = self0.accounts ∧ RecordsRep records fun j m =>
        enterOne (Function.update (R j) died.val (leaveOne (R j) died.val
            (b.keyOf (Acct.of a) slot.val security.val j) dying.val).1) m
          (b.keyOf (Acct.of a) slot.val security.val j) (Ownership.amountOf m (parts ps))
          (Ownership.amountOf m (divideList (parts ps) (Valued.carry (valued j) dying.val (leaveOne (R j) died.val
            (b.keyOf (Acct.of a) slot.val security.val j) dying.val).2))) ⦄ := by
  have reached_length : reached.val.length = J := by simpa using congrArg List.length reached_eq
  have values_length : values.val.length = J := by simpa using congrArg List.length values_eq
  unfold books.Books.pass_loop
  apply loop.spec_decr_nat (measure := fun (_, c) => J - c.val)
    (inv := fun (self, c) => c.val ≤ J ∧ self.accounts = self0.accounts ∧ RecordsRep self.records (mixed R
      (fun j m => enterOne (Function.update (R j) died.val (leaveOne (R j) died.val
            (b.keyOf (Acct.of a) slot.val security.val j) dying.val).1) m
          (b.keyOf (Acct.of a) slot.val security.val j) (Ownership.amountOf m (parts ps))
          (Ownership.amountOf m (divideList (parts ps) (Valued.carry (valued j) dying.val (leaveOne (R j) died.val
            (b.keyOf (Acct.of a) slot.val security.val j) dying.val).2)))) c.val))
  · rintro ⟨self, c⟩ ⟨le, accounts, self_rep⟩
    simp only
    unfold books.Books.pass_loop.body
    dsimp only
    split
    · have lt_c : c.val < J := by have := self_rep.1; scalar_tac
      let j : Fin J := ⟨c.val, lt_c⟩
      have lt' : a.val < self.accounts.length := by rw [accounts]; exact lt
      have pooled' : PooledRep J (self.accounts.val[a.val]'lt') b (Acct.of a) := by
        simp only [accounts]; exact pooled
      step with key_of_spec self b a lt' pooled' c j rfl slot security as ⟨k, k_eq⟩
      step with leave_spec self _ self_rep c j rfl died k dying as ⟨cost, mid, mid_accounts, mid_rep, cost_eq⟩
      rw [mixed_at _ _ c.val j rfl, k_eq] at mid_rep cost_eq
      have lt_r : c.val < reached.length := by simp only [alloc.vec.Vec.length]; omega
      step with alloc.vec.Vec.index_usize_spec _ _ lt_r as ⟨r, r_eq⟩
      have lt_v : c.val < values.length := by simp only [alloc.vec.Vec.length]; omega
      step with alloc.vec.Vec.index_usize_spec _ _ lt_v as ⟨v, v_eq⟩
      have r_is : r.val = (valued j).elim 0 (·.shares) := by
        rw [r_eq]; exact val_of_ofFn reached _ reached_eq j (by omega)
      have v_is : v.val = (valued j).elim 0 (·.value) := by
        rw [v_eq]; exact val_of_ofFn values _ values_eq j (by omega)
      step with carry_spec cost dying r v (valued j) r_is v_is (by rw [cost_eq, v_is]; exact carry_fits j)
        as ⟨carried, carried_eq⟩
      rw [cost_eq] at carried_eq
      step with divide_spec ps carried pos small as ⟨costs, costs_eq⟩
      have people : (parts costs).map (·.1) = (parts ps).map (·.1) := by rw [costs_eq, divideList_fst]
      step with enter_all_spec mid _ mid_rep c j rfl k ps costs once people below
        (fun x mem pos => by
          rw [Function.update_self, k_eq, costs_eq, carried_eq]
          exact fits j x mem pos)
        as ⟨out, out_accounts, out_rep⟩
      step as ⟨c1, c1_eq⟩
      refine ⟨by omega, out_accounts.trans (mid_accounts.trans accounts), ?_, by omega⟩
      rw [Function.update_idem, Function.update_self, k_eq, costs_eq, carried_eq] at out_rep
      rw [c1_eq]
      have := mixed_succ R (fun j m => enterOne (Function.update (R j) died.val (leaveOne (R j) died.val
            (b.keyOf (Acct.of a) slot.val security.val j) dying.val).1) m
          (b.keyOf (Acct.of a) slot.val security.val j) (Ownership.amountOf m (parts ps))
          (Ownership.amountOf m (divideList (parts ps) (Valued.carry (valued j) dying.val (leaveOne (R j) died.val
            (b.keyOf (Acct.of a) slot.val security.val j) dying.val).2)))) j
      exact this ▸ out_rep
    · have all : c.val = J := by have := self_rep.1; scalar_tac
      simp only [WP.spec_ok]
      refine ⟨accounts, ?_⟩
      rw [all, mixed_all] at self_rep
      exact self_rep
  · refine ⟨by simp, rfl, ?_⟩
    rw [show (0#usize).val = 0 from rfl, mixed_zero]
    exact rep

/-- What `held` found stands for what the specification's slot holds. -/
theorem held_rel {acc : books.Account} {spec : List (Option (Block ℕ ℕ))} (slots : List.Forall₂ SlotRep acc.lots.val spec)
    (slot : ℕ) : SlotRep ((acc.lots.val[slot]?).join) ((spec[slot]?).join) := by
  rcases Nat.lt_or_ge slot acc.lots.val.length with in_range | past
  · have spec_range : slot < spec.length := slots.length_eq ▸ in_range
    rw [List.getElem?_eq_getElem in_range, List.getElem?_eq_getElem spec_range]
    have := slots.get in_range spec_range
    cases h1 : acc.lots.val[slot] <;> cases h2 : spec[slot] <;> simp_all [SlotRep]
  · rw [List.getElem?_eq_none past, List.getElem?_eq_none (slots.length_eq ▸ past)]
    simp [SlotRep]

theorem pass_fields (b : RustSpecBooks J W) (a : Acct) (slot died : ℕ) (heirs : Ownership ℕ)
    (valued : Fin J → Option Valued) (held : Block ℕ ℕ) (found : (b.holdings.lots a)[slot]? = some (some held)) :
    (b.pass a slot died heirs valued).1.holdings = b.holdings.passBlock a slot died heirs ∧
      (b.pass a slot died heirs valued).1.pools = b.pools ∧
      (b.pass a slot died heirs valued).1.records = Books.enter
        (fun j m => (leaveOne (b.records j) m (b.keyOf a slot held.security j)
          (Books.dying died (held.owners.weightOf died) m)).1)
        (b.keyOf a slot held.security) (heirs.partOf (held.owners.weightOf died))
        (Books.passCost heirs (held.owners.weightOf died) fun j =>
          Valued.carry (valued j) (held.owners.weightOf died) (leaveOne (b.records j) died
            (b.keyOf a slot held.security j) (Books.dying died (held.owners.weightOf died) died)).2) := by
  unfold Books.pass
  split
  · rename_i held' found'
    rw [found] at found'
    cases found'
    exact ⟨rfl, rfl, rfl⟩
  · rename_i none
    exact absurd found (none held)

theorem pass_none (b : RustSpecBooks J W) (a : Acct) (slot died : ℕ) (heirs : Ownership ℕ)
    (valued : Fin J → Option Valued) (empty : ∀ held, (b.holdings.lots a)[slot]? ≠ some (some held)) :
    (b.pass a slot died heirs valued).1 = b := by
  unfold Books.pass
  split
  · rename_i held found; exact absurd found (empty held)
  · rfl

theorem divideList_zero (l : List (ℕ × ℕ)) (pos : 0 < amounts l) (m : ℕ) :
    Ownership.amountOf m (divideList l 0) = 0 := by
  have := Ownership.amountOf_le_sum m (divideList l 0)
  have := amounts_divideList l 0 pos
  simp only [amounts] at *
  omega

/-- The people of an ownership passed at a death are its own or the heirs'. -/
theorem passList_below (owners heirs : List (ℕ × ℕ)) (died : ℕ) (below : ∀ x ∈ owners, x.1 < Usize.max)
    (heirs_below : ∀ x ∈ heirs, x.1 < Usize.max) : ∀ x ∈ passList owners heirs died, x.1 < Usize.max := by
  intro x mem
  have : x.1 ∈ (passList owners heirs died).map (·.1) := List.mem_map_of_mem mem
  rcases Ownership.mem_addAll x.1 _ _ this with kept | added
  · obtain ⟨y, mem', is⟩ := List.mem_map.mp kept
    exact is ▸ below y (List.mem_of_mem_filter mem')
  · rw [divideList_fst] at added
    obtain ⟨y, mem', is⟩ := List.mem_map.mp added
    exact is ▸ heirs_below y mem'

theorem pass_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (a slot died : Usize)
    (lt : a.val < r.accounts.length) (successors : alloc.vec.Vec books.Part) (heirs : Ownership ℕ)
    (same : parts successors = heirs.owners) (small : heirs.Small)
    (reached values : alloc.vec.Vec U64) (valued : Fin J → Option Valued)
    (reached_eq : reached.val.map (·.val) = List.ofFn fun j => (valued j).elim 0 (·.shares))
    (values_eq : values.val.map (·.val) = List.ofFn fun j => (valued j).elim 0 (·.value))
    (rooms : ∀ held, (b.holdings.lots (Acct.of a))[slot.val]? = some (some held) → ∀ j member,
      (b.records j member).Room (b.keyOf (Acct.of a) slot.val held.security j)
        (sharesIn ((b.records j died.val).get (b.keyOf (Acct.of a) slot.val held.security j)))
        (basisIn ((b.records j died.val).get (b.keyOf (Acct.of a) slot.val held.security j))
          + (valued j).elim 0 (·.value))) :
    books.Books.pass r a slot died successors reached values ⦃ out => out.accounts.length = r.accounts.length ∧
      Represents J out (b.pass (Acct.of a) slot.val died.val heirs valued).1 ⦄ := by
  have acc_rep := account_at rep a lt
  obtain ⟨held_cash, owners_rep, pooled_len, pooled, slots⟩ := acc_rep
  have s_rep : OwnersRep successors heirs := ⟨same, by simpa [amounts] using small.1, small.2⟩
  obtain ⟨s_pos, s_small, s_once, s_below⟩ := owners_small s_rep
  unfold books.Books.pass
  step with held_spec a slot lt as ⟨o, o_eq⟩
  have slot_rel := held_rel slots slot.val
  rw [← o_eq] at slot_rel
  cases o with
  | none =>
    have empty : ∀ held, (b.holdings.lots (Acct.of a))[slot.val]? ≠ some (some held) := by
      intro held found
      rw [found] at slot_rel
      exact slot_rel
    simp only [WP.spec_ok, pass_none b _ _ _ heirs valued empty]
    exact ⟨trivial, rep⟩
  | some held =>
    obtain ⟨spec_held, spec_found⟩ : ∃ spec_held, (b.holdings.lots (Acct.of a))[slot.val]? = some (some spec_held) := by
      cases found : (b.holdings.lots (Acct.of a))[slot.val]? with
      | none => rw [found] at slot_rel; exact slot_rel.elim
      | some s => cases s with
        | none => rw [found] at slot_rel; exact slot_rel.elim
        | some s => exact ⟨s, rfl⟩
    have key_fits : ∀ j, KeyFits (b.keyOf (Acct.of a) slot.val spec_held.security j) := by
      intro j
      have slot_lt : slot.val < (b.holdings.lots (Acct.of a)).length := (List.getElem?_eq_some_iff.mp spec_found).1
      have := slots.length_eq
      have := (r.accounts.val[a.val]'lt).lots.property
      exact keyFits_keyOf b _ _ _ j (acct_lt a lt) (by omega)
    rw [spec_found] at slot_rel
    obtain ⟨sec_eq, day_eq, h_rep⟩ := slot_rel
    obtain ⟨h_pos, h_small, h_once, h_below⟩ := owners_small h_rep
    obtain ⟨b_holdings, b_pools, b_records⟩ :=
      pass_fields b (Acct.of a) slot.val died.val heirs valued spec_held spec_found
    simp only
    step with amount_of_spec died held.owners h_small as ⟨w, w_eq⟩
    rw [h_rep.1] at w_eq
    step with pass_shares_spec held.owners died successors h_once h_small h_below s_pos s_small s_below
      as ⟨owners, owners_eq⟩
    rw [h_rep.1, same] at owners_eq
    have lt_s : slot.val < (r.accounts.val[a.val]).lots.length := by
      by_contra past
      simp only [alloc.vec.Vec.length, not_lt] at past
      simp [List.getElem?_eq_none past] at o_eq
    step with alloc.vec.Vec.index_mut_usize_spec _ _ lt as ⟨acc, back, acc_eq, back_eq⟩
    subst acc_eq back_eq
    step with alloc.vec.Vec.index_mut_usize_spec _ _ lt_s as ⟨_, back1, _, back1_eq⟩
    subst back1_eq
    -- The block after, in Rust and in the specification.
    have block_rel : BlockRep { held with owners } (spec_held.pass died.val heirs) := by
      refine ⟨sec_eq, day_eq, ?_, ?_, ?_⟩
      · rw [owners_eq]; rfl
      · have := spec_held.owners.total_passShares died.val heirs
        simp only [Ownership.total] at this
        simpa [Block.pass, amounts, this] using h_rep.2.1
      · simp only [Block.pass, passShares_eq]
        exact passList_below _ _ _ h_rep.2.2 small.2
    have accounts_rep : ∀ (records : alloc.vec.Vec (alloc.vec.Vec books.Record)),
        RecordsRep records (b.pass (Acct.of a) slot.val died.val heirs valued).1.records →
        Represents J { accounts := r.accounts.set a { r.accounts.val[a.val] with
          lots := (r.accounts.val[a.val]).lots.set slot (some { held with owners }) }, records }
          (b.pass (Acct.of a) slot.val died.val heirs valued).1 := by
      intro records records_rep
      refine represents_set rep a lt _ ⟨b_pools, fun a' other => ?_⟩ ?_ records records_rep
      · rw [b_holdings]
        simp [Holdings.passBlock, spec_found, Function.update_of_ne other]
      · refine ⟨?_, ?_, pooled_len, fun j => ?_, ?_⟩
        · rw [b_holdings, Holdings.cash_passBlock]; exact held_cash
        · rw [b_holdings]; simp only [Holdings.passBlock, spec_found]; exact owners_rep
        · rw [b_pools, b_holdings]; simp only [Holdings.passBlock, spec_found]; exact pooled j
        · rw [b_holdings]
          simp only [Holdings.passBlock, spec_found, Function.update_self, alloc.vec.Vec.set_val_eq]
          exact forall₂_set slots slot.val _ _ block_rel
    have dying_eq : spec_held.owners.weightOf died.val = w.val := w_eq.symm
    split
    · have w_pos : 0 < w.val := by scalar_tac
      step with divide_spec successors w s_pos s_small as ⟨ps, ps_eq⟩
      rw [same] at ps_eq
      obtain ⟨p_pos, p_small, p_once, p_below⟩ := divided_small heirs w.val w_pos (by scalar_tac) small.2
      rw [← ps_eq] at p_pos p_small p_once p_below
      have lt' : a.val < (r.accounts.set a { r.accounts.val[a.val] with
          lots := (r.accounts.val[a.val]).lots.set slot (some { held with owners }) }).length := by simpa using lt
      have pooled' : PooledRep J ((r.accounts.set a { r.accounts.val[a.val] with
          lots := (r.accounts.val[a.val]).lots.set slot (some { held with owners }) }).val[a.val]'lt') b (Acct.of a) := by
        simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self]; exact ⟨pooled_len, pooled⟩
      have w_le : ∀ j, w.val ≤ sharesIn ((b.records j died.val).get (b.keyOf (Acct.of a) slot.val spec_held.security j)) := by
        intro j
        have := b.block_le (Acct.of a) slot.val spec_held spec_found j died.val
        rw [dying_eq] at this
        simpa [Record.sharesAt] using this
      have left_le : ∀ j, (leaveOne (b.records j) died.val (b.keyOf (Acct.of a) slot.val spec_held.security j) w.val).2
          ≤ basisIn ((b.records j died.val).get (b.keyOf (Acct.of a) slot.val spec_held.security j)) :=
        fun j => leaveOne_cost_le (b.records j) died.val (b.keyOf (Acct.of a) slot.val spec_held.security j) w.val
      have carried_le : ∀ j, Valued.carry (valued j) w.val (leaveOne (b.records j) died.val
          (b.keyOf (Acct.of a) slot.val spec_held.security j) w.val).2
          ≤ basisIn ((b.records j died.val).get (b.keyOf (Acct.of a) slot.val spec_held.security j))
            + (valued j).elim 0 (·.value) := fun j =>
        (Valued.carry_le _ _ _).trans (Nat.add_le_add_right (left_le j) _)
      step with pass_loop_spec { r with accounts := r.accounts.set a { r.accounts.val[a.val] with
          lots := (r.accounts.val[a.val]).lots.set slot (some { held with owners }) } } b a lt' pooled' b.records rep.2.2
        slot died held.security w reached values valued reached_eq values_eq ps p_once p_pos p_small p_below
        (fun j => by
          rw [sec_eq]
          obtain ⟨-, c_room, -⟩ := rooms spec_held spec_found j died.val
          have := left_le j
          omega)
        (fun j x mem pos => by
          rw [sec_eq]
          have x_le : x.2 ≤ w.val := by
            have := le_amounts _ x mem
            rw [ps_eq, amounts_divideList _ _ heirs.someWeight] at this
            exact this
          have cost_le : Ownership.amountOf x.1 (divideList (parts ps) (Valued.carry (valued j) w.val
              (leaveOne (b.records j) died.val (b.keyOf (Acct.of a) slot.val spec_held.security j) w.val).2))
              ≤ amounts (divideList (parts ps) (Valued.carry (valued j) w.val
                (leaveOne (b.records j) died.val (b.keyOf (Acct.of a) slot.val spec_held.security j) w.val).2)) :=
            Ownership.amountOf_le_sum _ _
          rw [amounts_divideList _ _ p_pos] at cost_le
          have := carried_le j
          have := w_le j
          by_cases at_died : x.1 = died.val
          · rw [at_died, Function.update_self]
            obtain ⟨s_le, c_le, l_le⟩ := leaveOne_le (b.records j) died.val
              (b.keyOf (Acct.of a) slot.val spec_held.security j) (b.keyOf (Acct.of a) slot.val spec_held.security j) w.val
            obtain ⟨s_room, c_room, l_room⟩ := rooms spec_held spec_found j died.val
            exact ⟨by omega, by rw [at_died] at cost_le; omega, .inr (by omega), key_fits j⟩
          · rw [Function.update_of_ne at_died]
            obtain ⟨s_room, c_room, l_room⟩ := rooms spec_held spec_found j x.1
            exact ⟨by omega, by omega, .inr l_room, key_fits j⟩)
        as ⟨accs, recs, accs_eq, recs_rep⟩
      refine ⟨by simp [accs_eq], ?_⟩
      rw [accs_eq]
      apply accounts_rep
      rw [b_records]
      convert recs_rep using 1
      funext j m
      have leave_fun : (fun m => (leaveOne (b.records j) m (b.keyOf (Acct.of a) slot.val spec_held.security j)
          (Books.dying died.val (spec_held.owners.weightOf died.val) m)).1)
          = Function.update (b.records j) died.val (leaveOne (b.records j) died.val
            (b.keyOf (Acct.of a) slot.val spec_held.security j) w.val).1 := by
        funext m
        by_cases at_died : m = died.val
        · subst at_died; simp [Books.dying, dying_eq]
        · simp [Books.dying, at_died, leaveOne_zero]
      simp only [Books.enter]
      have at_m := congrFun leave_fun m
      rw [at_m]
      simp only [enterOne, sec_eq, Books.passCost, dying_eq, w_pos, ↓reduceDIte, Books.dying, ↓reduceIte,
        Ownership.partOf, divide_eq, ps_eq, Ownership.apportion]
    · have w_zero : w.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨by simp, ?_⟩
      apply accounts_rep
      rw [b_records]
      convert rep.2.2 using 1
      funext j m
      simp [Books.enter, Books.dying, dying_eq, w_zero, leaveOne_zero, Ownership.partOf, divide_eq,
        divideList_zero _ heirs.someWeight]

end Merrillfront.RustBooks
