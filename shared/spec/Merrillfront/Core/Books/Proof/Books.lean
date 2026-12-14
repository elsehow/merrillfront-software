module

public import Merrillfront.Core.Books.Proof.Records

/-!
# When Rust books stand for the specification's

The Rust books stand for specification books (`Represents`) when every opened
account holds the same cash, owners and slots, each block the same security,
date and owners, a country pools in it exactly when the specification's
pools say it does with its wrapper, every account not yet opened holds
nothing, and for each country each person's record holds the same under
every key (`RecordRep`), a person past the end of Rust's list holding none.

Then the record-level steps of the Rust books: taking one person's shares out
of their record under a key (`Books.leave`), putting them in (`Books.enter`),
and doing either for each owner of a block in turn.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.RustBooks

variable {J : ℕ} {W : Type}

/-- Each country's record of each person. -/
abbrev SpecRecords (J : ℕ) := Fin J → ℕ → Record (Key Acct ℕ)

/-- A Rust list of owners stands for an ownership whose weights fit in a
`u64` and whose people Rust can count past. -/
def OwnersRep (v : alloc.vec.Vec books.Part) (o : Ownership ℕ) : Prop :=
  parts v = o.owners ∧ amounts o.owners ≤ U64.max ∧ ∀ x ∈ o.owners, x.1 < Usize.max

def BlockRep (rb : books.Block) (sb : Block ℕ ℕ) : Prop :=
  rb.security.val = sb.security ∧ rb.acquired.val = sb.acquired.days ∧ OwnersRep rb.owners sb.owners

def SlotRep : Option books.Block → Option (Block ℕ ℕ) → Prop
  | none, none => True
  | some rb, some sb => BlockRep rb sb
  | _, _ => False

/-- An opened account in Rust stands for the account `a` of the books. -/
def AccountRep (J : ℕ) (acc : books.Account) (b : RustSpecBooks J W) (a : Acct) : Prop :=
  acc.cash.val = b.holdings.cash a ∧ OwnersRep acc.owners (b.holdings.holding a).ownership ∧
    acc.pooled.val.length = J ∧ (∀ j : Fin J, acc.pooled.val[j.val]? = some (b.pools j (b.holdings.wrapper a))) ∧
    List.Forall₂ SlotRep acc.lots.val (b.holdings.lots a)

/-- Each person's record in one country: none past the end of Rust's list. -/
def PersonsRep (pv : alloc.vec.Vec books.Record) (f : ℕ → Record (Key Acct ℕ)) : Prop :=
  ∀ p, (pv.val[p]?).elim ((f p).entries = []) (RecordRep · (f p))

def RecordsRep (rr : alloc.vec.Vec (alloc.vec.Vec books.Record)) (R : SpecRecords J) : Prop :=
  rr.val.length = J ∧ ∀ (j : Fin J) pv, rr.val[j.val]? = some pv → PersonsRep pv (R j)

/-- **When Rust books stand for specification books.** -/
def Represents (J : ℕ) (r : books.Books) (b : RustSpecBooks J W) : Prop :=
  (∀ a : Acct, r.accounts.val.length ≤ a.val → b.holdings.cash a = 0 ∧ b.holdings.lots a = []) ∧
    (∀ (a : Usize) acc, r.accounts.val[a.val]? = some acc → AccountRep J acc b (Acct.of a)) ∧
    RecordsRep r.records b.records

/-! ## One person's record -/

/-- One person's record once `s` shares leave it under `k`, and the cost they
take: `Books.leave` for one person. -/
def leaveOne (f : ℕ → Record (Key Acct ℕ)) (p : ℕ) (k : Key Acct ℕ) (s : ℕ) : Record (Key Acct ℕ) × ℕ :=
  ((f p).take k s).getD (f p, 0)

/-- One person's record once `s` shares enter it under `k` at cost `c`:
`Books.enter` for one person. -/
def enterOne (f : ℕ → Record (Key Acct ℕ)) (p : ℕ) (k : Key Acct ℕ) (s c : ℕ) : Record (Key Acct ℕ) :=
  if pos : 0 < s then (f p).put k ⟨s, c, pos⟩ else f p

theorem persons_set {pv : alloc.vec.Vec books.Record} {f : ℕ → Record (Key Acct ℕ)}
    (rep : PersonsRep pv f) (p : Usize) (lt : p.val < pv.length) (e : books.Record)
    (r : Record (Key Acct ℕ)) (same : RecordRep e r) :
    PersonsRep (pv.set p e) (Function.update f p.val r) := by
  intro q
  by_cases at_p : q = p.val
  · subst at_p
    simp only [alloc.vec.Vec.set_val_eq, Function.update_self]
    rw [List.getElem?_set_self (by simpa using lt)]
    exact same
  · simp only [alloc.vec.Vec.set_val_eq, Function.update_of_ne at_p]
    rw [List.getElem?_set_ne (Ne.symm at_p)]
    exact rep q

theorem records_set {rr : alloc.vec.Vec (alloc.vec.Vec books.Record)} {R : SpecRecords J}
    (rep : RecordsRep rr R) (c : Usize) (j : Fin J) (at_j : c.val = j.val)
    (pv : alloc.vec.Vec books.Record) (g : ℕ → Record (Key Acct ℕ)) (same : PersonsRep pv g) :
    RecordsRep (rr.set c pv) (Function.update R j g) := by
  refine ⟨by simp [rep.1], fun j' pv' found => ?_⟩
  by_cases same_j : j' = j
  · subst same_j
    simp only [alloc.vec.Vec.set_val_eq, Function.update_self] at found ⊢
    rw [← at_j, List.getElem?_set_self (by rw [rep.1, at_j]; exact j'.isLt)] at found
    cases found
    exact same
  · simp only [alloc.vec.Vec.set_val_eq, Function.update_of_ne same_j] at found ⊢
    rw [List.getElem?_set_ne (by rw [at_j]; exact fun e => same_j (Fin.ext e.symm))] at found
    exact rep.2 j' pv' found

theorem update_self_eq (R : SpecRecords J) (j : Fin J) (p : ℕ) :
    Function.update R j (Function.update (R j) p (R j p)) = R := by
  simp

/-- The Rust list of a country's records. -/
theorem country_at {rr : alloc.vec.Vec (alloc.vec.Vec books.Record)} {R : SpecRecords J}
    (rep : RecordsRep rr R) (c : Usize) (j : Fin J) (at_j : c.val = j.val) :
    ∃ (lt : c.val < rr.length), PersonsRep (rr.val[c.val]'lt) (R j) := by
  have lt : c.val < rr.length := by have := rep.1; simp only [alloc.vec.Vec.length]; omega
  exact ⟨lt, rep.2 j _ (by rw [← at_j]; exact List.getElem?_eq_getElem lt)⟩

/-- Writing back what was read leaves a country's records as they were. -/
theorem set_back {α : Type} (v : alloc.vec.Vec α) (i : Usize) (lt : i.val < v.length) :
    v.set i (v.val[i.val]'lt) = v :=
  alloc.vec.Vec.set_getElem_eq _ v i lt

theorem leave_spec (r : books.Books) (R : SpecRecords J) (rep : RecordsRep r.records R) (c : Usize) (j : Fin J)
    (at_j : c.val = j.val) (p : Usize) (k : books.Key) (s : U64) :
    books.Books.leave r c p k s ⦃ cost out => out.accounts = r.accounts ∧
      RecordsRep out.records (Function.update R j (Function.update (R j) p.val (leaveOne (R j) p.val (key k) s.val).1)) ∧
      cost.val = (leaveOne (R j) p.val (key k) s.val).2 ⦄ := by
  obtain ⟨lt, persons⟩ := country_at rep c j at_j
  unfold books.Books.leave
  step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨pv, pv_eq⟩
  subst pv_eq
  split
  · have lt_p : p.val < (r.records.val[c.val]).length := by scalar_tac
    step with alloc.vec.Vec.index_mut_usize_spec _ _ lt as ⟨v2, back, v2_eq, back_eq⟩
    subst v2_eq back_eq
    step with alloc.vec.Vec.index_mut_usize_spec _ _ lt_p as ⟨v, back1, v_eq, back1_eq⟩
    subst back1_eq
    have v_rep : RecordRep v (R j p.val) := by
      have := persons p.val
      rw [List.getElem?_eq_getElem lt_p] at this
      simpa [v_eq] using this
    step with take_spec v k s (R j p.val) v_rep as ⟨res, w, res_rel⟩
    cases took : (R j p.val).take (key k) s.val with
    | none =>
      rw [took] at res_rel
      cases res with
      | none =>
        simp only [TakeRel] at res_rel
        subst res_rel v_eq
        simp only [leaveOne, took, Option.getD_none, update_self_eq, WP.spec_ok, set_back]
        exact ⟨rfl, by simpa using rep, rfl⟩
      | some _ => exact res_rel.elim
    | some result =>
      obtain ⟨r', cost'⟩ := result
      rw [took] at res_rel
      cases res with
      | none => exact res_rel.elim
      | some cost =>
        obtain ⟨w_rep, cost_eq⟩ := res_rel
        simp only [leaveOne, took, Option.getD_some, WP.spec_ok]
        exact ⟨rfl, records_set rep c j at_j _ _ (persons_set persons p lt_p w r' w_rep), cost_eq⟩
  · have past : (r.records.val[c.val]).length ≤ p.val := by scalar_tac
    have empty : (R j p.val).entries = [] := by
      have := persons p.val
      rw [List.getElem?_eq_none (by simpa using past)] at this
      exact this
    have refused : (R j p.val).take (key k) s.val = none := by
      simp [Record.take, Record.get, empty, Record.find]
    simp only [leaveOne, refused, Option.getD_none, update_self_eq, WP.spec_ok]
    exact ⟨rfl, rep, rfl⟩

theorem persons_push {pv : alloc.vec.Vec books.Record} {f : ℕ → Record (Key Acct ℕ)}
    (rep : PersonsRep pv f) (w : alloc.vec.Vec books.Record)
    (pushed : w.val = pv.val ++ [{ lots := alloc.vec.Vec.new _, pools := alloc.vec.Vec.new _ }]) :
    PersonsRep w f := by
  intro q
  rw [pushed]
  by_cases lt : q < pv.val.length
  · rw [List.getElem?_append_left lt]
    exact rep q
  · have empty : (f q).entries = [] := by
      have := rep q
      rwa [List.getElem?_eq_none (by omega)] at this
    rw [List.getElem?_append_right (by omega)]
    by_cases at_end : q = pv.val.length
    · subst at_end
      simpa using empty_rep _ empty
    · rw [List.getElem?_eq_none (by simp; omega)]
      exact empty

/-- A record holds no more under a key, and has no more entries, once shares
leave it. -/
theorem leaveOne_le (f : ℕ → Record (Key Acct ℕ)) (p : ℕ) (k k' : Key Acct ℕ) (s : ℕ) :
    sharesIn (((leaveOne f p k s).1).get k') ≤ sharesIn ((f p).get k') ∧
      basisIn (((leaveOne f p k s).1).get k') ≤ basisIn ((f p).get k') ∧
      ((leaveOne f p k s).1).entries.length ≤ (f p).entries.length := by
  unfold leaveOne
  cases took : (f p).take k s with
  | none => simp
  | some result =>
    obtain ⟨r', c⟩ := result
    obtain ⟨held, found, -, enough, -, rfl⟩ := Record.take_accepted _ _ _ _ _ took
    simp only [Option.getD_some, Record.get_set]
    refine ⟨?_, ?_, ?_⟩
    · split
      · rename_i same; subst same
        have := held.shares_less s enough
        rw [found]; simp only [sharesIn, Option.elim_some] at this ⊢; omega
      · exact le_refl _
    · split
      · rename_i same; subst same
        have := held.basis_less s enough
        rw [found]; simp only [basisIn, Option.elim_some] at this ⊢; omega
      · exact le_refl _
    · have mem := find_some_mem k (f p).entries held found
      have : ((f p).entries.filter (·.1 ≠ k)).length < (f p).entries.length := by
        apply List.length_filter_lt_length_iff_exists.mpr
        obtain ⟨x, mem, is⟩ := mem
        exact ⟨x, mem, by simp [is]⟩
      simp only [ne_eq, decide_not] at this
      cases held.less s <;> simp [Record.set]
      · omega
      · obtain ⟨x, mem, is⟩ := mem
        exact ⟨x.2, by rw [← is]; exact mem⟩

/-- What a record must still have room for: `s` shares and their cost `c`
more under `k`, and one more entry unless it holds some under `k`; and a
lot's account and slot Rust can count past. -/
def Fits (r : Record (Key Acct ℕ)) (k : Key Acct ℕ) (s c : ℕ) : Prop :=
  sharesIn (r.get k) + s ≤ U64.max ∧ basisIn (r.get k) + c ≤ U64.max ∧
    ((r.get k).isSome ∨ r.entries.length < Usize.max) ∧ KeyFits k

theorem enter_loop_spec (r : books.Books) (R : SpecRecords J) (rep : RecordsRep r.records R) (c : Usize)
    (j : Fin J) (at_j : c.val = j.val) (p : Usize) (below : p.val < Usize.max) :
    books.Books.enter_loop r c p ⦃ accounts records => accounts = r.accounts ∧ RecordsRep records R ∧
      ∃ lt : c.val < records.length, p.val < (records.val[c.val]'lt).length ⦄ := by
  unfold books.Books.enter_loop
  apply loop.spec_decr_nat
    (measure := fun self => p.val + 1 - ((self.records.val[c.val]?).map (·.length)).getD 0)
    (inv := fun self => self.accounts = r.accounts ∧ RecordsRep self.records R)
  · rintro self ⟨accounts, self_rep⟩
    obtain ⟨lt, persons⟩ := country_at self_rep c j at_j
    unfold books.Books.enter_loop.body
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨pv, pv_eq⟩
    subst pv_eq
    split
    · rename_i short
      step with alloc.vec.Vec.index_mut_usize_spec _ _ lt as ⟨pv, back, pv_eq, back_eq⟩
      subst pv_eq back_eq
      simp only [books.empty]
      have room : (self.records.val[c.val]).val.length < Usize.max := by
        simp only [alloc.vec.Vec.len] at short; scalar_tac
      step with alloc.vec.Vec.push_spec _ _ room as ⟨w, w_eq⟩
      refine ⟨accounts, ?_, ?_⟩
      · have := records_set self_rep c j at_j w (R j) (persons_push persons w w_eq)
        simpa using this
      · simp only [alloc.vec.Vec.set_val_eq]
        rw [List.getElem?_set_self (by simpa using lt), List.getElem?_eq_getElem lt]
        simp only [Option.map_some, Option.getD_some]
        simp only [alloc.vec.Vec.len] at short
        scalar_tac
    · rename_i enough
      simp only [WP.spec_ok]
      exact ⟨accounts, self_rep, lt, by simp only [alloc.vec.Vec.len] at enough; scalar_tac⟩
  · exact ⟨rfl, rep⟩

theorem enter_spec (r : books.Books) (R : SpecRecords J) (rep : RecordsRep r.records R) (c : Usize) (j : Fin J)
    (at_j : c.val = j.val) (p : Usize) (below : p.val < Usize.max) (k : books.Key) (s cost : U64)
    (fits : 0 < s.val → Fits (R j p.val) (key k) s.val cost.val) :
    books.Books.enter r c p k s cost ⦃ out => out.accounts = r.accounts ∧
      RecordsRep out.records (Function.update R j (Function.update (R j) p.val
        (enterOne (R j) p.val (key k) s.val cost.val))) ⦄ := by
  unfold books.Books.enter
  split
  · have pos : 0 < s.val := by scalar_tac
    obtain ⟨shares_fit, cost_fits, room, key_fits⟩ := fits pos
    step with enter_loop_spec r R rep c j at_j p below as ⟨accounts, records, accounts_eq, records_rep, lt, lt_p⟩
    obtain ⟨lt', persons⟩ := country_at records_rep c j at_j
    step with alloc.vec.Vec.index_mut_usize_spec _ _ lt as ⟨v2, back, v2_eq, back_eq⟩
    subst v2_eq back_eq
    step with alloc.vec.Vec.index_mut_usize_spec _ _ lt_p as ⟨v, back1, v_eq, back1_eq⟩
    subst back1_eq
    have v_rep : RecordRep v (R j p.val) := by
      have := persons p.val
      rw [List.getElem?_eq_getElem lt_p] at this
      simpa [v_eq] using this
    step with put_spec v k s cost (R j p.val) v_rep pos ⟨shares_fit, cost_fits⟩ (poolRoom_of _ _ room) key_fits as ⟨w, w_rep⟩
    simp only [enterOne, pos, ↓reduceDIte]
    exact ⟨accounts_eq, records_set records_rep c j at_j _ _ (persons_set persons p lt_p w _ w_rep)⟩
  · have : ¬ 0 < s.val := by scalar_tac
    simp only [enterOne, this, ↓reduceDIte, update_self_eq, WP.spec_ok]
    exact ⟨trivial, rep⟩

/-- What a list of distinct people lists against one of them is what it
lists them with. -/
theorem amountOf_nodup (l : List (ℕ × ℕ)) (once : (l.map (·.1)).Nodup) (i : ℕ) (lt : i < l.length) :
    Ownership.amountOf (l[i].1) l = l[i].2 := by
  induction l generalizing i with
  | nil => simp at lt
  | cons e rest ih =>
    obtain ⟨absent, rest_once⟩ := List.nodup_cons.mp once
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Ownership.amountOf_cons, ↓reduceIte]
      rw [Ownership.amountOf_eq_zero _ _ absent]
      simp
    | succ i =>
      have lt' : i < rest.length := by simpa using lt
      simp only [List.getElem_cons_succ, Ownership.amountOf_cons]
      have absent' : e.1 ∉ rest.map (·.1) := absent
      have : e.1 ≠ rest[i].1 := fun same => absent' (by rw [same]; exact List.mem_map_of_mem (List.getElem_mem lt'))
      simp only [this, ↓reduceIte, Nat.zero_add]
      exact ih rest_once i lt'

/-- What a list of distinct people lists against one of its entries' people
is that entry's amount. -/
theorem amountOf_nodup_mem (l : List (ℕ × ℕ)) (once : (l.map (·.1)).Nodup) (x : ℕ × ℕ) (mem : x ∈ l) :
    Ownership.amountOf x.1 l = x.2 := by
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
  exact amountOf_nodup l once i lt

/-- A person a list does not name gets nothing from it. -/
theorem amountOf_absent (l : List (ℕ × ℕ)) (m : ℕ) (absent : m ∉ l.map (·.1)) : Ownership.amountOf m l = 0 :=
  Ownership.amountOf_eq_zero _ _ absent

/-! ## Each owner in turn -/

/-- The `i`th of a list of distinct people is none of those before it. -/
theorem getElem_not_mem_take (names : List ℕ) (once : names.Nodup) (i : ℕ) (lt : i < names.length) :
    names[i] ∉ names.take i := by
  intro mem
  obtain ⟨k, hk, at_k⟩ := List.getElem_of_mem mem
  simp only [List.length_take, List.getElem_take] at hk at_k
  have := (List.Nodup.getElem_inj_iff once).mp at_k
  omega

/-- Changing the next person's entry is changing one more of the first. -/
theorem update_next {α : Type} (base new : ℕ → α) (names : List ℕ) (i : ℕ) (lt : i < names.length) :
    Function.update (fun m => if m ∈ names.take i then new m else base m) names[i] (new names[i])
      = fun m => if m ∈ names.take (i + 1) then new m else base m := by
  funext m
  have taken : names.take (i + 1) = names.take i ++ [names[i]] := List.take_succ_eq_append_getElem lt
  simp only [taken, List.mem_append, List.mem_singleton]
  by_cases at_i : m = names[i]
  · subst at_i; simp
  · simp [at_i]

theorem take_all_names {α : Type} (base new : ℕ → α) (l : List (ℕ × ℕ)) (i : ℕ) (all : i = l.length)
    (outside : ∀ m, m ∉ l.map (·.1) → new m = base m) :
    (fun m => if m ∈ (l.map (·.1)).take i then new m else base m) = new := by
  funext m
  rw [all, ← List.length_map (f := (·.1)), List.take_length]
  split
  · rfl
  · exact (outside m ‹_›).symm

theorem names_getElem (v : alloc.vec.Vec books.Part) (i : ℕ) (lt : i < v.length) (p : books.Part)
    (at_i : p = v.val[i]) : ((parts v).map (·.1))[i]'(by simpa using lt) = p.person.val := by
  simp [parts, part, at_i]

theorem enter_all_spec (r : books.Books) (R : SpecRecords J) (rep : RecordsRep r.records R) (c : Usize)
    (j : Fin J) (at_j : c.val = j.val) (k : books.Key) (owners costs : alloc.vec.Vec books.Part)
    (once : ((parts owners).map (·.1)).Nodup) (people : (parts costs).map (·.1) = (parts owners).map (·.1))
    (below : ∀ x ∈ parts owners, x.1 < Usize.max)
    (fits : ∀ x ∈ parts owners, 0 < x.2 → Fits (R j x.1) (key k) x.2 (Ownership.amountOf x.1 (parts costs))) :
    books.Books.enter_all r c k owners costs ⦃ out => out.accounts = r.accounts ∧
      RecordsRep out.records (Function.update R j fun m =>
        enterOne (R j) m (key k) (Ownership.amountOf m (parts owners)) (Ownership.amountOf m (parts costs))) ⦄ := by
  have costs_length : costs.length = owners.length := by
    simpa using congrArg List.length people
  have costs_once : ((parts costs).map (·.1)).Nodup := people ▸ once
  unfold books.Books.enter_all books.Books.enter_all_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => owners.length - i.val)
    (inv := fun (self, i) => i.val ≤ owners.length ∧ self.accounts = r.accounts ∧
      RecordsRep self.records (Function.update R j fun m =>
        if m ∈ ((parts owners).map (·.1)).take i.val then
          enterOne (R j) m (key k) (Ownership.amountOf m (parts owners)) (Ownership.amountOf m (parts costs))
        else R j m))
  · rintro ⟨self, i⟩ ⟨le, accounts, self_rep⟩
    simp only
    unfold books.Books.enter_all_loop.body
    dsimp only
    split
    · have lt : i.val < owners.length := by scalar_tac
      have lt' : i.val < (parts owners).length := by simpa using lt
      have lt_c : i.val < costs.length := by rw [costs_length]; exact lt
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨p, p_eq⟩
      step with alloc.vec.Vec.index_usize_spec _ _ lt_c as ⟨q, q_eq⟩
      have named := names_getElem owners i.val lt p p_eq
      have qname : q.person.val = p.person.val := by
        rw [← named, ← names_getElem costs i.val lt_c q q_eq]
        simp only [people]
      have fresh : p.person.val ∉ ((parts owners).map (·.1)).take i.val := by
        rw [← named]; exact getElem_not_mem_take _ once i.val (by simpa using lt)
      have mem : part p ∈ parts owners := by
        rw [p_eq, ← parts_getElem owners i.val lt]; exact List.getElem_mem lt'
      have count : Ownership.amountOf p.person.val (parts owners) = p.shares.val := by
        have := amountOf_nodup (parts owners) once i.val lt'
        rwa [parts_getElem owners i.val lt, ← p_eq] at this
      have cost : Ownership.amountOf p.person.val (parts costs) = q.shares.val := by
        have := amountOf_nodup (parts costs) costs_once i.val (by simpa [costs_length] using lt)
        rwa [parts_getElem costs i.val lt_c, ← q_eq, part, qname] at this
      have untouched : (Function.update R j fun m =>
          if m ∈ ((parts owners).map (·.1)).take i.val then
            enterOne (R j) m (key k) (Ownership.amountOf m (parts owners)) (Ownership.amountOf m (parts costs))
          else R j m) j p.person.val = R j p.person.val := by
        simp [fresh]
      step with enter_spec self _ self_rep c j at_j p.person (below _ mem) k p.shares q.shares
        (fun pos => by rw [untouched]; have := fits _ mem pos; simp only [part] at this; rwa [cost] at this)
        as ⟨out, out_accounts, out_rep⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, out_accounts.trans accounts, ?_, by simp only [alloc.vec.Vec.length] at lt ⊢; omega⟩
      rw [Function.update_idem, Function.update_self] at out_rep
      have enter_same : enterOne (fun m =>
            if m ∈ ((parts owners).map (·.1)).take i.val then
              enterOne (R j) m (key k) (Ownership.amountOf m (parts owners)) (Ownership.amountOf m (parts costs))
            else R j m) p.person.val (key k) p.shares.val q.shares.val
          = enterOne (R j) p.person.val (key k) (Ownership.amountOf p.person.val (parts owners))
              (Ownership.amountOf p.person.val (parts costs)) := by
        rw [count, cost]; simp [enterOne, fresh]
      rw [enter_same] at out_rep
      have := update_next (fun m => R j m) (fun m => enterOne (R j) m (key k) (Ownership.amountOf m (parts owners))
        (Ownership.amountOf m (parts costs))) ((parts owners).map (·.1)) i.val (by simpa using lt)
      rw [named] at this
      rw [i1_eq]
      simpa only [this] using out_rep
    · have all : i.val = owners.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨accounts, ?_⟩
      rw [take_all_names (fun m => R j m) _ (parts owners) i.val (by simpa using all) fun m absent => by
        rw [amountOf_absent _ m absent]; simp [enterOne]] at self_rep
      exact self_rep
  · refine ⟨by simp, rfl, ?_⟩
    simpa using rep

/-- Shares that leave a record under no shares leave it as it was. -/
theorem leaveOne_zero (f : ℕ → Record (Key Acct ℕ)) (p : ℕ) (k : Key Acct ℕ) : leaveOne f p k 0 = (f p, 0) := by
  simp [leaveOne, Record.take]
  split <;> simp

theorem leave_all_spec (r : books.Books) (R : SpecRecords J) (rep : RecordsRep r.records R) (c : Usize)
    (j : Fin J) (at_j : c.val = j.val) (k : books.Key) (owners : alloc.vec.Vec books.Part)
    (once : ((parts owners).map (·.1)).Nodup) :
    books.Books.leave_all r c k owners ⦃ costs out => out.accounts = r.accounts ∧
      RecordsRep out.records (Function.update R j fun m =>
        (leaveOne (R j) m (key k) (Ownership.amountOf m (parts owners))).1) ∧
      parts costs = (parts owners).map fun x => (x.1, (leaveOne (R j) x.1 (key k) x.2).2) ⦄ := by
  unfold books.Books.leave_all books.Books.leave_all_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => owners.length - i.val)
    (inv := fun (self, costs, i) => i.val ≤ owners.length ∧ costs.length = i.val ∧ self.accounts = r.accounts ∧
      RecordsRep self.records (Function.update R j fun m =>
        if m ∈ ((parts owners).map (·.1)).take i.val then
          (leaveOne (R j) m (key k) (Ownership.amountOf m (parts owners))).1
        else R j m) ∧
      parts costs = ((parts owners).take i.val).map fun x => (x.1, (leaveOne (R j) x.1 (key k) x.2).2))
  · rintro ⟨self, costs, i⟩ ⟨le, length, accounts, self_rep, costs_eq⟩
    simp only
    unfold books.Books.leave_all_loop.body
    dsimp only
    split
    · have lt : i.val < owners.length := by scalar_tac
      have lt' : i.val < (parts owners).length := by simpa using lt
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨p, p_eq⟩
      have named := names_getElem owners i.val lt p p_eq
      have fresh : p.person.val ∉ ((parts owners).map (·.1)).take i.val := by
        rw [← named]; exact getElem_not_mem_take _ once i.val (by simpa using lt)
      have count : Ownership.amountOf p.person.val (parts owners) = p.shares.val := by
        have := amountOf_nodup (parts owners) once i.val lt'
        rwa [parts_getElem owners i.val lt, ← p_eq] at this
      step with leave_spec self _ self_rep c j at_j p.person k p.shares as ⟨cost, out, out_accounts, out_rep, cost_eq⟩
      have room : costs.val.length < Usize.max := by
        have h1 : costs.val.length = i.val := by simpa [alloc.vec.Vec.length] using length
        have h2 : owners.val.length ≤ Usize.max := owners.property
        have h3 : i.val < owners.val.length := by simpa [alloc.vec.Vec.length] using lt
        omega
      step with alloc.vec.Vec.push_spec _ _ room as ⟨costs1, costs1_eq⟩
      step as ⟨i1, i1_eq⟩
      have leave_same : leaveOne (fun m =>
            if m ∈ ((parts owners).map (·.1)).take i.val then
              (leaveOne (R j) m (key k) (Ownership.amountOf m (parts owners))).1
            else R j m) p.person.val (key k) p.shares.val
          = leaveOne (R j) p.person.val (key k) (Ownership.amountOf p.person.val (parts owners)) := by
        rw [count]; simp [leaveOne, fresh]
      rw [Function.update_idem, Function.update_self, leave_same] at out_rep
      rw [Function.update_self, leave_same] at cost_eq
      refine ⟨by omega, by simp [alloc.vec.Vec.length, costs1_eq, length, i1_eq], out_accounts.trans accounts, ?_, ?_,
        by simp only [alloc.vec.Vec.length] at lt ⊢; omega⟩
      · have := update_next (fun m => R j m) (fun m => (leaveOne (R j) m (key k)
          (Ownership.amountOf m (parts owners))).1) ((parts owners).map (·.1)) i.val (by simpa using lt)
        rw [named] at this
        rw [i1_eq]
        simpa only [this] using out_rep
      · rw [parts_push costs _ costs1 costs1_eq, costs_eq, i1_eq, List.take_succ_eq_append_getElem lt',
          parts_getElem owners i.val lt, ← p_eq]
        simp [part, cost_eq, count]
    · have all : i.val = owners.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨accounts, ?_, ?_⟩
      · rw [take_all_names (fun m => R j m) _ (parts owners) i.val (by simpa using all) fun m absent => by
          rw [amountOf_absent _ m absent, leaveOne_zero]] at self_rep
        exact self_rep
      · rw [costs_eq, all, ← length_parts, List.take_length]
  · refine ⟨by simp, by simp, rfl, ?_, by simp [parts]⟩
    simpa using rep

theorem move_all_spec (r : books.Books) (R : SpecRecords J) (rep : RecordsRep r.records R) (c : Usize)
    (j : Fin J) (at_j : c.val = j.val) (old new : books.Key) (owners : alloc.vec.Vec books.Part)
    (once : ((parts owners).map (·.1)).Nodup) (below : ∀ x ∈ parts owners, x.1 < Usize.max)
    (fits : ∀ x ∈ parts owners, 0 < x.2 →
      Fits (leaveOne (R j) x.1 (key old) x.2).1 (key new) x.2 (leaveOne (R j) x.1 (key old) x.2).2) :
    books.Books.move_all r c old new owners ⦃ out => out.accounts = r.accounts ∧
      RecordsRep out.records (Function.update R j fun m =>
        enterOne (fun m => (leaveOne (R j) m (key old) (Ownership.amountOf m (parts owners))).1) m (key new)
          (Ownership.amountOf m (parts owners)) (leaveOne (R j) m (key old) (Ownership.amountOf m (parts owners))).2) ⦄ := by
  unfold books.Books.move_all books.Books.move_all_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => owners.length - i.val)
    (inv := fun (self, i) => i.val ≤ owners.length ∧ self.accounts = r.accounts ∧
      RecordsRep self.records (Function.update R j fun m =>
        if m ∈ ((parts owners).map (·.1)).take i.val then
          enterOne (fun m => (leaveOne (R j) m (key old) (Ownership.amountOf m (parts owners))).1) m (key new)
            (Ownership.amountOf m (parts owners)) (leaveOne (R j) m (key old) (Ownership.amountOf m (parts owners))).2
        else R j m))
  · rintro ⟨self, i⟩ ⟨le, accounts, self_rep⟩
    simp only
    unfold books.Books.move_all_loop.body
    dsimp only
    split
    · have lt : i.val < owners.length := by scalar_tac
      have lt' : i.val < (parts owners).length := by simpa using lt
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨p, p_eq⟩
      have named := names_getElem owners i.val lt p p_eq
      have fresh : p.person.val ∉ ((parts owners).map (·.1)).take i.val := by
        rw [← named]; exact getElem_not_mem_take _ once i.val (by simpa using lt)
      have mem : part p ∈ parts owners := by
        rw [p_eq, ← parts_getElem owners i.val lt]; exact List.getElem_mem lt'
      have count : Ownership.amountOf p.person.val (parts owners) = p.shares.val := by
        have := amountOf_nodup (parts owners) once i.val lt'
        rwa [parts_getElem owners i.val lt, ← p_eq] at this
      step with leave_spec self _ self_rep c j at_j p.person old p.shares
        as ⟨cost, mid, mid_accounts, mid_rep, cost_eq⟩
      have leave_same : leaveOne (Function.update R j (fun m =>
            if m ∈ ((parts owners).map (·.1)).take i.val then
              enterOne (fun m => (leaveOne (R j) m (key old) (Ownership.amountOf m (parts owners))).1) m (key new)
                (Ownership.amountOf m (parts owners))
                (leaveOne (R j) m (key old) (Ownership.amountOf m (parts owners))).2
            else R j m) j) p.person.val (key old) p.shares.val
          = leaveOne (R j) p.person.val (key old) p.shares.val := by
        simp [leaveOne, fresh]
      rw [leave_same] at mid_rep cost_eq
      step with enter_spec mid _ mid_rep c j at_j p.person (below _ mem) new p.shares cost
        (fun pos => by
          have := fits _ mem pos
          simp only [part] at this
          simp only [Function.update_self, cost_eq]
          exact this)
        as ⟨out, out_accounts, out_rep⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, out_accounts.trans (mid_accounts.trans accounts), ?_,
        by simp only [alloc.vec.Vec.length] at lt ⊢; omega⟩
      rw [Function.update_idem, Function.update_self, Function.update_idem, Function.update_self,
        Function.update_idem] at out_rep
      have enter_same : enterOne (Function.update (fun m =>
            if m ∈ ((parts owners).map (·.1)).take i.val then
              enterOne (fun m => (leaveOne (R j) m (key old) (Ownership.amountOf m (parts owners))).1) m (key new)
                (Ownership.amountOf m (parts owners))
                (leaveOne (R j) m (key old) (Ownership.amountOf m (parts owners))).2
            else R j m) p.person.val (leaveOne (R j) p.person.val (key old) p.shares.val).1) p.person.val (key new)
            p.shares.val cost.val
          = enterOne (fun m => (leaveOne (R j) m (key old) (Ownership.amountOf m (parts owners))).1) p.person.val
              (key new) (Ownership.amountOf p.person.val (parts owners))
              (leaveOne (R j) p.person.val (key old) (Ownership.amountOf p.person.val (parts owners))).2 := by
        rw [count, ← cost_eq]; simp [enterOne, count]
      rw [enter_same] at out_rep
      have := update_next (fun m => R j m) (fun m =>
        enterOne (fun m => (leaveOne (R j) m (key old) (Ownership.amountOf m (parts owners))).1) m (key new)
          (Ownership.amountOf m (parts owners)) (leaveOne (R j) m (key old) (Ownership.amountOf m (parts owners))).2)
        ((parts owners).map (·.1)) i.val (by simpa using lt)
      rw [named] at this
      rw [i1_eq]
      simpa only [Function.update_idem, this] using out_rep
    · have all : i.val = owners.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨accounts, ?_⟩
      rw [take_all_names (fun m => R j m) _ (parts owners) i.val (by simpa using all) fun m absent => by
        simp [enterOne, amountOf_absent _ m absent, leaveOne_zero]] at self_rep
      exact self_rep
  · refine ⟨by simp, rfl, ?_⟩
    simpa using rep

end Merrillfront.RustBooks
