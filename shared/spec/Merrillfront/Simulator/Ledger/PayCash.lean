module

public import Merrillfront.Simulator.Ledger.Withdraw
public import Merrillfront.Simulator.Ledger.TieDraw

/-!
# The month's payment from cash

`ledger::pay_cash` pays the month from cash alone: it takes the bill for settlement, adds up what can
be spent (the cash of the accounts the spending order lists, but for the pretax ones: `cashIn`),
decides the payments in priority from that and the month's income (`postings.payments`: the bill,
essential, flexible, extra), banks a surplus as the taxable account's cash or takes what is needed
from the accounts' cash in the order, each giving all its cash or what is still needed (the greedy
draw, `greedyCash`, over `payOrder`), and carries the unpaid part of the bill (`postings.carry`).
Nothing is sold, charged or withheld; the year's figures and the lots are not arguments.

`pay_cash_spec` says what every return leaves, `pay_cash_laws` what a payment that went through
did in plain terms, `pay_cash_posts` is its journal form and `payCashPhase_returns` says the phase
built on it returns and appends to the journal.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger

/-- What a month pays, in the order essential, flexible, extra, from what the accounts can spend
(`avail`), the income, the bill taken for settlement and the amounts asked. -/
def PaidOf (avail : ℕ) (income settlement : ℤ) (asked : Array U64 3#usize) : ℕ × ℕ × ℕ :=
  paidV (cashV avail income settlement) asked.val[0]!.val asked.val[1]!.val asked.val[2]!.val

/-- What the accounts must supply (negative: what is left over): the settlement and what is
paid, less the income. -/
def NeedOf (P : ℕ × ℕ × ℕ) (income settlement : ℤ) : ℤ :=
  settlement + ((P.1 + P.2.1 + P.2.2 : ℕ) : ℤ) - income


/-- `carry_laws`, as a statement. -/
def CarryLaws (settlement : ℤ) (overdue unfunded : ℕ) : Prop :=
  unpaidV settlement unfunded ≤ unfunded ∧
    unpaidV settlement unfunded ≤ settlement.toNat ∧
    (settlement ≤ 0 → unpaidV settlement unfunded = 0 ∧
      unfunded - olderV settlement overdue unfunded = unfunded) ∧
    olderV settlement overdue unfunded ≤ unpaidV settlement unfunded ∧
    unfunded - olderV settlement overdue unfunded =
      (unfunded - unpaidV settlement unfunded) +
        min (unpaidV settlement unfunded) (freshV settlement overdue) ∧
    (settlement ≤ overdue → unfunded - olderV settlement overdue unfunded
      = unfunded - unpaidV settlement unfunded)

theorem carryLaws (settlement : ℤ) (overdue unfunded : ℕ) : CarryLaws settlement overdue unfunded :=
  carry_laws settlement overdue unfunded

end Merrillfront.Simulator.Ledger

namespace Merrillfront.Simulator.Ledger.PayCash

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Posts Merrillfront.Simulator.Ledger.Withdraw

variable {J P Sec W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} {L : Type}

/-! ## 1. The accounts that pay, and what they hold -/

/-- The accounts the payment from cash draws on, in turn: those `order` lists, but for the pretax
ones. -/
def payOrder (order : List Usize) (pretax : List Bool) : List ℕ :=
  (order.filter fun a => !pretax[a.val]!).map (·.val)

/-- What can be spent: the cash of the accounts `payOrder` lists, added up. -/
def cashIn (A : List books.postings.Account) (order : List Usize) (pretax : List Bool) : ℕ :=
  ((payOrder order pretax).map (cashAt A)).sum

theorem payOrder_cons_pretax {a : Usize} {rest : List Usize} {pretax : List Bool}
    (h : pretax[a.val]! = true) : payOrder (a :: rest) pretax = payOrder rest pretax := by
  have h' : pretax[a.val]?.getD false = true := by simpa [List.getElem!_eq_getElem?_getD] using h
  simp [payOrder, h']

theorem payOrder_cons_paying {a : Usize} {rest : List Usize} {pretax : List Bool}
    (h : pretax[a.val]! = false) : payOrder (a :: rest) pretax = a.val :: payOrder rest pretax := by
  have h' : pretax[a.val]?.getD false = false := by simpa [List.getElem!_eq_getElem?_getD] using h
  simp [payOrder, h']

theorem payOrder_mem {order : List Usize} {pretax : List Bool} {j : ℕ} (h : j ∈ payOrder order pretax) :
    ∃ x ∈ order, x.val = j ∧ pretax[x.val]! = false := by
  simp only [payOrder, List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨x, ⟨hx, hp⟩, rfl⟩ := h
  exact ⟨x, hx, rfl, hp⟩

/-- An account's cash replaced, read as a function of the index. -/
theorem cashAt_set_fun (A : List books.postings.Account) (a : ℕ) (x : books.postings.Account)
    (ha : a < A.length) : cashAt (A.set a x) = Function.update (cashAt A) a x.cash.val := by
  funext j
  rw [cashAt_set _ _ _ ha]
  by_cases hj : j = a
  · subst hj; simp
  · simp [hj]

/-! ## 2. Adding up what can be spent -/

theorem cash_in_loop_body_spec (accounts : alloc.vec.Vec books.postings.Account)
    (order : alloc.vec.Vec Usize) (pretax : alloc.vec.Vec Bool)
    (hord : ∀ x ∈ order.val, x.val < accounts.val.length ∧ x.val < pretax.val.length)
    (total : U64) (i : Usize) :
    books.ledger.cash_in_loop.body accounts order pretax total i ⦃ r =>
      match r with
      | .cont (total1, i1) => i.val < order.val.length ∧ i1.val = i.val + 1 ∧
          total1.val + cashIn accounts.val (order.val.drop i1.val) pretax.val =
            total.val + cashIn accounts.val (order.val.drop i.val) pretax.val
      | .done (total1, f) =>
          (f = none ∧ ¬ i.val < order.val.length ∧ total1 = total) ∨
          (f = some .Range ∧ top < total.val + cashIn accounts.val (order.val.drop i.val) pretax.val) ⦄ := by
  unfold books.ledger.cash_in_loop.body
  simp only [alloc.vec.Vec.len, alloc.vec.Vec.index_slice_index, lift, bind_ok]
  split
  · rename_i hlt
    have hlt' : i.val < order.val.length := by simpa using hlt
    step with alloc.vec.Vec.index_usize_spec order i hlt' as ⟨a, ha⟩
    have hmem : a ∈ order.val := by rw [ha]; exact List.getElem_mem hlt'
    obtain ⟨haA, haP⟩ := hord a hmem
    have hdrop : order.val.drop i.val = a :: order.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt', ha]
    step with alloc.vec.Vec.index_usize_spec pretax a haP as ⟨b, hb⟩
    have hbv : pretax.val[a.val]! = b := by
      rw [hb]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem haP]
    split
    · rename_i hbt
      step as ⟨i2, hi2⟩
      refine ⟨hlt', hi2, ?_⟩
      rw [hdrop, hi2, cashIn, cashIn, payOrder_cons_pretax (by rw [hbv, hbt])]
    · rename_i hbf
      have hpf : pretax.val[a.val]! = false := by rw [hbv]; simpa using hbf
      step with alloc.vec.Vec.index_usize_spec accounts a haA as ⟨x, hx⟩
      have hcx : cashAt accounts.val a.val = x.cash.val :=
        cashAt_get (by rw [hx]; exact List.getElem?_eq_getElem haA)
      have hcons : cashIn accounts.val (order.val.drop i.val) pretax.val =
          x.cash.val + cashIn accounts.val (order.val.drop (i.val + 1)) pretax.val := by
        rw [hdrop, cashIn, payOrder_cons_paying hpf, List.map_cons, List.sum_cons, hcx]; rfl
      have h := U64.checked_add_bv_spec total x.cash
      cases eq : U64.checked_add total x.cash with
      | none =>
        rw [eq] at h
        simp only at h
        apply (WP.spec_ok _).mpr
        refine Or.inr ⟨rfl, ?_⟩
        rw [hcons, top_eq]
        omega
      | some v =>
        rw [eq] at h
        obtain ⟨h1, h2, -⟩ := h
        simp only
        step as ⟨i2, hi2⟩
        refine ⟨hlt', hi2, ?_⟩
        rw [hcons, hi2, h2]
        omega
  · rename_i hge
    have hge' : ¬ i.val < order.val.length := by simpa using hge
    apply (WP.spec_ok _).mpr
    exact Or.inl ⟨rfl, hge', rfl⟩

theorem cash_in_loop_spec (accounts : alloc.vec.Vec books.postings.Account)
    (order : alloc.vec.Vec Usize) (pretax : alloc.vec.Vec Bool)
    (hord : ∀ x ∈ order.val, x.val < accounts.val.length ∧ x.val < pretax.val.length) (n : ℕ) :
    ∀ (total : U64) (i : Usize), order.val.length - i.val = n → i.val ≤ order.val.length →
      books.ledger.cash_in_loop accounts order pretax total i ⦃ r =>
        (total.val + cashIn accounts.val (order.val.drop i.val) pretax.val ≤ top →
          r.2 = none ∧ r.1.val = total.val + cashIn accounts.val (order.val.drop i.val) pretax.val) ∧
        (top < total.val + cashIn accounts.val (order.val.drop i.val) pretax.val →
          r.2 = some .Range) ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro total i hn hle
    unfold books.ledger.cash_in_loop
    rw [loop]
    apply WP.spec_bind (cash_in_loop_body_spec accounts order pretax hord total i)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨total1, i1⟩ := x
      obtain ⟨hlt, hi1, hsum⟩ := hr
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      apply WP.spec_mono (ih n' (by omega) total1 i1 (by omega) (by omega))
      rintro res ⟨h1, h2⟩
      rw [← hsum]
      exact ⟨h1, h2⟩
    | done y =>
      obtain ⟨total1, f⟩ := y
      apply (WP.spec_ok _).mpr
      rcases hr with ⟨rfl, hge, rfl⟩ | ⟨rfl, hbig⟩
      · have hnil : order.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        have hb : total1.val ≤ top := by rw [top_eq]; scalar_tac
        rw [hnil]
        simp [cashIn, payOrder, hb]
      · exact ⟨fun hfit => absurd hfit (by omega), fun _ => rfl⟩

/-- **What can be spent**: the cash of the accounts the order lists, but for the pretax ones, added
up; refused as out of range if it does not fit a `u64`. -/
theorem cash_in_spec (accounts : alloc.vec.Vec books.postings.Account)
    (order : alloc.vec.Vec Usize) (pretax : alloc.vec.Vec Bool)
    (hord : ∀ x ∈ order.val, x.val < accounts.val.length ∧ x.val < pretax.val.length) :
    books.ledger.cash_in accounts order pretax ⦃ r =>
      (cashIn accounts.val order.val pretax.val ≤ top →
        ∃ v : U64, r = .Ok v ∧ v.val = cashIn accounts.val order.val pretax.val) ∧
      (top < cashIn accounts.val order.val pretax.val → r = .Err .Range) ⦄ := by
  unfold books.ledger.cash_in
  apply WP.spec_bind (cash_in_loop_spec accounts order pretax hord _ 0#u64 0#usize rfl (by simp))
  rintro ⟨total, fault⟩ ⟨h1, h2⟩
  simp only [show (0#usize).val = 0 by rfl, List.drop_zero, show (0#u64).val = 0 by rfl,
    Nat.zero_add] at h1 h2
  cases fault with
  | none =>
    refine (WP.spec_ok _).mpr ⟨fun hfit => ⟨total, rfl, (h1 hfit).2⟩, fun hbig => ?_⟩
    cases h2 hbig
  | some f =>
    refine (WP.spec_ok _).mpr ⟨fun hfit => ?_, fun hbig => ?_⟩
    · cases (h1 hfit).1
    · cases h2 hbig; rfl

/-! ## 3. Taking cash in the order -/

theorem take_cash_loop_body_spec (order : alloc.vec.Vec Usize) (pretax : alloc.vec.Vec Bool)
    (accounts : alloc.vec.Vec books.postings.Account) (need : U64) (i : Usize)
    (hord : ∀ x ∈ order.val, x.val < accounts.val.length ∧ x.val < pretax.val.length) :
    books.ledger.take_cash_loop.body order pretax accounts need i ⦃ r =>
      match r with
      | .cont (accounts1, need1, i1) => i.val < order.val.length ∧ i1.val = i.val + 1 ∧
          accounts1.val.length = accounts.val.length ∧
          (∀ j s, unitsOf accounts1.val j s = unitsOf accounts.val j s) ∧
          greedyCash (cashAt accounts.val) (payOrder (order.val.drop i.val) pretax.val) need.val =
            greedyCash (cashAt accounts1.val) (payOrder (order.val.drop i1.val) pretax.val) need1.val
      | .done (need1, accounts1) => ¬ i.val < order.val.length ∧ need1 = need ∧
          accounts1 = accounts ⦄ := by
  unfold books.ledger.take_cash_loop.body
  simp only [alloc.vec.Vec.len, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  split
  · rename_i hlt
    have hlt' : i.val < order.val.length := by simpa using hlt
    step with alloc.vec.Vec.index_usize_spec order i hlt' as ⟨a, ha⟩
    have hmem : a ∈ order.val := by rw [ha]; exact List.getElem_mem hlt'
    obtain ⟨haA, haP⟩ := hord a hmem
    have hdrop : order.val.drop i.val = a :: order.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt', ha]
    step with alloc.vec.Vec.index_usize_spec pretax a haP as ⟨b, hb⟩
    have hbv : pretax.val[a.val]! = b := by
      rw [hb]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem haP]
    split
    · rename_i hbt
      simp only [bind_ok]
      step as ⟨i2, hi2⟩
      refine ⟨hlt', hi2, fun _ _ => trivial, ?_⟩
      rw [hdrop, hi2, payOrder_cons_pretax (by rw [hbv, hbt])]
    · rename_i hbf
      have hpf : pretax.val[a.val]! = false := by rw [hbv]; simpa using hbf
      step with alloc.vec.Vec.index_usize_spec accounts a haA as ⟨x, hx⟩
      have hxo : accounts.val[a.val]? = some x := by rw [hx]; exact List.getElem?_eq_getElem haA
      have hcx : cashAt accounts.val a.val = x.cash.val := cashAt_get hxo
      obtain ⟨take1, htk, htkv⟩ : ∃ t : U64,
          (if x.cash < need then Result.ok x.cash else Result.ok need) = Result.ok t ∧
            t.val = min need.val x.cash.val := by
        split
        · refine ⟨_, rfl, ?_⟩
          have : x.cash.val < need.val := by scalar_tac
          omega
        · refine ⟨_, rfl, ?_⟩
          have : ¬ x.cash.val < need.val := by scalar_tac
          omega
      rw [htk]
      simp only [bind_ok]
      step as ⟨i2, hi2⟩
      apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec accounts a haA)
      rintro ⟨a2, back⟩ ⟨ha2, hback⟩
      have ha2' : a2 = x := by rw [ha2, hx]
      subst ha2'
      step as ⟨need2, hneed2⟩
      have hset : (back { a2 with cash := i2 }).val = accounts.val.set a.val { a2 with cash := i2 } := by
        rw [hback]; simp [alloc.vec.Vec.set_val_eq]
      have hcash2 : cashAt (back { a2 with cash := i2 }).val = Function.update (cashAt accounts.val) a.val
          (cashAt accounts.val a.val - min need.val (cashAt accounts.val a.val)) := by
        rw [hset, cashAt_set_fun _ _ _ haA, hcx]
        congr 1
        simp [hi2, htkv]
      step as ⟨i3, hi3⟩
      refine ⟨hlt', hi3, by rw [hset]; simp, fun j s => by rw [hset]; exact unitsOf_set_cash _ _ _ _ hxo j s, ?_⟩
      rw [hdrop, payOrder_cons_paying hpf, hi3, hcash2, hneed2, htkv]
      simp only [greedyCash, hcx]
  · rename_i hge
    have hge' : ¬ i.val < order.val.length := by simpa using hge
    apply (WP.spec_ok _).mpr
    exact ⟨hge', rfl, rfl⟩

theorem take_cash_loop_spec (order : alloc.vec.Vec Usize) (pretax : alloc.vec.Vec Bool) (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account) (need : U64) (i : Usize),
      (∀ x ∈ order.val, x.val < accounts.val.length ∧ x.val < pretax.val.length) →
      order.val.length - i.val = n → i.val ≤ order.val.length →
      books.ledger.take_cash_loop accounts order pretax need i ⦃ r =>
        r.2.val.length = accounts.val.length ∧
        (∀ j s, unitsOf r.2.val j s = unitsOf accounts.val j s) ∧
        cashAt r.2.val =
          (greedyCash (cashAt accounts.val) (payOrder (order.val.drop i.val) pretax.val) need.val).1 ∧
        r.1.val =
          (greedyCash (cashAt accounts.val) (payOrder (order.val.drop i.val) pretax.val) need.val).2 ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts need i hord hn hle
    unfold books.ledger.take_cash_loop
    rw [loop]
    apply WP.spec_bind (take_cash_loop_body_spec order pretax accounts need i hord)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨accounts1, need1, i1⟩ := x
      obtain ⟨hlt, hi1, hlen1, hunits1, hg⟩ := hr
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hord1 : ∀ x ∈ order.val, x.val < accounts1.val.length ∧ x.val < pretax.val.length := by
        intro y hy; rw [hlen1]; exact hord y hy
      apply WP.spec_mono (ih n' (by omega) accounts1 need1 i1 hord1 (by omega) (by omega))
      rintro res ⟨r1, r2, r3, r4⟩
      refine ⟨by rw [r1, hlen1], fun j s => by rw [r2, hunits1], ?_, ?_⟩
      · rw [r3, hg]
      · rw [r4, hg]
    | done y =>
      obtain ⟨need1, accounts1⟩ := y
      obtain ⟨hge, rfl, rfl⟩ := hr
      apply (WP.spec_ok _).mpr
      have hnil : order.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil]
      simp [payOrder, greedyCash]

/-- **Taking cash in the order**: each account `payOrder` lists, in turn, gives all its cash or what is
still needed, whichever is less (`greedyCash`); what is still needed after the last is returned. The
units and the number of accounts stay. -/
theorem take_cash_spec (accounts : alloc.vec.Vec books.postings.Account)
    (order : alloc.vec.Vec Usize) (pretax : alloc.vec.Vec Bool) (need : U64)
    (hord : ∀ x ∈ order.val, x.val < accounts.val.length ∧ x.val < pretax.val.length) :
    books.ledger.take_cash accounts order pretax need ⦃ r =>
      r.2.val.length = accounts.val.length ∧
      (∀ j s, unitsOf r.2.val j s = unitsOf accounts.val j s) ∧
      cashAt r.2.val = (greedyCash (cashAt accounts.val) (payOrder order.val pretax.val) need.val).1 ∧
      r.1.val = (greedyCash (cashAt accounts.val) (payOrder order.val pretax.val) need.val).2 ⦄ := by
  unfold books.ledger.take_cash
  have := take_cash_loop_spec order pretax _ accounts need 0#usize hord rfl (by simp)
  simpa using this

/-! ## 4. Banking a surplus or taking a need -/

/-- What the payment from cash does to the accounts' cash `c`, from the cents `nd` they must supply:
a surplus (`nd` not positive) joins the taxable account's cash and nothing is left unpaid; a need is
the greedy draw over the accounts `ord` (`greedyCash`). Gives the cash after and what is left
unpaid. -/
def flowV (c : ℕ → ℕ) (taxable : ℕ) (ord : List ℕ) (nd : ℤ) : (ℕ → ℕ) × ℕ :=
  if nd ≤ 0 then (Function.update c taxable (c taxable + (-nd).toNat), 0)
  else greedyCash c ord nd.toNat

/-- Whether a surplus banked fits the taxable account's cash. -/
def FlowFits (c : ℕ → ℕ) (taxable : ℕ) (nd : ℤ) : Prop := nd ≤ 0 → c taxable + (-nd).toNat ≤ top

/-- **Banking a surplus or taking a need**, with `need` within a `u64` either way (which the
payment's own figures always are, `need_range`). A surplus that does not fit the taxable account's
cash is refused and nothing changes; otherwise the accounts' cash is `flowV`'s and what is left unpaid
is returned. The units and the number of accounts stay. -/
theorem bank_or_take_spec (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (need : I128) (order : alloc.vec.Vec Usize) (pretax : alloc.vec.Vec Bool)
    (htax : taxable.val < accounts.val.length)
    (hord : ∀ x ∈ order.val, x.val < accounts.val.length ∧ x.val < pretax.val.length)
    (hlo : -need.val ≤ (top : ℤ)) (hhi : need.val ≤ (top : ℤ)) :
    books.ledger.bank_or_take accounts taxable need order pretax ⦃ p =>
      p.2.val.length = accounts.val.length ∧ (∀ j s, unitsOf p.2.val j s = unitsOf accounts.val j s) ∧
      (FlowFits (cashAt accounts.val) taxable.val need.val →
        ∃ u : U64, p.1 = .Ok u ∧
          u.val = (flowV (cashAt accounts.val) taxable.val (payOrder order.val pretax.val) need.val).2 ∧
          cashAt p.2.val = (flowV (cashAt accounts.val) taxable.val (payOrder order.val pretax.val) need.val).1) ∧
      (¬ FlowFits (cashAt accounts.val) taxable.val need.val → p.1 = .Err .Range ∧ p.2 = accounts) ⦄ := by
  unfold books.ledger.bank_or_take
  have hmax : (UScalar.hcast .I128 core.num.U64.MAX).val = (top : ℤ) := by
    rw [hcast128']; simp [core.num.U64.MAX, U64.rMax, top]
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index, lift, bind_ok]
  split
  · rename_i hn
    have hn' : need.val ≤ 0 := by scalar_tac
    have hmin : need.val ≠ IScalar.min IScalarTy.I128 := by
      have htop : (top : ℤ) = 2 ^ 64 - 1 := by simp [top]
      scalar_tac
    step as ⟨surplus, hs⟩
    split
    · rename_i hgt
      exfalso
      have : (top : ℤ) < -need.val := by rw [← hs, ← hmax]; scalar_tac
      omega
    · step with alloc.vec.Vec.index_usize_spec accounts taxable htax as ⟨x, hx⟩
      have hxo : accounts.val[taxable.val]? = some x := by rw [hx]; exact List.getElem?_eq_getElem htax
      have hcx : cashAt accounts.val taxable.val = x.cash.val := cashAt_get hxo
      have hsv : (IScalar.hcast .U64 surplus).val = (-need.val).toNat := by
        simp only [IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq]
        have : (0 : ℤ) ≤ surplus.val := by scalar_tac
        have : surplus.val < 2 ^ 64 := by rw [hs]; have : (top : ℤ) < 2 ^ 64 := by simp [top]
                                          omega
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      have h := U64.checked_add_bv_spec x.cash (IScalar.hcast .U64 surplus)
      cases eq : x.cash.checked_add (IScalar.hcast .U64 surplus) with
      | none =>
        rw [eq] at h
        simp only at h
        apply (WP.spec_ok _).mpr
        have hnf : ¬ FlowFits (cashAt accounts.val) taxable.val need.val := by
          intro hf
          have := hf hn'
          rw [hcx, top_eq] at this
          rw [hsv] at h
          omega
        exact ⟨rfl, fun _ _ => rfl, fun hf => absurd hf hnf, fun _ => ⟨rfl, rfl⟩⟩
      | some z =>
        rw [eq] at h
        obtain ⟨h1, h2, -⟩ := h
        apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec accounts taxable htax)
        rintro ⟨a1, back⟩ ⟨ha1, hback⟩
        have ha1' : a1 = x := by rw [ha1, hx]
        subst ha1'
        have hset : (back { a1 with cash := z }).val = accounts.val.set taxable.val { a1 with cash := z } := by
          rw [hback]; simp [alloc.vec.Vec.set_val_eq]
        have hfits : FlowFits (cashAt accounts.val) taxable.val need.val := by
          intro _
          rw [hcx, top_eq, ← hsv]
          omega
        apply (WP.spec_ok _).mpr
        refine ⟨by rw [hset]; simp, fun j s => by rw [hset]; exact unitsOf_set_cash _ _ _ _ hxo j s,
          fun _ => ⟨0#u64, rfl, ?_, ?_⟩, fun h => absurd hfits h⟩
        · simp [flowV, hn']
        · rw [hset, cashAt_set_fun _ _ _ htax]
          simp only [flowV, hn', ite_true, hcx]
          congr 1
          rw [h2, hsv]
  · rename_i hn
    have hn' : 0 < need.val := by scalar_tac
    split
    · rename_i hgt
      exfalso
      have : (top : ℤ) < need.val := by rw [← hmax]; scalar_tac
      omega
    · have hnv : ((IScalar.hcast .U64 need).val : ℤ) = need.val := by
        simp only [IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq]
        have : (top : ℤ) < 2 ^ 64 := by simp [top]
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      apply WP.spec_bind (take_cash_spec accounts order pretax (IScalar.hcast .U64 need) hord)
      rintro ⟨u, acc1⟩ ⟨r1, r2, r3, r4⟩
      have hnat : (IScalar.hcast .U64 need).val = need.val.toNat := by omega
      have hfits : FlowFits (cashAt accounts.val) taxable.val need.val := fun h => absurd h (by omega)
      apply (WP.spec_ok _).mpr
      refine ⟨r1, r2, fun _ => ⟨u, rfl, ?_, ?_⟩, fun h => absurd hfits h⟩
      · rw [r4, hnat]; simp [flowV, show ¬ need.val ≤ 0 by omega]
      · rw [r3, hnat]; simp [flowV, show ¬ need.val ≤ 0 by omega]

/-! ## 5. The payment -/

/-- **The payment's figures are within a `u64` either way**: what the accounts must supply is the
bill and what is paid less the income, never more than what can be spent when anything is paid, and
a surplus is at most the income less the bill. -/
theorem need_range (avail : ℕ) (havail : avail ≤ top) (income bill : I64) (asked : Array U64 3#usize) :
    -NeedOf (PaidOf avail income.val bill.val asked) income.val bill.val ≤ (top : ℤ) ∧
      NeedOf (PaidOf avail income.val bill.val asked) income.val bill.val ≤ (top : ℤ) := by
  obtain ⟨-, -, -, a4, -, -⟩ := paid_properties (cashV avail income.val bill.val)
    asked.val[0]!.val asked.val[1]!.val asked.val[2]!.val
  have h1 := bill.hmin
  have h2 := bill.hmax
  have h3 := income.hmin
  have h4 := income.hmax
  have hc : cashV avail income.val bill.val = (avail + income.val - bill.val).toNat := rfl
  simp only [NeedOf, PaidOf] at *
  have ht : (top : ℤ) = 2 ^ 64 - 1 := by simp [top]
  constructor <;> scalar_tac

/-- **The month's payment from cash, for every return.** The number of accounts and every
account's units stay.

* If what can be spent (`cashIn`) does not fit a `u64`, the payment is refused with the bill taken
  for settlement (zero) and nothing else changed.
* Otherwise the open tax month is `month`; `P` is what is paid of the essential, flexible and extra
  spending, in priority, from what can be spent and the income after the bill (`PaidOf`), and
  `nd` what the accounts must supply (`NeedOf`, negative for a surplus). A surplus that does not fit
  the taxable account's cash is refused, the bill taken. Otherwise the accounts' cash is `flowV`'s
  (the surplus banked in the taxable account, or the greedy draw over the accounts that pay), `P` is
  paid, and what is left unpaid `u` is carried: the bill and what is overdue are the part of the
  settlement left unpaid (`unpaidV`), and the unfunded figure is `u` less what was already overdue. -/
theorem pay_cash_spec (cash : books.ledger.Cash) (who : books.ledger.Who) (taxable month : Usize)
    (income : I64) (asked : Array U64 3#usize) (order : alloc.vec.Vec Usize)
    (pretax : alloc.vec.Vec Bool)
    (htax : taxable.val < cash.accounts.val.length)
    (hord : ∀ x ∈ order.val, x.val < cash.accounts.val.length ∧ x.val < pretax.val.length) :
    books.ledger.pay_cash cash who taxable month income asked order pretax ⦃ p =>
      p.2.1.accounts.val.length = cash.accounts.val.length ∧
      (∀ j s, unitsOf p.2.1.accounts.val j s = unitsOf cash.accounts.val j s) ∧
      (top < cashIn cash.accounts.val order.val pretax.val →
        p.1 = .Err .Range ∧ p.2.1 = { cash with bill := 0#i64 } ∧ p.2.2 = who) ∧
      (cashIn cash.accounts.val order.val pretax.val ≤ top →
        p.2.2 = { who with tax_month := month } ∧
        (¬ FlowFits (cashAt cash.accounts.val) taxable.val
            (NeedOf (PaidOf (cashIn cash.accounts.val order.val pretax.val) income.val cash.bill.val asked)
              income.val cash.bill.val) →
          p.1 = .Err .Range ∧ p.2.1 = { cash with bill := 0#i64 }) ∧
        (FlowFits (cashAt cash.accounts.val) taxable.val
            (NeedOf (PaidOf (cashIn cash.accounts.val order.val pretax.val) income.val cash.bill.val asked)
              income.val cash.bill.val) →
          (∃ s, p.1 = .Ok s ∧
            s.essential.val = (PaidOf (cashIn cash.accounts.val order.val pretax.val) income.val
              cash.bill.val asked).1 ∧
            s.flexible.val = (PaidOf (cashIn cash.accounts.val order.val pretax.val) income.val
              cash.bill.val asked).2.1 ∧
            s.extra.val = (PaidOf (cashIn cash.accounts.val order.val pretax.val) income.val
              cash.bill.val asked).2.2 ∧
            s.unfunded.val = (flowV (cashAt cash.accounts.val) taxable.val (payOrder order.val pretax.val)
                (NeedOf (PaidOf (cashIn cash.accounts.val order.val pretax.val) income.val cash.bill.val
                  asked) income.val cash.bill.val)).2 -
              olderV cash.bill.val cash.overdue.val
                (flowV (cashAt cash.accounts.val) taxable.val (payOrder order.val pretax.val)
                  (NeedOf (PaidOf (cashIn cash.accounts.val order.val pretax.val) income.val cash.bill.val
                    asked) income.val cash.bill.val)).2) ∧
          cashAt p.2.1.accounts.val = (flowV (cashAt cash.accounts.val) taxable.val
            (payOrder order.val pretax.val) (NeedOf (PaidOf (cashIn cash.accounts.val order.val pretax.val)
              income.val cash.bill.val asked) income.val cash.bill.val)).1 ∧
          p.2.1.bill.val = unpaidV cash.bill.val (flowV (cashAt cash.accounts.val) taxable.val
            (payOrder order.val pretax.val) (NeedOf (PaidOf (cashIn cash.accounts.val order.val pretax.val)
              income.val cash.bill.val asked) income.val cash.bill.val)).2 ∧
          p.2.1.overdue.val = unpaidV cash.bill.val (flowV (cashAt cash.accounts.val) taxable.val
            (payOrder order.val pretax.val) (NeedOf (PaidOf (cashIn cash.accounts.val order.val pretax.val)
              income.val cash.bill.val asked) income.val cash.bill.val)).2)) ⦄ := by
  unfold books.ledger.pay_cash
  apply WP.spec_bind (cash_in_spec cash.accounts order pretax hord)
  rintro r ⟨hfit, hbig⟩
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch.step_spec _)
  intro cf hcf
  by_cases hA : cashIn cash.accounts.val order.val pretax.val ≤ top
  swap
  · rw [hbig (by omega)] at hcf
    dsimp only at hcf
    subst hcf
    dsimp only
    simp only [from_residual_same, bind_ok]
    apply (WP.spec_ok _).mpr
    exact ⟨rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h hA⟩
  obtain ⟨v, hv, hvv⟩ := hfit hA
  rw [hv] at hcf
  dsimp only at hcf
  subst hcf
  dsimp only
  have hal : asked.val.length = 3 := asked.property
  step with Array.index_usize_spec asked 0#usize (by simp [hal]) as ⟨i4, hi4⟩
  step with Array.index_usize_spec asked 1#usize (by simp [hal]) as ⟨i5, hi5⟩
  step with Array.index_usize_spec asked 2#usize (by simp [hal]) as ⟨i6, hi6⟩
  have e4 : i4.val = asked.val[0]!.val := by rw [hi4]; simp [hal]
  have e5 : i5.val = asked.val[1]!.val := by rw [hi5]; simp [hal]
  have e6 : i6.val = asked.val[2]!.val := by rw [hi6]; simp [hal]
  apply WP.spec_bind (payments_spec v income cash.bill i4 i5 i6)
  intro paid ⟨hpe', hpf', hpx', hpn⟩
  set A := cashIn cash.accounts.val order.val pretax.val with hAdef
  have hPa : PaidOf A income.val cash.bill.val asked =
      (paid.essential.val, paid.flexible.val, paid.extra.val) := by
    simp only [PaidOf, hpe', hpf', hpx', e4, e5, e6, hvv]
  have hneedv : paid.need.val = NeedOf (PaidOf A income.val cash.bill.val asked) income.val
      cash.bill.val := by
    rw [hPa]; simp only [NeedOf]; rw [hpn]
  obtain ⟨hlo, hhi⟩ := need_range A hA income cash.bill asked
  rw [← hneedv] at hlo hhi
  apply WP.spec_bind (bank_or_take_spec cash.accounts taxable paid.need order pretax htax hord hlo hhi)
  rintro ⟨r1, acc1⟩ ⟨hl1, hu1, hok1, herr1⟩
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch.step_spec _)
  intro cf hcf
  rw [← hneedv]
  by_cases hF : FlowFits (cashAt cash.accounts.val) taxable.val paid.need.val
  swap
  · obtain ⟨e1, e2⟩ := herr1 hF
    subst e1 e2
    dsimp only at hcf
    subst hcf
    dsimp only
    simp only [from_residual_same, bind_ok]
    apply (WP.spec_ok _).mpr
    exact ⟨rfl, fun _ _ => rfl, fun h => absurd hA (by omega), fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩,
      fun h => absurd h hF⟩⟩
  obtain ⟨u, e1, hu, hc⟩ := hok1 hF
  subst e1
  dsimp only at hcf
  subst hcf
  dsimp only
  apply WP.spec_bind (carry_spec 0#i64 cash.overdue cash.bill u)
  rintro ⟨r2, i7, i8⟩ hcar
  have hunp : (0 : ℤ) + unpaidV cash.bill.val u.val ≤ hi ∧ lo ≤ (0 : ℤ) + unpaidV cash.bill.val u.val := by
    have := cash.bill.hmax
    simp only [unpaidV, hi, lo]
    constructor <;> scalar_tac
  apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch.step_spec _)
  intro cf hcf
  rcases hcar with ⟨w, hw, hrng, hwv, hi7, hi8⟩ | ⟨-, hnr, -, -⟩
  · dsimp only at hw hwv hi7 hi8
    subst hw
    dsimp only at hcf
    subst hcf
    dsimp only
    apply (WP.spec_ok _).mpr
    refine ⟨hl1, hu1, fun h => absurd hA (by omega), fun _ => ⟨rfl, fun h => absurd hF h, fun _ =>
      ⟨⟨_, rfl, ?_, ?_, ?_, ?_⟩, hc, ?_, ?_⟩⟩⟩
    · rw [hPa]
    · rw [hPa]
    · rw [hPa]
    · rw [hwv, hu]
    · rw [hi7, hu]; simp
    · rw [hi8, hu]
  · exfalso
    apply hnr
    simp only [show (0#i64).val = 0 by rfl]
    exact ⟨hunp.2, hunp.1⟩

/-! ## 6. A payment that went through, in plain terms -/

/-- An update summed over the accounts: the sum before, less the old value, plus the new. -/
theorem sum_update (c : ℕ → ℕ) (n a v : ℕ) (ha : a < n) :
    (∑ j ∈ Finset.range n, Function.update c a v j) + c a = (∑ j ∈ Finset.range n, c j) + v := by
  have hm : a ∈ Finset.range n := Finset.mem_range.2 ha
  rw [Finset.sum_update_of_mem hm, ← Finset.add_sum_erase _ _ hm, Finset.sdiff_singleton_eq_erase]
  omega

/-- **The greedy draw moves cash out and nothing else**: over accounts all below `n`, what it leaves
is never more than was needed, and the cash after plus what it took is the cash before. Accounts
may be listed more than once. -/
theorem greedyCash_total (n : ℕ) :
    ∀ (l : List ℕ) (c : ℕ → ℕ) (m : ℕ), (∀ a ∈ l, a < n) →
      (greedyCash c l m).2 ≤ m ∧
      (∑ j ∈ Finset.range n, (greedyCash c l m).1 j) + (m - (greedyCash c l m).2) =
        ∑ j ∈ Finset.range n, c j := by
  intro l
  induction l with
  | nil => intro c m _; simp [greedyCash]
  | cons a rest ih =>
    intro c m hl
    have ha : a < n := hl a List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (Function.update c a (c a - min m (c a))) (m - min m (c a))
      (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    have hs := sum_update c n a (c a - min m (c a)) ha
    simp only [greedyCash]
    constructor
    · omega
    · omega

/-- **When the greedy draw leaves something unpaid, every account it lists is empty.** -/
theorem greedyCash_short :
    ∀ (l : List ℕ) (c : ℕ → ℕ) (m : ℕ), 0 < (greedyCash c l m).2 → ∀ j ∈ l, (greedyCash c l m).1 j = 0 := by
  intro l
  induction l with
  | nil => intro c m _ j hj; simp at hj
  | cons a rest ih =>
    intro c m hpos j hj
    simp only [greedyCash] at hpos ⊢
    rcases List.mem_cons.mp hj with rfl | hr
    · have hle := greedyCash_le rest (Function.update c j (c j - min m (c j))) (m - min m (c j)) j
      simp only [Function.update_self] at hle
      have hlt : min m (c j) < m := by
        by_contra hge
        have hz : m - min m (c j) = 0 := by omega
        rw [hz, greedyCash_zero] at hpos
        simp at hpos
      omega
    · exact ih _ _ hpos j hr

/-- What the flow does, summed over the accounts (all those it names below `n`): the cash after plus
the cents supplied (`nd`, a surplus negative) is the cash before plus what is left unpaid. -/
theorem flowV_total (c : ℕ → ℕ) (n taxable : ℕ) (ord : List ℕ) (nd : ℤ) (ht : taxable < n)
    (hl : ∀ a ∈ ord, a < n) :
    ((∑ j ∈ Finset.range n, (flowV c taxable ord nd).1 j : ℕ) : ℤ) + nd =
      ((∑ j ∈ Finset.range n, c j : ℕ) : ℤ) + (flowV c taxable ord nd).2 := by
  unfold flowV
  split
  · rename_i hle
    have := sum_update c n taxable (c taxable + (-nd).toNat) ht
    simp only
    omega
  · rename_i hgt
    obtain ⟨h1, h2⟩ := greedyCash_total n ord c nd.toNat hl
    omega

/-- **What a payment from cash that went through did** (`pay_cash_spec`, read for an `Ok`); `u` is
what the accounts could not supply.

(a) Priority: nothing is paid beyond what was asked; together the three payments are what was asked
or what can be spent with the income after the bill (`cashV` of `cashIn`), whichever is less; a
flexible payment only once the essential one was made in full, an extra one only once both were.
(b) Money: the accounts' cash after, plus the bill and what was paid, is their cash before plus the
income plus `u`, to the cent; nothing else leaves or joins (no sale, fee or withholding). When
something is left unpaid every account that pays is empty. An account that does not pay (pretax, or
not in the order) keeps its cash, the taxable account aside, which banks a surplus. The units stay
and the open tax month is `month`.
(c) Arrears: what `carry` does with `u` (`CarryLaws`); the unfunded figure is `u` less what was
already overdue; the bill and what is overdue are both the part of the settlement left unpaid.
(d) A month whose income covers the bill and everything asked pays all of it, leaves nothing
unpaid, banks the rest in the taxable account and changes no other account; the arrears are
cleared. -/
theorem pay_cash_laws (cash : books.ledger.Cash) (who : books.ledger.Who) (taxable month : Usize)
    (income : I64) (asked : Array U64 3#usize) (order : alloc.vec.Vec Usize)
    (pretax : alloc.vec.Vec Bool)
    (htax : taxable.val < cash.accounts.val.length)
    (hord : ∀ x ∈ order.val, x.val < cash.accounts.val.length ∧ x.val < pretax.val.length) :
    books.ledger.pay_cash cash who taxable month income asked order pretax ⦃ p =>
      ∀ s, p.1 = .Ok s →
      ∃ u : ℕ,
        -- (a)
        s.essential.val ≤ asked.val[0]!.val ∧ s.flexible.val ≤ asked.val[1]!.val ∧
        s.extra.val ≤ asked.val[2]!.val ∧
        s.essential.val + s.flexible.val + s.extra.val =
          min (asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val)
            (cashV (cashIn cash.accounts.val order.val pretax.val) income.val cash.bill.val) ∧
        (s.flexible.val ≠ 0 → s.essential.val = asked.val[0]!.val) ∧
        (s.extra.val ≠ 0 → s.essential.val = asked.val[0]!.val ∧ s.flexible.val = asked.val[1]!.val) ∧
        -- (b)
        ((∑ j ∈ Finset.range cash.accounts.val.length, cashAt p.2.1.accounts.val j : ℕ) : ℤ) +
            cash.bill.val + ((s.essential.val + s.flexible.val + s.extra.val : ℕ) : ℤ) =
          ((∑ j ∈ Finset.range cash.accounts.val.length, cashAt cash.accounts.val j : ℕ) : ℤ) +
            income.val + u ∧
        (0 < u → ∀ j ∈ payOrder order.val pretax.val, cashAt p.2.1.accounts.val j = 0) ∧
        (∀ j, j ∉ payOrder order.val pretax.val → j ≠ taxable.val →
          cashAt p.2.1.accounts.val j = cashAt cash.accounts.val j) ∧
        p.2.1.accounts.val.length = cash.accounts.val.length ∧
        (∀ j t, unitsOf p.2.1.accounts.val j t = unitsOf cash.accounts.val j t) ∧
        p.2.2 = { who with tax_month := month } ∧
        -- (c)
        CarryLaws cash.bill.val cash.overdue.val u ∧
        s.unfunded.val = u - olderV cash.bill.val cash.overdue.val u ∧
        p.2.1.bill.val = unpaidV cash.bill.val u ∧ p.2.1.overdue.val = unpaidV cash.bill.val u ∧
        -- (d)
        (cash.bill.val + ((asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val : ℕ) : ℤ) ≤
            income.val →
          s.essential.val = asked.val[0]!.val ∧ s.flexible.val = asked.val[1]!.val ∧
          s.extra.val = asked.val[2]!.val ∧ u = 0 ∧ s.unfunded.val = 0 ∧
          (cashAt p.2.1.accounts.val taxable.val : ℤ) = cashAt cash.accounts.val taxable.val +
            (income.val - cash.bill.val -
              ((asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val : ℕ) : ℤ)) ∧
          (∀ j, j ≠ taxable.val → cashAt p.2.1.accounts.val j = cashAt cash.accounts.val j) ∧
          p.2.1.bill.val = 0 ∧ p.2.1.overdue.val = 0) ⦄ := by
  apply WP.spec_mono (pay_cash_spec cash who taxable month income asked order pretax htax hord)
  rintro p ⟨hl, hu, hbig, hok⟩ s hs
  by_cases hA : cashIn cash.accounts.val order.val pretax.val ≤ top
  swap
  · rw [(hbig (by omega)).1] at hs; cases hs
  obtain ⟨hwho, hnf, hf⟩ := hok hA
  set A := cashIn cash.accounts.val order.val pretax.val with hAdef
  set nd := NeedOf (PaidOf A income.val cash.bill.val asked) income.val cash.bill.val with hnd
  set c := cashAt cash.accounts.val with hc
  set F := flowV c taxable.val (payOrder order.val pretax.val) nd with hFdef
  by_cases hF : FlowFits c taxable.val nd
  swap
  · rw [(hnf hF).1] at hs; cases hs
  obtain ⟨⟨s', hs', he, hfl, hx, hunf⟩, hcash, hbill, hov⟩ := hf hF
  rw [hs'] at hs
  cases hs
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := paid_properties (cashV A income.val cash.bill.val)
    asked.val[0]!.val asked.val[1]!.val asked.val[2]!.val
  have hpaid : (PaidOf A income.val cash.bill.val asked) = paidV (cashV A income.val cash.bill.val)
      asked.val[0]!.val asked.val[1]!.val asked.val[2]!.val := rfl
  rw [hpaid] at he hfl hx
  have hlist : ∀ a ∈ payOrder order.val pretax.val, a < cash.accounts.val.length := by
    intro a ha
    obtain ⟨x, hx, rfl, -⟩ := payOrder_mem ha
    exact (hord x hx).1
  have htot : ((∑ j ∈ Finset.range cash.accounts.val.length, F.1 j : ℕ) : ℤ) + nd =
      ((∑ j ∈ Finset.range cash.accounts.val.length, c j : ℕ) : ℤ) + F.2 :=
    flowV_total c cash.accounts.val.length taxable.val (payOrder order.val pretax.val) nd htax hlist
  have hndv : nd = cash.bill.val + ((s.essential.val + s.flexible.val + s.extra.val : ℕ) : ℤ) -
      income.val := by
    rw [hnd]; simp only [NeedOf, hpaid]; push_cast; rw [he, hfl, hx]
  have hcar := carryLaws cash.bill.val cash.overdue.val F.2
  refine ⟨F.2, by rw [he]; exact a1, by rw [hfl]; exact a2, by rw [hx]; exact a3,
    by rw [he, hfl, hx]; exact a4, fun h => by rw [he]; exact a5 (by rwa [← hfl]),
    fun h => by rw [he, hfl]; exact a6 (by rwa [← hx]), ?_, ?_, ?_, hl, hu, hwho, hcar, hunf, hbill,
    hov, ?_⟩
  · rw [hcash]
    omega
  · intro hpos j hj
    rw [hcash]
    rw [hFdef] at hpos ⊢
    unfold flowV at hpos ⊢
    split at hpos
    · simp at hpos
    · rename_i hgt
      simp only [hgt, ite_false]
      exact greedyCash_short _ _ _ hpos j hj
  · intro j hj hjt
    rw [hcash, hFdef]
    unfold flowV
    split
    · simp [Function.update_of_ne hjt]
    · exact greedyCash_apart _ _ _ _ hj
  · intro hcover
    have hcv : cashV A income.val cash.bill.val = (A + income.val - cash.bill.val).toNat := rfl
    have hall : asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val ≤
        cashV A income.val cash.bill.val := by
      rw [hcv]; omega
    have hE : s.essential.val = asked.val[0]!.val := by rw [he]; omega
    have hFl : s.flexible.val = asked.val[1]!.val := by rw [hfl]; omega
    have hX : s.extra.val = asked.val[2]!.val := by rw [hx]; omega
    have hnd0 : nd ≤ 0 := by rw [hndv, hE, hFl, hX]; push_cast at hcover ⊢; omega
    have hF2 : F.2 = 0 := by rw [hFdef]; simp [flowV, hnd0]
    have hunp : unpaidV cash.bill.val 0 = 0 := by simp [unpaidV]
    refine ⟨hE, hFl, hX, hF2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hunf, hF2]; simp
    · rw [hcash, hFdef]
      simp only [flowV, hnd0, ite_true, Function.update_self]
      rw [hndv, hE, hFl, hX]
      push_cast
      omega
    · intro j hjt
      rw [hcash, hFdef]
      simp [flowV, hnd0, Function.update_of_ne hjt]
    · rw [hbill, hF2, hunp]; rfl
    · rw [hov, hF2, hunp]

/-! ## 7. The journal form -/

section Posts

variable {M : Spec J P Sec W N L}

/-- The entries of the greedy draw over accounts below `N`: each account in turn withdraws what it
gives, nothing when it gives nothing. -/
def greedyOps (c : ℕ → ℕ) : List ℕ → ℕ → List (Books.Op J P (Fin N) Sec)
  | [], _ => []
  | a :: l, m =>
    (if h : a < N ∧ min m (c a) ≠ 0 then [Books.Op.withdraw ⟨a, h.1⟩ (min m (c a))] else []) ++
      greedyOps (Function.update c a (c a - min m (c a))) l (m - min m (c a))

/-- **The greedy draw's entries replay**: on books whose cash is `c`, they withdraw what the draw
takes and leave books whose cash is the draw's, nothing else changed. -/
theorem greedyOps_run : ∀ (l : List ℕ) (b : Books J P (Fin N) Sec W) (c : ℕ → ℕ) (m : ℕ),
    (∀ a ∈ l, a < N) → b.holdings.cash = (fun j => c j.val) →
    ∃ k, b.run (greedyOps c l m) = some (withCash b (fun j => (greedyCash c l m).1 j.val), k) := by
  intro l
  induction l with
  | nil =>
    intro b c m _ hb
    refine ⟨0, ?_⟩
    simp only [greedyOps, greedyCash, Books.run]
    rw [← hb, withCash_self]
  | cons a rest ih =>
    intro b c m hl hb
    have ha : a < N := hl a List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < N := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    set t := min m (c a) with ht
    by_cases hz : t = 0
    · have hc' : Function.update c a (c a - t) = c := by
        rw [hz, Nat.sub_zero]; exact Function.update_eq_self a c
      obtain ⟨k, hk⟩ := ih b (Function.update c a (c a - t)) (m - t) hrest (by rw [hc']; exact hb)
      refine ⟨k, ?_⟩
      have hops : (greedyOps c (a :: rest) m : List (Books.Op J P (Fin N) Sec)) =
          greedyOps (Function.update c a (c a - t)) rest (m - t) := by
        simp only [greedyOps, ← ht]
        rw [dite_eq_right (fun h => h.2 hz), List.nil_append]
      have hg : greedyCash c (a :: rest) m = greedyCash (Function.update c a (c a - t)) rest (m - t) := by
        simp only [greedyCash, ← ht]
      rw [hops, hg]
      exact hk
    · have hca : b.holdings.cash ⟨a, ha⟩ = c a := by rw [hb]
      have hle : t ≤ b.holdings.cash ⟨a, ha⟩ := by rw [hca, ht]; exact min_le_right _ _
      set b1 := withCash b (Function.update b.holdings.cash ⟨a, ha⟩ (b.holdings.cash ⟨a, ha⟩ - t))
        with hb1
      have hb1c : b1.holdings.cash = fun j => (Function.update c a (c a - t)) j.val := by
        funext j
        rw [hb1, withCash_cash]
        by_cases hj : j = ⟨a, ha⟩
        · subst hj; simp [hca]
        · have hj' : j.val ≠ a := fun e => hj (Fin.ext e)
          rw [Function.update_of_ne hj, Function.update_of_ne hj', hb]
      obtain ⟨k, hk⟩ := ih b1 (Function.update c a (c a - t)) (m - t) hrest hb1c
      have h1 : b.run [Books.Op.withdraw ⟨a, ha⟩ t] = some (b1, 0 + 0) :=
        run_snoc (e := []) (k1 := 0) (by simp [Books.run]) (withdraw_step b _ t hle)
      refine ⟨0 + 0 + k, ?_⟩
      have hops : (greedyOps c (a :: rest) m : List (Books.Op J P (Fin N) Sec)) =
          [Books.Op.withdraw ⟨a, ha⟩ t] ++
          greedyOps (Function.update c a (c a - t)) rest (m - t) := by
        simp only [greedyOps, ← ht]
        rw [dite_eq_left ⟨ha, hz⟩]
      rw [hops, run_comp h1 hk, hb1, withCash_withCash]
      rfl

/-- Books moved by entries to the ledger's accounts after, the lots unchanged. -/
theorem posted_of_run {b b' : Books J P (Fin N) Sec W} {A A' : alloc.vec.Vec books.postings.Account}
    {lots : L} {e : List (Books.Op J P (Fin N) Sec)} {k : _} (hb : Ties M b A lots)
    (hlen : A'.val.length = A.val.length) (hrun : b.run e = some (b', k))
    (hb' : b' = withCash b (fun j => cashOf A'.val j.val)) : Posted M b A A' lots :=
  ⟨e, b', k, hrun, ⟨hb.1, by rw [hb', M.rep_cash]; exact hb.2.1, by rw [hb']; rfl⟩, hlen⟩

/-- **The journal form of the payment from cash**, for every return: the books in step with the
accounts and the real lots before are moved, by entries that replay on them, to books in step with
the accounts after and the same lots. A surplus is one `deposit` in the taxable account; a need is
one `withdraw` from each account that gives cash, in the order (`greedyOps`); a refusal posts
nothing. -/
theorem pay_cash_posts (cash : books.ledger.Cash) (who : books.ledger.Who) (taxable month : Usize)
    (income : I64) (asked : Array U64 3#usize) (order : alloc.vec.Vec Usize)
    (pretax : alloc.vec.Vec Bool)
    (htax : taxable.val < cash.accounts.val.length)
    (hord : ∀ x ∈ order.val, x.val < cash.accounts.val.length ∧ x.val < pretax.val.length)
    (hlN : cash.accounts.val.length ≤ N) {b : Books J P (Fin N) Sec W} {lots : L}
    (hb : Ties M b cash.accounts lots) :
    books.ledger.pay_cash cash who taxable month income asked order pretax ⦃ p =>
      Posted M b cash.accounts p.2.1.accounts lots ⦄ := by
  apply WP.spec_mono (pay_cash_spec cash who taxable month income asked order pretax htax hord)
  rintro p ⟨hl, -, hbig, hok⟩
  by_cases hA : cashIn cash.accounts.val order.val pretax.val ≤ top
  swap
  · rw [(hbig (by omega)).2.1]; exact posted_refl hb
  obtain ⟨-, hnf, hf⟩ := hok hA
  set nd := NeedOf (PaidOf (cashIn cash.accounts.val order.val pretax.val) income.val cash.bill.val asked)
    income.val cash.bill.val with hnd
  by_cases hF : FlowFits (cashAt cash.accounts.val) taxable.val nd
  swap
  · rw [(hnf hF).2]; exact posted_refl hb
  obtain ⟨-, hcash, -, -⟩ := hf hF
  have hbc : b.holdings.cash = fun j => cashAt cash.accounts.val j.val := hb.2.2
  unfold flowV at hcash
  split at hcash
  · rename_i hle
    have htN : taxable.val < N := by omega
    refine posted_of_run hb hl (run_snoc (e := []) (k1 := 0) (by simp [Books.run])
      (deposit_step b ⟨taxable.val, htN⟩ (-nd).toNat)) ?_
    congr 1
    funext j
    show _ = cashAt p.2.1.accounts.val j.val
    rw [hcash]
    by_cases hj : j = ⟨taxable.val, htN⟩
    · subst hj; simp [hbc]
    · have hj' : j.val ≠ taxable.val := fun e => hj (Fin.ext e)
      simp only [Function.update_of_ne hj, Function.update_of_ne hj', hbc]
  · have hlist : ∀ a ∈ payOrder order.val pretax.val, a < N := by
      intro a ha
      obtain ⟨x, hx, rfl, -⟩ := payOrder_mem ha
      have := (hord x hx).1
      omega
    obtain ⟨k, hk⟩ := greedyOps_run (payOrder order.val pretax.val) b (cashAt cash.accounts.val)
      nd.toNat hlist hbc
    refine posted_of_run hb hl hk ?_
    congr 1
    funext j
    show _ = cashAt p.2.1.accounts.val j.val
    rw [hcash]

end Posts

/-! ## 8. The payment phase -/

section Phase

variable {M : Spec J P Sec W N L}

/-- What the payment from cash needs of its arguments: the taxable index is one of the ledger's
accounts, the spending order names accounts of the ledger and `pretax` has an entry for each of
them, and the ledger has no more accounts than the books. -/
def PayCashPre (M : Spec J P Sec W N L) {S : Type} (s : MState M S) (a : PayCashArgs) : Prop :=
  a.taxable.val < s.g.cash.accounts.val.length ∧
  (∀ x ∈ a.order.val, x.val < s.g.cash.accounts.val.length ∧ x.val < a.pretax.val.length) ∧
  s.g.cash.accounts.val.length ≤ N

/-- **The payment phase from cash returns** whenever its arguments are in range, every outcome a
refusal included, and appends its entries to the journal (`pay_cash_posts`). It needs no contract
of the lots, which it does not touch, and no `Failure::Unfit`, which it cannot return. -/
theorem payCashPhase_returns {S : Type} (s : MState M S) (a : PayCashArgs) (hpre : PayCashPre M s a) :
    ∃ r s', payCashPhase s a = Result.ok (r, s') ∧ (mjournal (M := M) (S := S)).appends s s' := by
  unfold payCashPhase
  obtain ⟨htl, hord, hlN⟩ := hpre
  obtain ⟨out, hout, hpost⟩ := spec_ok_val (pay_cash_posts s.g.cash s.g.who a.taxable a.month a.income
    a.asked a.order a.pretax htl hord hlN (b := journal.books s.g) (lots := s.lots) ⟨s.inv, s.rep, rfl⟩)
  rw [hout]
  obtain ⟨r, cash', who'⟩ := out
  obtain ⟨e, b', k, hrun, ⟨hinv, hrep, hcash⟩, -⟩ := hpost
  obtain ⟨s', hs'⟩ := finish_returns s { s.g with cash := cash', who := who' } s.lots hinv
    (e, b') ⟨⟨k, hrun⟩, withCash_eq_self _ _ hcash, hrep⟩
  refine ⟨r, s', ?_, finish_appends hs'⟩
  simp only [bind_ok]
  simp [hs']

end Phase

end Merrillfront.Simulator.Ledger.PayCash
