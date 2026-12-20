module

public import Merrillfront.Core.Books.Proof.Rules

/-! Journal evidence for the integer holdings books of a scheduled account.
The acquisition receives basis with no cash payment in this book. The sale
credits rounded proceeds and the sweep withdraws those same proceeds. -/

@[expose] public section

namespace Merrillfront.Monthly.Scheduled

open Aeneas Aeneas.Std RustBooks

variable {W : Type} {r : books.Books} {b : RustSpecBooks 2 W}

/-- The matching sweep is available and restores the account cash balances. -/
private theorem sweep_cash (a : Acct) (slot shares proceeds : ℕ)
    {sold : RustSpecBooks 2 W} {changes : Fin 2 → ℕ → Change}
    (accepted : b.sell a slot shares proceeds (fun _ => proceeds) = some (sold, changes)) :
    ∃ closing, sold.withdraw a proceeds = some closing ∧ closing.holdings.cash = b.holdings.cash := by
  have credited : sold.holdings.cash = Function.update b.holdings.cash a (b.holdings.cash a + proceeds) := by
    unfold Books.sell at accepted
    split at accepted
    · cases accepted
    · rename_i h taken hsold
      cases accepted
      obtain ⟨mid, took, rfl⟩ := Holdings.sell_accepted _ _ _ _ _ _ _ hsold
      obtain ⟨_, _, _, _, _, midEq⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
      change (mid.deposit a proceeds).cash = _
      rw [midEq]
      rfl
  have available : proceeds ≤ sold.holdings.cash a := by rw [credited, Function.update_self]; omega
  obtain ⟨closing, swept⟩ := Option.isSome_iff_exists.mp ((sold.withdraw_isSome a proceeds).mpr available)
  obtain ⟨_, closed⟩ := Holdings.withdraw_accepted _ _ _ _ (Books.withdraw_accepted _ _ _ _ swept).1
  refine ⟨closing, swept, ?_⟩
  rw [closed]
  simp [credited, Function.update_idem]

/-- An accepted lot sale and sweep replay the exact sale and matching cash
withdrawal. The returned receipt reports the sale's changes, and the proof
uses the same book implementation that scheduled holdings call. -/
theorem sell_and_sweep_journal (rep : Represents 2 r b) (a slot : Usize)
    (lt : a.val < r.accounts.length) (shares proceeds : U64)
    (fits : b.holdings.cash (Acct.of a) + proceeds.val ≤ U64.max)
    (accepted : (b.sell (Acct.of a) slot.val shares.val proceeds.val fun _ => proceeds.val).isSome) :
    books.Books.sell_and_sweep r a slot shares proceeds ⦃ out =>
      ∃ closing changes, Represents 2 out.2 closing ∧ out.2.accounts.length = r.accounts.length ∧
        closing.holdings.cash = b.holdings.cash ∧
        b.run [.sell (Acct.of a) slot.val shares.val proceeds.val (fun _ => proceeds.val), .withdraw (Acct.of a) proceeds.val] =
          some (closing, changes) ∧
        ∃ receipt, out.1 = some receipt ∧ SaleReports (parts receipt.proceeds) (receipt.costs.val.map parts) changes ⦄ := by
  obtain ⟨⟨sold, changes⟩, soldEq⟩ := Option.isSome_iff_exists.mp accepted
  obtain ⟨closing, sweptEq, cashEq⟩ := sweep_cash _ _ _ _ soldEq
  unfold books.Books.sell_and_sweep
  step with sell_spec rep a slot lt shares proceeds fits as ⟨result, mid, length, soldRep⟩
  simp only [soldEq, InPlaceReporting] at soldRep
  obtain ⟨⟨report, rfl, reported⟩, midRep⟩ := soldRep
  have ltMid : a.val < mid.accounts.length := length ▸ lt
  simp only [Option.isSome_some, ite_true]
  step with withdraw_spec midRep a ltMid proceeds as ⟨accepted, after, afterLength, withdrew⟩
  simp only [sweptEq, InPlace] at withdrew
  obtain ⟨rfl, afterRep⟩ := withdrew
  simp [massert]
  refine ⟨closing, afterRep, afterLength.trans length, cashEq, changes, ?_, reported⟩
  simp [Books.run, Books.step, soldEq, sweptEq, Change.zero_add']
  funext j member
  ext <;> simp

/-- The sale and its cash sweep change only the selected account's selected
slot. The slot is left empty after a complete sale, keeping later indices
stable. -/
theorem sale_lot_frame (opening closing : RustSpecBooks 2 W) (account : Acct)
    (slot shares proceeds : ℕ) (changes : Fin 2 → ℕ → Change)
    (ran : opening.run [.sell account slot shares proceeds (fun _ => proceeds), .withdraw account proceeds] =
      some (closing, changes)) :
    ∃ held, (opening.holdings.lots account)[slot]? = some (some held) ∧ shares ≤ held.shares ∧
      closing.holdings.lots = Function.update opening.holdings.lots account
        ((opening.holdings.lots account).set slot (held.less shares)) := by
  cases sold : opening.sell account slot shares proceeds (fun _ => proceeds) with
  | none => simp [Books.run, Books.step, sold] at ran
  | some sale =>
    obtain ⟨after, saleChanges⟩ := sale
    cases swept : after.withdraw account proceeds with
    | none => simp [Books.run, Books.step, sold, swept] at ran
    | some final =>
      simp [Books.run, Books.step, sold, swept] at ran
      rw [← ran.1, Holdings.lots_withdraw _ _ _ _ (Books.withdraw_accepted _ _ _ _ swept).1]
      unfold Books.sell at sold
      split at sold
      · cases sold
      · rename_i h taken raw
        obtain ⟨taking, took, rfl⟩ := Holdings.sell_accepted _ _ _ _ _ _ _ raw
        obtain ⟨held, _, found, enough, _, next⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
        obtain ⟨rfl, _⟩ := Option.some.inj sold
        exact ⟨held, found, enough, congrArg Holdings.lots next⟩

/-- An empty slot remains allocated, so a sale keeps every account's slot
count. -/
theorem sale_slot_count (opening closing : RustSpecBooks 2 W) (account : Acct)
    (slot shares proceeds : ℕ) (changes : Fin 2 → ℕ → Change)
    (ran : opening.run [.sell account slot shares proceeds (fun _ => proceeds), .withdraw account proceeds] =
      some (closing, changes)) (other : Acct) :
    (closing.holdings.lots other).length = (opening.holdings.lots other).length := by
  obtain ⟨held, _, _, frame⟩ := sale_lot_frame opening closing account slot shares proceeds changes ran
  rw [frame]
  by_cases same : other = account
  · subst other
    simp
  · rw [Function.update_of_ne same]

/-- The selected slot gives up exactly the posted shares. Every other slot
retains its quantity, including another slot in the same account. -/
theorem sale_lot_volume (opening closing : RustSpecBooks 2 W) (account : Acct)
    (slot shares proceeds : ℕ) (changes : Fin 2 → ℕ → Change)
    (ran : opening.run [.sell account slot shares proceeds (fun _ => proceeds), .withdraw account proceeds] =
      some (closing, changes)) (other : Acct) (otherSlot : ℕ) :
    let before := ((opening.holdings.lots other).getD otherSlot none).elim 0 Block.shares
    ((closing.holdings.lots other).getD otherSlot none).elim 0 Block.shares =
      if other = account ∧ otherSlot = slot then before - shares else before := by
  dsimp only
  obtain ⟨held, found, enough, frame⟩ := sale_lot_frame opening closing account slot shares proceeds changes ran
  rw [frame]
  by_cases sameAccount : other = account
  · subst other
    simp only [Function.update_self, true_and]
    by_cases sameSlot : otherSlot = slot
    · subst otherSlot
      have inside := (List.getElem?_eq_some_iff.mp found).choose
      simp only [List.getD_eq_getElem?_getD, found, List.getElem?_set_self inside, Option.getD_some,
        Option.elim_some, ite_true]
      have := held.shares_less shares enough
      omega
    · simp [sameSlot, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm sameSlot)]
  · simp [sameAccount, Function.update_of_ne]

/-- A refused sale has no receipt and leaves the entire Rust book unchanged. -/
theorem sell_and_sweep_refused (rep : Represents 2 r b) (a slot : Usize)
    (lt : a.val < r.accounts.length) (shares proceeds : U64)
    (fits : b.holdings.cash (Acct.of a) + proceeds.val ≤ U64.max)
    (refused : b.sell (Acct.of a) slot.val shares.val proceeds.val (fun _ => proceeds.val) = none) :
    books.Books.sell_and_sweep r a slot shares proceeds ⦃ out => out = (none, r) ⦄ := by
  unfold books.Books.sell_and_sweep
  step with sell_spec rep a slot lt shares proceeds fits as ⟨result, mid, _, soldRep⟩
  simp only [refused, InPlaceReporting] at soldRep
  obtain ⟨rfl, rfl⟩ := soldRep
  simp

/-- A scheduled receipt adds the represented shares and cost without taking
cash out of the integer book. The real cash budget is settled elsewhere. -/
theorem receive_journal (rep : Represents 2 r b) (a : Usize) (lt : a.val < r.accounts.length)
    (security : Usize) (acquired : Date) (day shares : U64) (costs : alloc.vec.Vec U64)
    (cost : Fin 2 → ℕ) (room : (b.holdings.lots (Acct.of a)).length < Usize.max)
    (dayEq : day.val = acquired.days) (costsEq : costs.val.map (·.val) = List.ofFn cost)
    (rooms : ∀ j member, (b.records j member).Room
      (b.keyOf (Acct.of a) (b.holdings.lots (Acct.of a)).length security.val j) shares.val (cost j))
    (positive : 0 < shares.val) :
    books.Books.acquire r a security day shares 0#u64 costs ⦃ out => out.1 = true ∧
      ∃ closing changes, Represents 2 out.2 closing ∧
        b.run [.acquire (Acct.of a) security.val acquired shares.val 0 cost] = some (closing, changes) ⦄ := by
  obtain ⟨⟨closing, changes⟩, acquiredEq⟩ := Option.isSome_iff_exists.mp
    ((b.acquire_isSome (Acct.of a) security.val acquired shares.val 0 cost).mpr ⟨positive, Nat.zero_le _⟩)
  step with acquire_spec rep a lt security acquired day shares 0#u64 costs cost room dayEq costsEq rooms
    as ⟨out, _, acquiredRep⟩
  simp only [acquiredEq, Option.map_some, InPlace] at acquiredRep
  refine ⟨acquiredRep.1, closing, changes, acquiredRep.2, ?_⟩
  simp [Books.run, Books.step, acquiredEq]
  funext j member
  ext <;> simp

/-- The US step-up and Canadian deemed sale update the same integer cost
entry. They classify its change as basis stepped up or gain realized. -/
theorem rebase_journal (rep : Represents 2 r b) (j : Fin 2) (country member : Usize)
    (countryEq : country.val = j.val) (k : books.Key) (shares value : U64) (deemed : Bool)
    (fits : basisIn ((b.records j member.val).get (key k)) + value.val ≤ U64.max)
    (accepted : (b.rebase j member.val (key k) shares.val value.val).isSome) :
    let op : Books.Op (Fin 2) ℕ Acct ℕ := if deemed then
      .deemSale j member.val (key k) shares.val value.val else
      .stepUp j member.val (key k) shares.val value.val
    books.Books.rebase r country member k shares value ⦃ out =>
      ∃ old closing, out.1 = some old ∧ Represents 2 out.2 closing ∧
        b.run [op] = some (closing, Books.only j member.val (if deemed then
          {gain := (value.val : ℤ) - old.val} else {stepped := (value.val : ℤ) - old.val})) ⦄ := by
  dsimp only
  obtain ⟨⟨closing, cost⟩, rebased⟩ := Option.isSome_iff_exists.mp accepted
  step with rebase_spec rep j country member countryEq k shares value fits as ⟨out, _, agreement⟩
  simp only [rebased, InPlaceReporting] at agreement
  obtain ⟨⟨old, reported, same⟩, closed⟩ := agreement
  refine ⟨old, closing, reported, closed, ?_⟩
  cases deemed <;> simp [Books.run, Books.step, rebased, same] <;> funext country owner <;> ext <;> simp

/-- The lot passes at carrying cost. Canadian realization and US step-up,
when supplied, are their own rebase entries. -/
theorem pass_at_cost_journal (rep : Represents 2 r b) (a slot died : Usize)
    (lt : a.val < r.accounts.length) (successors : alloc.vec.Vec books.Part) (heirs : Ownership ℕ)
    (same : parts successors = heirs.owners) (small : heirs.Small)
    (carry : alloc.vec.Vec U64) (carryEq : carry.val.map (·.val) = [0, 0])
    (rooms : ∀ held, (b.holdings.lots (Acct.of a))[slot.val]? = some (some held) → ∀ j member,
      (b.records j member).Room (b.keyOf (Acct.of a) slot.val held.security j)
        (sharesIn ((b.records j died.val).get (b.keyOf (Acct.of a) slot.val held.security j)))
        (basisIn ((b.records j died.val).get (b.keyOf (Acct.of a) slot.val held.security j)))) :
    books.Books.pass r a slot died successors carry carry ⦃ out =>
      ∃ closing changes, Represents 2 out closing ∧
        b.run [.pass (Acct.of a) slot.val died.val heirs (fun _ => none)] = some (closing, changes) ⦄ := by
  let valued : Fin 2 → Option Valued := fun _ => none
  have carryShares : carry.val.map (·.val) = List.ofFn (fun j => (valued j).elim 0 (·.shares)) := carryEq
  have carryValues : carry.val.map (·.val) = List.ofFn (fun j => (valued j).elim 0 (·.value)) := carryEq
  step with pass_spec rep a slot died lt successors heirs same small carry carry valued carryShares carryValues
    (by simpa [valued] using rooms) as ⟨out, _, passed⟩
  let result := b.pass (Acct.of a) slot.val died.val heirs valued
  refine ⟨result.1, result.2, passed, ?_⟩
  simp only [Books.run, Books.step, Option.bind_some, Option.map_some, Option.some.injEq]
  rw [Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext country owner
  ext <;> simp [result, valued]

/-- Future purchases take their title from the successor. Retitling posts no
change to existing lots, costs or cash. -/
theorem retitle_journal (rep : Represents 2 r b) (a : Usize) (lt : a.val < r.accounts.length)
    (owners : alloc.vec.Vec books.Part) (holding : Holding ℕ)
    (same : parts owners = holding.ownership.owners) (small : holding.ownership.Small) :
    let title := Function.update b.holdings.holding (Acct.of a) holding
    books.Books.retitle r a owners ⦃ out =>
      ∃ closing, Represents 2 out closing ∧
        b.run [.retitle title] = some (closing, 0) ⦄ := by
  dsimp only
  step with retitle_spec rep a lt owners holding same small as ⟨out, _, retitled⟩
  exact ⟨_, retitled, by simp [Books.run, Books.step, Change.zero_add']⟩

end Merrillfront.Monthly.Scheduled
