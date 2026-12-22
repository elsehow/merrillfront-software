module

public import Merrillfront.Simulator.Step.Parts
public import Merrillfront.Simulator.Ledger.Amounts

/-!
# Selling a number of shares of a security, and buying one, as operations on the books

Plain facts about what a run of sales and a purchase do to the books, for an account of
`Fin N` accounts.

* Section 1: a quantity of shares that raises `c` cents at a small enough quote is worth `c`
  cents (`unitsFor_value`).
* Section 2: the shares of a security in an account (`shareOf`) and how they move when a slot is
  replaced or a block is added.
* Section 3: a greedy list of sales out of an account's slots, in slot order (`takeSells`), each
  sale at a block of the security, no slot twice, adding up to the shares asked for.
* Section 4: the sales run on the books (`sells_run`, `sellsOps_run`): the proceeds telescope, the
  shares of the security fall by those sold, and nothing else is touched but the records under the
  keys of the slots sold.
* Section 5: a purchase runs when the account holds the cash (`acquire_runs`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieShelter

open Merrillfront

/-! ## 1. What the shares that raise a sum are worth -/

/-- **Rounding to the nearest is within half a divisor**: the whole number nearest to `y / q`,
times `q`, is no more than half a `q` from `y`. -/
theorem nearest_close {y q : ℕ} (hq : 0 < q) :
    2 * (nearest y q * q) ≤ 2 * y + q ∧ 2 * y ≤ 2 * (nearest y q * q) + q := by
  have hd := Nat.div_add_mod y q
  have hr := Nat.mod_lt y hq
  unfold nearest
  generalize y / q = m at *
  generalize y % q = r at *
  have e : (m + 1) * q = q * m + q := by ring
  have e' : m * q = q * m := by ring
  dsimp only
  split_ifs with c
  · rw [e]; omega
  · rw [e']; omega

/-- **The shares a sum buys are worth that sum**: when the units that `c` cents buy at a quote
below one cent's worth of units, the units are worth `c` cents at that quote. -/
theorem unitsFor_value {c q u : ℕ} (h : unitsForV c q = some u) (small : q < perCent) :
    Share.value u q = c := by
  have hq : q ≠ 0 := by
    intro z; simp [unitsForV, ratioV, z] at h
  have hu : u = nearest (c * perCent) q := by
    unfold unitsForV at h
    rw [ratioV_ne hq] at h
    split_ifs at h
    · exact (Option.some.inj h).symm
  have close := nearest_close (y := c * perCent) (q := q) (by omega)
  rw [← hu] at close
  have unit : Share.unit * Share.unit = perCent := by simp [Share.unit, perCent]
  unfold Share.value Share.cents
  rw [unit]
  unfold perCent at small close ⊢
  unfold nearest
  have hd := Nat.div_add_mod (u * q) (10 ^ 16)
  have hr := Nat.mod_lt (u * q) (show 0 < 10 ^ 16 by norm_num)
  generalize u * q = e at *
  generalize e / 10 ^ 16 = m at *
  generalize e % 10 ^ 16 = r at *
  norm_num at *
  split_ifs <;> omega

/-! ## 2. The shares of a security in an account -/

variable {J P Sec W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}

/-- **The shares of `sec` in account `a`**: the shares of its blocks of that security, over all its
slots. -/
def shareOf (b : Books J P (Fin N) Sec W) (a : Fin N) (sec : Sec) : ℕ :=
  (((b.holdings.lots a).filterMap id).filter (·.security = sec)).map (·.shares) |>.sum

/-- What a slot holds of `sec`: the shares of its block if it is of that security, none otherwise. -/
def held (sec : Sec) (o : Option (Block P Sec)) : ℕ :=
  o.elim 0 fun blk => if blk.security = sec then blk.shares else 0

/-- The shares of `sec` over a list of slots. -/
def slotsShares (sec : Sec) (lots : List (Option (Block P Sec))) : ℕ :=
  (((lots.filterMap id).filter (·.security = sec)).map (·.shares)).sum

omit [DecidableEq J] in
/-- The shares of a security in an account are those of its slots. -/
theorem shareOf_eq (b : Books J P (Fin N) Sec W) (a : Fin N) (sec : Sec) :
    shareOf b a sec = slotsShares sec (b.holdings.lots a) := rfl

omit [DecidableEq P] in
/-- A slot's shares of `sec` and the rest's are the whole's. -/
theorem slotsShares_cons (sec : Sec) (o : Option (Block P Sec)) (l : List (Option (Block P Sec))) :
    slotsShares sec (o :: l) = held sec o + slotsShares sec l := by
  cases o with
  | none => simp [slotsShares, held]
  | some blk =>
    by_cases s : blk.security = sec <;> simp [slotsShares, held, s]

omit [DecidableEq P] in
/-- A slot at the end of the list adds its shares of `sec`. -/
theorem slotsShares_append (sec : Sec) (l : List (Option (Block P Sec))) (x : Option (Block P Sec)) :
    slotsShares sec (l ++ [x]) = slotsShares sec l + held sec x := by
  induction l with
  | nil => rw [List.nil_append, slotsShares_cons]; simp [slotsShares]
  | cons o l ih => simp only [List.cons_append, slotsShares_cons, ih]; omega

omit [DecidableEq P] in
/-- Replacing a slot that holds a block changes the shares of `sec` by the difference. -/
theorem slotsShares_set (sec : Sec) :
    ∀ (l : List (Option (Block P Sec))) (i : ℕ) (blk : Block P Sec) (x : Option (Block P Sec)),
      l[i]? = some (some blk) →
        slotsShares sec (l.set i x) + held sec (some blk) = slotsShares sec l + held sec x
  | [], i, _, _, h => by simp at h
  | o :: l, 0, blk, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [slotsShares_cons]
    omega
  | o :: l, i + 1, blk, x, h => by
    simp only [List.getElem?_cons_succ] at h
    have := slotsShares_set sec l i blk x h
    simp only [List.set_cons_succ, slotsShares_cons]
    omega

/-! ## 3. A greedy list of sales -/

/-- **The sales that take `n` shares of `sec`, from slot `start` on**: as (slot, shares) pairs. Each
slot holding a block of `sec`, in order, gives up as many as it can of what is still wanted. -/
def takeFrom : List (Option (Block P Sec)) → Sec → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _, _ => []
  | none :: rest, sec, start, n => takeFrom rest sec (start + 1) n
  | some blk :: rest, sec, start, n =>
    if blk.security = sec ∧ 0 < n then
      (start, min n blk.shares) :: takeFrom rest sec (start + 1) (n - min n blk.shares)
    else takeFrom rest sec (start + 1) n

/-- **The sales that take `n` shares of `sec` out of an account's slots**, in slot order. -/
def takeSells (lots : List (Option (Block P Sec))) (sec : Sec) (n : ℕ) : List (ℕ × ℕ) :=
  takeFrom lots sec 0 n

omit [DecidableEq P] in
/-- **Each sale is of a block of the security**: from slot `start` on, each pair takes some shares,
no more than its block holds, of a block of `sec`. -/
theorem takeFrom_mem : ∀ (lots : List (Option (Block P Sec))) (sec : Sec) (start n : ℕ) (p : ℕ × ℕ),
    p ∈ takeFrom lots sec start n →
      start ≤ p.1 ∧ 0 < p.2 ∧ ∃ blk, lots[p.1 - start]? = some (some blk) ∧ blk.security = sec ∧ p.2 ≤ blk.shares
  | [], _, _, _, _, h => by simp [takeFrom] at h
  | none :: rest, sec, start, n, p, h => by
    simp only [takeFrom] at h
    obtain ⟨le, pos, blk, found, s, enough⟩ := takeFrom_mem rest sec (start + 1) n p h
    refine ⟨by omega, pos, blk, ?_, s, enough⟩
    obtain ⟨k, hk⟩ : ∃ k, p.1 - start = k + 1 := ⟨p.1 - (start + 1), by omega⟩
    rw [hk]
    have : p.1 - (start + 1) = k := by omega
    rw [this] at found
    simpa using found
  | some blk :: rest, sec, start, n, p, h => by
    simp only [takeFrom] at h
    split_ifs at h with c
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨le_refl _, by have := blk.shares_pos; simp only; omega, blk, by simp, c.1, by simp⟩
      · obtain ⟨le, pos, blk', found, s, enough⟩ := takeFrom_mem rest sec (start + 1) _ p h
        refine ⟨by omega, pos, blk', ?_, s, enough⟩
        obtain ⟨k, hk⟩ : ∃ k, p.1 - start = k + 1 := ⟨p.1 - (start + 1), by omega⟩
        rw [hk]
        have : p.1 - (start + 1) = k := by omega
        rw [this] at found
        simpa using found
    · obtain ⟨le, pos, blk', found, s, enough⟩ := takeFrom_mem rest sec (start + 1) n p h
      refine ⟨by omega, pos, blk', ?_, s, enough⟩
      obtain ⟨k, hk⟩ : ∃ k, p.1 - start = k + 1 := ⟨p.1 - (start + 1), by omega⟩
      rw [hk]
      have : p.1 - (start + 1) = k := by omega
      rw [this] at found
      simpa using found

omit [DecidableEq P] in
/-- **No slot is sold twice**: the slots of the sales are strictly increasing. -/
theorem takeFrom_sorted : ∀ (lots : List (Option (Block P Sec))) (sec : Sec) (start n : ℕ),
    (takeFrom lots sec start n).Pairwise (fun x y => x.1 < y.1)
  | [], _, _, _ => by simp [takeFrom]
  | none :: rest, sec, start, n => by
    simp only [takeFrom]
    exact takeFrom_sorted rest sec (start + 1) n
  | some blk :: rest, sec, start, n => by
    simp only [takeFrom]
    split_ifs with c
    · refine List.pairwise_cons.mpr ⟨fun p mem => ?_, takeFrom_sorted rest sec _ _⟩
      have := (takeFrom_mem rest sec _ _ p mem).1
      simp only; omega
    · exact takeFrom_sorted rest sec (start + 1) n

omit [DecidableEq P] in
/-- **The sales add up to the shares asked for** when the slots hold that many of the security. -/
theorem takeFrom_sum : ∀ (lots : List (Option (Block P Sec))) (sec : Sec) (start n : ℕ),
    n ≤ slotsShares sec lots → ((takeFrom lots sec start n).map Prod.snd).sum = n
  | [], _, _, n, h => by simp [takeFrom, slotsShares] at h ⊢; omega
  | none :: rest, sec, start, n, h => by
    simp only [takeFrom]
    refine takeFrom_sum rest sec (start + 1) n ?_
    rw [slotsShares_cons] at h
    simpa [held] using h
  | some blk :: rest, sec, start, n, h => by
    rw [slotsShares_cons] at h
    simp only [takeFrom]
    split_ifs with c
    · have rest_ok : n - min n blk.shares ≤ slotsShares sec rest := by
        simp [held, c.1] at h
        omega
      have := takeFrom_sum rest sec (start + 1) _ rest_ok
      simp only [List.map_cons, List.sum_cons, this]
      omega
    · have rest_ok : n ≤ slotsShares sec rest := by
        by_cases s : blk.security = sec
        · have : n = 0 := by by_contra z; exact c ⟨s, by omega⟩
          omega
        · simp [held, s] at h
          omega
      exact takeFrom_sum rest sec (start + 1) n rest_ok

/-! ## 4. The sales run -/

omit [DecidableEq P] in
/-- A slot's shares of a security, once some are sold out of a block of it. -/
theorem held_less (blk : Block P Sec) (sec : Sec) (sh : ℕ) (hsec : blk.security = sec)
    (enough : sh ≤ blk.shares) (s : Sec) :
    held s (blk.less sh) + (if s = sec then sh else 0) = held s (some blk) := by
  subst hsec
  have les := blk.shares_less sh enough
  by_cases e : s = blk.security
  · subst e
    cases is : blk.less sh with
    | none => rw [is] at les; simp only [Option.elim_none] at les; simp [held]; omega
    | some rest =>
      rw [is] at les
      simp only [Option.elim_some] at les
      simp [held, Holdings.security_less blk sh is]; omega
  · cases is : blk.less sh with
    | none => simp [held, Ne.symm e]; intro h; exact absurd h e
    | some rest => simp [held, Holdings.security_less blk sh is, e, Ne.symm e]

/-- **The sales as operations**: the sale of each pair, paying what the sale of those shares adds to
the worth of those sold before them, so what is paid for all of them is the worth of all of them
at once. `before` is the shares sold by the pairs before. -/
def sellsFrom (a : Fin N) (q : ℕ) (ex : J → ℕ → ℕ) :
    ℕ → List (ℕ × ℕ) → List (Books.Op J P (Fin N) Sec)
  | _, [] => []
  | before, (slot, sh) :: rest =>
    .sell a slot sh (Share.value (before + sh) q - Share.value before q) ex
      :: sellsFrom a q ex (before + sh) rest

/-- **The sales of a list of pairs as operations on the account**, at quote `q`. -/
def sellsOps (a : Fin N) (q : ℕ) (ex : J → ℕ → ℕ) (ps : List (ℕ × ℕ)) :
    List (Books.Op J P (Fin N) Sec) :=
  sellsFrom a q ex 0 ps

omit [DecidableEq J] in
/-- What an accepted sale did, as the holdings' sale and the one record change. -/
theorem sell_facts {b after : Books J P (Fin N) Sec W} {a : Fin N} {slot sh paid : ℕ}
    {ex : J → ℕ → ℕ} {ch : J → P → Change}
    (accepted : b.sell a slot sh paid ex = some (after, ch)) :
    ∃ (taking : Holdings P (Fin N) Sec W) (taken : Block P Sec),
      b.holdings.takeOut a slot sh = some (taking, taken) ∧ after.holdings = taking.deposit a paid ∧
      after.pools = b.pools ∧
      after.records = fun j m => (Books.leave b.records (b.keyOf a slot taken.security)
        taken.owners.weightOf j m).1 := by
  simp only [Books.sell] at accepted
  split at accepted
  · cases accepted
  · rename_i after' taken sold
    simp only [Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, -⟩ := accepted
    obtain ⟨taking, took, rfl⟩ := Holdings.sell_accepted _ _ _ _ _ _ _ sold
    exact ⟨taking, taken, took, rfl, rfl, rfl⟩

omit [DecidableEq J] [DecidableEq P] in
/-- A record's leaving changes no entry but the one under the key it leaves. -/
theorem get_leave {K : Type} [DecidableEq K] (records : J → P → Record K) (key : J → K)
    (count : P → ℕ) (j : J) (m : P) (k : K) (ne : k ≠ key j) :
    ((Books.leave records key count j m).1).get k = (records j m).get k := by
  unfold Books.leave
  cases took : (records j m).take (key j) (count m) with
  | none => rfl
  | some r =>
    obtain ⟨r', cost⟩ := r
    obtain ⟨held, -, -, -, -, rfl⟩ := Record.take_accepted _ _ _ _ _ took
    simp [Record.get_set, ne]

omit [DecidableEq J] [DecidableEq P] in
/-- A record's entering changes no entry but the one under the key it enters. -/
theorem get_enter {K : Type} [DecidableEq K] (records : J → P → Record K) (key : J → K)
    (count : P → ℕ) (cost : J → P → ℕ) (j : J) (m : P) (k : K) (ne : k ≠ key j) :
    (Books.enter records key count cost j m).get k = (records j m).get k := by
  unfold Books.enter
  split
  · simp [Record.put, Record.get_set, ne]
  · rfl

/-- One accepted sale at a slot holding a block: what it left. -/
theorem sell_step {b : Books J P (Fin N) Sec W} {a : Fin N} {slot sh paid : ℕ} {ex : J → ℕ → ℕ}
    {blk : Block P Sec} (found : (b.holdings.lots a)[slot]? = some (some blk)) (pos : 0 < sh)
    (enough : sh ≤ blk.shares) :
    ∃ b' k, b.step (.sell a slot sh paid ex) = some (b', k) ∧
      b'.holdings.cash = Function.update b.holdings.cash a (b.holdings.cash a + paid) ∧
      b'.holdings.lots = Function.update b.holdings.lots a ((b.holdings.lots a).set slot (blk.less sh)) ∧
      b'.holdings.wrapper = b.holdings.wrapper ∧ b'.holdings.holding = b.holdings.holding ∧
      b'.pools = b.pools ∧
      ∀ c m k', k' ≠ Key.of (b.pools c) b.holdings.wrapper a slot blk.security →
        (b'.records c m).get k' = (b.records c m).get k' := by
  obtain ⟨⟨b', k⟩, hb⟩ := Option.isSome_iff_exists.mp
    ((b.sell_isSome a slot sh paid ex).mpr ⟨blk, found, pos, enough⟩)
  refine ⟨b', k, hb, ?_⟩
  obtain ⟨taking, taken, took, hh, hp, hr⟩ := sell_facts hb
  obtain ⟨held, pos', found', enough', rfl, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
  have same : held = blk := by
    rw [found] at found'; exact (Option.some.inj (Option.some.inj found')).symm
  subst same
  refine ⟨by rw [hh]; rfl, by rw [hh]; rfl, by rw [hh]; rfl, by rw [hh]; rfl, hp, ?_⟩
  intro c m k' ne
  rw [hr]
  exact get_leave _ _ _ _ _ _ ne

/-- **The sales run, whatever the pairs**: given pairs whose slots rise and each of which is a sale
of some shares, no more than the block holds, of a block of `sec`, the sales run. The cash grows by
what the shares sold are worth together, the shares of `sec` fall by those sold and no other
security's change, no other account's slots change, and no record changes under a key other than
a slot of `sec`'s. -/
theorem sells_run (a : Fin N) (sec : Sec) (q : ℕ) (ex : J → ℕ → ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (b : Books J P (Fin N) Sec W) (before : ℕ),
      ps.Pairwise (fun x y => x.1 < y.1) →
      (∀ p ∈ ps, 0 < p.2 ∧ ∃ blk, (b.holdings.lots a)[p.1]? = some (some blk) ∧ blk.security = sec ∧
        p.2 ≤ blk.shares) →
      ∃ b' k, b.run (sellsFrom a q ex before ps) = some (b', k) ∧
        b'.holdings.cash = Function.update b.holdings.cash a (b.holdings.cash a +
          (Share.value (before + (ps.map Prod.snd).sum) q - Share.value before q)) ∧
        (∀ s, shareOf b' a s + (if s = sec then (ps.map Prod.snd).sum else 0) = shareOf b a s) ∧
        (∀ a', a' ≠ a → b'.holdings.lots a' = b.holdings.lots a') ∧
        b'.holdings.wrapper = b.holdings.wrapper ∧ b'.holdings.holding = b.holdings.holding ∧
        b'.pools = b.pools ∧
        ∀ c m k', (∀ slot, k' ≠ Key.of (b.pools c) b.holdings.wrapper a slot sec) →
          (b'.records c m).get k' = (b.records c m).get k'
  | [], b, before, _, _ => by
    refine ⟨b, 0, by simp [sellsFrom, Books.run], ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
    · simp
    · intro s; simp
    · intro _ _; rfl
    · intro _ _ _ _; rfl
  | (slot, sh) :: ps, b, before, sorted, good => by
    obtain ⟨pos, blk, found, hsec, enough⟩ := good (slot, sh) List.mem_cons_self
    obtain ⟨b1, k1, hstep, cash1, lots1, wrap1, hold1, pools1, rec1⟩ :=
      sell_step (ex := ex) (paid := Share.value (before + sh) q - Share.value before q) found pos enough
    have srt := List.pairwise_cons.mp sorted
    obtain ⟨b', k2, hrun, cash2, shares2, lots2, wrap2, hold2, pools2, rec2⟩ :=
      sells_run a sec q ex ps b1 (before + sh) srt.2 (by
        intro p mem
        obtain ⟨ppos, blk', found', s', enough'⟩ := good p (List.mem_cons_of_mem _ mem)
        refine ⟨ppos, blk', ?_, s', enough'⟩
        have lt := srt.1 p mem
        rw [lots1]
        simp only [Function.update_self]
        rw [List.getElem?_set_ne (by simp only at lt; omega)]
        exact found')
    refine ⟨b', k1 + k2, by simp [sellsFrom, Books.run, hstep, hrun], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cash2, cash1]
      simp only [Function.update_self, Function.update_idem, List.map_cons, List.sum_cons]
      have m1 := Share.value_mono (Nat.le_add_right before sh) q
      have m2 := Share.value_mono (Nat.le_add_right (before + sh) (ps.map Prod.snd).sum) q
      have e : before + (sh + (ps.map Prod.snd).sum) = before + sh + (ps.map Prod.snd).sum := by omega
      rw [e]
      have e2 : b.holdings.cash a + (Share.value (before + sh) q - Share.value before q) +
          (Share.value (before + sh + (ps.map Prod.snd).sum) q - Share.value (before + sh) q)
          = b.holdings.cash a + (Share.value (before + sh + (ps.map Prod.snd).sum) q - Share.value before q) := by
        omega
      rw [e2]
    · intro s
      have h2 := shares2 s
      have h1 : shareOf b1 a s + (if s = sec then sh else 0) = shareOf b a s := by
        rw [shareOf_eq, shareOf_eq, lots1]
        simp only [Function.update_self]
        have := slotsShares_set s _ _ blk (blk.less sh) found
        dsimp only at this
        have hl := held_less blk sec sh hsec enough s
        omega
      simp only [List.map_cons, List.sum_cons]
      split_ifs at h1 h2 ⊢ <;> omega
    · intro a' ne
      rw [lots2 a' ne, lots1]
      simp [Function.update_of_ne ne]
    · rw [wrap2, wrap1]
    · rw [hold2, hold1]
    · rw [pools2, pools1]
    · intro c m k' hk
      rw [rec2 c m k' (fun slot' => by rw [pools1, wrap1]; exact hk slot'),
        rec1 c m k' (by rw [hsec]; exact hk slot)]

/-- **A greedy list of sales out of an account runs**, taking `n` shares of `sec` when the account
holds that many: the cash grows by what `n` shares are worth, the shares of `sec` fall by `n` and
no other security's change, no other account's slots change, registrations, holdings and pools are
as they were, and no record changes under a key other than a slot of `sec` in the account. -/
theorem sellsOps_run (b : Books J P (Fin N) Sec W) (a : Fin N) (sec : Sec) (q : ℕ) (ex : J → ℕ → ℕ)
    (n : ℕ) (enough : n ≤ shareOf b a sec) :
    ∃ b' k, b.run (sellsOps a q ex (takeSells (b.holdings.lots a) sec n)) = some (b', k) ∧
      b'.holdings.cash = Function.update b.holdings.cash a (b.holdings.cash a + Share.value n q) ∧
      shareOf b' a sec + n = shareOf b a sec ∧
      (∀ sec', sec' ≠ sec → shareOf b' a sec' = shareOf b a sec') ∧
      (∀ a', a' ≠ a → b'.holdings.lots a' = b.holdings.lots a') ∧
      b'.holdings.wrapper = b.holdings.wrapper ∧ b'.holdings.holding = b.holdings.holding ∧
      b'.pools = b.pools ∧
      ∀ c m k, (∀ slot, k ≠ Key.of (b.pools c) b.holdings.wrapper a slot sec) →
        (b'.records c m).get k = (b.records c m).get k := by
  have total := takeFrom_sum (b.holdings.lots a) sec 0 n enough
  obtain ⟨b', k, hrun, cash, shares, lots, wrap, hold, pools, recs⟩ :=
    sells_run a sec q ex (takeSells (b.holdings.lots a) sec n) b 0 (takeFrom_sorted _ _ _ _) (by
      intro p mem
      obtain ⟨-, pos, blk, found, s, le⟩ := takeFrom_mem _ _ _ _ p mem
      exact ⟨pos, blk, by simpa using found, s, le⟩)
  have zero : Share.value 0 q = 0 := by simp [Share.value, Share.cents, nearest]
  have total' : ((takeSells (b.holdings.lots a) sec n).map Prod.snd).sum = n := total
  refine ⟨b', k, hrun, ?_, ?_, ?_, lots, wrap, hold, pools, recs⟩
  · rw [cash, total']; simp [zero]
  · have := shares sec; rw [total'] at this; simpa using this
  · intro sec' ne
    have := shares sec'; simpa [ne] using this

/-! ## 5. A purchase runs -/

omit [DecidableEq J] in
/-- One accepted purchase: the holdings', and the one record entry. -/
theorem acquire_facts {b after : Books J P (Fin N) Sec W} {a : Fin N} {sec : Sec} {date : Date}
    {u paid : ℕ} {cost : J → ℕ} {ch : J → P → Change}
    (accepted : b.acquire a sec date u paid cost = some (after, ch)) :
    ∃ (pos : 0 < u) (paidFor : Holdings P (Fin N) Sec W),
      b.holdings.withdraw a paid = some paidFor ∧
      after.holdings = paidFor.addBlock a (b.holdings.block a sec date u pos) ∧ after.pools = b.pools ∧
      after.records = Books.enter b.records (b.keyOf a (b.holdings.lots a).length sec)
        (b.holdings.block a sec date u pos).owners.weightOf
        (fun j member => (b.holdings.block a sec date u pos).owners.partOf (cost j) member) := by
  simp only [Books.acquire] at accepted
  split at accepted
  · rename_i pos
    split at accepted
    · cases accepted
    · rename_i after' bought
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, -⟩ := accepted
      obtain ⟨pos', paidFor, withdrawn, rfl⟩ := Holdings.acquire_accepted _ _ _ _ _ _ _ bought
      exact ⟨pos, paidFor, withdrawn, rfl, rfl, rfl⟩
  · cases accepted

/-- **A purchase runs** when it buys some shares and the account holds the cash: the account pays,
its shares of the security rise by those bought and no other security's change, no other account's
slots change, registrations, holdings and pools are as they were, and no record changes under a
key other than the new slot's in each country. -/
theorem acquire_runs (b : Books J P (Fin N) Sec W) (a : Fin N) (sec : Sec) (date : Date)
    (u paid : ℕ) (cost : J → ℕ) (pos : 0 < u) (cash : paid ≤ b.holdings.cash a) :
    ∃ b' k, b.step (Books.Op.acquire a sec date u paid cost) = some (b', k) ∧
      b'.holdings.cash = Function.update b.holdings.cash a (b.holdings.cash a - paid) ∧
      shareOf b' a sec = shareOf b a sec + u ∧
      (∀ sec', sec' ≠ sec → shareOf b' a sec' = shareOf b a sec') ∧
      (∀ a', a' ≠ a → b'.holdings.lots a' = b.holdings.lots a') ∧
      b'.holdings.wrapper = b.holdings.wrapper ∧ b'.holdings.holding = b.holdings.holding ∧
      b'.pools = b.pools ∧
      ∀ c m k, k ≠ Key.of (b.pools c) b.holdings.wrapper a (b.holdings.lots a).length sec →
        (b'.records c m).get k = (b.records c m).get k := by
  obtain ⟨⟨b', k⟩, hb⟩ := Option.isSome_iff_exists.mp
    ((b.acquire_isSome a sec date u paid cost).mpr ⟨pos, cash⟩)
  obtain ⟨pos', paidFor, drawn, hh, hp, hr⟩ := acquire_facts hb
  obtain ⟨-, hpf⟩ := Holdings.withdraw_accepted _ _ _ _ drawn
  have lots_same : paidFor.lots = b.holdings.lots := Holdings.lots_withdraw _ _ _ _ drawn
  have blk_sec : (b.holdings.block a sec date u pos').security = sec := rfl
  have blk_shares : (b.holdings.block a sec date u pos').shares = u := by
    simp [Holdings.block, Block.shares, Ownership.total_apportion]
  refine ⟨b', k, hb, by rw [hh, hpf]; rfl, ?_, ?_, ?_, by rw [hh, hpf]; rfl, by rw [hh, hpf]; rfl, hp, ?_⟩
  · rw [shareOf_eq, shareOf_eq, hh]
    simp only [Holdings.addBlock, Function.update_self, lots_same, slotsShares_append, held, blk_sec,
      blk_shares, Option.elim_some, ite_true]
  · intro sec' ne
    rw [shareOf_eq, shareOf_eq, hh]
    simp only [Holdings.addBlock, Function.update_self, lots_same, slotsShares_append, held, blk_sec,
      Option.elim_some, Ne.symm ne]
    simp
  · intro a' ne
    rw [hh]
    simp [Holdings.addBlock, Function.update_of_ne ne, lots_same]
  · intro c m k' ne
    rw [hr]
    exact get_enter _ _ _ _ _ _ _ ne

end Merrillfront.Simulator.Ledger.TieShelter
