module

public import Merrillfront.Simulator.Ledger.Month

/-!
# Selling and buying a sleeve, at the journal level

`sell_sleeve` and `buy_sleeve` of `books::postings`, each for every outcome it returns: the entries
they post, the books they leave, and what the books keep in step with the ledger's accounts.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Posts

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Month

variable {J P Sec W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} {L : Type}

/-! ## 1. What one operation does to the blocks and the cash -/

/-- The shares of `sec` in a slot. -/
def blkU (sec : Sec) : Option (Block P Sec) → ℕ
  | some blk => if blk.security = sec then blk.shares else 0
  | none => 0

omit [DecidableEq J] in
theorem shelteredUnits_eq (b : Books J P (Fin N) Sec W) (a : Fin N) (sec : Sec) :
    shelteredUnits b a sec = ((b.holdings.lots a).map (blkU sec)).sum := rfl

omit [DecidableEq J] [DecidableEq P] in
theorem blkU_less (sec : Sec) (blk : Block P Sec) (m : ℕ) (h : m ≤ blk.shares) :
    blkU sec (blk.less m) + (if blk.security = sec then m else 0) = blkU sec (some blk) := by
  have hs := blk.shares_less m h
  cases hl : blk.less m with
  | none =>
    simp only [hl, Option.elim_none] at hs
    simp only [blkU]
    split_ifs <;> omega
  | some c =>
    have hc : c.security = blk.security := by
      simp only [Block.less, Option.map_eq_some_iff] at hl
      obtain ⟨o, -, rfl⟩ := hl
      rfl
    simp only [hl, Option.elim_some] at hs
    simp only [blkU, hc]
    split_ifs <;> omega

omit [DecidableEq J] in
/-- A sale posts its shares out of the block's slot and its proceeds to the account's cash. -/
theorem sell_effect {b b' : Books J P (Fin N) Sec W} {k} {a : Fin N} {slot sh p : ℕ}
    (h : b.sell a slot sh p = some (b', k)) :
    ∃ held, (b.holdings.lots a)[slot]? = some (some held) ∧ 0 < sh ∧ sh ≤ held.shares ∧
      b'.holdings.lots = Function.update b.holdings.lots a ((b.holdings.lots a).set slot (held.less sh)) ∧
      b'.holdings.cash = Function.update b.holdings.cash a (b.holdings.cash a + p) := by
  simp only [Books.sell] at h
  split at h
  · cases h
  · rename_i after taken sold
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨taking, took, rfl⟩ := Holdings.sell_accepted _ _ _ _ _ _ _ sold
    obtain ⟨held, pos, found, enough, -, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
    exact ⟨held, found, pos, enough, rfl, rfl⟩

theorem run_cons {b b1 b' : Books J P (Fin N) Sec W} {op : Books.Op J P (Fin N) Sec} {e : List _} {k1 k2}
    (h1 : b.step op = some (b1, k1)) (h2 : b1.run e = some (b', k2)) :
    b.run (op :: e) = some (b', k1 + k2) := by
  simp [Books.run, h1, h2]

/-- Sales of `need` shares of `sec` in list order from the blocks `r` of an account, after the
slots `pre`, each for no proceeds: they are accepted whenever the blocks hold the shares, and
leave every other account, and every account's cash, as it was. -/
theorem drain (a : Fin N) (sec : Sec) :
    ∀ (r : List (Option (Block P Sec))) (pre : List (Option (Block P Sec)))
      (b : Books J P (Fin N) Sec W) (need : ℕ),
    b.holdings.lots a = pre ++ r → need ≤ (r.map (blkU sec)).sum →
    ∃ (e : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k : _)
      (r' : List (Option (Block P Sec))),
      b.run e = some (b', k) ∧ (∀ op ∈ e, ∃ slot sh, op = Books.Op.sell a slot sh 0) ∧
      b'.holdings.lots a = pre ++ r' ∧
      (∀ sec', (r'.map (blkU sec')).sum + (if sec' = sec then need else 0) = (r.map (blkU sec')).sum) ∧
      (∀ a', a' ≠ a → b'.holdings.lots a' = b.holdings.lots a') ∧
      b'.holdings.cash = b.holdings.cash := by
  intro r
  induction r with
  | nil =>
    intro pre b need hl hn
    simp at hn
    subst hn
    exact ⟨[], b, 0, [], by simp [Books.run], by simp, by simpa using hl, by simp, fun _ _ => rfl, rfl⟩
  | cons x rest ih =>
    intro pre b need hl hn
    by_cases h0 : need = 0
    · subst h0
      exact ⟨[], b, 0, x :: rest, by simp [Books.run], by simp, hl, by simp, fun _ _ => rfl, rfl⟩
    · have skip : blkU sec x = 0 ∨ ∃ blk, x = some blk ∧ blk.security = sec := by
        cases x with
        | none => exact Or.inl rfl
        | some blk =>
          by_cases hs : blk.security = sec
          · exact Or.inr ⟨blk, rfl, hs⟩
          · exact Or.inl (by simp [blkU, hs])
      rcases skip with hx | ⟨blk, rfl, hsec⟩
      · obtain ⟨e, b', k, r', hrun, hops, hl', hsum, hoth, hcash⟩ :=
          ih (pre ++ [x]) b need (by simpa using hl) (by simp [hx] at hn; simpa using hn)
        exact ⟨e, b', k, x :: r', hrun, hops, by simpa using hl',
          fun sec' => by have := hsum sec'; simp only [List.map_cons, List.sum_cons]; omega, hoth, hcash⟩
      · have hfound : (b.holdings.lots a)[pre.length]? = some (some blk) := by
          rw [hl]; simp
        have hpos := blk.shares_pos
        have hm : min blk.shares need ≤ blk.shares := Nat.min_le_left _ _
        have hm0 : 0 < min blk.shares need := by omega
        have hsome : (b.sell a pre.length (min blk.shares need) 0).isSome := by
          rw [Books.sell_isSome]
          exact ⟨blk, hfound, hm0, hm⟩
        obtain ⟨⟨b1, k1⟩, hb1⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨held, hheld, -, -, hlots, hcash⟩ := sell_effect hb1
        rw [hfound] at hheld
        have : held = blk := (Option.some.inj (Option.some.inj hheld)).symm
        subst this
        have hl1 : b1.holdings.lots a = (pre ++ [held.less (min held.shares need)]) ++ rest := by
          rw [hlots, hl]
          simp [List.set_append_right]
        obtain ⟨e, b', k, r', hrun, hops, hl', hsum, hoth, hcash'⟩ := ih (pre ++ [held.less (min held.shares need)]) b1
          (need - min held.shares need) hl1 (by
            simp only [List.map_cons, List.sum_cons] at hn
            have : blkU sec (some held) = held.shares := by simp [blkU, hsec]
            omega)
        refine ⟨.sell a pre.length (min held.shares need) 0 :: e, b', k1 + k,
          held.less (min held.shares need) :: r', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact run_cons (by simpa [Books.step] using hb1) hrun
        · intro op hop
          rcases List.mem_cons.mp hop with rfl | hop
          · exact ⟨_, _, rfl⟩
          · exact hops op hop
        · simpa using hl'
        · intro sec'
          have h1 := hsum sec'
          have h2 := blkU_less sec' held (min held.shares need) hm
          simp only [List.map_cons, List.sum_cons]
          by_cases hss : sec' = sec
          · subst hss
            simp only [hsec, ite_true] at h1 h2 ⊢
            omega
          · have : ¬ held.security = sec' := fun h => hss (h.symm.trans hsec)
            simp only [hss, this, ite_false] at h1 h2 ⊢
            omega
        · intro a' ha'
          rw [hoth a' ha', hlots]
          simp [Function.update_of_ne ha']
        · rw [hcash', hcash]
          simp

theorem add_zero' {α β : Type} (c : α → β → Change) : c + 0 = c := by
  funext x y
  show c x y + 0 = c x y
  ext <;> simp

theorem run_snoc {b b1 b' : Books J P (Fin N) Sec W} {op : Books.Op J P (Fin N) Sec} {e : List _} {k1 k2}
    (h1 : b.run e = some (b1, k1)) (h2 : b1.step op = some (b', k2)) :
    b.run (e ++ [op]) = some (b', k1 + k2) := by
  simp [Books.run_append, h1, Books.run, h2, add_zero']

theorem run_comp {b b1 b' : Books J P (Fin N) Sec W} {e1 e2 : List (Books.Op J P (Fin N) Sec)} {k1 k2}
    (h1 : b.run e1 = some (b1, k1)) (h2 : b1.run e2 = some (b', k2)) :
    b.run (e1 ++ e2) = some (b', k1 + k2) := by
  simp [Books.run_append, h1, h2]

/-! ## 2. The sheltered accounts

The entries that touch a sheltered account only: a sale, a purchase, a deposit. Whether they
disturb what `Rep` says of the taxable account is a property of the relation `Rep`: it is the
assumption `ShelterBlind` below, to be proved of the real relation. -/

/-- An entry that touches a sheltered account only. -/
def SheltersOnly (M : Spec J P Sec W N L) : Books.Op J P (Fin N) Sec → Prop
  | .sell a _ _ _ => a ≠ M.taxable
  | .deposit a _ => a ≠ M.taxable
  | .acquire a _ _ _ _ _ => a ≠ M.taxable
  | _ => False

/-- `Rep` reads the taxable account and nothing else: entries that touch only sheltered
accounts keep it. (What the pools key apart: a sheltered account's blocks never share a key with
the taxable account's.) -/
def ShelterBlind (M : Spec J P Sec W N L) : Prop :=
  ∀ lots (b b' : Books J P (Fin N) Sec W) e k, M.Rep lots b → (∀ op ∈ e, SheltersOnly M op) →
    b.run e = some (b', k) → M.Rep lots b'

/-- A sheltered sale of `n` units of sleeve `i`, whatever it paid: sales from the account's blocks in
list order, each for no proceeds, then the deposit of what the call paid. -/
theorem shelter_sell (M : Spec J P Sec W N L) (hinj : Function.Injective M.sleeve)
    (b : Books J P (Fin N) Sec W) (a : Fin N) (ha : a ≠ M.taxable) {units : ℕ → ℕ → ℕ}
    (hb : Sheltered M b units) (i : Fin 2) (n : ℕ) (hn : n ≤ units a.val i.val) (paid : ℕ) :
    ∃ (e : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k : _),
      b.run e = some (b', k) ∧ (∀ op ∈ e, SheltersOnly M op) ∧
      b'.holdings.cash = Function.update b.holdings.cash a (b.holdings.cash a + paid) ∧
      (∀ a', a' ≠ a → b'.holdings.lots a' = b.holdings.lots a') ∧
      ∀ j : Fin 2, shelteredUnits b' a (M.sleeve j) + (if j = i then n else 0) =
        shelteredUnits b a (M.sleeve j) := by
  have hn' : n ≤ ((b.holdings.lots a).map (blkU (M.sleeve i))).sum := by
    rw [← shelteredUnits_eq, hb a ha i]; exact hn
  obtain ⟨e, b1, k, r', hrun, hops, hl, hsum, hoth, hcash⟩ :=
    drain a (M.sleeve i) (b.holdings.lots a) [] b n (by simp) hn'
  refine ⟨e ++ [Books.Op.deposit a paid], b1.deposit a paid, k + 0, ?_, ?_, ?_, ?_, ?_⟩
  · exact run_snoc hrun (by simp [Books.step])
  · intro op hop
    rcases List.mem_append.mp hop with hop | hop
    · obtain ⟨slot, sh, rfl⟩ := hops op hop
      exact ha
    · simp at hop; subst hop; exact ha
  · show Function.update b1.holdings.cash a (b1.holdings.cash a + paid) = _
    rw [hcash]
  · intro a' ha'
    show b1.holdings.lots a' = _
    exact hoth a' ha'
  · intro j
    have := hsum (M.sleeve j)
    simp only [hinj.eq_iff] at this
    rw [shelteredUnits_eq, shelteredUnits_eq]
    show ((b1.holdings.lots a).map _).sum + _ = _
    rw [hl]
    simpa using this

omit [DecidableEq J] in
/-- A purchase pays out of the account's cash and puts a block of exactly the shares and the
security into its next slot. -/
theorem acquire_effect {b b' : Books J P (Fin N) Sec W} {k} {a : Fin N} {sec : Sec} {date : Date}
    {sh paid : ℕ} {cost : J → ℕ}
    (h : b.acquire a sec date sh paid cost = some (b', k)) :
    ∃ blk : Block P Sec, blk.security = sec ∧ blk.shares = sh ∧ 0 < sh ∧ paid ≤ b.holdings.cash a ∧
      b'.holdings.lots = Function.update b.holdings.lots a (b.holdings.lots a ++ [some blk]) ∧
      b'.holdings.cash = Function.update b.holdings.cash a (b.holdings.cash a - paid) := by
  simp only [Books.acquire] at h
  split at h
  · rename_i pos
    split at h
    · cases h
    · rename_i after bought
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨-, paidFor, withdrawn, rfl⟩ := Holdings.acquire_accepted _ _ _ _ _ _ _ bought
      obtain ⟨hle, rfl⟩ := Holdings.withdraw_accepted _ _ _ _ withdrawn
      refine ⟨b.holdings.block a sec date sh pos, rfl, ?_, pos, hle, rfl, rfl⟩
      simp [Holdings.block, Block.shares, Ownership.total_apportion]
  · cases h

/-- A sheltered purchase of `u` units of sleeve `i` for `cents`. -/
theorem shelter_buy (M : Spec J P Sec W N L) (hinj : Function.Injective M.sleeve)
    (b : Books J P (Fin N) Sec W) (a : Fin N) (i : Fin 2) (u cents : ℕ) (hu : 0 < u)
    (hc : cents ≤ b.holdings.cash a) (date : Date) :
    ∃ (b' : Books J P (Fin N) Sec W) (k : _),
      b.run [Books.Op.acquire a (M.sleeve i) date u cents (fun _ => cents)] = some (b', k) ∧
      b'.holdings.cash = Function.update b.holdings.cash a (b.holdings.cash a - cents) ∧
      (∀ a', a' ≠ a → b'.holdings.lots a' = b.holdings.lots a') ∧
      ∀ j : Fin 2, shelteredUnits b' a (M.sleeve j) =
        shelteredUnits b a (M.sleeve j) + (if j = i then u else 0) := by
  have hsome : (b.acquire a (M.sleeve i) date u cents (fun _ => cents)).isSome := by
    rw [Books.acquire_isSome]; exact ⟨hu, hc⟩
  obtain ⟨⟨b', k⟩, hb⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨blk, hsec, hsh, -, -, hlots, hcash⟩ := acquire_effect hb
  refine ⟨b', k + 0, ?_, hcash, ?_, ?_⟩
  · simp [Books.run, Books.step, hb, add_zero']
  · intro a' ha'
    rw [hlots]; simp [Function.update_of_ne ha']
  · intro j
    rw [shelteredUnits_eq, shelteredUnits_eq, hlots]
    simp only [Function.update_self, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, blkU, hsec, hsh, hinj.eq_iff, add_zero]
    by_cases h : j = i
    · simp [h]
    · have h' : ¬ i = j := fun e => h e.symm
      simp [h, h']

/-- A withdrawal of what the account holds changes its cash and nothing else. -/
theorem withdraw_step (b : Books J P (Fin N) Sec W) (a : Fin N) (n : ℕ) (h : n ≤ b.holdings.cash a) :
    b.step (Books.Op.withdraw a n) =
      some (withCash b (Function.update b.holdings.cash a (b.holdings.cash a - n)), 0) := by
  have hsome : (b.withdraw a n).isSome := by rw [Books.withdraw_isSome]; exact h
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hd, hp, hr⟩ := Books.withdraw_accepted b b' a n hb'
  obtain ⟨-, hh⟩ := Holdings.withdraw_accepted _ _ _ _ hd
  have : b' = withCash b (Function.update b.holdings.cash a (b.holdings.cash a - n)) :=
    books_ext (by rw [hh]; rfl) hp hr
  simp [Books.step, hb', this]

/-! ## 3. Selling a sleeve -/

/-- What `sell_sleeve` credits the account: the cents of the sale it paid; nothing for a fault. -/
def paidOf : core.result.Result U64 books.postings.Fault → ℕ
  | .Ok v => v.val
  | .Err _ => 0

theorem unitsOf_set (A : List books.postings.Account) (a : ℕ) (x : books.postings.Account)
    (ha : a < A.length) (j t : ℕ) :
    unitsOf (A.set a x) j t = if j = a then unitsAt x t else unitsOf A j t := by
  unfold unitsOf
  by_cases h : j = a
  · subst h; simp [ha]
  · simp [h, Ne.symm h]

theorem cashOf_set (A : List books.postings.Account) (a : ℕ) (x : books.postings.Account)
    (ha : a < A.length) (j : ℕ) :
    cashOf (A.set a x) j = if j = a then x.cash.val else cashOf A j := by
  unfold cashOf
  by_cases h : j = a
  · subst h; simp [ha]
  · simp [h, Ne.symm h]

theorem soldV_le {u c q n : ℕ} (h : soldV u c q = some n) : n ≤ u := by
  unfold soldV at h
  cases hw : worthV u q with
  | none => simp [hw] at h
  | some v => simp only [hw, Option.bind_some] at h; exact unitsSoldV_le h

/-- `sell_sleeve`, for every outcome it returns. For books `b` that read the lots and whose sheltered blocks sum to the ledger's units, the call returns, and
entries replay on `b` to books `b'` that read the lots after, hold the cash the call left in the
account (cash up by what it paid, not yet in the ledger's accounts, which the caller credits), and
whose sheltered blocks sum to the units the accounts then hold. A fault (only `Range`, only a
sheltered sale) leaves the units it took, and no cash. -/
theorem sell_sleeve_posts {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}
    (hj : LotsJournal I U M) (hsb : ShelterBlind M) (hinj : Function.Injective M.sleeve)
    (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize) (lots : L)
    (a s : Usize) (c quote : U64) (hI : M.LInv lots) (htax : taxable.val = M.taxable.val)
    (hN : a.val < N) (ha : a.val < accounts.val.length) (hs : s.val < 2)
    (b : Books J P (Fin N) Sec W) (hrep : M.Rep lots b)
    (hsh : Sheltered M b (unitsOf accounts.val)) :
    books.postings.sell_sleeve I accounts taxable lots a s c quote ⦃ p =>
      ∃ (e : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k : _),
        b.run e = some (b', k) ∧ M.LInv p.2.2 ∧ M.Rep p.2.2 b' ∧
        b'.holdings.cash = Function.update b.holdings.cash ⟨a.val, hN⟩
          (b.holdings.cash ⟨a.val, hN⟩ + paidOf p.1) ∧
        Sheltered M b' (unitsOf p.2.1.val) ∧ p.2.1.val.length = accounts.val.length ∧
        (∀ j, cashOf p.2.1.val j = cashOf accounts.val j) ∧
        (∀ f, p.1 = .Err f → f = .Range) ⦄ := by
  by_cases hT : a.val = taxable.val
  · have hTf : (⟨a.val, hN⟩ : Fin N) = M.taxable := Fin.ext (by simp [hT, htax])
    unfold books.postings.sell_sleeve
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step with alloc.vec.Vec.index_usize_spec accounts a ha as ⟨a1, ha1⟩
    step with Array.index_usize_spec a1.units s (by simp; omega) as ⟨u, hu⟩
    have : a = taxable := UScalar.eq_of_val_eq hT
    subst this
    simp only [↓reduceIte]
    obtain ⟨w, hw, hwv⟩ := hj.worth lots hI s quote hs
    obtain ⟨paid, lots', hsell, hinv, hp, hu1, hu2⟩ := hj.sell lots hI s c quote (decide (c ≥ w)) hs
    rw [hw]
    simp only [bind_ok]
    rw [hsell]
    simp only [bind_ok]
    apply (WP.spec_ok _).mpr
    obtain ⟨pieces, b', k, -, -, hrun, hrep', hcashT, hoth⟩ :=
      hj.sell_entries lots hI s c quote (decide (c ≥ w)) hs paid lots' hsell b hrep
    refine ⟨_, b', k, hrun, hinv, hrep', ?_, ?_, rfl, fun _ => rfl, fun f hf => by cases hf⟩
    · funext j
      by_cases hjt : j = M.taxable
      · subst hjt
        rw [← hTf] at hcashT ⊢
        simpa [paidOf] using hcashT
      · rw [Function.update_of_ne (fun h => hjt (h.trans hTf))]
        exact (hoth j hjt).1
    · exact sheltered_congr hsh fun a' ha' => (hoth a' ha').2
  · have hne : a.val ≠ taxable.val := hT
    have hne' : (⟨a.val, hN⟩ : Fin N) ≠ M.taxable := fun h => hT (by
      have := congrArg Fin.val h; simpa [htax] using this)
    obtain ⟨acct, hacct⟩ : ∃ x, accounts.val[a.val]? = some x := ⟨_, List.getElem?_eq_getElem ha⟩
    apply WP.spec_mono (sell_sleeve_sheltered I accounts taxable lots a s c quote acct hacct hs hne)
    rintro ⟨r, acc1, lots1⟩ ⟨h1, after, h2, h3, h4, h5, h6, -, h8⟩
    simp only at h1 h2 h3 h4 h5 h6 h8
    subst h1
    set n := (soldV (unitsAt acct s.val) c.val quote.val).getD 0 with hn
    have hn_le : n ≤ unitsAt acct s.val := by
      cases hso : soldV (unitsAt acct s.val) c.val quote.val with
      | none => simp [hn, hso]
      | some m => simpa [hn, hso] using soldV_le hso
    have hafter : unitsAt after s.val = unitsAt acct s.val - n := by
      cases hso : soldV (unitsAt acct s.val) c.val quote.val with
      | none => simp [hn, hso, h6 hso]
      | some m => simp [hn, hso, h5 m hso]
    have hunit : unitsOf accounts.val a.val s.val = unitsAt acct s.val := by
      simp [unitsOf, hacct]
    obtain ⟨e, b', k, hrun, hops, hc', hlots, hu⟩ := shelter_sell M hinj b ⟨a.val, hN⟩ hne'
      (units := unitsOf accounts.val) hsh ⟨s.val, hs⟩ n (by simpa [hunit] using hn_le) (paidOf r)
    refine ⟨e, b', k, hrun, hI, hsb _ b b' e k hrep hops hrun, hc', ?_, ?_, ?_, h8⟩
    · intro a'' ha'' i
      rw [h2]
      by_cases haa : a'' = ⟨a.val, hN⟩
      · subst haa
        rw [unitsOf_set _ _ _ ha]
        simp only [ite_true]
        have h := hu i
        rw [hsh _ hne' i] at h
        by_cases hi : i = ⟨s.val, hs⟩
        · subst hi
          simp only [ite_true] at h
          rw [hafter]
          simp only [unitsOf, hacct, Option.map_some, Option.getD_some] at h
          omega
        · simp only [hi, ite_false, add_zero] at h
          rw [h4 i.val i.isLt (fun e => hi (Fin.ext e))]
          simpa [unitsOf, hacct] using h
      · have hne3 : ¬ a''.val = a.val := fun e => haa (Fin.ext e)
        rw [unitsOf_set _ _ _ ha]
        simp only [hne3, ite_false]
        rw [← hsh a'' ha'' i, shelteredUnits_congr (hlots a'' haa)]
    · rw [h2]; simp
    · intro j
      rw [h2, cashOf_set _ _ _ ha]
      by_cases hja : j = a.val
      · subst hja; simp [h3, cashOf, hacct]
      · simp [hja]

/-! ## 4. Buying a sleeve -/

theorem unitsOf_set_cash (A : List books.postings.Account) (a : ℕ) (x : books.postings.Account)
    (hx : A[a]? = some x) (c : U64) : unitsOf (A.set a { x with cash := c }) = unitsOf A := by
  have ha : a < A.length := by
    by_contra h; simp [List.getElem?_eq_none (by omega : A.length ≤ a)] at hx
  funext j t
  rw [unitsOf_set _ _ _ ha]
  by_cases h : j = a
  · subst h; simp [unitsOf, hx, unitsAt]
  · simp [h]

/-- The books agree with the ledger's accounts and the real lots: the lots are in the invariant, the
books read them, hold the accounts' cash, and the sheltered blocks sum to the accounts' units. -/
def Ties (M : Spec J P Sec W N L) (b : Books J P (Fin N) Sec W)
    (accounts : alloc.vec.Vec books.postings.Account) (lots : L) : Prop :=
  M.LInv lots ∧ M.Rep lots b ∧ b.holdings.cash = (fun j => cashOf accounts.val j.val) ∧
    Sheltered M b (unitsOf accounts.val)

/-- What a step of the ledger leaves, from accounts `accounts` to `accounts'` and the real lots
`lots'`: entries that replay on `b` to books that agree with the accounts and lots after. -/
def Posted (M : Spec J P Sec W N L) (b : Books J P (Fin N) Sec W)
    (accounts accounts' : alloc.vec.Vec books.postings.Account) (lots' : L) : Prop :=
  ∃ (e : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k : _),
    b.run e = some (b', k) ∧ Ties M b' accounts' lots' ∧ accounts'.val.length = accounts.val.length

/-- What `buy_sleeve` leaves. -/
abbrev BuyPosted (M : Spec J P Sec W N L) (b : Books J P (Fin N) Sec W)
    (accounts : alloc.vec.Vec books.postings.Account)
    (p : core.result.Result Unit books.postings.Fault × alloc.vec.Vec books.postings.Account × L) : Prop :=
  Posted M b accounts p.2.1 p.2.2

theorem posted_refl {M : Spec J P Sec W N L} {b : Books J P (Fin N) Sec W}
    {accounts : alloc.vec.Vec books.postings.Account} {lots : L} (h : Ties M b accounts lots) :
    Posted M b accounts accounts lots :=
  ⟨[], b, 0, by simp [Books.run], h, rfl⟩

theorem buy_noop {M : Spec J P Sec W N L} {b : Books J P (Fin N) Sec W}
    {accounts : alloc.vec.Vec books.postings.Account} {lots : L} (hI : M.LInv lots)
    (hrep : M.Rep lots b) (hcash : b.holdings.cash = fun j => cashOf accounts.val j.val)
    (hsh : Sheltered M b (unitsOf accounts.val)) (r) :
    BuyPosted M b accounts (r, accounts, lots) :=
  posted_refl ⟨hI, hrep, hcash, hsh⟩

/-- `buy_sleeve`, for every outcome it returns: it returns, and entries replay on `b` to books
that read the lots after, hold the ledger's cash after and whose sheltered blocks sum to the
units the accounts then hold. A refusal posts nothing. A purchase posts one `acquire` of exactly
the units added for exactly the cents, with a sheltered one dated `date` (a convention, see the
header of `Month.lean`; the taxable lots date theirs). -/
theorem buy_sleeve_posts {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}
    (hj : LotsJournal I U M) (hsb : ShelterBlind M) (hinj : Function.Injective M.sleeve)
    (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize) (lots : L)
    (a s : Usize) (cents quote : U64) (date : Date) (hI : M.LInv lots) (htax : taxable.val = M.taxable.val)
    (hN : a.val < N) (ha : a.val < accounts.val.length) (hs : s.val < 2)
    (b : Books J P (Fin N) Sec W) (hrep : M.Rep lots b)
    (hcash : b.holdings.cash = fun j => cashOf accounts.val j.val)
    (hsh : Sheltered M b (unitsOf accounts.val)) :
    books.postings.buy_sleeve I accounts taxable lots a s cents quote ⦃ p =>
      BuyPosted M b accounts p ⦄ := by
  unfold books.postings.buy_sleeve
  split
  · apply (WP.spec_ok _).mpr
    exact buy_noop hI hrep hcash hsh _
  · rename_i hz
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step with alloc.vec.Vec.index_usize_spec accounts a ha as ⟨a1, ha1⟩
    have hx : accounts.val[a.val]? = some a1 := by rw [ha1]; simp [List.getElem?_eq_getElem ha]
    have hcm : a1.cash.val = cashOf accounts.val a.val := by simp [cashOf, hx]
    split
    · apply (WP.spec_ok _).mpr
      exact buy_noop hI hrep hcash hsh _
    · rename_i hle
      have hle' : cents.val ≤ a1.cash.val := by
        by_contra h; exact hle ((UScalar.lt_equiv _ _).2 (by omega))
      split
      · rename_i hT
        have hT' : a.val = taxable.val := by simp [hT]
        have hTf : (⟨a.val, hN⟩ : Fin N) = M.taxable := Fin.ext (by simp [hT', htax])
        obtain ⟨r, lots', hb, hinv, hOk, hErr⟩ := hj.buy lots hI s cents quote hs
        obtain ⟨hE, hO0, hO1⟩ := hj.buy_entries lots hI s cents quote hs r lots' hb b hrep
        rw [hb]
        simp only [bind_ok]
        cases r with
        | Err why =>
          apply (WP.spec_ok _).mpr
          exact buy_noop hinv (hE why rfl) hcash hsh _
        | Ok u0 =>
          rcases hOk rfl with ⟨hc0, -⟩ | ⟨u, hu, hu0, hup, hoth⟩
          · exact absurd hc0 (fun h => hz (UScalar.eq_of_val_eq (by simpa using h)))
          · have hcpos : 0 < cents.val := by
              by_contra h
              exact hz (UScalar.eq_of_val_eq (by simpa using (by omega : cents.val = 0)))
            obtain ⟨date, cost, b', k, hrun, hrep', hcT, hoth'⟩ := hO1 rfl hcpos
            apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec accounts a ha)
            rintro ⟨a2, back⟩ ⟨ha2, hback⟩
            have ha2' : a2 = a1 := by rw [ha2]; simpa [List.getElem?_eq_getElem ha] using hx
            subst ha2'
            have hcle : cents.val ≤ a2.cash.val := hle'
            step as ⟨i, hi⟩
            have hset : (back { a2 with cash := i }).val =
                accounts.val.set a.val { a2 with cash := i } := by
              rw [hback]; simp [alloc.vec.Vec.set_val_eq]
            refine ⟨[Books.Op.acquire M.taxable (M.sleeve ⟨s.val, hs⟩) date (U lots' s.val - U lots s.val)
              cents.val cost], b', k, hrun, ⟨hinv, hrep', ?_, ?_⟩, ?_⟩
            · funext j
              simp only [hset, cashOf_set _ _ _ ha]
              by_cases hjt : j = M.taxable
              · subst hjt
                rw [← hTf] at hcT ⊢
                simp only [hcash] at hcT
                simp [hi, hcm]
                omega
              · have : j.val ≠ a.val := fun e => hjt (Fin.ext e |>.trans hTf)
                simp only [this, ite_false]
                rw [(hoth' j hjt).1, hcash]
            · simp only [hset, unitsOf_set_cash _ _ _ hx]
              exact sheltered_congr hsh fun a' ha' => (hoth' a' ha').2
            · simp [hset]
      · rename_i hT
        have hT' : a.val ≠ taxable.val := fun h => hT (UScalar.eq_of_val_eq h)
        have hne' : (⟨a.val, hN⟩ : Fin N) ≠ M.taxable := fun h => hT' (by
          have := congrArg Fin.val h; simpa [htax] using this)
        apply WP.spec_bind (units_for_spec cents quote)
        intro o ho
        cases o with
        | none =>
          apply (WP.spec_ok _).mpr
          exact buy_noop hI hrep hcash hsh _
        | some u =>
          dsimp only
          split
          · apply (WP.spec_ok _).mpr
            exact buy_noop hI hrep hcash hsh _
          · rename_i hu0
            have hu0' : 0 < u.val := by
              rcases Nat.eq_zero_or_pos u.val with h | h
              · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hu0
              · exact h
            step with Array.index_usize_spec a1.units s (by simp; omega) as ⟨i, hi⟩
            have hi' : i.val = unitsAt a1 s.val := by
              rw [hi]
              simp [unitsAt, List.getElem!_eq_getElem?_getD,
                List.getElem?_eq_getElem (show s.val < a1.units.val.length by simp; omega)]
            simp only [lift, bind_ok]
            have h := U64.checked_add_bv_spec i u
            cases eq : i.checked_add u with
            | none =>
              apply (WP.spec_ok _).mpr
              exact buy_noop hI hrep hcash hsh _
            | some u1 =>
              rw [eq] at h
              have h2 := h.2.1
              apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec accounts a ha)
              rintro ⟨a2, back⟩ ⟨ha2, hback⟩
              have ha2' : a2 = a1 := by rw [ha2]; simpa [List.getElem?_eq_getElem ha] using hx
              subst ha2'
              step as ⟨a3, ha3⟩
              have hlen1 : (back { a2 with units := a3 }).val =
                  accounts.val.set a.val { a2 with units := a3 } := by
                rw [hback]; simp [alloc.vec.Vec.set_val_eq]
              have hl1 : a.val < (back { a2 with units := a3 }).val.length := by
                rw [hlen1]; simpa using ha
              apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec (back { a2 with units := a3 }) a hl1)
              rintro ⟨a4, back1⟩ ⟨ha4, hback1⟩
              have ha4' : a4 = { a2 with units := a3 } := by simp [ha4, hlen1]
              subst ha4'
              step as ⟨i1, hi1⟩
              have hfin : (back1 { cash := i1, units := a3 }).val =
                  accounts.val.set a.val { cash := i1, units := a3 } := by
                rw [hback1]; simp [alloc.vec.Vec.set_val_eq, hlen1, List.set_set]
              obtain ⟨b', k, hrun, hc', hlots, hu⟩ := shelter_buy M hinj b ⟨a.val, hN⟩ ⟨s.val, hs⟩ u.val
                cents.val hu0' (by rw [hcash]; simpa [hcm] using hle') date
              refine ⟨_, b', k, hrun, ⟨hI, hsb _ b b' _ k hrep (by simp [SheltersOnly, hne']) hrun, ?_, ?_⟩, ?_⟩
              · funext j
                simp only [hfin, cashOf_set _ _ _ ha]
                rw [hc']
                by_cases hja : j = ⟨a.val, hN⟩
                · subst hja; simp [hcash, hi1, hcm]
                · have : j.val ≠ a.val := fun e => hja (Fin.ext e)
                  simp [this, hja, hcash]
              · intro a'' ha'' i'
                simp only [hfin]
                by_cases haa : a'' = ⟨a.val, hN⟩
                · subst haa
                  rw [unitsOf_set _ _ _ ha]
                  simp only [ite_true]
                  have h3 := hu i'
                  rw [hsh _ hne' i'] at h3
                  have hset' := unitsAt_set a2 s u1 hs i'.val
                  rw [← ha3] at hset'
                  show _ = unitsAt { a2 with units := a3 } i'.val
                  rw [hset']
                  by_cases hi2 : i' = ⟨s.val, hs⟩
                  · subst hi2
                    simp only [ite_true] at h3 ⊢
                    simp only [unitsOf, hx, Option.map_some, Option.getD_some] at h3
                    omega
                  · have : i'.val ≠ s.val := fun e => hi2 (Fin.ext e)
                    simp only [hi2, ite_false, add_zero] at h3
                    simp only [this, ite_false]
                    simpa [unitsOf, hx] using h3
                · have hne3 : ¬ a''.val = a.val := fun e => haa (Fin.ext e)
                  rw [unitsOf_set _ _ _ ha]
                  simp only [hne3, ite_false]
                  rw [← hsh a'' ha'' i', shelteredUnits_congr (hlots a'' haa)]
              · simp [hfin]

/-! ## 5. Trading an account -/

/-- A sale that paid `d` cents and was not credited to the ledger's cash (a fault) is posted with
a withdrawal of the cents. -/
theorem refund_posted {M : Spec J P Sec W N L} {b b1 : Books J P (Fin N) Sec W} {e k}
    {accounts accounts1 : alloc.vec.Vec books.postings.Account} {lots1 : L} {a : Fin N} {d : ℕ}
    (hrun : b.run e = some (b1, k)) (hI : M.LInv lots1) (hrep : M.Rep lots1 b1)
    (hb : b.holdings.cash = fun j => cashOf accounts.val j.val)
    (hc1 : b1.holdings.cash = Function.update b.holdings.cash a (b.holdings.cash a + d))
    (hsh1 : Sheltered M b1 (unitsOf accounts1.val)) (hlen : accounts1.val.length = accounts.val.length)
    (hcashOf : ∀ j, cashOf accounts1.val j = cashOf accounts.val j) :
    Posted M b accounts accounts1 lots1 := by
  have hle : d ≤ b1.holdings.cash a := by rw [hc1]; simp
  refine ⟨e ++ [Books.Op.withdraw a d], _, k + 0, run_snoc hrun (withdraw_step b1 a d hle), ⟨hI, ?_, ?_, ?_⟩, hlen⟩
  · rw [M.rep_cash]; exact hrep
  · funext j
    simp only [withCash_cash]
    by_cases hj : j = a
    · subst hj; simp [hc1, hb, hcashOf]
    · simp [hc1, hj, hb, hcashOf]
  · exact fun a' ha' i => hsh1 a' ha' i

/-- A sale that paid `d` cents, credited to the account's cash in the ledger. -/
theorem credit_posted {M : Spec J P Sec W N L} {b b1 : Books J P (Fin N) Sec W} {e k}
    {accounts accounts1 acc2 : alloc.vec.Vec books.postings.Account} {lots1 : L} {a : Usize}
    {hN : a.val < N} {d : ℕ} {a2 : books.postings.Account} {v1 : U64}
    (hrun : b.run e = some (b1, k)) (hI : M.LInv lots1) (hrep : M.Rep lots1 b1)
    (hb : b.holdings.cash = fun j => cashOf accounts.val j.val)
    (hc1 : b1.holdings.cash = Function.update b.holdings.cash ⟨a.val, hN⟩
      (b.holdings.cash ⟨a.val, hN⟩ + d))
    (hsh1 : Sheltered M b1 (unitsOf accounts1.val)) (hlen : accounts1.val.length = accounts.val.length)
    (hcashOf : ∀ j, cashOf accounts1.val j = cashOf accounts.val j)
    (ha1 : a.val < accounts1.val.length) (hx : accounts1.val[a.val]? = some a2)
    (hv1 : v1.val = a2.cash.val + d)
    (hset : acc2.val = accounts1.val.set a.val { a2 with cash := v1 }) :
    Posted M b accounts acc2 lots1 := by
  refine ⟨e, b1, k, hrun, ⟨hI, hrep, ?_, ?_⟩, by rw [hset]; simp [hlen]⟩
  · funext j
    rw [hset, cashOf_set _ _ _ ha1]
    by_cases hj : j.val = a.val
    · have : j = ⟨a.val, hN⟩ := Fin.ext hj
      subst this
      have hcx : cashOf accounts.val a.val = a2.cash.val := by rw [← hcashOf]; simp [cashOf, hx]
      simp [hc1, hb, hv1, hcx]
    · have : j ≠ ⟨a.val, hN⟩ := fun e => hj (by simp [e])
      simp [hc1, hj, this, hb, hcashOf]
  · rw [hset, unitsOf_set_cash _ _ _ hx]
    exact hsh1

section Trade

variable {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}

theorem loop0_body_posts (hj : LotsJournal I U M) (hsb : ShelterBlind M)
    (hinj : Function.Injective M.sleeve) (taxable : Usize) (htax : taxable.val = M.taxable.val)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize)
    (hap : a.val < plan.val.length) (hN : a.val < N)
    (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (traded : Array U64 2#usize)
    (s : Usize) (ha : a.val < accounts.val.length) (b : Books J P (Fin N) Sec W)
    (hb : Ties M b accounts lots) :
    books.postings.trade_account_loop0.body I taxable quote plan a accounts lots traded s ⦃ r =>
      match r with
      | .cont (acc1, lots1, _, s1) => s.val < 2 ∧ s1.val = s.val + 1 ∧ Posted M b accounts acc1 lots1
      | .done (acc1, lots1, _, _) => Posted M b accounts acc1 lots1 ⦄ := by
  unfold books.postings.trade_account_loop0.body
  split
  · rename_i hs
    have hs' : s.val < 2 := by simpa using hs
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step with alloc.vec.Vec.index_usize_spec plan a hap as ⟨a1, ha1⟩
    step with Array.index_usize_spec a1 s (by simp; omega) as ⟨i, hi⟩
    split
    · step with Array.index_usize_spec a1 s (by simp; omega) as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨cents, hcents⟩
      step with Array.index_usize_spec quote s (by simp; omega) as ⟨i4, hi4⟩
      apply WP.spec_bind (sell_sleeve_posts hj hsb hinj accounts taxable lots a s cents i4 hb.1 htax
        hN ha hs' b hb.2.1 hb.2.2.2)
      rintro ⟨r, acc1, lots1⟩ ⟨e, b1, k, hrun, hinv, hrep1, hc1, hsh1, hlen1, hcashOf, -⟩
      simp only at hinv hrep1 hc1 hsh1 hlen1 hcashOf
      have ha1' : a.val < acc1.val.length := by rw [hlen1]; exact ha
      cases r with
      | Err f =>
        apply (WP.spec_ok _).mpr
        exact refund_posted (a := ⟨a.val, hN⟩) (d := 0) hrun hinv hrep1 hb.2.2.1 (by simpa [paidOf] using hc1) hsh1 hlen1
          hcashOf
      | Ok v =>
        simp only [paidOf] at hc1
        apply WP.spec_bind (alloc.vec.Vec.index_usize_spec acc1 a ha1')
        intro a2 ha2
        have hx : acc1.val[a.val]? = some a2 := by rw [ha2]; simp [List.getElem?_eq_getElem ha1']
        apply WP.spec_bind (sum_spec a2.cash v)
        rintro r1 ⟨hr1, hr1f⟩
        cases r1 with
        | Err f =>
          dsimp only
          apply (WP.spec_ok _).mpr
          exact refund_posted (a := ⟨a.val, hN⟩) (d := v.val) hrun hinv hrep1 hb.2.2.1 hc1 hsh1 hlen1 hcashOf
        | Ok v1 =>
          simp only [Ledger.cents, sumV] at hr1
          have hv1 : v1.val = a2.cash.val + v.val := by
            split_ifs at hr1
            · exact (Option.some.inj hr1)
          dsimp only
          apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec acc1 a ha1')
          rintro ⟨a3, back⟩ ⟨ha3, hback⟩
          have ha3' : a3 = a2 := by rw [ha3]; exact Option.some.inj (by rw [← hx]; simp [List.getElem?_eq_getElem ha1'])
          subst ha3'
          have hset : (back { cash := v1, units := a3.units }).val =
              acc1.val.set a.val { a3 with cash := v1 } := by
            rw [hback]; simp [alloc.vec.Vec.set_val_eq]
          have hpost : Posted M b accounts (back { cash := v1, units := a3.units }) lots1 :=
            credit_posted hrun hinv hrep1 hb.2.2.1 hc1 hsh1 hlen1 hcashOf ha1' hx hv1 hset
          split
          · have hl5 : s.val < traded.val.length := by simp; omega
            apply WP.spec_bind (Array.index_usize_spec traded s hl5)
            intro i5 hi5
            apply WP.spec_bind (sum_spec i5 v)
            rintro r2 ⟨hr2, hr2f⟩
            cases r2 with
            | Err f =>
              apply (WP.spec_ok _).mpr
              exact hpost
            | Ok v2 =>
              step with Array.update_spec traded s v2 hl5 as ⟨a4, ha4⟩
              step as ⟨s1, hs1⟩
              exact ⟨hs', by simp [hs1], hpost⟩
          · step as ⟨s1, hs1⟩
            exact ⟨hs', by simp [hs1], hpost⟩
    · step as ⟨s1, hs1⟩
      exact ⟨hs', by simp [hs1], posted_refl hb⟩
  · apply (WP.spec_ok _).mpr
    exact posted_refl hb

theorem loop0_posts (hj : LotsJournal I U M) (hsb : ShelterBlind M)
    (hinj : Function.Injective M.sleeve) (taxable : Usize) (htax : taxable.val = M.taxable.val)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize)
    (hap : a.val < plan.val.length) (hN : a.val < N) (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (traded : Array U64 2#usize)
      (s : Usize) (b : Books J P (Fin N) Sec W), 2 - s.val = n → a.val < accounts.val.length →
      Ties M b accounts lots →
      books.postings.trade_account_loop0 I accounts taxable lots quote plan a traded s ⦃ res =>
        Posted M b accounts res.1 res.2.1 ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts lots traded s b hn ha hb
    unfold books.postings.trade_account_loop0
    rw [loop]
    apply WP.spec_bind (loop0_body_posts hj hsb hinj taxable htax quote plan a hap hN accounts lots traded
      s ha b hb)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨acc1, lots1, tr1, s1⟩ := x
      obtain ⟨hs, hs1, e1, b1, k1, hr1, hT1, hl1⟩ := hr
      have ha1 : a.val < acc1.val.length := by rw [hl1]; exact ha
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      apply WP.spec_mono (ih n' (by omega) acc1 lots1 tr1 s1 b1 (by omega) ha1 hT1)
      rintro res ⟨e2, b2, k2, hr2, hT2, hl2⟩
      exact ⟨e1 ++ e2, b2, k1 + k2, run_comp hr1 hr2, hT2, by rw [hl2, hl1]⟩
    | done y =>
      obtain ⟨acc1, lots1, tr1, f⟩ := y
      apply (WP.spec_ok _).mpr
      exact hr

theorem loop1_body_posts (hj : LotsJournal I U M) (hsb : ShelterBlind M)
    (hinj : Function.Injective M.sleeve) (taxable : Usize) (htax : taxable.val = M.taxable.val)
    (date : Date) (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize)
    (hap : a.val < plan.val.length) (hN : a.val < N)
    (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (traded : Array U64 2#usize)
    (s : Usize) (ha : a.val < accounts.val.length) (b : Books J P (Fin N) Sec W)
    (hb : Ties M b accounts lots) :
    books.postings.trade_account_loop1.body I taxable quote plan a accounts lots traded s ⦃ r =>
      match r with
      | .cont (acc1, lots1, _, s1) => s.val < 2 ∧ s1.val = s.val + 1 ∧ Posted M b accounts acc1 lots1
      | .done (acc1, lots1, _, _) => Posted M b accounts acc1 lots1 ⦄ := by
  unfold books.postings.trade_account_loop1.body
  split
  · rename_i hs
    have hs' : s.val < 2 := by simpa using hs
    simp only [alloc.vec.Vec.index_slice_index]
    step with alloc.vec.Vec.index_usize_spec plan a hap as ⟨a1, ha1⟩
    step with Array.index_usize_spec a1 s (by simp; omega) as ⟨i, hi⟩
    split
    · step with Array.index_usize_spec a1 s (by simp; omega) as ⟨i1, hi1⟩
      step as ⟨planned, hplanned⟩
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec accounts a ha)
      intro a2 ha2
      obtain ⟨cents, hcents⟩ : ∃ cents : U64,
          (if planned < a2.cash then Result.ok planned else Result.ok a2.cash : Result U64) = Result.ok cents := by
        split <;> exact ⟨_, rfl⟩
      rw [hcents]
      step with Array.index_usize_spec quote s (by simp; omega) as ⟨i2, hi2⟩
      apply WP.spec_bind (buy_sleeve_posts hj hsb hinj accounts taxable lots a s cents i2 date hb.1 htax
        hN ha hs' b hb.2.1 hb.2.2.1 hb.2.2.2)
      rintro ⟨r, acc1, lots1⟩ hpost
      change Posted M b accounts acc1 lots1 at hpost
      cases r with
      | Err f =>
        apply (WP.spec_ok _).mpr
        exact hpost
      | Ok u0 =>
        split
        · have hl5 : s.val < traded.val.length := by simp; omega
          apply WP.spec_bind (Array.index_usize_spec traded s hl5)
          intro i3 hi3
          apply WP.spec_bind (sum_spec i3 cents)
          rintro r1 ⟨hr1, hr1f⟩
          cases r1 with
          | Err f =>
            apply (WP.spec_ok _).mpr
            exact hpost
          | Ok v =>
            step with Array.update_spec traded s v hl5 as ⟨a3, ha3⟩
            step as ⟨s1, hs1⟩
            exact ⟨hs', by simp [hs1], hpost⟩
        · step as ⟨s1, hs1⟩
          exact ⟨hs', by simp [hs1], hpost⟩
    · step as ⟨s1, hs1⟩
      exact ⟨hs', by simp [hs1], posted_refl hb⟩
  · apply (WP.spec_ok _).mpr
    exact posted_refl hb

theorem loop1_posts (hj : LotsJournal I U M) (hsb : ShelterBlind M)
    (hinj : Function.Injective M.sleeve) (taxable : Usize) (htax : taxable.val = M.taxable.val)
    (date : Date) (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize)
    (hap : a.val < plan.val.length) (hN : a.val < N) (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (traded : Array U64 2#usize)
      (s : Usize) (b : Books J P (Fin N) Sec W), 2 - s.val = n → a.val < accounts.val.length →
      Ties M b accounts lots →
      books.postings.trade_account_loop1 I accounts taxable lots quote plan a traded s ⦃ res =>
        Posted M b accounts res.1 res.2.1 ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts lots traded s b hn ha hb
    unfold books.postings.trade_account_loop1
    rw [loop]
    apply WP.spec_bind (loop1_body_posts hj hsb hinj taxable htax date quote plan a hap hN accounts lots
      traded s ha b hb)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨acc1, lots1, tr1, s1⟩ := x
      obtain ⟨hs, hs1, e1, b1, k1, hr1, hT1, hl1⟩ := hr
      have ha1 : a.val < acc1.val.length := by rw [hl1]; exact ha
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      apply WP.spec_mono (ih n' (by omega) acc1 lots1 tr1 s1 b1 (by omega) ha1 hT1)
      rintro res ⟨e2, b2, k2, hr2, hT2, hl2⟩
      exact ⟨e1 ++ e2, b2, k1 + k2, run_comp hr1 hr2, hT2, by rw [hl2, hl1]⟩
    | done y =>
      obtain ⟨acc1, lots1, tr1, f⟩ := y
      apply (WP.spec_ok _).mpr
      exact hr

theorem trade_account_posts (hj : LotsJournal I U M) (hsb : ShelterBlind M)
    (hinj : Function.Injective M.sleeve) (taxable : Usize) (htax : taxable.val = M.taxable.val)
    (date : Date) (accounts : alloc.vec.Vec books.postings.Account) (lots : L)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize)
    (traded : Array U64 2#usize) (hap : a.val < plan.val.length) (hN : a.val < N)
    (ha : a.val < accounts.val.length) (b : Books J P (Fin N) Sec W) (hb : Ties M b accounts lots) :
    books.postings.trade_account I accounts taxable lots quote plan a traded ⦃ p =>
      Posted M b accounts p.2.1 p.2.2.1 ⦄ := by
  unfold books.postings.trade_account
  apply WP.spec_bind (loop0_posts hj hsb hinj taxable htax quote plan a hap hN (2 - 0#usize.val)
    accounts lots traded 0#usize b rfl ha hb)
  rintro ⟨acc1, lots1, tr1, fault⟩ hP
  change Posted M b accounts acc1 lots1 at hP
  cases fault with
  | none =>
    obtain ⟨e1, b1, k1, hr1, hT1, hl1⟩ := hP
    have ha1 : a.val < acc1.val.length := by rw [hl1]; exact ha
    apply WP.spec_bind (loop1_posts hj hsb hinj taxable htax date quote plan a hap hN (2 - 0#usize.val)
      acc1 lots1 tr1 0#usize b1 rfl ha1 hT1)
    rintro ⟨acc2, lots2, tr2, fault1⟩ ⟨e2, b2, k2, hr2, hT2, hl2⟩
    have hP2 : Posted M b accounts acc2 lots2 :=
      ⟨e1 ++ e2, b2, k1 + k2, run_comp hr1 hr2, hT2, by rw [hl2, hl1]⟩
    cases fault1 with
    | none => apply (WP.spec_ok _).mpr; exact hP2
    | some f => apply (WP.spec_ok _).mpr; exact hP2
  | some f => apply (WP.spec_ok _).mpr; exact hP

theorem trade_loop_body_posts (hj : LotsJournal I U M) (hsb : ShelterBlind M)
    (hinj : Function.Injective M.sleeve) (taxable : Usize) (htax : taxable.val = M.taxable.val)
    (date : Date) (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize))
    (hle : plan.val.length ≤ N) (accounts : alloc.vec.Vec books.postings.Account) (lots : L)
    (traded : Array U64 2#usize) (a : Usize) (hlen : plan.val.length ≤ accounts.val.length)
    (b : Books J P (Fin N) Sec W) (hb : Ties M b accounts lots) :
    books.postings.trade_loop.body I taxable quote plan accounts lots traded a ⦃ r =>
      match r with
      | .cont (acc1, lots1, _, a1) => a.val < plan.val.length ∧ a1.val = a.val + 1 ∧
          Posted M b accounts acc1 lots1
      | .done (acc1, lots1, _, _) => Posted M b accounts acc1 lots1 ⦄ := by
  unfold books.postings.trade_loop.body
  simp only [alloc.vec.Vec.len]
  split
  · rename_i hlt
    have hap : a.val < plan.val.length := by simpa [alloc.vec.Vec.len] using hlt
    apply WP.spec_bind (trade_account_posts hj hsb hinj taxable htax date accounts lots quote plan a traded
      hap (by omega) (by omega) b hb)
    rintro ⟨r, acc1, lots1, tr1⟩ hP
    change Posted M b accounts acc1 lots1 at hP
    cases r with
    | Ok u =>
      step as ⟨a1, ha1⟩
      exact ⟨hap, by simp [ha1], hP⟩
    | Err f =>
      apply (WP.spec_ok _).mpr
      exact hP
  · apply (WP.spec_ok _).mpr
    exact posted_refl hb

theorem trade_loop_posts (hj : LotsJournal I U M) (hsb : ShelterBlind M)
    (hinj : Function.Injective M.sleeve) (taxable : Usize) (htax : taxable.val = M.taxable.val)
    (date : Date) (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize))
    (hle : plan.val.length ≤ N) (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (traded : Array U64 2#usize)
      (a : Usize) (b : Books J P (Fin N) Sec W), plan.val.length - a.val = n →
      plan.val.length ≤ accounts.val.length → Ties M b accounts lots →
      books.postings.trade_loop I accounts taxable lots quote plan traded a ⦃ res =>
        Posted M b accounts res.1 res.2.1 ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts lots traded a b hn hlen hb
    unfold books.postings.trade_loop
    rw [loop]
    apply WP.spec_bind (trade_loop_body_posts hj hsb hinj taxable htax date quote plan hle accounts lots
      traded a hlen b hb)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨acc1, lots1, tr1, a1⟩ := x
      obtain ⟨hlt, ha1, e1, b1, k1, hr1, hT1, hl1⟩ := hr
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      apply WP.spec_mono (ih n' (by omega) acc1 lots1 tr1 a1 b1 (by omega) (by rw [hl1]; exact hlen) hT1)
      rintro res ⟨e2, b2, k2, hr2, hT2, hl2⟩
      exact ⟨e1 ++ e2, b2, k1 + k2, run_comp hr1 hr2, hT2, by rw [hl2, hl1]⟩
    | done y =>
      obtain ⟨acc1, lots1, tr1, f⟩ := y
      apply (WP.spec_ok _).mpr
      exact hr

/-- `trade`, for every outcome it returns: entries replay on `b` to books that agree with the
accounts and lots it leaves. The first fault stops the trades and what was done stands. -/
theorem trade_posts (hj : LotsJournal I U M) (hsb : ShelterBlind M)
    (hinj : Function.Injective M.sleeve) (taxable : Usize) (htax : taxable.val = M.taxable.val)
    (date : Date) (accounts : alloc.vec.Vec books.postings.Account) (lots : L)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize))
    (hle : plan.val.length ≤ accounts.val.length) (hlN : accounts.val.length ≤ N)
    (b : Books J P (Fin N) Sec W) (hb : Ties M b accounts lots) :
    books.postings.trade I accounts taxable lots quote plan ⦃ p =>
      Posted M b accounts p.2.1 p.2.2 ⦄ := by
  unfold books.postings.trade
  apply WP.spec_bind (trade_loop_posts hj hsb hinj taxable htax date quote plan (by omega)
    (plan.val.length - (0#usize).val) accounts lots (Array.repeat 2#usize 0#u64) 0#usize b rfl hle hb)
  rintro ⟨acc1, lots1, tr1, fault⟩ hP
  change Posted M b accounts acc1 lots1 at hP
  cases fault with
  | none => apply (WP.spec_ok _).mpr; exact hP
  | some f => apply (WP.spec_ok _).mpr; exact hP

/-- A review, for every outcome it returns: it returns (`ledger_review_spec`) and entries replay on
`b` to books that agree with the accounts and the real lots it leaves. The plan only reads, and
the fee goes to the bill, outside the books, so only the trade posts. -/
theorem review_posts (hj : LotsJournal I U M) (hsb : ShelterBlind M)
    (hinj : Function.Injective M.sleeve) (taxable : Usize) (htax : taxable.val = M.taxable.val)
    (date : Date) (cash : books.ledger.Cash) (who : books.ledger.Who) (lots : L)
    (month : Usize) (quote : Array U64 2#usize) (floor : U64) (shift : I64)
    (buy sell : alloc.vec.Vec Usize) (fee_rate : U64)
    (hord : ∀ a ∈ ordNat (reviewOrder shift buy sell), a < cash.accounts.val.length)
    (hnd : (ordNat (reviewOrder shift buy sell)).Nodup) (hlN : cash.accounts.val.length ≤ N)
    (b : Books J P (Fin N) Sec W) (hb : Ties M b cash.accounts lots) :
    books.ledger.review I cash who lots taxable month quote floor shift buy sell fee_rate ⦃ p =>
      M.LInv p.2.2.2 ∧ p.2.2.1 = { who with tax_month := month } ∧
        Posted M b cash.accounts p.2.1.accounts p.2.2.2 ⦄ := by
  apply WP.spec_mono (ledger_review_spec I U hj.toLotsContract cash who lots hb.1 taxable month quote floor
    shift buy sell fee_rate hord hnd)
  rintro ⟨r, cash', who', lots'⟩ ⟨hinv, hw, W, hW, hcase⟩
  simp only at hinv hw hcase ⊢
  refine ⟨hinv, hw, ?_⟩
  rcases hcase with ⟨-, h2, h3, -⟩ | ⟨plan, hplan, hcase⟩
  · rw [h2, h3]; exact posted_refl hb
  · obtain ⟨es, rem, hfill, hlen, rows⟩ := hplan
    have hT : ∀ (rr : core.result.Result (Array U64 2#usize) books.postings.Fault) A' lots1,
        books.postings.trade I cash.accounts taxable lots quote plan = .ok (rr, A', lots1) →
        Posted M b cash.accounts A' lots1 := by
      intro rr A' lots1 heq
      obtain ⟨v, hv, hpv⟩ := spec_ok_val (trade_posts hj hsb hinj taxable htax date cash.accounts lots quote
        plan (by omega) hlN b hb)
      rw [heq] at hv
      have := Result.ok_injective hv
      subst this
      exact hpv
    rcases hcase with ⟨g, A', lots1, heq, -, h2, h3⟩ | ⟨t, A', lots1, heq, -, h3, hf⟩
    · rw [h2, h3]; exact hT _ _ _ heq
    · rw [h3]
      rcases hf with ⟨-, -, h2⟩ | ⟨c, -, -, h2, -⟩
      · rw [h2]; exact hT _ _ _ heq
      · rw [h2]; exact hT _ _ _ heq

end Trade

/-! ## 6. The review phase -/

/-- What the review needs of its arguments: the orders name accounts of the list, each once (the
shell checks it at opening), the list is no longer than the books' accounts, and the taxable
index is the books' taxable account. -/
def ReviewPre (M : Spec J P Sec W N L) {S : Type} (s : MState M S) (a : ReviewArgs) : Prop :=
  (∀ x ∈ ordNat (reviewOrder a.shift a.buy a.sell), x < s.g.cash.accounts.val.length) ∧
  (ordNat (reviewOrder a.shift a.buy a.sell)).Nodup ∧ s.g.cash.accounts.val.length ≤ N ∧
  a.taxable.val = M.taxable.val

/-- The review phase returns whenever the integer review does, and under the contracts it does:
the new real lots keep the invariant and the entries of the trades land. -/
theorem reviewPhase_returns {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}
    (hj : LotsJournal I U M) (hsb : ShelterBlind M) (hinj : Function.Injective M.sleeve)
    {S : Type} (s : MState M S) (a : ReviewArgs) (hpre : ReviewPre M s a) :
    ∃ r s', reviewPhase I s a = Result.ok (r, s') ∧ (mjournal (M := M) (S := S)).appends s s' := by
  unfold reviewPhase
  obtain ⟨out, hout, hpost⟩ := spec_ok_val (review_posts hj hsb hinj a.taxable hpre.2.2.2 Date.epoch
    s.g.cash s.g.who s.lots a.month a.quote a.floor a.shift a.buy a.sell a.fee hpre.1 hpre.2.1
    hpre.2.2.1 (journal.books s.g) ⟨s.inv, s.rep, rfl, s.shelter⟩)
  rw [hout]
  obtain ⟨r, cash', who', lots'⟩ := out
  obtain ⟨hinv, -, e, b', k, hrun, ⟨-, hrep, hcash, hsh⟩, -⟩ := hpost
  simp only at hinv hrep hcash hsh hrun
  have hfin := finish_returns s { s.g with cash := cash', who := who' } lots' hinv (e, b')
    ⟨⟨k, hrun⟩, withCash_eq_self _ _ hcash, hrep, hsh⟩
  obtain ⟨s', hs'⟩ := hfin
  refine ⟨r, s', ?_, finish_appends hs'⟩
  simp only [bind_ok]
  simp [hs']

end Merrillfront.Simulator.Ledger.Posts
