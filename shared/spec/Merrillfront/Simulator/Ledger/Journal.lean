module

public import Merrillfront.Simulator.Run.MonthlyProof
public import Merrillfront.Core.Books.Proof.Rules
public import Merrillfront.Simulator.Ledger.Flows
public import Merrillfront.Simulator.Ledger.Year

/-!
# The ledger as books: the month's growth

Trial of the design in `journal-design.md`: the integer ledger state, with a ghost
book of the taxable lots and a ghost record of postings, is read as a `BookJournal`.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Journal

open Merrillfront Merrillfront.Monthly

variable {J P Sec W : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ}

/-- The cash of account `a` in the ledger's list, in cents; none there is none. -/
def cashOf (accounts : List books.postings.Account) (a : ℕ) : ℕ :=
  (accounts[a]?.map (·.cash.val)).getD 0

/-- The books with each account's cash replaced; blocks, records and pools stay. -/
def withCash (b : Books J P (Fin N) Sec W) (cash : Fin N → ℕ) : Books J P (Fin N) Sec W :=
  { b with holdings := { b.holdings with cash }, agrees := b.agrees }

theorem books_ext {b c : Books J P (Fin N) Sec W} (h : b.holdings = c.holdings) (p : b.pools = c.pools)
    (r : b.records = c.records) : b = c := by
  cases b; cases c; cases h; cases p; cases r; rfl

@[simp] theorem withCash_cash (b : Books J P (Fin N) Sec W) (cash : Fin N → ℕ) :
    (withCash b cash).holdings.cash = cash := rfl

theorem withCash_withCash (b : Books J P (Fin N) Sec W) (c d : Fin N → ℕ) :
    withCash (withCash b c) d = withCash b d := rfl

theorem withCash_self (b : Books J P (Fin N) Sec W) : withCash b b.holdings.cash = b := rfl

/-- The ledger's integer state, with what the integers do not hold: a book of the
taxable lots (its cash is ignored), the owners' tax month and cash weights, the owners' pay and the year's income figures (outside the
books by design), and the list of operations the phases have posted. -/
structure Ghost (J P Sec W : Type) [DecidableEq P] [DecidableEq Sec] (N : ℕ) where
  cash : books.ledger.Cash
  tallies : books.ledger.Tallies
  who : books.ledger.Who
  pay : books.ledger.Pay
  annual : books.ledger.Annual
  lots : Books J P (Fin N) Sec W
  posted : List (Books.Op J P (Fin N) Sec)

/-- The books the state denotes: the lots book, with the ledger's cash in each account. -/
def journal : BookJournal (Ghost J P Sec W N) J P (Fin N) Sec W where
  books s := withCash s.lots fun a => cashOf s.cash.accounts.val a.val
  entries s := s.posted

/-! ## 1. Faithfulness of the reading -/

/-- Each account's cash in the denoted books is the ledger's cash for that account. -/
theorem cash_faithful (s : Ghost J P Sec W N) (a : Fin N) :
    (journal.books s).holdings.cash a = cashOf s.cash.accounts.val a.val := rfl

/-- Where the ledger has the account, its cash is that account's `cash` field. -/
theorem cash_faithful_account (s : Ghost J P Sec W N) (a : Fin N) (acct : books.postings.Account)
    (found : s.cash.accounts.val[a.val]? = some acct) :
    (journal.books s).holdings.cash a = acct.cash.val := by
  simp [cash_faithful, cashOf, found]

/-- Everything but cash is the lots book's: its blocks, wrappers, holdings, pools, records. -/
theorem lots_faithful (s : Ghost J P Sec W N) :
    (journal.books s).holdings.lots = s.lots.holdings.lots ∧
    (journal.books s).holdings.wrapper = s.lots.holdings.wrapper ∧
    (journal.books s).holdings.holding = s.lots.holdings.holding ∧
    (journal.books s).pools = s.lots.pools ∧ (journal.books s).records = s.lots.records :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The journal's entries are the state's posted operations. -/
theorem entries_faithful (s : Ghost J P Sec W N) : journal.entries s = s.posted := rfl

/-- The household's cash in the denoted books is the ledger's cash over the first `N`
accounts. -/
theorem totalCash_faithful (s : Ghost J P Sec W N) :
    (journal.books s).holdings.totalCash = ∑ a : Fin N, cashOf s.cash.accounts.val a.val := rfl

/-- The taxable account's shares of the security `sec` in a book: the units the lots hold. -/
def lotUnits (h : Holdings P (Fin N) Sec W) (taxable : Fin N) (sec : Sec) : ℕ :=
  h.sum fun a _ b => if a = taxable ∧ b.security = sec then b.shares else 0

/-- The seam of the taxable lots: the units the ledger is given for the sleeves are what the
lots book holds of the two securities `sleeve`. -/
def UnitsAre (s : Ghost J P Sec W N) (taxable : Fin N) (sleeve : Fin 2 → Sec)
    (units : Array U64 2#usize) : Prop :=
  ∀ i : Fin 2, (units.val[i.val]!).val = lotUnits (journal.books s).holdings taxable (sleeve i)

/-! ## 2. Running deposits -/

theorem deposit_eq_withCash (b : Books J P (Fin N) Sec W) (a : Fin N) (n : ℕ) :
    b.deposit a n = withCash b (Function.update b.holdings.cash a (b.holdings.cash a + n)) := rfl

theorem run_deposit [DecidableEq J] (b : Books J P (Fin N) Sec W) (a : Fin N) (n : ℕ)
    (rest : List (Books.Op J P (Fin N) Sec)) :
    b.run (.deposit a n :: rest) = (b.deposit a n).run rest := by
  simp only [Books.run, Books.step, Option.bind_some]
  cases h : (b.deposit a n).run rest with
  | none => rfl
  | some r => simp [Change.zero_add']

/-- The three receipts of an account: interest, stock payout, bond payout. -/
def batch (a : Fin N) (r : ℕ × ℕ × ℕ) : List (Books.Op J P (Fin N) Sec) :=
  [.deposit a r.1, .deposit a r.2.1, .deposit a r.2.2]

/-- The accounts of `l` up to the first that has no receipts. -/
def upTo (f : Fin N → Option (ℕ × ℕ × ℕ)) : List (Fin N) → List (Fin N)
  | [] => []
  | a :: tl => match f a with
    | none => []
    | some _ => a :: upTo f tl

/-- One batch of deposits for each account of `upTo f l`, in order. -/
def entriesOf (f : Fin N → Option (ℕ × ℕ × ℕ)) (l : List (Fin N)) : List (Books.Op J P (Fin N) Sec) :=
  (upTo f l).flatMap fun a => batch a ((f a).getD (0, 0, 0))

theorem upTo_subset (f : Fin N → Option (ℕ × ℕ × ℕ)) (l : List (Fin N)) : ∀ x ∈ upTo f l, x ∈ l := by
  induction l with
  | nil => simp [upTo]
  | cons a tl ih =>
    intro x hx
    simp only [upTo] at hx
    split at hx
    · cases hx
    · rcases List.mem_cons.mp hx with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih x h)

/-- What a batch deposits. -/
def total (r : ℕ × ℕ × ℕ) : ℕ := r.1 + r.2.1 + r.2.2

theorem run_entriesOf [DecidableEq J] (f : Fin N → Option (ℕ × ℕ × ℕ)) (l : List (Fin N))
    (hl : l.Nodup) (b : Books J P (Fin N) Sec W) :
    b.run (entriesOf f l) = some (withCash b fun x =>
      b.holdings.cash x + if x ∈ upTo f l then total ((f x).getD (0, 0, 0)) else 0, 0) := by
  induction l generalizing b with
  | nil => simp [entriesOf, upTo, Books.run, withCash_self]
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    cases hf : f a with
    | none => simp [entriesOf, upTo, hf, Books.run]; rfl
    | some r =>
      have step : (entriesOf f (a :: tl) : List (Books.Op J P (Fin N) Sec)) = batch a r ++ entriesOf f tl := by
        simp [entriesOf, upTo, hf, batch]
      rw [step]
      simp only [batch, List.cons_append, List.nil_append, run_deposit]
      rw [deposit_eq_withCash, deposit_eq_withCash, deposit_eq_withCash, ih hl.2]
      simp only [withCash_withCash, withCash_cash]
      congr 3
      funext x
      have notin : a ∉ upTo f tl := fun h => hl.1 (upTo_subset f tl a h)
      by_cases hx : x = a
      · subst hx
        simp [upTo, hf, notin, total]
        omega
      · simp [upTo, hf, hx]
  
/-! ## 3. What the month's growth pays each account -/

/-- What account `j` receives in a month: its interest, then the payout of its stock units,
then of its bond units (the taxable account's units are the lots'). None when the account
is not there, or a paying quote, a part or the new cash does not fit `u64`. -/
def receiptAt (L : List books.postings.Account) (taxable : ℕ) (lots : Array U64 2#usize)
    (rates : books.postings.Rates) (quote : Array U64 2#usize) (j : ℕ) : Option (ℕ × ℕ × ℕ) :=
  match payingAt rates quote 0, payingAt rates quote 1, L[j]? with
  | some q0, some q1, some acct =>
    let units := if j = taxable then lots else acct.units
    (growV acct.cash.val rates.interest.val
        [worthV units.val[0]!.val q0, worthV units.val[1]!.val q1]).map fun r =>
      (r.2, (worthV units.val[0]!.val q0).getD 0, (worthV units.val[1]!.val q1).getD 0)
  | _, _, _ => none

/-- The month's growth as entries: for each account, in order, a deposit of its interest, of
its stock payout and of its bond payout (zero amounts included), up to the first account
that did not grow. -/
def growEntries (L : List books.postings.Account) (taxable : ℕ) (lots : Array U64 2#usize)
    (rates : books.postings.Rates) (quote : Array U64 2#usize) :
    List (Books.Op J P (Fin N) Sec) :=
  entriesOf (fun a : Fin N => receiptAt L taxable lots rates quote a.val) (List.finRange N)

private theorem getBang (ps : Array U64 2#usize) (i : ℕ) (x : U64) (h : ps.val[i]? = some x) :
    ps.val[i]! = x := by
  simp [getElem!_def, h]

theorem receipt_of_growAt {L : List books.postings.Account} {taxable : ℕ}
    {lots ps quote : Array U64 2#usize} {rates : books.postings.Rates}
    (hps : ∀ i < 2, ∃ x, ps.val[i]? = some x ∧ payingAt rates quote i = some x.val)
    {j c e : ℕ} (h : growAt L taxable lots ps rates.interest.val j = some (c, e)) :
    ∃ acct p0 p1, L[j]? = some acct ∧
      payoutAt (if j = taxable then lots else acct.units) ps 0 = some p0 ∧
      payoutAt (if j = taxable then lots else acct.units) ps 1 = some p1 ∧
      receiptAt L taxable lots rates quote j = some (e, p0, p1) ∧
      c = acct.cash.val + e + p0 + p1 := by
  obtain ⟨acct, p0, p1, hL, he, hp0, hp1, hc⟩ := growAt_parts h
  obtain ⟨x0, hx0, hq0⟩ := hps 0 (by omega)
  obtain ⟨x1, hx1, hq1⟩ := hps 1 (by omega)
  have g0 := getBang ps 0 x0 hx0
  have g1 := getBang ps 1 x1 hx1
  refine ⟨acct, p0, p1, hL, hp0, hp1, ?_, hc⟩
  have hgrow : growV acct.cash.val rates.interest.val
      (payoutsOf (if j = taxable then lots else acct.units) ps) = some (c, e) := by
    unfold growAt at h; rw [hL] at h; exact h
  simp only [payoutsOf, payoutAt, g0, g1] at hgrow hp0 hp1
  simp only [receiptAt, hq0, hq1, hL]
  rw [hp0, hp1] at hgrow ⊢
  simp only [hgrow, Option.map_some, Option.getD_some]

theorem receipt_none_of_growAt_none {L : List books.postings.Account} {taxable : ℕ}
    {lots ps quote : Array U64 2#usize} {rates : books.postings.Rates}
    (hps : ∀ i < 2, ∃ x, ps.val[i]? = some x ∧ payingAt rates quote i = some x.val)
    {j : ℕ} (h : growAt L taxable lots ps rates.interest.val j = none) :
    receiptAt L taxable lots rates quote j = none := by
  obtain ⟨x0, hx0, hq0⟩ := hps 0 (by omega)
  obtain ⟨x1, hx1, hq1⟩ := hps 1 (by omega)
  have g0 := getBang ps 0 x0 hx0
  have g1 := getBang ps 1 x1 hx1
  unfold growAt at h
  unfold receiptAt
  rw [hq0, hq1]
  cases hL : L[j]? with
  | none => rfl
  | some acct =>
    rw [hL] at h
    simp only [payoutsOf, payoutAt, g0, g1] at h
    simp only [h, Option.map_none]

/-! ## 4. The accounts that grew -/

theorem upTo_map_succ {n : ℕ} (f : Fin (n + 1) → Option (ℕ × ℕ × ℕ)) (l : List (Fin n)) :
    upTo f (l.map Fin.succ) = (upTo (fun y => f y.succ) l).map Fin.succ := by
  induction l with
  | nil => simp [upTo]
  | cons a tl ih =>
    simp only [List.map_cons, upTo]
    cases f a.succ <;> simp [ih]

/-- The accounts that grow, in order, are those whose every predecessor grew too. -/
theorem mem_upTo_finRange (f : Fin N → Option (ℕ × ℕ × ℕ)) (x : Fin N) :
    x ∈ upTo f (List.finRange N) ↔ ∀ y : Fin N, y ≤ x → (f y).isSome := by
  induction N with
  | zero => exact x.elim0
  | succ n ih =>
    rw [List.finRange_succ]
    simp only [upTo]
    cases hf : f 0 with
    | none =>
      simp only [List.not_mem_nil, false_iff]
      intro h
      have := h 0 (Fin.zero_le x)
      simp [hf] at this
    | some r =>
      rw [upTo_map_succ]
      induction x using Fin.cases with
      | zero =>
        simp only [List.mem_cons, true_or, true_iff]
        intro y hy
        have : y = 0 := Fin.le_zero_iff.mp hy
        subst this; simp [hf]
      | succ x' =>
        simp only [List.mem_cons, Fin.succ_ne_zero, false_or, List.mem_map, Fin.succ_inj, exists_eq_right]
        rw [ih (fun y => f y.succ) x']
        constructor
        · intro h y hy
          induction y using Fin.cases with
          | zero => simp [hf]
          | succ y' => exact h y' (Fin.succ_le_succ_iff.mp hy)
        · intro h y hy
          exact h y.succ (Fin.succ_le_succ_iff.mpr hy)

/-- The entries of a growth that got through its first `k` accounts: running them on the
books of the cash before gives the books of the cash after. -/
theorem run_growEntries [DecidableEq J] (L accts : List books.postings.Account) (taxable : ℕ)
    (lots : Array U64 2#usize) (rates : books.postings.Rates) (quote : Array U64 2#usize)
    (lb : Books J P (Fin N) Sec W) (k : ℕ)
    (hdone : ∀ j < k, ∃ acct r, L[j]? = some acct ∧ receiptAt L taxable lots rates quote j = some r ∧
      cashOf accts j = acct.cash.val + total r)
    (hrest : ∀ j, k ≤ j → cashOf accts j = cashOf L j)
    (hstop : k < N → receiptAt L taxable lots rates quote k = none) :
    (withCash lb fun a => cashOf L a.val).run (growEntries L taxable lots rates quote)
      = some (withCash lb fun a => cashOf accts a.val, 0) := by
  unfold growEntries
  rw [run_entriesOf _ _ (List.nodup_finRange N)]
  simp only [withCash_cash, withCash_withCash, Option.some.injEq, Prod.mk.injEq, and_true]
  congr 1
  funext a
  by_cases hk : a.val < k
  · have mem : a ∈ upTo (fun a : Fin N => receiptAt L taxable lots rates quote a.val) (List.finRange N) := by
      rw [mem_upTo_finRange]
      intro y hy
      obtain ⟨acct, r, -, hr, -⟩ := hdone y.val (lt_of_le_of_lt hy hk)
      simp [hr]
    obtain ⟨acct, r, hL, hr, hc⟩ := hdone a.val hk
    have hc' : (Option.map (fun x => x.cash.val) accts[a.val]?).getD 0 = acct.cash.val + total r := hc
    simp [mem, hr, cashOf, hL, hc', total]
  · have mem : a ∉ upTo (fun a : Fin N => receiptAt L taxable lots rates quote a.val) (List.finRange N) := by
      rw [mem_upTo_finRange]
      intro h
      have := h ⟨k, by omega⟩ (by simp [Fin.le_def]; omega)
      simp [hstop (by omega)] at this
    simp [mem, hrest a.val (by omega)]

/-- Accounts after a month's growth have grown up to the `k`-th: each of the first `k` holds
its old cash and its receipts, the rest are as they were, and the `k`-th (if there is one among
the `N`) has no receipts. -/
def GrewTo (N : ℕ) (L accts : List books.postings.Account) (taxable : ℕ) (lots : Array U64 2#usize)
    (rates : books.postings.Rates) (quote : Array U64 2#usize) (k : ℕ) : Prop :=
  (∀ j < k, ∃ acct r, L[j]? = some acct ∧ receiptAt L taxable lots rates quote j = some r ∧
      cashOf accts j = acct.cash.val + total r) ∧
  (∀ j, k ≤ j → cashOf accts j = cashOf L j) ∧
  (k < N → receiptAt L taxable lots rates quote k = none)

theorem grew_of_grown {N : ℕ} {L accts : List books.postings.Account} {taxable : ℕ}
    {lots ps quote : Array U64 2#usize} {rates : books.postings.Rates} {i i1 i2 : U64} {k : ℕ}
    (hps : ∀ i < 2, ∃ x, ps.val[i]? = some x ∧ payingAt rates quote i = some x.val)
    (g : Grown L taxable lots ps rates.interest.val accts i i1 i2 k)
    (stop : ∀ n, k = n → receiptAt L taxable lots rates quote n = none) :
    GrewTo N L accts taxable lots rates quote k := by
  obtain ⟨-, -, hdone, hrest, -, -⟩ := g
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun _ => stop k rfl⟩
  · obtain ⟨c, e, acct, y, hL, hg, hy, -, hyc⟩ := hdone j hj
    obtain ⟨acct', p0, p1, hL', -, -, hr, hcc⟩ := receipt_of_growAt hps hg
    rw [hL] at hL'
    cases hL'
    refine ⟨acct, (e, p0, p1), hL, hr, ?_⟩
    simp only [cashOf, hy, Option.map_some, Option.getD_some, hyc, hcc, total]
    omega
  · simp only [cashOf, hrest j hj]

/-- A month's growth of the accounts, in terms of the receipts the books are given: the accounts
left have grown up to some `k` (all of them, on success), the units never change, and what the
taxable account received is its own receipts. -/
theorem grow_books (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots quote : Array U64 2#usize) (rates : books.postings.Rates) :
    books.postings.grow accounts taxable lots quote rates ⦃ p =>
      ∃ k, GrewTo N accounts.val p.2.val taxable.val lots rates quote k ∧
      (∀ got, p.1 = .Ok got → k = accounts.val.length ∧ p.2.val.length = accounts.val.length ∧
        (∀ j < accounts.val.length, ∃ a b, accounts.val[j]? = some a ∧ p.2.val[j]? = some b ∧
          b.units = a.units) ∧
        (taxable.val < accounts.val.length →
          receiptAt accounts.val taxable.val lots rates quote taxable.val
            = some (got.interest.val, got.stock.val, got.bond.val)) ∧
        (accounts.val.length ≤ taxable.val →
          got.stock.val = 0 ∧ got.bond.val = 0 ∧ got.interest.val = 0)) ∧
      (∀ f, p.1 = .Err f → f = .Range) ⦄ := by
  apply WP.spec_mono (grow_spec accounts taxable lots quote rates)
  rintro ⟨r, accts⟩ ⟨hok, herr⟩
  cases r with
  | Ok got =>
    obtain ⟨ps, hps, g⟩ := hok got rfl
    have stop : ∀ n, accounts.val.length = n →
        receiptAt accounts.val taxable.val lots rates quote n = none := by
      intro n hn
      subst hn
      simp [receiptAt]
    refine ⟨accounts.val.length, grew_of_grown hps g stop, fun got' h => ?_, (fun f h => by cases h)⟩
    cases h
    obtain ⟨-, hlen, hdone, -, hrec, hzero⟩ := g
    refine ⟨rfl, hlen, fun j hj => ?_, fun ht => ?_, fun ht => hzero (by omega)⟩
    · obtain ⟨c, e, acct, y, hL, -, hy, hyu, -⟩ := hdone j hj
      exact ⟨acct, y, hL, hy, hyu⟩
    · obtain ⟨c, e, hg, h0, h1, h2⟩ := hrec ht
      obtain ⟨acct, p0, p1, hL, hp0, hp1, hr, -⟩ := receipt_of_growAt hps hg
      simp only [ite_true] at hp0 hp1
      rw [h0] at hp0
      rw [h1] at hp1
      rw [hr, h2]
      cases hp0; cases hp1; rfl
  | Err f =>
    obtain ⟨hf, cases⟩ := herr f rfl
    rcases cases with ⟨same, i, hi, none⟩ | ⟨ps, hps, k, i, i1, i2, g, hk, hnone⟩
    · refine ⟨0, ⟨fun j hj => by omega, fun j _ => by rw [same], fun _ => ?_⟩, (fun got h => by cases h), fun f' h => ?_⟩
      · unfold receiptAt
        by_cases h0 : i = 0
        · subst h0; simp [none]
        · have : i = 1 := by omega
          subst this; simp [none]
      · cases h; exact hf
    · exact ⟨k, grew_of_grown hps g fun n hn => hn ▸ receipt_none_of_growAt_none hps hnone,
        (fun got h => by cases h), (fun f' h => by cases h; exact hf)⟩

/-! ## 5. The ledger's month of growth -/

/-- What `tally_payouts_spec` says of a successful tally: the opening tallies and the
weights are numbers, the payouts are deflated and divided among the owners, and each owner's
two tallies take their share. -/
def TallyOk (payouts : Array (Array U64 2#usize) 2#usize) (got : books.postings.Got)
    (weights : books.year.Weights) (after before : U64)
    (out : Array (Array U64 2#usize) 2#usize) : Prop :=
  ∃ d0 i0 d1 i1, Year.tallyVals payouts = [[d0, i0], [d1, i1]] ∧
  ∃ ws0 ws1 wb0 wb1 wc0 wc1 : U64, weights.stock.val = [ws0, ws1] ∧ weights.bond.val = [wb0, wb1] ∧
    weights.cash.val = [wc0, wc1] ∧
  ∃ V V1 V2 s0 s1 b0 b1 c0 c1 D0 I0 D1 I1,
    Year.deflateFine got.stock.val after.val = some V ∧
    Year.deflateFine got.bond.val after.val = some V1 ∧
    Year.deflateFine got.interest.val before.val = some V2 ∧
    Year.Divides V ws0.val ws1.val s0 s1 ∧ Year.Divides V1 wb0.val wb1.val b0 b1 ∧
    Year.Divides V2 wc0.val wc1.val c0 c1 ∧
    Year.rowTally d0 i0 s0 b0 c0 D0 I0 ∧ Year.rowTally d1 i1 s1 b1 c1 D1 I1 ∧
    Year.tallyVals out = [[D0, I0], [D1, I1]]

/-- What a successful `ledger.grow` did besides the cash of the accounts. -/
def GrowOk (cash : books.ledger.Cash) (tallies : books.ledger.Tallies) (taxable : Usize)
    (units quote : Array U64 2#usize) (rates : books.postings.Rates) (weights : books.year.Weights)
    (before after : U64) (cash' : books.ledger.Cash) (tallies' : books.ledger.Tallies) : Prop :=
  cash'.accounts.val.length = cash.accounts.val.length ∧
  (∀ j < cash.accounts.val.length, ∃ a b, cash.accounts.val[j]? = some a ∧
    cash'.accounts.val[j]? = some b ∧ b.units = a.units) ∧
  indexV cash.bill.val cash.overdue.val rates.inflation.val = some cash'.bill.val ∧
  ∃ got : books.postings.Got,
    (taxable.val < cash.accounts.val.length →
      receiptAt cash.accounts.val taxable.val units rates quote taxable.val
        = some (got.interest.val, got.stock.val, got.bond.val)) ∧
    (cash.accounts.val.length ≤ taxable.val → got.stock.val = 0 ∧ got.bond.val = 0 ∧ got.interest.val = 0) ∧
    TallyOk tallies.payouts got weights after before tallies'.payouts

/-- What a refused `ledger.grow` left. -/
def GrowErr (cash : books.ledger.Cash) (tallies : books.ledger.Tallies)
    (rates : books.postings.Rates) (cash' : books.ledger.Cash) (tallies' : books.ledger.Tallies) : Prop :=
  (cash'.bill = cash.bill ∨ indexV cash.bill.val cash.overdue.val rates.inflation.val = some cash'.bill.val) ∧
  (Year.tallyVals tallies'.payouts)[1]? = (Year.tallyVals tallies.payouts)[1]?

/-- The month's growth of the ledger, in the terms of the books. If it succeeds, every account
has grown (`GrewTo` all of them), and `GrowOk`. If it is refused, it is with `Range`, some
accounts (a prefix, none when a paying quote overflows) have grown, and `GrowErr`. In both, the
overdue part of the bill and the tallies of gains, sale rows and carried losses are as they
were. -/
def GrowPost (N : ℕ) (cash : books.ledger.Cash) (tallies : books.ledger.Tallies) (taxable : Usize)
    (units quote : Array U64 2#usize) (rates : books.postings.Rates) (weights : books.year.Weights)
    (before after : U64)
    (p : core.result.Result Unit books.postings.Fault × books.ledger.Cash × books.ledger.Tallies) : Prop :=
  p.2.1.overdue = cash.overdue ∧ p.2.2.gains = tallies.gains ∧ p.2.2.rows = tallies.rows ∧
  p.2.2.banks = tallies.banks ∧
  (p.1 = .Ok () → GrewTo N cash.accounts.val p.2.1.accounts.val taxable.val units rates quote
      cash.accounts.val.length ∧
    GrowOk cash tallies taxable units quote rates weights before after p.2.1 p.2.2) ∧
  (∀ f, p.1 = .Err f → f = .Range ∧
    (∃ k, GrewTo N cash.accounts.val p.2.1.accounts.val taxable.val units rates quote k) ∧
    GrowErr cash tallies rates p.2.1 p.2.2)

theorem fits_of_inflation {bill : I64} {overdue inflation : U64} (h : inflation.val ≤ 2 ^ 63) :
    (bill.val - overdue.val).natAbs * inflation.val ≤ U128.max := by
  have b1 : -2 ^ 63 ≤ bill.val := by scalar_tac
  have b2 : bill.val < 2 ^ 63 := by scalar_tac
  have o2 : overdue.val < 2 ^ 64 := by scalar_tac
  have o1 : 0 ≤ overdue.val := by scalar_tac
  have hn : (bill.val - overdue.val).natAbs ≤ 2 ^ 64 + 2 ^ 63 := by omega
  have : U128.max = 2 ^ 128 - 1 := by simp [U128.max_def, U128.numBits_def]
  rw [this]
  calc (bill.val - overdue.val).natAbs * inflation.val
      ≤ (2 ^ 64 + 2 ^ 63) * 2 ^ 63 := Nat.mul_le_mul hn h
    _ ≤ 2 ^ 128 - 1 := by norm_num

/-- A total specification gives the value the computation returns. -/
theorem ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ v, m = .ok v ∧ p v := by
  cases hm : m with
  | ret v => exact ⟨v, rfl, by rw [hm] at h; exact (WP.spec_ok _).mp h⟩
  | vis e k => rw [hm] at h; simp [WP.spec_vis] at h
  | div => rw [hm] at h; simp at h

/-- A product past the type's range is the failure `integerOverflow`. -/
theorem umul_overflow {ty : UScalarTy} (x y : UScalar ty) (h : UScalar.max ty < x.val * y.val) :
    (x * y : Result (UScalar ty)) = .fail .integerOverflow := by
  show UScalar.mul x y = _
  simp only [UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt, Result.ofOption]
  have : ¬ UScalar.check_bounds ty (x.val * y.val) := by
    simp only [UScalar.max] at h
    simp; omega
  simp [this]

private theorem hcast_val' (x : U64) : (UScalar.hcast .I128 x).val = x.val := by
  simp only [UScalar.hcast_val_eq]
  have : (x.val : ℤ) < 2 ^ 64 := by scalar_tac
  rw [Int.bmod_eq_of_le] <;> norm_num; omega

private theorem icast_val' (x : I64) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

/-- When the product `|bill - overdue| * inflation` does not fit `u128`, `index_bill` does not return a
value: the multiplication of the translation is `UScalar.mul`, which is `Result.fail integerOverflow`
there (the crate is built with overflow checks), and everything before it cannot fail. -/
theorem index_bill_overflow (bill : I64) (overdue inflation : U64)
    (hn : ¬ (bill.val - overdue.val).natAbs * inflation.val ≤ U128.max) :
    books.postings.index_bill bill overdue inflation = .fail .integerOverflow := by
  unfold books.postings.index_bill
  simp only [lift, bind_ok]
  obtain ⟨fresh, hfe, hf⟩ := ok_of_spec (m := IScalar.cast IScalarTy.I128 bill - UScalar.hcast IScalarTy.I128 overdue)
    (p := fun z => z.val = bill.val - overdue.val) (by
      apply WP.spec_mono (IScalar.sub_spec (x := IScalar.cast IScalarTy.I128 bill) (y := UScalar.hcast IScalarTy.I128 overdue) (by simp only [icast_val', hcast_val']; scalar_tac) (by simp only [icast_val', hcast_val']; scalar_tac))
      intro z hz
      simpa only [icast_val', hcast_val'] using hz)
  rw [hfe]
  simp only [bind_ok]
  obtain ⟨fresh1, hf1e, hf1⟩ := ok_of_spec (m := if fresh < 0#i128 then -.fresh else Result.ok fresh)
    (p := fun z => z.val = |fresh.val|) (by
      split
      · step as ⟨n, hn⟩
        have : fresh.val < 0 := by scalar_tac
        rw [abs_of_neg this]; exact hn
      · have : ¬ fresh.val < 0 := by scalar_tac
        simp only [WP.spec_ok]
        rw [abs_of_nonneg (by omega)])
  rw [hf1e]
  simp only [bind_ok]
  have hsize : (IScalar.hcast .U128 fresh1).val = (bill.val - overdue.val).natAbs := by
    simp only [IScalar.hcast_val_eq, UScalarTy.U128_numBits_eq]
    rw [hf1, hf]
    have b1 : -2 ^ 63 ≤ bill.val := by scalar_tac
    have b2 : bill.val < 2 ^ 63 := by scalar_tac
    have o2 : overdue.val < 2 ^ 64 := by scalar_tac
    rcases abs_cases ((bill.val : ℤ) - overdue.val) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
      rw [Int.emod_eq_of_lt (by omega) (by omega)] <;> omega
  rw [umul_overflow]
  · simp
  · rw [hsize]
    have hc : (UScalar.cast .U128 inflation).val = inflation.val :=
      UScalar.cast_val_mod_pow_greater_numBits_eq .U128 inflation (by decide)
    rw [hc, UScalar.max_UScalarTy_U128_eq]
    omega

private theorem arr2 {α : Type} (x : Array α 2#usize) : ∃ a b, x.val = [a, b] := by
  obtain ⟨a, b, h⟩ := List.length_eq_two.mp (by simp : x.val.length = 2)
  exact ⟨a, b, h⟩

theorem ledger_grow_spec (cash : books.ledger.Cash) (tallies : books.ledger.Tallies) (taxable : Usize)
    (units quote : Array U64 2#usize) (rates : books.postings.Rates) (weights : books.year.Weights)
    (before after : U64)
    (fits : (cash.bill.val - cash.overdue.val).natAbs * rates.inflation.val ≤ U128.max) :
    books.ledger.grow cash tallies taxable units quote rates weights before after ⦃ p =>
      GrowPost N cash tallies taxable units quote rates weights before after p ⦄ := by
  unfold books.ledger.grow
  apply WP.spec_bind (grow_books (N := N) cash.accounts taxable units quote rates)
  rintro ⟨r, v⟩ ⟨k, hk, hOk, hErr⟩
  cases r with
  | Err f =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_eq]
    refine ⟨rfl, rfl, rfl, rfl, (fun h => by cases h), fun f' h => ?_⟩
    cases h
    exact ⟨hErr f rfl, ⟨k, hk⟩, Or.inl rfl, rfl⟩
  | Ok g =>
    obtain ⟨hkl, hlen, hunits, hrec, hzero⟩ := hOk g rfl
    subst hkl
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_eq]
    apply WP.spec_bind (index_bill_spec cash.bill cash.overdue rates.inflation fits)
    rintro r1 ⟨hr1, hf1⟩
    cases r1 with
    | Err f =>
      simp
      refine ⟨rfl, rfl, rfl, rfl, (fun h => by cases h), fun f' h => ?_⟩
      cases h
      exact ⟨hf1 f rfl, ⟨_, hk⟩, Or.inl rfl, rfl⟩
    | Ok b =>
      simp
      have hb' : indexV cash.bill.val cash.overdue.val rates.inflation.val = some b.val := hr1.symm
      obtain ⟨r0, r1, hr⟩ := arr2 tallies.payouts
      obtain ⟨x0, y0, h0⟩ := arr2 r0
      obtain ⟨x1, y1, h1⟩ := arr2 r1
      obtain ⟨ws0, ws1, hs⟩ := arr2 weights.stock
      obtain ⟨wb0, wb1, hb⟩ := arr2 weights.bond
      obtain ⟨wc0, wc1, hc⟩ := arr2 weights.cash
      have hp : Year.tallyVals tallies.payouts = [[x0.val, y0.val], [x1.val, y1.val]] := by
        simp [Year.tallyVals, hr, h0, h1]
      apply WP.spec_bind (Year.tally_payouts_spec tallies.payouts x0.val y0.val x1.val y1.val hp g
        weights after before ws0 ws1 wb0 wb1 wc0 wc1 hs hb hc)
      rintro ⟨r2, a⟩ post
      apply (WP.spec_ok _).mpr
      cases r2 with
      | Ok u =>
        obtain ⟨V, V1, V2, s0, s1, b0, b1, c0, c1, D0, I0, D1, I1, e1, e2, e3, dv1, dv2, dv3, rt0, rt1, out⟩ := post
        refine ⟨rfl, rfl, rfl, rfl, fun _ => ⟨hk, hlen, hunits, hb', g, hrec, hzero,
          x0.val, y0.val, x1.val, y1.val, hp, ws0, ws1, wb0, wb1, wc0, wc1, hs, hb, hc,
          V, V1, V2, s0, s1, b0, b1, c0, c1, D0, I0, D1, I1, e1, e2, e3, dv1, dv2, dv3, rt0, rt1, out⟩,
          fun f' h => by cases h⟩
      | Err f =>
        obtain ⟨hf, hrows⟩ := post
        refine ⟨rfl, rfl, rfl, rfl, (fun h => by cases h), fun f' h => ?_⟩
        cases h
        refine ⟨hf, ⟨_, hk⟩, Or.inr hb', ?_⟩
        rcases hrows with h | ⟨D0, I0, h⟩ <;> simp [h, hp]

/-! ## 6. The growth phase of the ghost state -/

/-- The month's growth of the state the journal reads: `ledger.grow` on the integers, and in
the list the deposits that growth made (`growEntries` of the accounts as they were), whether or
not the growth was refused. The lots book is not touched. -/
def Ghost.grow (s : Ghost J P Sec W N) (taxable : Usize) (units quote : Array U64 2#usize)
    (rates : books.postings.Rates) (weights : books.year.Weights) (before after : U64) :
    Result (core.result.Result Unit books.postings.Fault × Ghost J P Sec W N) := do
  let (r, c2, t2) ←
    books.ledger.grow s.cash s.tallies taxable units quote rates weights before after
  let added := growEntries s.cash.accounts.val taxable.val units rates quote
  Result.ok (r, { s with cash := c2, tallies := t2, posted := s.posted ++ added })

/-- The contract of the month's growth. Whatever `ledger.grow` does (it never fails to return),
the state after appends to the journal: the books it denotes are the books before with the
deposits `growEntries` run on them. Besides, `GrowPost` says what the ledger did to the rest of
its state, and that the lots book is untouched. -/
theorem Ghost.grow_spec [DecidableEq J] (s : Ghost J P Sec W N) (taxable : Usize)
    (units quote : Array U64 2#usize) (rates : books.postings.Rates) (weights : books.year.Weights)
    (before after : U64)
    (fits : (s.cash.bill.val - s.cash.overdue.val).natAbs * rates.inflation.val ≤ U128.max) :
    s.grow taxable units quote rates weights before after ⦃ p =>
      GrowPost N s.cash s.tallies taxable units quote rates weights before after
        (p.1, p.2.cash, p.2.tallies) ∧
      journal.appends s p.2 ∧ p.2.lots = s.lots ∧
      p.2.posted = s.posted ++ growEntries s.cash.accounts.val taxable.val units rates quote ⦄ := by
  unfold Ghost.grow
  apply WP.spec_bind (ledger_grow_spec (N := N) s.cash s.tallies taxable units quote rates weights
    before after fits)
  rintro ⟨r, c', t'⟩ post
  apply (WP.spec_ok _).mpr
  refine ⟨post, ?_, rfl, rfl⟩
  have grew : ∃ k, GrewTo N s.cash.accounts.val c'.accounts.val taxable.val units rates quote k := by
    cases r with
    | Ok u => exact ⟨_, (post.2.2.2.2.1 rfl).1⟩
    | Err f => exact (post.2.2.2.2.2 f rfl).2.1
  obtain ⟨k, hdone, hrest, hstop⟩ := grew
  refine ⟨growEntries s.cash.accounts.val taxable.val units rates quote, 0, rfl, ?_⟩
  exact run_growEntries s.cash.accounts.val c'.accounts.val taxable.val units rates quote s.lots k
    hdone hrest hstop

/-- The growth phase, in the form `BookOperations` asks of a phase that takes a mutable book
and may be refused: every returned state, refusal included, appends to the journal. No bound is
assumed: when `|bill - overdue| * inflation` does not fit `u128`, `index_bill` fails
(`index_bill_overflow`), so the growth returns only if the accounts' growth was itself refused
before the bill was indexed, and that refusal appends its prefix. -/
theorem Ghost.grow_preserves [DecidableEq J] (s : Ghost J P Sec W N) (taxable : Usize)
    (units quote : Array U64 2#usize) (rates : books.postings.Rates) (weights : books.year.Weights)
    (before after : U64) :
    Preserves journal.appends s (s.grow taxable units quote rates weights before after) := by
  intro value closing h
  by_cases fits : (s.cash.bill.val - s.cash.overdue.val).natAbs * rates.inflation.val ≤ U128.max
  · have := Ghost.grow_spec s taxable units quote rates weights before after fits
    rw [h] at this
    exact ((WP.spec_ok _).mp this).2.1
  · unfold Ghost.grow at h
    obtain ⟨⟨r, c2, t2⟩, hlg, hh⟩ := bind_returned h
    have hcl := (Prod.mk.inj (Result.ok_injective hh)).2
    unfold books.ledger.grow at hlg
    obtain ⟨⟨r0, v⟩, hg, hrest⟩ := bind_returned hlg
    have sp := grow_books (N := N) s.cash.accounts taxable units quote rates
    rw [hg] at sp
    obtain ⟨k, hk, -, -⟩ := (WP.spec_ok _).mp sp
    cases r0 with
    | Ok g =>
      exfalso
      simp [core.result.Result.Insts.CoreOpsTry.branch] at hrest
      rw [index_bill_overflow _ _ _ fits] at hrest
      simp at hrest
    | Err f =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hrest
      obtain ⟨-, rfl, rfl⟩ := hrest
      subst hcl
      obtain ⟨hdone, hrest', hstop⟩ := hk
      exact ⟨growEntries s.cash.accounts.val taxable.val units rates quote, 0, rfl,
        run_growEntries s.cash.accounts.val v.val taxable.val units rates quote s.lots k hdone hrest' hstop⟩

/-- The growth phase on success, the form of `BookOperations.grow`. -/
theorem Ghost.grow_appends [DecidableEq J] (s s' : Ghost J P Sec W N) (taxable : Usize)
    (units quote : Array U64 2#usize) (rates : books.postings.Rates) (weights : books.year.Weights)
    (before after : U64)
    (ran : s.grow taxable units quote rates weights before after = .ok (.Ok (), s')) :
    journal.appends s s' :=
  Ghost.grow_preserves s taxable units quote rates weights before after _ _ ran

/-- The seam of the taxable lots. When the units the ledger is given are what the lots book
holds of the two securities, the taxable account's receipts are computed from the lots book's
shares: the payouts deposited for it are those of the books' own blocks. -/
theorem receipt_taxable_of_lots [DecidableEq J] (s : Ghost J P Sec W N) (taxable : Fin N)
    (sleeve : Fin 2 → Sec) (units quote : Array U64 2#usize) (rates : books.postings.Rates)
    (acct : books.postings.Account) (found : s.cash.accounts.val[taxable.val]? = some acct)
    (seam : UnitsAre s taxable sleeve units) :
    receiptAt s.cash.accounts.val taxable.val units rates quote taxable.val =
      match payingAt rates quote 0, payingAt rates quote 1 with
      | some q0, some q1 =>
        (growV acct.cash.val rates.interest.val
          [worthV (lotUnits (journal.books s).holdings taxable (sleeve 0)) q0,
           worthV (lotUnits (journal.books s).holdings taxable (sleeve 1)) q1]).map fun r =>
          (r.2, (worthV (lotUnits (journal.books s).holdings taxable (sleeve 0)) q0).getD 0,
            (worthV (lotUnits (journal.books s).holdings taxable (sleeve 1)) q1).getD 0)
      | _, _ => none := by
  have h0 := seam 0
  have h1 := seam 1
  simp only [Fin.val_zero, Fin.val_one] at h0 h1
  unfold receiptAt
  rw [found]
  cases payingAt rates quote 0 <;> cases payingAt rates quote 1 <;> simp only [ite_true, h0, h1]

/-! ## 7. At the types the proved books use

The books of the proved crate (`RustSpecBooks`) name accounts by `Acct`, people and securities
by numbers and have two countries; the ledger's ghost state at those types is `RustGhost`. The
ledger's accounts past its count hold no cash there, as `Represents` requires. -/

/-- The ghost state at the types of `RustSpecBooks`. -/
abbrev RustGhost (W : Type) := Ghost (Fin 2) ℕ ℕ W (Usize.max + 1)

/-- The lots book of a `RustGhost` is a `RustSpecBooks 2 W`. -/
example (W : Type) (s : RustGhost W) : RustSpecBooks 2 W := s.lots

/-- The growth contract at the types of the proved books. -/
theorem rust_grow_preserves {W : Type} (s : RustGhost W) (taxable : Usize)
    (units quote : Array U64 2#usize) (rates : books.postings.Rates) (weights : books.year.Weights)
    (before after : U64) :
    Preserves journal.appends s (s.grow taxable units quote rates weights before after) :=
  Ghost.grow_preserves s taxable units quote rates weights before after

/-! ## 8. Wages and income: phases that post nothing -/

/-- A month's gross pay: `ledger.record_pay` on the pay groups. It changes only `pay.total`, each
owner's pay of the tax year in the two currencies (the pay is a fact for the tax engine, not
money moving between accounts), and posts nothing. -/
def Ghost.recordPay (s : Ghost J P Sec W N) (cents : Array (Array U64 2#usize) 2#usize) (fx : U64) :
    Result (core.result.Result Unit books.postings.Fault × Ghost J P Sec W N) := do
  let (r, pay') ← books.ledger.record_pay s.pay cents fx
  Result.ok (r, { s with pay := pay' })

/-- A month's income facts: `ledger.record_income` on the annual figures. It changes only
`annual.withheld`, `annual.leave` and `annual.benefits` (the year's withholding, leave pay and
benefits, for the tax engine) and posts nothing: income enters the accounts only in `pay`. -/
def Ghost.recordIncome (s : Ghost J P Sec W N) (facts : Array books.ledger.Facts 2#usize) (fx : U64) :
    Result (core.result.Result (Array U64 2#usize) books.postings.Fault × Ghost J P Sec W N) := do
  let (r, annual') ← books.ledger.record_income s.annual facts fx
  Result.ok (r, { s with annual := annual' })

/-- A phase that changed only the pay and income figures. -/
def OnlyFigures (s s' : Ghost J P Sec W N) : Prop :=
  s'.cash = s.cash ∧ s'.tallies = s.tallies ∧ s'.lots = s.lots ∧ s'.posted = s.posted

theorem Ghost.recordPay_figures (s : Ghost J P Sec W N) (cents : Array (Array U64 2#usize) 2#usize)
    (fx : U64) : Preserves (fun a b => OnlyFigures a b ∧ b.annual = a.annual) s (s.recordPay cents fx) := by
  intro value closing h
  unfold Ghost.recordPay at h
  obtain ⟨⟨r, pay'⟩, -, hh⟩ := bind_returned h
  have hcl := (Prod.mk.inj (Result.ok_injective hh)).2
  subst hcl
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

theorem Ghost.recordIncome_figures (s : Ghost J P Sec W N) (facts : Array books.ledger.Facts 2#usize)
    (fx : U64) : Preserves (fun a b => OnlyFigures a b ∧ b.pay = a.pay) s (s.recordIncome facts fx) := by
  intro value closing h
  unfold Ghost.recordIncome at h
  obtain ⟨⟨r, annual'⟩, -, hh⟩ := bind_returned h
  have hcl := (Prod.mk.inj (Result.ok_injective hh)).2
  subst hcl
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- A phase that changed only the figures leaves the denoted books and the entries as they were. -/
theorem OnlyFigures.unchanged [DecidableEq J] {s s' : Ghost J P Sec W N} (h : OnlyFigures s s') :
    journal.unchanged s s' := by
  obtain ⟨hc, -, hl, hp⟩ := h
  exact ⟨by simp [journal, hc, hl], by simp [journal, hp]⟩

/-- Wages append nothing, whatever the phase returns, a refusal included: the books and the
entries are unchanged, so the journal appends (the empty list). -/
theorem Ghost.recordPay_preserves [DecidableEq J] (s : Ghost J P Sec W N)
    (cents : Array (Array U64 2#usize) 2#usize) (fx : U64) :
    Preserves journal.appends s (s.recordPay cents fx) := fun v c h =>
  journal.appends_of_unchanged (Ghost.recordPay_figures s cents fx v c h).1.unchanged

/-- Income appends nothing, whatever the phase returns, a refusal included. -/
theorem Ghost.recordIncome_preserves [DecidableEq J] (s : Ghost J P Sec W N)
    (facts : Array books.ledger.Facts 2#usize) (fx : U64) :
    Preserves journal.appends s (s.recordIncome facts fx) := fun v c h =>
  journal.appends_of_unchanged (Ghost.recordIncome_figures s facts fx v c h).1.unchanged

end Merrillfront.Simulator.Ledger.Journal
