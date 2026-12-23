module

public import Merrillfront.Simulator.Ledger.Posts
public import Merrillfront.Simulator.Step.Parts
public import Merrillfront.Simulator.Ledger.TieBasket

/-!
# Executing a listed order

`ledger::execute` carries out an order that is already decided: the sheltered accounts trade the
plan's cents (`trade`, with the taxable account's row zero), the taxable account sells the lots the
order lists, stocks then bonds, each list in one pass over the sleeve's lots (`sell_picks`), pays the
fee from its cash, and buys the order's whole units, bonds then stocks (`buy_whole`). The first
fault ends it and what was done stands.

The order is arbitrary here: nothing below says how it was chosen.

The taxable lots are reached through the trait `Lots`. `ListedJournal` says, as a `Prop` of
hypotheses to be proved of the real lots, what the two calls of a listed order do to lots in the
invariant; the plan's trades do not reach the lots. `execute_spec` is the one
statement of the order under it: the order returns, the lots keep the invariant, the entries of
every step replay on the books (`Posts`), an order carried out conserves cash and units
(`ExecuteOk`), and in the taxable account it posts, entry by entry, the pieces of its sales, its fee
and its purchases (`Runs`). An order whose every part fits is carried out (`execute_returns`): its
trades go through, its listed sales are met, its cash covers the fee and the purchases fit
(`BuyFits`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Execute

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger.Posts

variable {J P Sec W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} {L : Type}

/-! ## 1. What an order assumes of the taxable lots -/

/-- What whole `units` at `quote` cost with their `charge` (the broker's commission and the spread):
nothing for no units, else their worth and the charge. -/
def costV (units quote charge : ℕ) : Option ℕ :=
  if units = 0 then some 0 else (worthV units quote).map (· + charge)

/-- The security of the block in slot `slot` of the account `a` of the books `b`, if it holds one:
what a sale out of that slot sells (`Household.sold`). -/
def blockSec (b : Books J P (Fin N) Sec W) (a : Fin N) (slot : ℕ) : Option Sec :=
  ((b.holdings.lots a)[slot]?.join).map (·.security)

/-- The shares the pieces `l` sell of the security `sec`, their blocks read in the account `a` of
the books `b`. -/
def secShares (b : Books J P (Fin N) Sec W) (a : Fin N) (sec : Sec) (l : List Piece) : ℕ :=
  ((l.filter fun p => blockSec b a p.slot = some sec).map (·.shares)).sum

/-- What `take` shares of an order of `n` shares at the price `q` are paid after `before` of its
shares, the order bearing the charge `c`, as the specification pays a sale (`Household.sale`): what
the shares sold through them are worth less what those before them were, less the part of the
charge they bear. -/
def specPart (q c n before take : ℕ) : ℕ :=
  (Share.value (before + take) q - Share.value before q) -
    (Household.borne c n (before + take) q - Household.borne c n before q)

/-- **Pieces priced as the specification prices a basket's sales**, their blocks read in the
account `a` of the books `b`, at the price `q`, each security's order bearing the charge `charge`:
each piece sells from a block of a security `InS` admits, and is paid its part of the order of
that security, after the shares the pieces before it sell of it, the order being all the shares the
pieces sell of it. -/
def PiecesPriced (b : Books J P (Fin N) Sec W) (a : Fin N) (q : ℕ) (charge : Sec → ℕ) (InS : Sec → Prop)
    (pieces : List Piece) : Prop :=
  ∀ pre p post, pieces = pre ++ p :: post → ∃ sec, InS sec ∧ blockSec b a p.slot = some sec ∧
    p.proceeds = specPart q (charge sec) (secShares b a sec pieces) (secShares b a sec pre) p.shares

/-- The contract of the taxable lots for a listed order. For lots in the invariant and a sleeve
among the two:

* `listed_entries`: the listed sale returns, met (`some paid`) or not (`none`), and keeps the
  invariant. The sleeve holds `sold` units fewer and the other sleeve is unchanged. For any books `b`
  reading the lots, and however the countries count the proceeds (`exchange`), there are pieces, of
  `sold` shares together, whose entries (one `sell` per piece) replay on `b` to books reading the
  lots after, the taxable account's cash more by the pieces'
  proceeds and the other accounts' cash as it was. When the sale is met the proceeds add up to
  exactly `paid`, and when the picks are priced as `M.Priced` says, each piece is paid as the
  specification pays a sale (`PiecesPriced`), and they sell the picks' lots (`Spec.Picked`). A sale
  that is not met keeps what it sold: its pieces
  are posted all the same.
* `units_entries`: the purchase of whole units returns and keeps the invariant; the other sleeve is
  unchanged. A refusal leaves the sleeve's units and every books' reading as they were. Otherwise
  the sleeve holds exactly the units more, and for books `b` reading the lots whose taxable cash
  covers what the units cost (`costV`: their worth and their charge), the purchase is one
  `acquire` of exactly the units for exactly that cost, dated on the lots' day and counted in each
  country as the lots count it (`M.day`, `M.counted`), the taxable account's cash that much less
  and the other accounts' cash as it was.

A lots implementation that pays a cent the pieces do not show, or adds a unit not asked for,
violates it. -/
structure ListedJournal (I : books.postings.Lots L) (U : L → ℕ → ℕ) (M : Spec J P Sec W N L) :
    Prop where
  listed_entries : ∀ lots, M.LInv lots → ∀ (s : Usize) (picks : Slice books.lots.Pick) (q : U64)
    (hs : s.val < 2),
    ∃ (o : Option U64) (lots' : L) (sold : ℕ),
      I.sell_listed lots s picks q = Result.ok (o, lots') ∧ M.LInv lots' ∧
      U lots' s.val + sold = U lots s.val ∧ (∀ t, t < 2 → t ≠ s.val → U lots' t = U lots t) ∧
      M.day lots' = M.day lots ∧ M.counted lots' = M.counted lots ∧
      M.rowsExchange lots' = M.rowsExchange lots ∧
      (∀ t, t < 2 → t ≠ s.val → ∀ picks' q' charge, M.Priced lots t picks' q' charge →
        M.Priced lots' t picks' q' charge) ∧
      ∀ (exchange : J → ℕ → ℕ) (b : Books J P (Fin N) Sec W), M.Rep lots b →
        ∃ (pieces : List Piece) (b' : Books J P (Fin N) Sec W) (k : _),
          (pieces.map (·.shares)).sum = sold ∧
          (∀ paid, o = some paid → (pieces.map (·.proceeds)).sum = paid.val) ∧
          (∀ charge, M.Priced lots s.val picks q.val charge → o.isSome →
            PiecesPriced b M.taxable q.val charge (M.InSleeve ⟨s.val, hs⟩) pieces) ∧
          (o.isSome → M.Picked lots s.val picks b (pieces.map fun p => (p.slot, p.shares))) ∧
          (∀ date : Date, date.days = M.day lots → M.SoldRows lots lots'
            (TieBasket.salesSold date (M.rowsExchange lots) (asSells M.taxable pieces) b)) ∧
          b.run (sellOps M.taxable exchange pieces) = some (b', k) ∧ M.Rep lots' b' ∧
          b'.holdings.cash M.taxable = b.holdings.cash M.taxable + (pieces.map (·.proceeds)).sum ∧
          ∀ a, a ≠ M.taxable → b'.holdings.cash a = b.holdings.cash a
  /-- A list of no picks is met: the sale answers no cents, and the lots keep the invariant. -/
  listed_none : ∀ lots, M.LInv lots → ∀ (s : Usize) (picks : Slice books.lots.Pick) (q : U64),
    s.val < 2 → picks.val = [] →
      ∃ lots', I.sell_listed lots s picks q = Result.ok (some 0#u64, lots') ∧ M.LInv lots'
  units_entries : ∀ lots, M.LInv lots → ∀ (s : Usize) (units q charge : U64) (hs : s.val < 2),
    ∃ (r : core.result.Result Unit Str) (lots' : L),
      I.buy_units lots s units q charge = Result.ok (r, lots') ∧ M.LInv lots' ∧
      (∀ t, t < 2 → t ≠ s.val → U lots' t = U lots t) ∧
      M.day lots' = M.day lots ∧ M.counted lots' = M.counted lots ∧
      M.rowsExchange lots' = M.rowsExchange lots ∧ M.SoldRows lots lots' (fun _ => []) ∧
      (∀ why, r = core.result.Result.Err why → U lots' s.val = U lots s.val) ∧
      (r = core.result.Result.Ok () → U lots' s.val = U lots s.val + units.val) ∧
      ∀ b : Books J P (Fin N) Sec W, M.Rep lots b →
        (∀ why, r = core.result.Result.Err why → M.Rep lots' b) ∧
        (r = core.result.Result.Ok () → ∀ cost, 0 < units.val →
          costV units.val q.val charge.val = some cost → cost ≤ b.holdings.cash M.taxable →
          ∃ (date : _) (c : _) (b' : Books J P (Fin N) Sec W) (k : _),
            date.days = M.day lots ∧ c = M.counted lots cost ∧
            b.run [Books.Op.acquire M.taxable (M.sleeve ⟨s.val, hs⟩) date units.val cost c] =
              some (b', k) ∧
            M.Rep lots' b' ∧ b'.holdings.cash M.taxable + cost = b.holdings.cash M.taxable ∧
            ∀ a, a ≠ M.taxable → b'.holdings.cash a = b.holdings.cash a)

/-! ## 2. The accounts and the books across a step -/

/-- From the accounts `A` to `A'` only account `tx`'s cash may have moved: there are as many
accounts, and the other accounts' cash and every account's sheltered units are as they were. -/
structure Frame (tx : ℕ) (A A' : List books.postings.Account) : Prop where
  len : A'.length = A.length
  cash : ∀ j, j ≠ tx → cashAt A' j = cashAt A j
  units : ∀ j s, unitsOf A' j s = unitsOf A j s

theorem Frame.refl (tx : ℕ) (A : List books.postings.Account) : Frame tx A A :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Frame.trans {tx : ℕ} {A B C : List books.postings.Account} (h1 : Frame tx A B)
    (h2 : Frame tx B C) : Frame tx A C :=
  ⟨h2.len.trans h1.len, fun j hj => (h2.cash j hj).trans (h1.cash j hj),
    fun j s => (h2.units j s).trans (h1.units j s)⟩

/-- Replacing account `tx`'s cash moves only that. -/
theorem frame_set {A : List books.postings.Account} {tx : ℕ} {a : books.postings.Account} (c : U64)
    (h : A[tx]? = some a) :
    Frame tx A (A.set tx { a with cash := c }) ∧ cashAt (A.set tx { a with cash := c }) tx = c.val := by
  have hlt : tx < A.length := (List.getElem?_eq_some_iff.mp h).1
  refine ⟨⟨by simp, fun j hj => ?_, fun j s => ?_⟩, ?_⟩
  · simp [cashAt, List.getElem?_set_ne (Ne.symm hj)]
  · by_cases hj : j = tx
    · subst hj
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp h
      simp [unitsOf, unitsAt, hlt]
    · simp [unitsOf, List.getElem?_set_ne (Ne.symm hj)]
  · simp [cashAt, hlt]

/-- What a step of the ledger posts, from the accounts `A` and the real lots `lots` to `A'` and
`lots'`: on any books that agree with the former, entries replay to books that agree with the
latter. -/
def Posts (M : Spec J P Sec W N L) (A : alloc.vec.Vec books.postings.Account) (lots : L)
    (A' : alloc.vec.Vec books.postings.Account) (lots' : L) : Prop :=
  ∀ b : Books J P (Fin N) Sec W, Ties M b A lots → Posted M b A A' lots'

theorem Posts.refl {M : Spec J P Sec W N L} {A : alloc.vec.Vec books.postings.Account} {lots : L} :
    Posts M A lots A lots := fun _ hb => posted_refl hb

theorem Posts.trans {M : Spec J P Sec W N L} {A A1 A2 : alloc.vec.Vec books.postings.Account}
    {l l1 l2 : L} (h1 : Posts M A l A1 l1) (h2 : Posts M A1 l1 A2 l2) : Posts M A l A2 l2 := by
  intro b hb
  obtain ⟨e1, b1, k1, hr1, hT1, hl1⟩ := h1 b hb
  obtain ⟨e2, b2, k2, hr2, hT2, hl2⟩ := h2 b1 hT1
  exact ⟨e1 ++ e2, b2, k1 + k2, run_comp hr1 hr2, hT2, hl2.trans hl1⟩

private theorem stock_c : books.postings.STOCK.val = 0 := by simp [books.postings.STOCK]
private theorem bond_c : books.postings.BOND.val = 1 := by simp [books.postings.BOND]

/-- No units are worth nothing. -/
theorem worthV_zero (q : ℕ) : worthV 0 q = some 0 := by
  simp [worthV, ratioV, nearest, perCent]

/-- A withdrawal from the taxable account's cash, on books that agree with the ledger: one
`withdraw` of the cents, after which they agree again. -/
theorem withdraw_ties {M : Spec J P Sec W N L} {A A' : alloc.vec.Vec books.postings.Account}
    {lots : L} {tx : Usize} {a : books.postings.Account} {c : U64} {d : ℕ}
    (htax : tx.val = M.taxable.val) (hx : A.val[tx.val]? = some a) (hc : c.val + d = a.cash.val)
    (hset : A'.val = A.val.set tx.val { a with cash := c }) (b : Books J P (Fin N) Sec W)
    (hb : Ties M b A lots) :
    ∃ (b' : Books J P (Fin N) Sec W) (k : _), b.run [Books.Op.withdraw M.taxable d] = some (b', k) ∧
      Ties M b' A' lots := by
  have hlt : tx.val < A.val.length := (List.getElem?_eq_some_iff.mp hx).1
  have hcm : b.holdings.cash M.taxable = a.cash.val := by
    rw [hb.2.2]; simp [cashOf, ← htax, hx]
  refine ⟨withCash b (Function.update b.holdings.cash M.taxable (b.holdings.cash M.taxable - d)), 0 + 0,
    run_snoc (e := []) (k1 := 0) (by simp [Books.run]) (withdraw_step b _ _ (by omega)),
    ⟨hb.1, ?_, ?_⟩⟩
  · rw [M.rep_cash]; exact hb.2.1
  · funext j
    simp only [withCash_cash, hset, cashOf_set _ _ _ hlt]
    by_cases hj : j = M.taxable
    · subst hj; simp [htax, hcm]; omega
    · have : j.val ≠ tx.val := fun e => hj (Fin.ext (e.trans htax))
      simp [this, hj, hb.2.2]

/-- A withdrawal from the taxable account's cash, in the ledger and in the books: one `withdraw`
of the cents. -/
theorem withdraw_posts {M : Spec J P Sec W N L} {A A' : alloc.vec.Vec books.postings.Account}
    {lots : L} {tx : Usize} {a : books.postings.Account} {c : U64} {d : ℕ}
    (htax : tx.val = M.taxable.val) (hx : A.val[tx.val]? = some a) (hc : c.val + d = a.cash.val)
    (hset : A'.val = A.val.set tx.val { a with cash := c }) : Posts M A lots A' lots := by
  intro b hb
  obtain ⟨b', k, hr, hT⟩ := withdraw_ties htax hx hc hset b hb
  exact ⟨_, b', k, hr, hT, by simp [hset]⟩

/-- **The books agree with the ledger in the taxable account**: the lots are in the invariant, the
books read them, and the taxable account's cash is the ledger's. The other accounts' cash is not
read: an order's sheltered trades are tied to the books apart. -/
def TaxTies (M : Spec J P Sec W N L) (b : Books J P (Fin N) Sec W)
    (A : alloc.vec.Vec books.postings.Account) (lots : L) : Prop :=
  M.LInv lots ∧ M.Rep lots b ∧ b.holdings.cash M.taxable = cashAt A.val M.taxable.val

/-- A withdrawal from the taxable account's cash, on books that agree with the ledger there: one
`withdraw` of the cents, after which they agree again. -/
theorem withdraw_taxTies {M : Spec J P Sec W N L} {A A' : alloc.vec.Vec books.postings.Account}
    {lots : L} {tx : Usize} {a : books.postings.Account} {c : U64} {d : ℕ}
    (htax : tx.val = M.taxable.val) (hx : A.val[tx.val]? = some a) (hc : c.val + d = a.cash.val)
    (hset : A'.val = A.val.set tx.val { a with cash := c }) (b : Books J P (Fin N) Sec W)
    (hb : TaxTies M b A lots) :
    ∃ (b' : Books J P (Fin N) Sec W) (k : _), b.run [Books.Op.withdraw M.taxable d] = some (b', k) ∧
      TaxTies M b' A' lots := by
  have hlt : tx.val < A.val.length := (List.getElem?_eq_some_iff.mp hx).1
  have hcm : b.holdings.cash M.taxable = a.cash.val := by
    rw [hb.2.2]; simp [cashAt, ← htax, hx]
  refine ⟨withCash b (Function.update b.holdings.cash M.taxable (b.holdings.cash M.taxable - d)), 0 + 0,
    run_snoc (e := []) (k1 := 0) (by simp [Books.run]) (withdraw_step b _ _ (by omega)),
    ⟨hb.1, ?_, ?_⟩⟩
  · rw [M.rep_cash]; exact hb.2.1
  · show _ = cashOf A'.val M.taxable.val
    simp only [withCash_cash, hset, cashOf_set _ _ _ hlt]
    simp [htax, hcm]
    omega

/-! ## 3. The plan's trades -/

/-- `trade`, with its laws and its entries in one statement: the lots are not touched. -/
theorem trade_step {M : Spec J P Sec W N L}
    (accounts : alloc.vec.Vec books.postings.Account) (lots : L)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize))
    (hle : plan.val.length ≤ accounts.val.length) (hlN : accounts.val.length ≤ N) :
    books.postings.trade accounts quote plan ⦃ p =>
      (p.1 = .Ok () → TradeOk accounts quote plan p.2) ∧ Posts M accounts lots p.2 lots ⦄ := by
  obtain ⟨v, hv, hT⟩ := spec_ok_val (trade_laws accounts quote plan hle)
  rw [hv]
  apply (WP.spec_ok _).mpr
  refine ⟨hT, fun b hb => ?_⟩
  obtain ⟨v', hv', hP⟩ := spec_ok_val (trade_posts (M := M) lots accounts quote plan hle hlN b hb)
  rw [hv] at hv'
  obtain rfl := Result.ok_injective hv'
  exact hP

/-! ## 4. The listed sale of a sleeve -/

/-- What a step of the lots keeps, from `lots` to `lots'`, a sleeve `s` having traded: the day the
lots date their acquisitions on, what each country counts a purchase's cents as, and what the other
sleeve's lists are told of their prices. -/
def Keeps (M : Spec J P Sec W N L) (lots lots' : L) (s : ℕ) : Prop :=
  M.day lots' = M.day lots ∧ M.counted lots' = M.counted lots ∧ M.rowsExchange lots' = M.rowsExchange lots ∧
  ∀ t, t < 2 → t ≠ s → ∀ picks' q' charge, M.Priced lots t picks' q' charge → M.Priced lots' t picks' q' charge

/-- **What a listed sale carried out posts**, from the accounts `A` and lots `lots` to `A'` and
`lots'`, the list `picks` of the sleeve `s` met at the quote `q` and paying `paid`: on any books that
agree with the ledger before in the taxable account (`TaxTies`), however the countries count the
proceeds, one `sell` per piece, to books that agree with it after; the pieces are paid `paid`, and, when the picks are priced as
`M.Priced` says, as the specification pays a basket's sales; and they sell the picks' lots (`Spec.Picked`). -/
def SaleRuns (M : Spec J P Sec W N L) (A : alloc.vec.Vec books.postings.Account) (lots : L)
    (A' : alloc.vec.Vec books.postings.Account) (lots' : L) (s : Fin 2) (picks : Slice books.lots.Pick)
    (q paid : ℕ) : Prop :=
  ∀ b : Books J P (Fin N) Sec W, TaxTies M b A lots → ∀ exchange : J → ℕ → ℕ,
    ∃ (pieces : List Piece) (b' : Books J P (Fin N) Sec W) (k : _),
      b.run (sellOps M.taxable exchange pieces) = some (b', k) ∧ TaxTies M b' A' lots' ∧
      (pieces.map (·.proceeds)).sum = paid ∧
      (∀ charge, M.Priced lots s.val picks q charge → PiecesPriced b M.taxable q charge (M.InSleeve s) pieces) ∧
      M.Picked lots s.val picks b (pieces.map fun p => (p.slot, p.shares)) ∧
      ∀ date : Date, date.days = M.day lots → M.SoldRows lots lots'
        (TieBasket.salesSold date (M.rowsExchange lots) (asSells M.taxable pieces) b)

/-- The entries of a purchase of `units` of the sleeve `s` costing `cost`, dated `date` and counted
`c` in each country: nothing for no units, else one `acquire`. -/
def acquireOps (M : Spec J P Sec W N L) (s : Fin 2) (date : Date) (units cost : ℕ) (c : J → ℕ) :
    List (Books.Op J P (Fin N) Sec) :=
  if units = 0 then [] else [Books.Op.acquire M.taxable (M.sleeve s) date units cost c]

/-- **What a purchase carried out posts**, from the accounts `A` and lots `lots` to `A'` and `lots'`:
on any books that agree with the ledger before in the taxable account, dated on the lots' day and
counted as the lots count it, `acquireOps`, to books that agree with it after. -/
def BuyRuns (M : Spec J P Sec W N L) (A : alloc.vec.Vec books.postings.Account) (lots : L)
    (A' : alloc.vec.Vec books.postings.Account) (lots' : L) (s : Fin 2) (units cost : ℕ) : Prop :=
  ∀ b : Books J P (Fin N) Sec W, TaxTies M b A lots → ∀ date : Date, date.days = M.day lots →
    ∃ (b' : Books J P (Fin N) Sec W) (k : _),
      b.run (acquireOps M s date units cost (M.counted lots cost)) = some (b', k) ∧ TaxTies M b' A' lots'

/-- `sell_picks`, for every outcome it returns. The lots keep the invariant, the sleeve holds no
more units than it did and the other sleeve the same, only the taxable account's cash may have
moved, and the entries replay: the pieces of the lots sold, and for a sale that is refused (a list
not met, or cash that would not fit) a withdrawal of what the pieces paid, which the ledger did
not credit. A sale carried out credits the taxable account exactly what it returns. -/
theorem sell_picks_spec {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}
    (hj : ListedJournal I U M) (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots : L) (s : Usize) (picks : Slice books.lots.Pick) (q : U64) (hI : M.LInv lots)
    (htax : taxable.val = M.taxable.val) (ha : taxable.val < accounts.val.length) (hs : s.val < 2) :
    books.ledger.sell_picks I accounts taxable lots s picks q ⦃ p =>
      M.LInv p.2.2 ∧ Frame taxable.val accounts.val p.2.1.val ∧
      (∃ sold, U p.2.2 s.val + sold = U lots s.val) ∧
      (∀ t, t < 2 → t ≠ s.val → U p.2.2 t = U lots t) ∧
      Posts M accounts lots p.2.1 p.2.2 ∧ Keeps M lots p.2.2 s.val ∧
      ∀ paid, p.1 = .Ok paid →
        cashAt p.2.1.val taxable.val = cashAt accounts.val taxable.val + paid.val ∧
        (∃ o, I.sell_listed lots s picks q = .ok (o, p.2.2)) ∧
        SaleRuns M accounts lots p.2.1 p.2.2 ⟨s.val, hs⟩ picks q.val paid.val ⦄ := by
  unfold books.ledger.sell_picks
  obtain ⟨o, lots', sold, hcall, hinv, hsold, hoth, hday, hcnt, hrx, hpri, hent⟩ :=
    hj.listed_entries lots hI s picks q hs
  have keeps : Keeps M lots lots' s.val := ⟨hday, hcnt, hrx, hpri⟩
  rw [hcall]
  simp only [bind_ok]
  have hN : taxable.val < N := by rw [htax]; exact M.taxable.isLt
  have hTf : (⟨taxable.val, hN⟩ : Fin N) = M.taxable := Fin.ext htax
  -- the books after the pieces, for any books before
  have pieces : ∀ b : Books J P (Fin N) Sec W, Ties M b accounts lots →
      ∃ (d : ℕ) (e : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k : _),
        (∀ paid, o = some paid → d = paid.val) ∧ b.run e = some (b', k) ∧ M.Rep lots' b' ∧
        b'.holdings.cash = Function.update b.holdings.cash ⟨taxable.val, hN⟩
          (b.holdings.cash ⟨taxable.val, hN⟩ + d) := by
    intro b hb
    obtain ⟨ps, b', k, -, hpaid, -, -, -, hrun, hrep', hcT, hothc⟩ := hent (fun _ x => x) b hb.2.1
    refine ⟨_, _, b', k, hpaid, hrun, hrep', ?_⟩
    funext j
    by_cases hjt : j = M.taxable
    · subst hjt; rw [hTf]; simpa using hcT
    · rw [hTf, Function.update_of_ne hjt]; exact hothc j hjt
  have refused : Posts M accounts lots accounts lots' := by
    intro b hb
    obtain ⟨d, e, b', k, -, hrun, hrep', hc1⟩ := pieces b hb
    exact refund_posted hrun hinv hrep' hb.2.2 hc1 rfl (fun _ => rfl)
  cases o with
  | none =>
    apply (WP.spec_ok _).mpr
    exact ⟨hinv, Frame.refl _ _, ⟨sold, hsold⟩, hoth, refused, keeps, fun paid h => by cases h⟩
  | some paid =>
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step with alloc.vec.Vec.index_usize_spec accounts taxable ha as ⟨a1, ha1⟩
    have hx : accounts.val[taxable.val]? = some a1 := by
      rw [ha1]; simp [List.getElem?_eq_getElem ha]
    simp only [lift, bind_ok]
    have h := U64.checked_add_bv_spec a1.cash paid
    cases eq : a1.cash.checked_add paid with
    | none =>
      apply (WP.spec_ok _).mpr
      exact ⟨hinv, Frame.refl _ _, ⟨sold, hsold⟩, hoth, refused, keeps, fun paid h => by cases h⟩
    | some v =>
      rw [eq] at h
      have hv : v.val = a1.cash.val + paid.val := h.2.1
      apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec accounts taxable ha)
      rintro ⟨a2, back⟩ ⟨ha2, hback⟩
      have ha2' : a2 = a1 := by rw [ha2]; simpa [List.getElem?_eq_getElem ha] using hx
      subst ha2'
      have hset : (back { a2 with cash := v }).val =
          accounts.val.set taxable.val { a2 with cash := v } := by
        rw [hback]; simp [alloc.vec.Vec.set_val_eq]
      apply (WP.spec_ok _).mpr
      obtain ⟨hF, hcv⟩ := frame_set v hx
      refine ⟨hinv, by rw [hset]; exact hF, ⟨sold, hsold⟩, hoth, fun b hb => ?_, keeps, fun p hp => ?_⟩
      · obtain ⟨d, e, b', k, hd, hrun, hrep', hc1⟩ := pieces b hb
        exact credit_posted hrun hinv hrep' hb.2.2 hc1 rfl (fun _ => rfl) ha hx
          (by rw [hd paid rfl]; exact hv) hset
      · injection hp with hp
        subst hp
        have hcash' : cashAt (back { a2 with cash := v }).val taxable.val =
            cashAt accounts.val taxable.val + paid.val := by
          rw [hset, hcv, hv]; simp [cashAt, hx]
        refine ⟨hcash', rfl, fun b hb exchange => ?_⟩
        obtain ⟨ps, b', k, -, hpaid, hpr, hpk, hsr, hrun, hrep', hcT, -⟩ := hent exchange b hb.2.1
        refine ⟨ps, b', k, hrun, ⟨hinv, hrep', ?_⟩, hpaid paid rfl, fun charge pr => hpr charge pr rfl,
          hpk rfl, hsr⟩
        have hcT' : b'.holdings.cash M.taxable = b.holdings.cash M.taxable + (ps.map (·.proceeds)).sum := by
          simpa using hcT
        rw [hcT', hb.2.2, hpaid paid rfl, ← htax, hcash']

/-- **A listed sale of no picks returns and leaves the accounts**: the sale answers no cents, so the
accounts are as they were, and the lots keep the invariant. -/
theorem sell_picks_none {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}
    (hj : ListedJournal I U M) (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots : L) (s : Usize) (picks : Slice books.lots.Pick) (q : U64) (hI : M.LInv lots)
    (ha : taxable.val < accounts.val.length) (hs : s.val < 2) (none : picks.val = []) :
    books.ledger.sell_picks I accounts taxable lots s picks q ⦃ p =>
      p.1 = .Ok 0#u64 ∧ p.2.1 = accounts ∧ M.LInv p.2.2 ⦄ := by
  unfold books.ledger.sell_picks
  obtain ⟨lots', hcall, hinv⟩ := hj.listed_none lots hI s picks q hs none
  rw [hcall]
  simp only [bind_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  step with alloc.vec.Vec.index_usize_spec accounts taxable ha as ⟨a1, ha1⟩
  simp only [lift, bind_ok]
  have h := U64.checked_add_bv_spec a1.cash 0#u64
  cases eq : a1.cash.checked_add 0#u64 with
  | none =>
    exfalso
    rw [eq] at h
    scalar_tac
  | some v =>
    rw [eq] at h
    have hv : v = a1.cash := by scalar_tac
    apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec accounts taxable ha)
    rintro ⟨a2, back⟩ ⟨ha2, hback⟩
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, ?_, hinv⟩
    have e : { a2 with cash := v } = a2 := by rw [hv, ha2, ← ha1]
    rw [e, hback, ha2]
    show accounts.set taxable _ = accounts
    apply alloc.vec.Vec.ext
    simp [alloc.vec.Vec.set_val_eq]

/-- **`sell_picks` returns when the sale is met and its cash fits**: the lots meet the list, paying
`paid`, and the taxable account's cash with it fits `u64`. -/
theorem sell_picks_returns (I : books.postings.Lots L) (accounts : alloc.vec.Vec books.postings.Account)
    (taxable : Usize) (lots : L) (s : Usize) (picks : Slice books.lots.Pick) (q paid : U64) (lots' : L)
    (ha : taxable.val < accounts.val.length)
    (met : I.sell_listed lots s picks q = Result.ok (some paid, lots'))
    (fits : cashAt accounts.val taxable.val + paid.val ≤ top) :
    books.ledger.sell_picks I accounts taxable lots s picks q ⦃ p => p.1 = .Ok paid ⦄ := by
  unfold books.ledger.sell_picks
  rw [met]
  simp only [bind_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  step with alloc.vec.Vec.index_usize_spec accounts taxable ha as ⟨a1, ha1⟩
  have hx : accounts.val[taxable.val]? = some a1 := by
    rw [ha1]; simp [List.getElem?_eq_getElem ha]
  have hc : a1.cash.val + paid.val ≤ U64.max := by
    rw [← top_eq]; simpa [cashAt, hx] using fits
  simp only [lift, bind_ok]
  have h := U64.checked_add_bv_spec a1.cash paid
  cases eq : a1.cash.checked_add paid with
  | none => rw [eq] at h; simp at h; omega
  | some v =>
    apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec accounts taxable ha)
    rintro ⟨a2, back⟩ -
    exact (WP.spec_ok _).mpr rfl

/-! ## 5. The purchase of whole units -/

/-- `buy_whole`, for every outcome it returns. The lots keep the invariant, the other sleeve holds
what it did, only the taxable account's cash may have moved, and the entries replay: nothing for no
units or a refusal, else one `acquire`. A purchase carried out returns exactly what the units are
worth at the quote and the broker's charge (`costV`), takes exactly that from the taxable
account's cash, and adds exactly the units to the sleeve. -/
theorem buy_whole_spec {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}
    (hj : ListedJournal I U M) (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots : L) (s : Usize) (units q charge : U64) (hI : M.LInv lots)
    (htax : taxable.val = M.taxable.val) (ha : taxable.val < accounts.val.length) (hs : s.val < 2) :
    books.ledger.buy_whole I accounts taxable lots s units q charge ⦃ p =>
      M.LInv p.2.2 ∧ Frame taxable.val accounts.val p.2.1.val ∧
      (∀ t, t < 2 → t ≠ s.val → U p.2.2 t = U lots t) ∧
      Posts M accounts lots p.2.1 p.2.2 ∧ M.day p.2.2 = M.day lots ∧ M.counted p.2.2 = M.counted lots ∧
      M.rowsExchange p.2.2 = M.rowsExchange lots ∧ M.SoldRows lots p.2.2 (fun _ => []) ∧
      ∀ cost, p.1 = .Ok cost → costV units.val q.val charge.val = some cost.val ∧
        cashAt p.2.1.val taxable.val + cost.val = cashAt accounts.val taxable.val ∧
        U p.2.2 s.val = U lots s.val + units.val ∧
        BuyRuns M accounts lots p.2.1 p.2.2 ⟨s.val, hs⟩ units.val cost.val ⦄ := by
  unfold books.ledger.buy_whole
  split
  · rename_i hz
    apply (WP.spec_ok _).mpr
    refine ⟨hI, Frame.refl _ _, fun _ _ _ => rfl, Posts.refl, rfl, rfl, rfl, M.sold_refl _, fun cost hc => ?_⟩
    injection hc with hc
    subst hc
    have hz' : units.val = 0 := by simp [hz]
    refine ⟨by simp [hz, costV], by simp, by simp [hz'], fun b hb date _ => ⟨b, 0, ?_, hb⟩⟩
    simp [acquireOps, hz', Books.run]
  · rename_i hz
    have hpos : 0 < units.val := by
      rcases Nat.eq_zero_or_pos units.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hz
      · exact h
    apply WP.spec_bind (Merrillfront.Simulator.Ledger.worth_spec units q)
    intro o ho
    cases o with
    | none =>
      apply (WP.spec_ok _).mpr
      exact ⟨hI, Frame.refl _ _, fun _ _ _ => rfl, Posts.refl, rfl, rfl, rfl, M.sold_refl _, fun cost hc => by cases hc⟩
    | some worth =>
      simp only [Option.map_some] at ho
      simp only [lift, bind_ok]
      have added := U64.checked_add_bv_spec worth charge
      cases hadd : U64.checked_add worth charge with
      | none =>
        apply (WP.spec_ok _).mpr
        exact ⟨hI, Frame.refl _ _, fun _ _ _ => rfl, Posts.refl, rfl, rfl, rfl, M.sold_refl _, fun cost hc => by cases hc⟩
      | some cost =>
        rw [hadd] at added
        have hcost : costV units.val q.val charge.val = some cost.val := by
          have : units.val ≠ 0 := by omega
          simp only [costV, this, ↓reduceIte, ← ho, Option.map_some]
          rw [added.2.1]
        simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
        step with alloc.vec.Vec.index_usize_spec accounts taxable ha as ⟨a1, ha1⟩
        have hx : accounts.val[taxable.val]? = some a1 := by
          rw [ha1]; simp [List.getElem?_eq_getElem ha]
        split
        · apply (WP.spec_ok _).mpr
          exact ⟨hI, Frame.refl _ _, fun _ _ _ => rfl, Posts.refl, rfl, rfl, rfl, M.sold_refl _, fun cost hc => by cases hc⟩
        · rename_i hlt
          have hle : cost.val ≤ a1.cash.val := by
            by_contra h; exact hlt ((UScalar.lt_equiv _ _).2 (by omega))
          obtain ⟨r, lots', hcall, hinv, hoth, hday, hcnt, hrx, hsr, hErr, hOk, hent⟩ :=
            hj.units_entries lots hI s units q charge hs
          rw [hcall]
          simp only [bind_ok]
          cases r with
          | Err why =>
            apply (WP.spec_ok _).mpr
            refine ⟨hinv, Frame.refl _ _, hoth, fun b hb => ?_, hday, hcnt, hrx, hsr, fun c hc => by cases hc⟩
            exact posted_refl ⟨hinv, (hent b hb.2.1).1 why rfl, hb.2.2⟩
          | Ok u =>
            apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec accounts taxable ha)
            rintro ⟨a2, back⟩ ⟨ha2, hback⟩
            have ha2' : a2 = a1 := by rw [ha2]; simpa [List.getElem?_eq_getElem ha] using hx
            subst ha2'
            step as ⟨i, hi⟩
            have hset : (back { a2 with cash := i }).val =
                accounts.val.set taxable.val { a2 with cash := i } := by
              rw [hback]; simp [alloc.vec.Vec.set_val_eq]
            obtain ⟨hF, hcv⟩ := frame_set i hx
            refine ⟨hinv, by rw [hset]; exact hF, hoth, fun b hb => ?_, hday, hcnt, hrx, hsr, fun c hc => ?_⟩
            · have hcm : b.holdings.cash M.taxable = a2.cash.val := by
                rw [hb.2.2]; simp [cashOf, ← htax, hx]
              obtain ⟨date, c, b', k, -, -, hrun, hrep', hcT, hothc⟩ :=
                (hent b hb.2.1).2 rfl cost.val hpos hcost (by omega)
              refine ⟨_, b', k, hrun, ⟨hinv, hrep', ?_⟩, by simp [hset]⟩
              funext j
              rw [hset, cashOf_set _ _ _ ha]
              by_cases hjt : j = M.taxable
              · subst hjt
                simp [htax, hi]
                omega
              · have : j.val ≠ taxable.val := fun e => hjt (Fin.ext (e.trans htax))
                simp only [this, ite_false]
                rw [hothc j hjt, hb.2.2]
            · injection hc with hc
              subst hc
              refine ⟨hcost, ?_, hOk rfl, fun b hb date hdate => ?_⟩
              · rw [hset, hcv]
                simp [cashAt, hx, hi]
                omega
              · have hcm : b.holdings.cash M.taxable = a2.cash.val := by
                  rw [hb.2.2]; simp [cashAt, ← htax, hx]
                obtain ⟨date0, c, b', k, hd0, hc0, hrun, hrep', hcT, hothc⟩ :=
                  (hent b hb.2.1).2 rfl cost.val hpos hcost (by omega)
                obtain rfl : date = date0 := Date.days_injective (hdate.trans hd0.symm)
                subst hc0
                refine ⟨b', k, by simpa [acquireOps, Nat.pos_iff_ne_zero.mp hpos] using hrun, hinv, hrep', ?_⟩
                show _ = cashOf _ M.taxable.val
                rw [hset, cashOf_set _ _ _ ha]
                simp [htax, hi]
                omega

/-- **A purchase of whole units that fits** the cash `cash`: no units, or units whose cost (`costV`:
their worth and their charge) the cash covers and which the lots take (`buy_units` returns `Ok`);
then `next` holds of the lots after and the cash left. -/
def BuyFits (I : books.postings.Lots L) (lots : L) (s : Usize) (units q charge : U64) (cash : ℕ)
    (next : L → ℕ → Prop) : Prop :=
  (units.val = 0 ∧ next lots cash) ∨
  ∃ cost lots', 0 < units.val ∧ costV units.val q.val charge.val = some cost ∧ cost ≤ cash ∧
    I.buy_units lots s units q charge = Result.ok (.Ok (), lots') ∧ next lots' (cash - cost)

/-- **`buy_whole` returns when the purchase fits** the taxable account's cash (`BuyFits`), to lots
of which `next` holds with the cash left. -/
theorem buy_whole_returns (I : books.postings.Lots L) (accounts : alloc.vec.Vec books.postings.Account)
    (taxable : Usize) (lots : L) (s : Usize) (units q charge : U64) (ha : taxable.val < accounts.val.length)
    (next : L → ℕ → Prop) (fits : BuyFits I lots s units q charge (cashAt accounts.val taxable.val) next) :
    books.ledger.buy_whole I accounts taxable lots s units q charge ⦃ p => ∃ c, p.1 = .Ok c ∧
      ((units.val = 0 ∧ next p.2.2 (cashAt accounts.val taxable.val)) ∨
        ∃ cost, costV units.val q.val charge.val = some cost ∧
          next p.2.2 (cashAt accounts.val taxable.val - cost)) ⦄ := by
  unfold books.ledger.buy_whole
  split
  · rename_i hz
    have hz' : units.val = 0 := by simp [hz]
    rcases fits with ⟨-, hn⟩ | ⟨cost, lots', hpos, -⟩
    · exact (WP.spec_ok _).mpr ⟨_, rfl, .inl ⟨hz', hn⟩⟩
    · omega
  rename_i hz
  have hz' : units.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq (by simpa using h))
  rcases fits with ⟨h0, -⟩ | ⟨cost, lots', -, hcost, hcash, hcall, hn⟩
  · exact absurd h0 hz'
  have htop : cost ≤ U64.max := by
    have : cashAt accounts.val taxable.val ≤ U64.max := by
      unfold cashAt
      cases accounts.val[taxable.val]? with
      | none => simp
      | some x => simp only [Option.map_some, Option.getD_some]; scalar_tac
    omega
  apply WP.spec_bind (Merrillfront.Simulator.Ledger.worth_spec units q)
  intro o ho
  have hw : ∃ w, worthV units.val q.val = some w ∧ w + charge.val = cost := by
    simp only [costV, hz', ↓reduceIte, Option.map_eq_some_iff] at hcost
    exact hcost
  obtain ⟨w, hw, hwc⟩ := hw
  cases o with
  | none => rw [← ho] at hw; cases hw
  | some worth =>
    simp only [Option.map_some, hw, Option.some.injEq] at ho
    simp only [lift, bind_ok]
    have added := U64.checked_add_bv_spec worth charge
    cases hadd : U64.checked_add worth charge with
    | none => rw [hadd] at added; simp at added; omega
    | some c =>
      rw [hadd] at added
      have hc : c.val = cost := by have := added.2.1; omega
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      step with alloc.vec.Vec.index_usize_spec accounts taxable ha as ⟨a1, ha1⟩
      have hx : accounts.val[taxable.val]? = some a1 := by
        rw [ha1]; simp [List.getElem?_eq_getElem ha]
      have hle : c.val ≤ a1.cash.val := by
        rw [hc]; simpa [cashAt, hx] using hcash
      split
      · rename_i hlt; exact absurd ((UScalar.lt_equiv _ _).1 hlt) (by omega)
      rw [hcall]
      simp only [bind_ok]
      apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec accounts taxable ha)
      rintro ⟨a2, back⟩ ⟨ha2, -⟩
      have ha2' : a2 = a1 := by rw [ha2]; simpa [List.getElem?_eq_getElem ha] using hx
      subst ha2'
      step as ⟨i, hi⟩
      exact ⟨_, rfl, .inr ⟨cost, hcost, hn⟩⟩

/-! ## 6. The order -/

/-- The order's plan is one `execute` carries out: no longer than the accounts, and with the
taxable account's row zero when it has one (the taxable account trades by the order's lists). -/
def OrderFits (taxable : Usize) (accounts : alloc.vec.Vec books.postings.Account)
    (order : books.ledger.Order) : Prop :=
  order.plan.val.length ≤ accounts.val.length ∧
  (taxable.val < order.plan.val.length →
    planAt order.plan taxable.val 0 = 0 ∧ planAt order.plan taxable.val 1 = 0)

/-- What an order carried out did, from the accounts `accounts` and lots `lots` to `A'` and `lots'`,
returning `ex` (the cents each sleeve's listed sale paid and each sleeve's purchase cost):

* the plan fits, its trades returned the accounts `A1` and are as `trade_laws` says (`TradeOk`): the
  sheltered accounts trade there, and nowhere else, and the lots are not touched;
* after them only the taxable account's cash moved: the accounts are as many, the other accounts'
  cash and every account's sheltered units are as the trades left them;
* cash is conserved in the taxable account: its cash after, with the fee and what the purchases
  cost, is its cash before with what the listed sales paid;
* each purchase cost exactly what its units are worth at the sleeve's quote;
* the lots' units of each sleeve are those before, less some units sold, with exactly the units
  bought. -/
def ExecuteOk (U : L → ℕ → ℕ) (taxable : Usize)
    (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (quote : Array U64 2#usize)
    (order : books.ledger.Order) (A' : alloc.vec.Vec books.postings.Account) (lots' : L)
    (ex : books.ledger.Executed) : Prop :=
  ∃ (A1 : alloc.vec.Vec books.postings.Account) (sold : ℕ → ℕ),
    OrderFits taxable accounts order ∧
    books.postings.trade accounts quote order.plan = .ok (.Ok (), A1) ∧
    TradeOk accounts quote order.plan A1 ∧
    A'.val.length = accounts.val.length ∧
    (∀ j, j ≠ taxable.val → cashAt A'.val j = cashAt A1.val j) ∧
    (∀ j s, unitsOf A'.val j s = unitsOf A1.val j s) ∧
    cashAt A'.val taxable.val + order.fee.val + (ex.bought.val[0]!.val + ex.bought.val[1]!.val) =
      cashAt accounts.val taxable.val + (ex.sold.val[0]!.val + ex.sold.val[1]!.val) ∧
    (∀ s < 2, costV order.buys.val[s]!.val (quoteAt quote s) order.charges.val[s]!.val =
      some ex.bought.val[s]!.val) ∧
    (∀ s < 2, U lots' s + sold s = U lots s + order.buys.val[s]!.val)

/-- **What an order carried out posts in the taxable account**, from the accounts `A` and the lots
`lots` to `A'` and `lots'`, returning `ex`: on any books that agree with the ledger before in the
taxable account (`TaxTies`), however the countries count the proceeds and on any date of the lots'
day, the pieces of the stock sale, then those of the bond sale, then the fee withdrawn, to books that
agree with the ledger there at the accounts `Amid` and the lots `lotsMid`; and from any books that
agree so, the purchase of the bonds and then of the stocks (`acquireOps`, counted as the lots count
them), to books that agree with the ledger after. The purchases are stated from any such books, so
that what an order does elsewhere (its sheltered purchases) may come between. When each sleeve's
picks are priced as `M.Priced` says, its pieces are paid as the specification pays a basket's sales,
their blocks read in the books before them. The stock sale's pieces sell its picks' lots in the
books before it, of the lots before (`Spec.Picked`); the bond sale's sell its picks' lots in the books
the stock sale leaves, of the lots the stock sale leaves (`lots1`, what `sell_listed` returns). -/
def Runs (M : Spec J P Sec W N L) (I : books.postings.Lots L) (A : alloc.vec.Vec books.postings.Account) (lots : L)
    (quote : Array U64 2#usize) (order : books.ledger.Order) (A' : alloc.vec.Vec books.postings.Account)
    (lots' : L) (ex : books.ledger.Executed) : Prop :=
  ∀ b : Books J P (Fin N) Sec W, TaxTies M b A lots → ∀ (exchange : J → ℕ → ℕ) (date : Date),
    date.days = M.day lots →
    ∃ (ps0 ps1 : List Piece) (b1 b2 b3 : Books J P (Fin N) Sec W) (k1 k2 k3 : J → P → Change)
      (Amid : alloc.vec.Vec books.postings.Account) (lotsMid : L),
      b.run (sellOps M.taxable exchange ps0) = some (b1, k1) ∧
      b1.run (sellOps M.taxable exchange ps1) = some (b2, k2) ∧
      b2.run [Books.Op.withdraw M.taxable order.fee.val] = some (b3, k3) ∧
      TaxTies M b3 Amid lotsMid ∧
      (∀ b3' : Books J P (Fin N) Sec W, TaxTies M b3' Amid lotsMid →
        ∃ (b4 b5 : Books J P (Fin N) Sec W) (k4 k5 : J → P → Change),
          b3'.run (acquireOps M 1 date order.buys.val[1]!.val ex.bought.val[1]!.val
            (M.counted lots ex.bought.val[1]!.val)) = some (b4, k4) ∧
          b4.run (acquireOps M 0 date order.buys.val[0]!.val ex.bought.val[0]!.val
            (M.counted lots ex.bought.val[0]!.val)) = some (b5, k5) ∧
          TaxTies M b5 A' lots') ∧
      (∀ charge, M.Priced lots 0 (alloc.vec.Vec.deref order.sales.val[0]!) (quoteAt quote 0) charge →
        PiecesPriced b M.taxable (quoteAt quote 0) charge (M.InSleeve 0) ps0) ∧
      (∀ charge, M.Priced lots 1 (alloc.vec.Vec.deref order.sales.val[1]!) (quoteAt quote 1) charge →
        PiecesPriced b1 M.taxable (quoteAt quote 1) charge (M.InSleeve 1) ps1) ∧
      M.Picked lots 0 (alloc.vec.Vec.deref order.sales.val[0]!) b (ps0.map fun p => (p.slot, p.shares)) ∧
      (∃ (o1 : Option U64) (lots1 : L),
        I.sell_listed lots books.postings.STOCK (alloc.vec.Vec.deref order.sales.val[0]!) quote.val[0]! =
          .ok (o1, lots1) ∧
        M.Picked lots1 1 (alloc.vec.Vec.deref order.sales.val[1]!) b1 (ps1.map fun p => (p.slot, p.shares))) ∧
      M.SoldRows lots lots' fun m => TieBasket.salesSold date (M.rowsExchange lots) (asSells M.taxable ps0) b m ++
        TieBasket.salesSold date (M.rowsExchange lots) (asSells M.taxable ps1) b1 m

/-- **`execute`, for every outcome it returns.** For lots in the invariant, a taxable index that is
the books' taxable account and one of the ledger's accounts, and accounts no more than the books':

* the order returns, the lots keep the invariant, the month is recorded, and of the cash only the
  accounts change;
* the entries of everything done replay (`Posts`): on any books that agree with the accounts and
  lots before, to books that agree with those after, whatever the outcome;
* an order carried out (`Ok`) is as `ExecuteOk` and `Runs` say;
* a plan that does not fit is refused with nothing but the month changed. -/
theorem execute_spec {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}
    (hj : ListedJournal I U M) (cash : books.ledger.Cash) (who : books.ledger.Who) (lots : L)
    (taxable month : Usize) (quote : Array U64 2#usize) (order : books.ledger.Order)
    (hI : M.LInv lots) (htax : taxable.val = M.taxable.val)
    (ha : taxable.val < cash.accounts.val.length) (hlN : cash.accounts.val.length ≤ N) :
    books.ledger.execute I cash who lots taxable month quote order ⦃ p =>
      M.LInv p.2.2.2 ∧ p.2.2.1 = { who with tax_month := month } ∧
      p.2.1 = { cash with accounts := p.2.1.accounts } ∧
      Posts M cash.accounts lots p.2.1.accounts p.2.2.2 ∧
      (∀ ex, p.1 = .Ok ex →
        ExecuteOk U taxable cash.accounts lots quote order p.2.1.accounts p.2.2.2 ex) ∧
      (∀ ex, p.1 = .Ok ex → Runs M I cash.accounts lots quote order p.2.1.accounts p.2.2.2 ex) ∧
      (¬ OrderFits taxable cash.accounts order →
        p.1 = .Err .Range ∧ p.2.1 = cash ∧ p.2.2.2 = lots) ⦄ := by
  unfold books.ledger.execute
  simp only [alloc.vec.Vec.len, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  split
  · rename_i hgt
    apply (WP.spec_ok _).mpr
    exact ⟨hI, rfl, rfl, Posts.refl, fun ex h => (by cases h), fun ex h => (by cases h), fun _ => ⟨rfl, rfl, rfl⟩⟩
  · rename_i hgt
    have hle : order.plan.val.length ≤ cash.accounts.val.length := by scalar_tac
    split
    on_goal 1 =>
      rename_i hlt
      have hlt' : taxable.val < order.plan.val.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec order.plan taxable hlt' as ⟨row, hrow⟩
      step with Array.index_usize_spec row books.postings.STOCK (by simp [stock_c]) as ⟨i3, hi3⟩
      split
      · apply (WP.spec_ok _).mpr
        exact ⟨hI, rfl, rfl, Posts.refl, fun ex h => (by cases h), fun ex h => (by cases h), fun _ => ⟨rfl, rfl, rfl⟩⟩
      rename_i hne3
      step with Array.index_usize_spec row books.postings.BOND (by simp [bond_c]) as ⟨i4, hi4⟩
      split
      · apply (WP.spec_ok _).mpr
        exact ⟨hI, rfl, rfl, Posts.refl, fun ex h => (by cases h), fun ex h => (by cases h), fun _ => ⟨rfl, rfl, rfl⟩⟩
      rename_i hne4
      have hfit : OrderFits taxable cash.accounts order := by
        refine ⟨hle, fun _ => ⟨?_, ?_⟩⟩
        · have e3 : i3.val = 0 := by
            simpa using hne3
          have h0 : planAt order.plan taxable.val 0 = i3.val := by
            subst hi3 hrow
            simp [planAt, hlt', stock_c]
          rw [h0, e3]
        · have e4 : i4.val = 0 := by
            simpa using hne4
          have h1 : planAt order.plan taxable.val 1 = i4.val := by
            subst hi4 hrow
            simp [planAt, hlt', bond_c]
          rw [h1, e4]
    on_goal 2 =>
      rename_i hlt
      have hfit : OrderFits taxable cash.accounts order := ⟨hle, fun h => absurd h (by scalar_tac)⟩
    all_goals (
      apply WP.spec_bind (spec_eq (trade_step (M := M) cash.accounts lots quote order.plan hle hlN))
      rintro ⟨r, v⟩ ⟨⟨hT, hP1⟩, heq⟩
      dsimp only at hT hP1
      cases r with
      | Err f =>
        simp only [uncurry_apply_pair, branch_Err', bind_ok, from_residual_same]
        apply (WP.spec_ok _).mpr
        exact ⟨hI, rfl, rfl, hP1, fun ex h => (by cases h), fun ex h => (by cases h), fun hn => absurd hfit hn⟩
      | Ok t =>
        simp only [uncurry_apply_pair, branch_Ok', bind_ok]
        have hTO := hT rfl
        obtain ⟨paid, spent, hlen1, hbeyond, -, -, -, hzero, -⟩ := id hTO
        have ha1 : taxable.val < v.val.length := by rw [hlen1]; exact ha
        have hc1 : cashAt v.val taxable.val = cashAt cash.accounts.val taxable.val := by
          by_cases h : taxable.val < order.plan.val.length
          · exact (hzero _ h (hfit.2 h).1 (hfit.2 h).2).1
          · exact (hbeyond _ (by omega) ha).1
        -- the listed sale of the stocks
        step with Array.index_usize_spec order.sales books.postings.STOCK (by simp [stock_c]) as ⟨v1, hv1⟩
        step with Array.index_usize_spec quote books.postings.STOCK (by simp [stock_c]) as ⟨i5, hi5⟩
        apply WP.spec_bind (sell_picks_spec hj v taxable lots books.postings.STOCK
          (alloc.vec.Vec.deref v1) i5 hI htax ha1 (by simp [stock_c]))
        rintro ⟨r1, v2, lots2⟩ ⟨hinv2, hF2, ⟨n0, hn0⟩, ho2, hP2, hK2, hc2⟩
        dsimp only at hinv2 hF2 hn0 ho2 hP2 hK2 hc2
        cases r1 with
        | Err f =>
          simp only [uncurry_apply_pair, branch_Err', bind_ok, from_residual_same]
          apply (WP.spec_ok _).mpr
          exact ⟨hinv2, rfl, rfl, hP1.trans hP2, fun ex h => (by cases h), fun ex h => (by cases h), fun hn => absurd hfit hn⟩
        | Ok val =>
          simp only [uncurry_apply_pair, branch_Ok', bind_ok]
          obtain ⟨hc2, hL2, hR2⟩ := hc2 val rfl
          have ha2 : taxable.val < v2.val.length := by rw [hF2.len]; exact ha1
          -- the listed sale of the bonds
          step with Array.index_usize_spec order.sales books.postings.BOND (by simp [bond_c]) as ⟨v3, hv3⟩
          step with Array.index_usize_spec quote books.postings.BOND (by simp [bond_c]) as ⟨i6, hi6⟩
          apply WP.spec_bind (sell_picks_spec hj v2 taxable lots2 books.postings.BOND
            (alloc.vec.Vec.deref v3) i6 hinv2 htax ha2 (by simp [bond_c]))
          rintro ⟨r2, v4, lots3⟩ ⟨hinv3, hF3, ⟨n1, hn1⟩, ho3, hP3, hK3, hc3⟩
          dsimp only at hinv3 hF3 hn1 ho3 hP3 hK3 hc3
          cases r2 with
          | Err f =>
            simp only [uncurry_apply_pair, branch_Err', bind_ok, from_residual_same]
            apply (WP.spec_ok _).mpr
            exact ⟨hinv3, rfl, rfl, (hP1.trans hP2).trans hP3, fun ex h => (by cases h), fun ex h => (by cases h),
              fun hn => absurd hfit hn⟩
          | Ok val1 =>
            simp only [uncurry_apply_pair, branch_Ok', bind_ok]
            obtain ⟨hc3, -, hR3⟩ := hc3 val1 rfl
            have ha4 : taxable.val < v4.val.length := by rw [hF3.len]; exact ha2
            -- the fee
            step with alloc.vec.Vec.index_usize_spec v4 taxable ha4 as ⟨a1, ha1e⟩
            have hx : v4.val[taxable.val]? = some a1 := by
              rw [ha1e]; simp [List.getElem?_eq_getElem ha4]
            split
            · apply (WP.spec_ok _).mpr
              exact ⟨hinv3, rfl, rfl, (hP1.trans hP2).trans hP3, fun ex h => (by cases h), fun ex h => (by cases h),
                fun hn => absurd hfit hn⟩
            rename_i hfee
            have hfee' : order.fee.val ≤ a1.cash.val := by
              by_contra h; exact hfee ((UScalar.lt_equiv _ _).2 (by omega))
            apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec v4 taxable ha4)
            rintro ⟨a2, back⟩ ⟨ha2e, hback⟩
            have ha2' : a2 = a1 := by rw [ha2e]; simpa [List.getElem?_eq_getElem ha4] using hx
            subst ha2'
            step as ⟨i7, hi7⟩
            have hset : (back { a2 with cash := i7 }).val =
                v4.val.set taxable.val { a2 with cash := i7 } := by
              rw [hback]; simp [alloc.vec.Vec.set_val_eq]
            obtain ⟨hF4, hc4⟩ := frame_set i7 hx
            rw [← hset] at hF4 hc4
            have hP4 : Posts M v4 lots3 (back { a2 with cash := i7 }) lots3 :=
              withdraw_posts (d := order.fee.val) htax hx (by omega) hset
            have hc4' : cashAt (back { a2 with cash := i7 }).val taxable.val + order.fee.val =
                cashAt v4.val taxable.val := by
              rw [hc4, hi7]; simp [cashAt, hx]; omega
            have ha5 : taxable.val < (back { a2 with cash := i7 }).val.length := by
              rw [hF4.len]; exact ha4
            -- the purchase of the bonds
            step with Array.index_usize_spec order.buys books.postings.BOND (by simp [bond_c]) as ⟨i8, hi8⟩
            step with Array.index_usize_spec order.charges books.postings.BOND (by simp [bond_c])
              as ⟨k8, hk8⟩
            apply WP.spec_bind (buy_whole_spec hj (back { a2 with cash := i7 }) taxable lots3
              books.postings.BOND i8 i6 k8 hinv3 htax ha5 (by simp [bond_c]))
            rintro ⟨r3, v6, lots4⟩ ⟨hinv4, hF5, ho4, hP5, hd4, hn4, hx4, hs4, hc5⟩
            dsimp only at hinv4 hF5 ho4 hP5 hd4 hn4 hx4 hs4 hc5
            cases r3 with
            | Err f =>
              simp only [uncurry_apply_pair, branch_Err', bind_ok, from_residual_same]
              apply (WP.spec_ok _).mpr
              exact ⟨hinv4, rfl, rfl, (((hP1.trans hP2).trans hP3).trans hP4).trans hP5,
                fun ex h => (by cases h), fun ex h => (by cases h), fun hn => absurd hfit hn⟩
            | Ok val2 =>
              simp only [uncurry_apply_pair, branch_Ok', bind_ok]
              obtain ⟨hw5, hc5, hu5, hB5⟩ := hc5 val2 rfl
              have ha6 : taxable.val < v6.val.length := by rw [hF5.len]; exact ha5
              -- the purchase of the stocks
              step with Array.index_usize_spec order.buys books.postings.STOCK (by simp [stock_c]) as ⟨i9, hi9⟩
              step with Array.index_usize_spec order.charges books.postings.STOCK (by simp [stock_c])
                as ⟨k9, hk9⟩
              apply WP.spec_bind (buy_whole_spec hj v6 taxable lots4 books.postings.STOCK i9 i5 k9 hinv4
                htax ha6 (by simp [stock_c]))
              rintro ⟨r4, v7, lots5⟩ ⟨hinv5, hF6, ho5, hP6, hd5, hn5, hx5, hs5, hc6⟩
              dsimp only at hinv5 hF6 ho5 hP6 hd5 hn5 hx5 hs5 hc6
              cases r4 with
              | Err f =>
                simp only [uncurry_apply_pair, branch_Err', bind_ok, from_residual_same]
                apply (WP.spec_ok _).mpr
                exact ⟨hinv5, rfl, rfl,
                  ((((hP1.trans hP2).trans hP3).trans hP4).trans hP5).trans hP6,
                  fun ex h => (by cases h), fun ex h => (by cases h), fun hn => absurd hfit hn⟩
              | Ok val3 =>
                simp only [uncurry_apply_pair, branch_Ok', bind_ok]
                obtain ⟨hw6, hc6, hu6, hB6⟩ := hc6 val3 rfl
                apply (WP.spec_ok _).mpr
                refine ⟨hinv5, rfl, rfl,
                  ((((hP1.trans hP2).trans hP3).trans hP4).trans hP5).trans hP6,
                  fun ex h => ?_, fun ex h => ?_, fun hn => absurd hfit hn⟩
                rotate_left
                · injection h with h
                  subst h
                  intro b hb exchange date hdate
                  have hT0 : TaxTies M b v lots := ⟨hb.1, hb.2.1, by rw [hb.2.2, ← htax, hc1]⟩
                  obtain ⟨ps0, b1, k1, hr1, hT1, -, hpr0, hpk0, hsr0⟩ := hR2 b hT0 exchange
                  obtain ⟨ps1, b2, k2, hr2, hT2, -, hpr1, hpk1, hsr1⟩ := hR3 b1 hT1 exchange
                  obtain ⟨b3, k3, hr3, hT3⟩ :=
                    withdraw_taxTies (d := order.fee.val) htax hx (by omega) hset b2 hT2
                  have hday3 : M.day lots3 = M.day lots := hK3.1.trans hK2.1
                  have hcnt3 : M.counted lots3 = M.counted lots := hK3.2.1.trans hK2.2.1
                  have e0 : (⟨books.postings.STOCK.val, by simp [stock_c]⟩ : Fin 2) = 0 := Fin.ext stock_c
                  have e1 : (⟨books.postings.BOND.val, by simp [bond_c]⟩ : Fin 2) = 1 := Fin.ext bond_c
                  refine ⟨ps0, ps1, b1, b2, b3, k1, k2, k3, _, lots3, hr1, hr2, hr3, hT3, fun b3' hT3' => ?_, ?_, ?_,
                    ?_, ?_, ?_⟩
                  · obtain ⟨b4, k4, hr4, hT4⟩ := hB5 b3' hT3' date (hdate.trans hday3.symm)
                    obtain ⟨b5, k5, hr5, hT5⟩ := hB6 b4 hT4 date (by rw [hd4, hday3]; exact hdate)
                    refine ⟨b4, b5, k4, k5, ?_, ?_, hT5⟩
                    · rw [e1, hcnt3] at hr4
                      simpa [Array.make, hi8, bond_c] using hr4
                    · rw [e0, hn4, hcnt3] at hr5
                      simpa [Array.make, hi9, stock_c] using hr5
                  · intro charge pr
                    rw [e0] at hpr0
                    have := hpr0 charge (by simpa [hv1, hi5, quoteAt, stock_c] using pr)
                    simpa [hi5, quoteAt, stock_c] using this
                  · intro charge pr
                    rw [e1] at hpr1
                    have pr2 := hK2.2.2.2 1 (by decide) (by simp [stock_c]) _ _ _ pr
                    have := hpr1 charge (by simpa [hv3, hi6, quoteAt, bond_c] using pr2)
                    simpa [hi6, quoteAt, bond_c] using this
                  · rw [e0] at hpk0
                    simpa [hv1, stock_c] using hpk0
                  · obtain ⟨o1, hl1⟩ := hL2
                    refine ⟨o1, lots2, ?_, ?_⟩
                    · simpa [hv1, hi5, stock_c] using hl1
                    · rw [e1] at hpk1
                      simpa [hv3, bond_c] using hpk1
                  · have g0 := hsr0 date hdate
                    have g1 := hsr1 date (by rw [hK2.1]; exact hdate)
                    rw [hK2.2.2.1] at g1
                    have g := M.sold_trans _ _ _ _ _ (M.sold_trans _ _ _ _ _ (M.sold_trans _ _ _ _ _ g0 g1) hs4) hs5
                    simp only [List.append_nil] at g
                    exact g
                injection h with h
                subst h
                have hF := (((hF2.trans hF3).trans hF4).trans hF5).trans hF6
                simp only [stock_c, bond_c] at ho2 ho3 ho4 ho5 hn0 hn1 hu5 hu6
                refine ⟨v, fun s => if s = 0 then n0 else n1, hfit, heq, hTO,
                  hF.len.trans hlen1, hF.cash, hF.units, ?_, fun s hs => ?_, fun s hs => ?_⟩
                · simp [Array.make]
                  omega
                · rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
                  · simpa [Array.make, quoteAt, hi9, hi5, hk9, stock_c] using hw6
                  · simpa [Array.make, quoteAt, hi8, hi6, hk8, bond_c] using hw5
                · have a0 := ho3 0 (by omega) (by omega)
                  have a1' := ho2 1 (by omega) (by omega)
                  have b0 := ho4 0 (by omega) (by omega)
                  have b1 := ho5 1 (by omega) (by omega)
                  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
                  · simp [hi9, stock_c] at hu6 ⊢
                    omega
                  · simp [hi8, bond_c] at hu5 ⊢
                    omega)

/-- A purchase of no units returns nothing and changes nothing. -/
theorem buy_whole_zero (I : books.postings.Lots L) (accounts : alloc.vec.Vec books.postings.Account)
    (taxable : Usize) (lots : L) (s : Usize) (q charge : U64) :
    books.ledger.buy_whole I accounts taxable lots s 0#u64 q charge =
      Result.ok (core.result.Result.Ok 0#u64, accounts, lots) := by
  unfold books.ledger.buy_whole
  simp

/-- **An order that trades only in the sheltered accounts is carried out**: when the plan fits, its
trades go through, no taxable lot is listed for sale, no unit is bought in the taxable account and
there is no fee, `execute` returns `Ok`, having sold and bought nothing there. -/
theorem execute_sheltered_ok {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}
    (hj : ListedJournal I U M) (cash : books.ledger.Cash) (who : books.ledger.Who) (lots : L)
    (taxable month : Usize) (quote : Array U64 2#usize) (order : books.ledger.Order)
    (hI : M.LInv lots) (ha : taxable.val < cash.accounts.val.length) (hlN : cash.accounts.val.length ≤ N)
    (fits : OrderFits taxable cash.accounts order)
    (A1 : alloc.vec.Vec books.postings.Account)
    (traded : books.postings.trade cash.accounts quote order.plan = Result.ok (.Ok (), A1))
    (no_sales : ∀ s : Fin 2, (order.sales.val[s.val]!).val = [])
    (no_buys : ∀ s : Fin 2, order.buys.val[s.val]! = 0#u64) (no_fee : order.fee = 0#u64) :
    books.ledger.execute I cash who lots taxable month quote order ⦃ p =>
      p.1 = .Ok ⟨Array.make 2#usize [0#u64, 0#u64] (by simp), Array.make 2#usize [0#u64, 0#u64] (by simp)⟩ ∧
      p.2.1 = { cash with accounts := A1 } ∧ p.2.2.1 = { who with tax_month := month } ⦄ := by
  unfold books.ledger.execute
  simp only [alloc.vec.Vec.len, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  split
  · rename_i hgt
    exfalso
    have := fits.1
    scalar_tac
  have hle : order.plan.val.length ≤ cash.accounts.val.length := fits.1
  split
  on_goal 1 =>
    rename_i hlt
    have hlt' : taxable.val < order.plan.val.length := by scalar_tac
    have z := fits.2 hlt'
    step with alloc.vec.Vec.index_usize_spec order.plan taxable hlt' as ⟨row, hrow⟩
    step with Array.index_usize_spec row books.postings.STOCK (by simp [stock_c]) as ⟨i3, hi3⟩
    have h0 : planAt order.plan taxable.val 0 = i3.val := by
      subst hi3 hrow
      simp [planAt, hlt', stock_c]
    split
    · rename_i hne3
      exfalso
      have e3 : i3.val = 0 := by rw [← h0]; exact z.1
      have : i3 = 0#i64 := by scalar_tac
      simp [this] at hne3
    step with Array.index_usize_spec row books.postings.BOND (by simp [bond_c]) as ⟨i4, hi4⟩
    have h1 : planAt order.plan taxable.val 1 = i4.val := by
      subst hi4 hrow
      simp [planAt, hlt', bond_c]
    split
    · rename_i hne4
      exfalso
      have e4 : i4.val = 0 := by rw [← h1]; exact z.2
      have : i4 = 0#i64 := by scalar_tac
      simp [this] at hne4
  all_goals (
    apply WP.spec_bind (spec_eq (trade_step (M := M) cash.accounts lots quote order.plan hle hlN))
    rintro ⟨r, v⟩ ⟨⟨hT, -⟩, heq⟩
    obtain ⟨hr, hv⟩ := Prod.mk.inj (Result.ok_injective (heq.symm.trans traded))
    subst hr hv
    simp only [uncurry_apply_pair, branch_Ok', bind_ok]
    obtain ⟨paid, spent, hlen1, -⟩ := hT rfl
    have ha1 : taxable.val < v.val.length := by rw [hlen1]; exact ha
    step with Array.index_usize_spec order.sales books.postings.STOCK (by simp [stock_c]) as ⟨v1, hv1⟩
    step with Array.index_usize_spec quote books.postings.STOCK (by simp [stock_c]) as ⟨i5, hi5⟩
    apply WP.spec_bind (sell_picks_none hj v taxable lots books.postings.STOCK (alloc.vec.Vec.deref v1) i5 hI ha1
      (by simp [stock_c]) (by simpa [hv1, stock_c, alloc.vec.Vec.deref, Slice.from_val] using no_sales 0))
    rintro ⟨r1, v2, lots2⟩ ⟨hr1, hv2, hinv2⟩
    dsimp only at hr1 hv2 hinv2
    subst hr1
    subst v2
    simp only [uncurry_apply_pair, branch_Ok', bind_ok]
    step with Array.index_usize_spec order.sales books.postings.BOND (by simp [bond_c]) as ⟨v3, hv3⟩
    step with Array.index_usize_spec quote books.postings.BOND (by simp [bond_c]) as ⟨i6, hi6⟩
    apply WP.spec_bind (sell_picks_none hj v taxable lots2 books.postings.BOND (alloc.vec.Vec.deref v3) i6 hinv2 ha1
      (by simp [bond_c]) (by simpa [hv3, bond_c, alloc.vec.Vec.deref, Slice.from_val] using no_sales 1))
    rintro ⟨r2, v4, lots3⟩ ⟨hr2, hv4, -⟩
    dsimp only at hr2 hv4
    subst hr2
    subst v4
    simp only [uncurry_apply_pair, branch_Ok', bind_ok]
    step with alloc.vec.Vec.index_usize_spec v taxable ha1 as ⟨a1, ha1e⟩
    split
    · rename_i hfee
      exfalso
      rw [no_fee] at hfee
      scalar_tac
    apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec v taxable ha1)
    rintro ⟨a2, back⟩ ⟨ha2e, hback⟩
    step as ⟨i7, hi7⟩
    step with Array.index_usize_spec order.buys books.postings.BOND (by simp [bond_c]) as ⟨i8, hi8⟩
    step with Array.index_usize_spec order.charges books.postings.BOND (by simp [bond_c]) as ⟨k8, hk8⟩
    have z8 : i8 = 0#u64 := by rw [hi8]; simpa [bond_c] using no_buys 1
    subst z8
    rw [buy_whole_zero]
    simp only [uncurry_apply_pair, branch_Ok', bind_ok]
    step with Array.index_usize_spec order.buys books.postings.STOCK (by simp [stock_c]) as ⟨i9, hi9⟩
    step with Array.index_usize_spec order.charges books.postings.STOCK (by simp [stock_c]) as ⟨k9, hk9⟩
    have z9 : i9 = 0#u64 := by rw [hi9]; simpa [stock_c] using no_buys 0
    subst z9
    rw [buy_whole_zero]
    simp only [uncurry_apply_pair, branch_Ok', bind_ok]
    have e7 : i7 = a2.cash := by rw [no_fee] at hi7; scalar_tac
    have eb : back { cash := i7, units := a2.units } = v := by
      rw [hback, e7, ha2e]
      apply alloc.vec.Vec.ext
      simp only [alloc.vec.Vec.set_val_eq]
      apply List.ext_getElem (by simp)
      intro n h1 h2
      simp only [List.getElem_set]
      split
      · rename_i e
        subst e
        rfl
      · rfl
    rw [eb]
    exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl⟩)

/-- **An order whose every part fits is carried out.** The plan fits and its trades go through to
`A1`; the stock sleeve's listed sale is met from the lots before, paying `paid0`, and the bond
sleeve's from the lots that sale leaves, paying `paid1`; the taxable account's cash with both fits a
`u64` and covers the fee; and the purchases, the bonds' and then the stocks', fit the cash left, each
taken by the lots before it (`BuyFits`). Then `execute` returns `Ok`. -/
theorem execute_returns {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}
    (hj : ListedJournal I U M) (cash : books.ledger.Cash) (who : books.ledger.Who) (lots : L)
    (taxable month : Usize) (quote : Array U64 2#usize) (order : books.ledger.Order)
    (hI : M.LInv lots) (htax : taxable.val = M.taxable.val) (ha : taxable.val < cash.accounts.val.length)
    (hlN : cash.accounts.val.length ≤ N) (fits : OrderFits taxable cash.accounts order)
    (A1 : alloc.vec.Vec books.postings.Account)
    (traded : books.postings.trade cash.accounts quote order.plan = Result.ok (.Ok (), A1))
    (paid0 paid1 : U64) (lots1 lots2 : L)
    (met0 : I.sell_listed lots books.postings.STOCK (alloc.vec.Vec.deref order.sales.val[0]!) quote.val[0]! =
      Result.ok (some paid0, lots1))
    (met1 : I.sell_listed lots1 books.postings.BOND (alloc.vec.Vec.deref order.sales.val[1]!) quote.val[1]! =
      Result.ok (some paid1, lots2))
    (room : cashAt A1.val taxable.val + paid0.val + paid1.val ≤ top)
    (fee : order.fee.val ≤ cashAt A1.val taxable.val + paid0.val + paid1.val)
    (buys : BuyFits I lots2 books.postings.BOND order.buys.val[1]! quote.val[1]! order.charges.val[1]!
      (cashAt A1.val taxable.val + paid0.val + paid1.val - order.fee.val) fun lots3 left =>
        BuyFits I lots3 books.postings.STOCK order.buys.val[0]! quote.val[0]! order.charges.val[0]! left
          fun _ _ => True) :
    books.ledger.execute I cash who lots taxable month quote order ⦃ p => ∃ ex, p.1 = .Ok ex ⦄ := by
  unfold books.ledger.execute
  simp only [alloc.vec.Vec.len, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  split
  · rename_i hgt
    exfalso
    have := fits.1
    scalar_tac
  have hle : order.plan.val.length ≤ cash.accounts.val.length := fits.1
  split
  on_goal 1 =>
    rename_i hlt
    have hlt' : taxable.val < order.plan.val.length := by scalar_tac
    have z := fits.2 hlt'
    step with alloc.vec.Vec.index_usize_spec order.plan taxable hlt' as ⟨row, hrow⟩
    step with Array.index_usize_spec row books.postings.STOCK (by simp [stock_c]) as ⟨i3, hi3⟩
    have h0 : planAt order.plan taxable.val 0 = i3.val := by
      subst hi3 hrow
      simp [planAt, hlt', stock_c]
    split
    · rename_i hne3
      exfalso
      have e3 : i3.val = 0 := by rw [← h0]; exact z.1
      have : i3 = 0#i64 := by scalar_tac
      simp [this] at hne3
    step with Array.index_usize_spec row books.postings.BOND (by simp [bond_c]) as ⟨i4, hi4⟩
    have h1 : planAt order.plan taxable.val 1 = i4.val := by
      subst hi4 hrow
      simp [planAt, hlt', bond_c]
    split
    · rename_i hne4
      exfalso
      have e4 : i4.val = 0 := by rw [← h1]; exact z.2
      have : i4 = 0#i64 := by scalar_tac
      simp [this] at hne4
  all_goals (
    apply WP.spec_bind (spec_eq (trade_step (M := M) cash.accounts lots quote order.plan hle hlN))
    rintro ⟨r, v⟩ ⟨⟨hT, -⟩, heq⟩
    obtain ⟨hr, hv⟩ := Prod.mk.inj (Result.ok_injective (heq.symm.trans traded))
    subst hr hv
    simp only [uncurry_apply_pair, branch_Ok', bind_ok]
    obtain ⟨-, -, hlen1, -⟩ := hT rfl
    have ha1 : taxable.val < v.val.length := by rw [hlen1]; exact ha
    -- the stock sale
    step with Array.index_usize_spec order.sales books.postings.STOCK (by simp [stock_c]) as ⟨v1, hv1⟩
    step with Array.index_usize_spec quote books.postings.STOCK (by simp [stock_c]) as ⟨i5, hi5⟩
    have e1 : order.sales.val[0]! = v1 := by simp [hv1, stock_c]
    have e5 : quote.val[0]! = i5 := by simp [hi5, stock_c]
    rw [e1, e5] at met0
    rw [e5] at buys
    apply WP.spec_bind (WP.spec_and
      (sell_picks_spec hj v taxable lots books.postings.STOCK (alloc.vec.Vec.deref v1) i5 hI htax ha1
        (by simp [stock_c]))
      (sell_picks_returns I v taxable lots books.postings.STOCK (alloc.vec.Vec.deref v1) i5 paid0 lots1 ha1 met0
        (by omega)))
    rintro ⟨r1, v2, lots1'⟩ ⟨⟨hinv2, frame2, -, -, -, -, ok2⟩, hr1⟩
    dsimp only at hr1 hinv2 frame2 ok2
    subst hr1
    obtain ⟨cash2, ⟨o, ho⟩, -⟩ := ok2 paid0 rfl
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective (met0.symm.trans ho))
    simp only [uncurry_apply_pair, branch_Ok', bind_ok]
    have ha2 : taxable.val < v2.val.length := by rw [frame2.len]; exact ha1
    -- the bond sale
    step with Array.index_usize_spec order.sales books.postings.BOND (by simp [bond_c]) as ⟨v3, hv3⟩
    step with Array.index_usize_spec quote books.postings.BOND (by simp [bond_c]) as ⟨i6, hi6⟩
    have e3 : order.sales.val[1]! = v3 := by simp [hv3, bond_c]
    have e6 : quote.val[1]! = i6 := by simp [hi6, bond_c]
    rw [e3, e6] at met1
    rw [e6] at buys
    apply WP.spec_bind (WP.spec_and
      (sell_picks_spec hj v2 taxable lots1 books.postings.BOND (alloc.vec.Vec.deref v3) i6 hinv2 htax ha2
        (by simp [bond_c]))
      (sell_picks_returns I v2 taxable lots1 books.postings.BOND (alloc.vec.Vec.deref v3) i6 paid1 lots2 ha2 met1
        (by omega)))
    rintro ⟨r2, v4, lots2'⟩ ⟨⟨hinv4, frame4, -, -, -, -, ok4⟩, hr2⟩
    dsimp only at hr2 hinv4 frame4 ok4
    subst hr2
    obtain ⟨cash4, ⟨o', ho'⟩, -⟩ := ok4 paid1 rfl
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective (met1.symm.trans ho'))
    simp only [uncurry_apply_pair, branch_Ok', bind_ok]
    have ha4 : taxable.val < v4.val.length := by rw [frame4.len]; exact ha2
    -- the fee
    step with alloc.vec.Vec.index_usize_spec v4 taxable ha4 as ⟨a1, ha1e⟩
    have hx4 : v4.val[taxable.val]? = some a1 := by rw [ha1e]; simp [List.getElem?_eq_getElem ha4]
    have c4 : a1.cash.val = cashAt v.val taxable.val + paid0.val + paid1.val := by
      have : cashAt v4.val taxable.val = a1.cash.val := by simp [cashAt, hx4]
      omega
    split
    · rename_i hfee
      exfalso
      have := (UScalar.lt_equiv _ _).1 hfee
      omega
    apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec v4 taxable ha4)
    rintro ⟨a2, back⟩ ⟨ha2e, hback⟩
    have ha2' : a2 = a1 := by rw [ha2e]; simpa [List.getElem?_eq_getElem ha4] using hx4
    subst ha2'
    step as ⟨i7, hi7⟩
    have c5 : cashAt (back { a2 with cash := i7 }).val taxable.val =
        cashAt v.val taxable.val + paid0.val + paid1.val - order.fee.val := by
      rw [hback, ← c4]
      simp [cashAt, alloc.vec.Vec.set_val_eq, ha4]
      omega
    have ha5 : taxable.val < (back { a2 with cash := i7 }).val.length := by
      rw [hback]; simpa [alloc.vec.Vec.set_val_eq] using ha4
    -- the bonds' purchase
    step with Array.index_usize_spec order.buys books.postings.BOND (by simp [bond_c]) as ⟨i8, hi8⟩
    step with Array.index_usize_spec order.charges books.postings.BOND (by simp [bond_c]) as ⟨k8, hk8⟩
    have e8 : order.buys.val[1]! = i8 := by simp [hi8, bond_c]
    have ek8 : order.charges.val[1]! = k8 := by simp [hk8, bond_c]
    rw [e8, ek8, ← c5] at buys
    apply WP.spec_bind (WP.spec_and
      (buy_whole_spec hj (back { a2 with cash := i7 }) taxable lots2 books.postings.BOND i8 i6 k8 hinv4 htax ha5
        (by simp [bond_c]))
      (buy_whole_returns I (back { a2 with cash := i7 }) taxable lots2 books.postings.BOND i8 i6 k8 ha5 _ buys))
    rintro ⟨r3, v6, lots3⟩ ⟨⟨-, frame6, -, -, -, -, -, -, ok6⟩, c, hr3, hnext⟩
    dsimp only at hr3 frame6 ok6 hnext
    subst hr3
    obtain ⟨hcost6, cash6, -, -⟩ := ok6 c rfl
    simp only [uncurry_apply_pair, branch_Ok', bind_ok]
    have ha6 : taxable.val < v6.val.length := by rw [frame6.len]; exact ha5
    have stock : BuyFits I lots3 books.postings.STOCK order.buys.val[0]! i5 order.charges.val[0]!
        (cashAt v6.val taxable.val) fun _ _ => True := by
      rcases hnext with ⟨hz, hn⟩ | ⟨cost, hc, hn⟩
      · have : c.val = 0 := by simp [costV, hz] at hcost6; omega
        rw [show cashAt v6.val taxable.val = cashAt (back { a2 with cash := i7 }).val taxable.val by omega]
        exact hn
      · have : c.val = cost := by rw [hc] at hcost6; exact (Option.some.inj hcost6).symm
        rw [show cashAt v6.val taxable.val = cashAt (back { a2 with cash := i7 }).val taxable.val - cost by omega]
        exact hn
    -- the stocks' purchase
    step with Array.index_usize_spec order.buys books.postings.STOCK (by simp [stock_c]) as ⟨i9, hi9⟩
    step with Array.index_usize_spec order.charges books.postings.STOCK (by simp [stock_c]) as ⟨k9, hk9⟩
    have e9 : order.buys.val[0]! = i9 := by simp [hi9, stock_c]
    have ek9 : order.charges.val[0]! = k9 := by simp [hk9, stock_c]
    rw [e9, ek9] at stock
    apply WP.spec_bind (buy_whole_returns I v6 taxable lots3 books.postings.STOCK i9 i5 k9 ha6 _ stock)
    rintro ⟨r4, v7, lots4⟩ ⟨c', hr4, -⟩
    dsimp only at hr4
    subst hr4
    simp only [uncurry_apply_pair, branch_Ok', bind_ok]
    exact (WP.spec_ok _).mpr ⟨_, rfl⟩)

/-- **An order whose every part fits**, from the accounts `accounts` and the lots `lots`: the plan fits
and its trades go through (`trade_returns` gives this of a plan that fits, `TradeFits`); the stock
sleeve's listed sale is met, and the bond sleeve's from the lots it leaves; the taxable account's cash
with what both pay fits a `u64` and covers the fee; and the purchases, the bonds' then the stocks',
fit the cash left (`BuyFits`). -/
def OrderReturns (I : books.postings.Lots L) (lots : L) (accounts : alloc.vec.Vec books.postings.Account)
    (taxable : Usize) (quote : Array U64 2#usize) (order : books.ledger.Order) : Prop :=
  OrderFits taxable accounts order ∧
  ∃ (A1 : alloc.vec.Vec books.postings.Account) (paid0 paid1 : U64) (lots1 lots2 : L),
    books.postings.trade accounts quote order.plan = Result.ok (.Ok (), A1) ∧
    I.sell_listed lots books.postings.STOCK (alloc.vec.Vec.deref order.sales.val[0]!) quote.val[0]! =
      Result.ok (some paid0, lots1) ∧
    I.sell_listed lots1 books.postings.BOND (alloc.vec.Vec.deref order.sales.val[1]!) quote.val[1]! =
      Result.ok (some paid1, lots2) ∧
    cashAt A1.val taxable.val + paid0.val + paid1.val ≤ top ∧
    order.fee.val ≤ cashAt A1.val taxable.val + paid0.val + paid1.val ∧
    BuyFits I lots2 books.postings.BOND order.buys.val[1]! quote.val[1]! order.charges.val[1]!
      (cashAt A1.val taxable.val + paid0.val + paid1.val - order.fee.val) fun lots3 left =>
        BuyFits I lots3 books.postings.STOCK order.buys.val[0]! quote.val[0]! order.charges.val[0]! left
          fun _ _ => True

/-- `execute_returns`, of an order whose every part fits. -/
theorem execute_of_returns {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}
    (hj : ListedJournal I U M) (cash : books.ledger.Cash) (who : books.ledger.Who) (lots : L)
    (taxable month : Usize) (quote : Array U64 2#usize) (order : books.ledger.Order)
    (hI : M.LInv lots) (htax : taxable.val = M.taxable.val) (ha : taxable.val < cash.accounts.val.length)
    (hlN : cash.accounts.val.length ≤ N) (returns : OrderReturns I lots cash.accounts taxable quote order) :
    books.ledger.execute I cash who lots taxable month quote order ⦃ p => ∃ ex, p.1 = .Ok ex ⦄ := by
  obtain ⟨fits, A1, paid0, paid1, lots1, lots2, traded, met0, met1, room, fee, buys⟩ := returns
  exact execute_returns hj cash who lots taxable month quote order hI htax ha hlN fits A1 traded paid0 paid1
    lots1 lots2 met0 met1 room fee buys

/-! ## 7. The order's phase on the model book -/

section Phase

variable {M : Spec J P Sec W N L} {S : Type}

/-- **The order's phase returns** for every order, every outcome a refusal included: from a model
state whose taxable index is the books' taxable account and one of the ledger's accounts, with no
more accounts than the books, `executePhase` returns, appends its entries to the journal and leaves
as many accounts. A lots implementation that broke `ListedJournal` could make it fail. -/
theorem executePhase_returns {I : books.postings.Lots L} {U : L → ℕ → ℕ} (hj : ListedJournal I U M)
    (s : MState M S) (taxable month : Usize) (quote : Array U64 2#usize) (o : books.ledger.Order)
    (htax : taxable.val = M.taxable.val) (ha : taxable.val < s.g.cash.accounts.val.length)
    (hlN : s.g.cash.accounts.val.length ≤ N) :
    ∃ r s', executePhase I s taxable month quote o = Result.ok (r, s') ∧
      (mjournal (M := M) (S := S)).appends s s' ∧
      s'.g.cash.accounts.val.length = s.g.cash.accounts.val.length := by
  unfold executePhase
  obtain ⟨out, hout, hpost⟩ := spec_ok_val (execute_spec hj s.g.cash s.g.who (M.lend s.lots s.g.tallies) taxable
    month quote o (M.lend_inv _ _ s.inv) htax ha hlN)
  rw [hout]
  obtain ⟨r, cash', who', lots'⟩ := out
  obtain ⟨hinv, -, -, hposts, -, -, -⟩ := hpost
  obtain ⟨e, b', k, hrun, ⟨-, hrep, hc⟩, hlen⟩ := hposts (journal.books s.g)
    ⟨M.lend_inv _ _ s.inv, M.lend_rep _ _ _ s.rep, rfl⟩
  obtain ⟨s', hs'⟩ := finish_returns s
    { s.g with cash := cash', who := who', tallies := M.kept lots' s.g.tallies } lots' hinv (e, b')
    ⟨⟨k, hrun⟩, withCash_eq_self _ _ hc, hrep⟩
  refine ⟨r, s', ?_, finish_appends hs', ?_⟩
  · simp only [bind_ok]
    simp [hs']
  · obtain ⟨-, p, -, hg, -, -⟩ := finish_spec hs'
    rw [hg]
    exact hlen

/-- **The order's phase carries out an order `execute` carries out**: when `execute` returns `Ok ex`
with cash and the month's records `Q` holds of, so does the phase, to a state whose ghost is the one
before with that cash and those records (its lots and journal posted), and whose shell is the one
before. -/
theorem executePhase_of_ok {I : books.postings.Lots L} {U : L → ℕ → ℕ} (hj : ListedJournal I U M)
    (s : MState M S) (taxable month : Usize) (quote : Array U64 2#usize) (o : books.ledger.Order)
    (htax : taxable.val = M.taxable.val) (ha : taxable.val < s.g.cash.accounts.val.length)
    (hlN : s.g.cash.accounts.val.length ≤ N) {ex : books.ledger.Executed}
    (Q : books.ledger.Cash → books.ledger.Who → Prop)
    (hok : books.ledger.execute I s.g.cash s.g.who (M.lend s.lots s.g.tallies) taxable month quote o ⦃ p =>
      p.1 = .Ok ex ∧ Q p.2.1 p.2.2.1 ⦄) :
    ∃ s1, executePhase I s taxable month quote o = Result.ok (.Ok ex, s1) ∧ Q s1.g.cash s1.g.who ∧
      s1.g = { s.g with cash := s1.g.cash, who := s1.g.who, tallies := M.kept s1.lots s.g.tallies,
                        lots := s1.g.lots, posted := s1.g.posted } ∧
      s1.shell = s.shell := by
  obtain ⟨r, s', hrun, -, -⟩ := executePhase_returns hj s taxable month quote o htax ha hlN
  obtain ⟨out, hout, hp, hq⟩ := spec_ok_val hok
  obtain ⟨r0, cash', who', lots'⟩ := out
  simp only at hp hq
  subst hp
  unfold executePhase at hrun ⊢
  rw [hout] at hrun ⊢
  simp only [bind_ok] at hrun ⊢
  cases hf : finish s { s.g with cash := cash', who := who', tallies := M.kept lots' s.g.tallies } lots' with
  | ret s1' =>
    obtain ⟨-, p, -, hg, hl, hsh⟩ := finish_spec hf
    refine ⟨s1', by simp [hf], ?_, ?_, hsh⟩
    · rw [hg]; exact hq
    · rw [hg, hl]
  | vis e k => simp [hf] at hrun
  | div => simp [hf] at hrun

/-- **The order's phase carries out an order whose every part fits** (`OrderReturns`). -/
theorem executePhase_of_returns {I : books.postings.Lots L} {U : L → ℕ → ℕ} (hj : ListedJournal I U M)
    (s : MState M S) (taxable month : Usize) (quote : Array U64 2#usize) (o : books.ledger.Order)
    (htax : taxable.val = M.taxable.val) (ha : taxable.val < s.g.cash.accounts.val.length)
    (hlN : s.g.cash.accounts.val.length ≤ N)
    (returns : OrderReturns I (M.lend s.lots s.g.tallies) s.g.cash.accounts taxable quote o) :
    ∃ ex s1, executePhase I s taxable month quote o = Result.ok (.Ok ex, s1) := by
  obtain ⟨out, hout, ex, hex⟩ := spec_ok_val (execute_of_returns hj s.g.cash s.g.who (M.lend s.lots s.g.tallies)
    taxable month quote o (M.lend_inv _ _ s.inv) htax ha hlN returns)
  obtain ⟨s1, h1, -⟩ := executePhase_of_ok hj s taxable month quote o htax ha hlN (ex := ex) (fun _ _ => True)
    (by rw [hout]; exact (WP.spec_ok _).mpr ⟨hex, trivial⟩)
  exact ⟨ex, s1, h1⟩

end Phase

end Merrillfront.Simulator.Ledger.Execute
