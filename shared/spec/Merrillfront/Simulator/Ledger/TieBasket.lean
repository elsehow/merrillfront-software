module

public import Merrillfront.Simulator.Step.Rebalance

/-!
# The all-or-nothing basket as operations on the books

The specification's basket (`Household.rebalance`) trades its sales, pays the fee, then trades its
purchases, each leg in turn on the books and the register (`Books.runTrades`). Here a basket of plain
sales followed by plain purchases is shown to be accepted whenever the books accept the same sales and
purchases as operations and no loss of a sale is barred (`Household.barred`), and what it adds to the
register is read from its sales alone (`salesSold`, `GrewBySales`).
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.TieBasket

open Merrillfront Merrillfront.Books

variable {Jurisdiction Person Account Security Wrapper Status : Type} {Rates : Jurisdiction → Type}
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account]
  [DecidableEq Jurisdiction] {year : TaxYear}

/-! ## The record beyond the sales -/

/-- The gains of `l` realized in `account` on a date of the tax year `y`. -/
def gainsIn (l : List (Realized Account)) (account : Account) (y : ℕ) : ℤ :=
  ((l.filter fun x => x.account = account ∧ x.date.taxYear.year = y).map (·.gain)).sum

/-- Country `j`'s gains on the parts of sales `l` made in `account` on a date of the tax year `y`. -/
def soldIn (l : List (Sold Jurisdiction Account Security)) (j : Jurisdiction) (account : Account) (y : ℕ) : ℤ :=
  ((l.filter fun x => x.account = account ∧ x.date.taxYear.year = y).map (·.gain j)).sum

/-- **What a member's record in country `j` holds in `account` in the tax year `y` beyond their
sales there**: the gains the record realized there less the country's gains on their parts of sales.
A sale adds as much to both; a gain deemed at a death, or a loss a match realizes back, to the record
alone. -/
def residual (r : Register Jurisdiction Person Account Security) (j : Jurisdiction) (p : Person)
    (account : Account) (y : ℕ) : ℤ :=
  gainsIn (r.realized j p) account y - soldIn (r.sold p) j account y

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
theorem gainsIn_append (l l' : List (Realized Account)) (account : Account) (y : ℕ) :
    gainsIn (l ++ l') account y = gainsIn l account y + gainsIn l' account y := by
  unfold gainsIn
  rw [List.filter_append, List.map_append, List.sum_append]

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
theorem soldIn_append (l l' : List (Sold Jurisdiction Account Security)) (j : Jurisdiction) (account : Account) (y : ℕ) :
    soldIn (l ++ l') j account y = soldIn l j account y + soldIn l' j account y := by
  unfold soldIn
  rw [List.filter_append, List.map_append, List.sum_append]

/-- **A register grown by sales alone**: each record and each member's sales only grow, and what each
record holds beyond the sales is as it was, in every account and tax year. -/
structure GrewBySales (r r' : Register Jurisdiction Person Account Security) : Prop where
  realized : ∀ j p, ∃ g, r'.realized j p = r.realized j p ++ g
  sold : ∀ p, ∃ s, r'.sold p = r.sold p ++ s
  residual : ∀ j p account y, residual r' j p account y = residual r j p account y

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
theorem GrewBySales.refl (r : Register Jurisdiction Person Account Security) : GrewBySales r r :=
  ⟨fun _ _ => ⟨[], by simp⟩, fun _ => ⟨[], by simp⟩, fun _ _ _ _ => rfl⟩

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
theorem GrewBySales.trans {r r' r'' : Register Jurisdiction Person Account Security}
    (h1 : GrewBySales r r') (h2 : GrewBySales r' r'') : GrewBySales r r'' := by
  refine ⟨fun j p => ?_, fun p => ?_, fun j p a y => (h2.residual j p a y).trans (h1.residual j p a y)⟩
  · obtain ⟨g1, e1⟩ := h1.realized j p
    obtain ⟨g2, e2⟩ := h2.realized j p
    exact ⟨g1 ++ g2, by rw [e2, e1, List.append_assoc]⟩
  · obtain ⟨s1, e1⟩ := h1.sold p
    obtain ⟨s2, e2⟩ := h2.sold p
    exact ⟨s1 ++ s2, by rw [e2, e1, List.append_assoc]⟩

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
theorem GrewBySales.congr {r r' r'' : Register Jurisdiction Person Account Security}
    (h : GrewBySales r r') (hr : r''.realized = r'.realized) (hs : r''.sold = r'.sold) : GrewBySales r r'' :=
  ⟨fun j p => by rw [hr]; exact h.realized j p, fun p => by rw [hs]; exact h.sold p,
    fun j p a y => by unfold TieBasket.residual; rw [hr, hs]; exact h.residual j p a y⟩

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
/-- A register whose records and sales grow by `gain` and `parts`, of equal gains in every account and
tax year, has grown by sales alone. -/
theorem GrewBySales.of_append (r : Register Jurisdiction Person Account Security)
    (gain : Jurisdiction → Person → List (Realized Account)) (parts : Person → List (Sold Jurisdiction Account Security))
    (same : ∀ j m a y, gainsIn (gain j m) a y = soldIn (parts m) j a y) :
    GrewBySales r ⟨fun j m => r.realized j m ++ gain j m, fun m => r.sold m ++ parts m⟩ :=
  ⟨fun j p => ⟨gain j p, rfl⟩, fun p => ⟨parts p, rfl⟩, fun j p a y => by
    simp only [TieBasket.residual, gainsIn_append, soldIn_append, same]
    omega⟩

/-! ## Histories of sales -/

omit [DecidableEq Jurisdiction] in
/-- A sale the books accept is a trade: it adds the same realized gains and parts to any register. -/
theorem make_sell (b after : Books Jurisdiction Person Account Security Wrapper)
    (date : Date) (account : Account) (slot shares paid : ℕ) (proceeds : Jurisdiction → ℕ → ℕ)
    (changes : Jurisdiction → Person → Change)
    (sold : b.sell account slot shares paid proceeds = some (after, changes)) :
    ∃ (gain : Jurisdiction → Person → List (Realized Account))
      (parts : Person → List (Sold Jurisdiction Account Security)),
      (∃ held, (b.holdings.lots account)[slot]? = some (some held) ∧
        parts = fun member => soldOf date account held changes member) ∧
      ((∀ j, proceeds j 0 = 0) → ∀ j m a y, gainsIn (gain j m) a y = soldIn (parts m) j a y) ∧
      ∀ r : Register Jurisdiction Person Account Security,
        make b r date (.sell account slot shares paid proceeds) =
          some (after, ⟨fun j m => r.realized j m ++ gain j m, fun m => r.sold m ++ parts m⟩) := by
  have some : (b.sell account slot shares paid proceeds).isSome := by simp [sold]
  obtain ⟨held, found, -⟩ := (b.sell_isSome account slot shares paid proceeds).mp some
  refine ⟨fun j member => gained date account changes j member,
    fun member => soldOf date account held changes member, ⟨held, found, rfl⟩,
    fun zero j m a y => ?_, fun r => ?_⟩
  · obtain ⟨held', pos, found', gain⟩ := b.sell_gain after account slot shares paid proceeds changes sold
    have same : held' = held := by
      rw [found'] at found
      simpa using found
    subst same
    have none : ¬0 < held'.owners.weightOf m → (changes j m).gain = 0 := fun owns => by
      have part : held'.owners.partOf shares m = 0 := Ownership.partOf_eq_zero _ _ _ (by omega)
      rw [gain, Ownership.partOf_eq_zero _ _ _ (by rw [Ownership.weightOf_apportion, part]), zero j, part]
      cases (b.records j m).get (b.keyOf account slot held'.security j) <;> simp [Lot.basisOf]
    by_cases owns : 0 < held'.owners.weightOf m
    · by_cases z : (changes j m).gain = 0 <;> by_cases w : account = a ∧ date.taxYear.year = y <;>
        simp [gainsIn, soldIn, gained, soldOf, owns, z, w]
    · simp [gainsIn, soldIn, gained, soldOf, owns, none owns]
  · simp [make, found, sold]

/-- **Each member's parts of a history of sales**, on `date`, the countries counting the proceeds as
`exchange`: for each sale in turn, out of the block it sells from in the books before it, each member's
part (`soldOf`). -/
def salesSold (date : Date) (exchange : Jurisdiction → ℕ → ℕ) :
    List (Sell Account × ℕ) → Books Jurisdiction Person Account Security Wrapper → Person →
      List (Sold Jurisdiction Account Security)
  | [], _ => fun _ => []
  | p :: rest, b =>
    match (b.holdings.lots p.1.account)[p.1.slot]?.join, b.sell p.1.account p.1.slot p.1.shares p.2 exchange with
    | some held, some (next, changes) => fun m =>
      soldOf date p.1.account held changes m ++ salesSold date exchange rest next m
    | _, _ => fun _ => []

omit [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
/-- No owner's part of an amount is more than all of it. -/
theorem partOf_le_amount (o : Ownership Person) (a : ℕ) (m : Person) : o.partOf a m ≤ a := by
  have := Ownership.amountOf_le_sum m (o.divide a)
  rwa [(o.divide_whole a).2.2] at this

omit [DecidableEq Jurisdiction] in
/-- **A sale is the same however its cents are counted beyond them**: two countings that agree on
every part of the cash give the same sale. -/
theorem sell_congr (b : Books Jurisdiction Person Account Security Wrapper) (account : Account)
    (slot shares paid : ℕ) (e1 e2 : Jurisdiction → ℕ → ℕ) (h : ∀ j x, x ≤ paid → e1 j x = e2 j x) :
    b.sell account slot shares paid e1 = b.sell account slot shares paid e2 := by
  unfold Books.sell
  split
  · rfl
  · rename_i after taken _
    have e : ∀ j m, e1 j (taken.owners.partOf paid m) = e2 j (taken.owners.partOf paid m) :=
      fun j m => h j _ (partOf_le_amount _ _ _)
    simp only [e]

omit [DecidableEq Jurisdiction] in
/-- The parts of sales are the same however their cents are counted beyond each sale's. -/
theorem salesSold_congr (date : Date) (e1 e2 : Jurisdiction → ℕ → ℕ) :
    ∀ (l : List (Sell Account × ℕ)) (b : Books Jurisdiction Person Account Security Wrapper),
      (∀ p ∈ l, ∀ j x, x ≤ p.2 → e1 j x = e2 j x) → salesSold date e1 l b = salesSold date e2 l b
  | [], _, _ => rfl
  | p :: rest, b, h => by
    have hs := sell_congr b p.1.account p.1.slot p.1.shares p.2 e1 e2 (h p (by simp))
    simp only [salesSold, hs]
    split
    · rename_i held next changes _ _
      rw [salesSold_congr date e1 e2 rest next fun q hq => h q (by simp [hq])]
    · rfl

/-- The parts of two runs of sales are the first's, then the second's from the books the first left. -/
theorem salesSold_append (date : Date) (e : Jurisdiction → ℕ → ℕ) :
    ∀ (l1 l2 : List (Sell Account × ℕ)) (b b1 : Books Jurisdiction Person Account Security Wrapper)
      (k : Jurisdiction → Person → Change),
      b.run (l1.map fun p => Books.Op.sell p.1.account p.1.slot p.1.shares p.2 e) = some (b1, k) →
      salesSold date e (l1 ++ l2) b = fun m => salesSold date e l1 b m ++ salesSold date e l2 b1 m
  | [], l2, b, b1, k, hrun => by
    simp only [List.map_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, -⟩ := hrun
    funext m
    simp [salesSold]
  | p :: l1, l2, b, b1, k, hrun => by
    simp only [List.map_cons, Books.run, Books.step, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hrun
    obtain ⟨c, kc, hs, b2, k2, hr, rfl, -⟩ := hrun
    obtain ⟨held, found, -⟩ := (b.sell_isSome p.1.account p.1.slot p.1.shares p.2 e).mp (by simp [hs])
    have ih := salesSold_append date e l1 l2 c b2 k2 hr
    funext m
    simp only [List.cons_append, salesSold, found, Option.join_some, hs]
    rw [ih, List.append_assoc]

omit [DecidableEq Jurisdiction] in
/-- A history of sales has at most one part of each member for each sale. -/
theorem salesSold_length (date : Date) (e : Jurisdiction → ℕ → ℕ) :
    ∀ (l : List (Sell Account × ℕ)) (b : Books Jurisdiction Person Account Security Wrapper) (m : Person),
      (salesSold date e l b m).length ≤ l.length
  | [], _, _ => by simp [salesSold]
  | p :: rest, b, m => by
    rcases hh : (b.holdings.lots p.1.account)[p.1.slot]?.join with _ | held
    · simp [salesSold, hh]
    rcases hs : b.sell p.1.account p.1.slot p.1.shares p.2 e with _ | ⟨next, changes⟩
    · simp [salesSold, hh, hs]
    · simp only [salesSold, hh, hs, List.length_append, List.length_cons]
      have := salesSold_length date e rest next m
      have : (soldOf date p.1.account held changes m).length ≤ 1 := by
        simp only [soldOf]; split_ifs <;> simp
      omega

omit [DecidableEq Jurisdiction] in
/-- Every part of a history of sales on `date` is dated `date`, in the account of one of its sales. -/
theorem mem_salesSold (date : Date) (e : Jurisdiction → ℕ → ℕ) :
    ∀ (l : List (Sell Account × ℕ)) (b : Books Jurisdiction Person Account Security Wrapper) (m : Person),
      ∀ x ∈ salesSold date e l b m, x.date = date ∧ ∃ p ∈ l, x.account = p.1.account
  | [], _, _, x, hx => by simp [salesSold] at hx
  | p :: rest, b, m, x, hx => by
    rcases hh : (b.holdings.lots p.1.account)[p.1.slot]?.join with _ | held
    · simp [salesSold, hh] at hx
    rcases hs : b.sell p.1.account p.1.slot p.1.shares p.2 e with _ | ⟨next, changes⟩
    · simp [salesSold, hh, hs] at hx
    · simp only [salesSold, hh, hs] at hx
      rcases List.mem_append.mp hx with hx | hx
      · simp only [soldOf] at hx
        split_ifs at hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact ⟨rfl, p, by simp, rfl⟩
        · simp at hx
      · obtain ⟨d, q, hq, e⟩ := mem_salesSold date e rest next m x hx
        exact ⟨d, q, by simp [hq], e⟩

/-- **A history of sales is accepted when the books accept it.** The sales add the same realized gains
and parts to any register, the parts each member's of each sale in turn (`salesSold`). -/
theorem runTrades_sells (date : Date) (exchange : Jurisdiction → ℕ → ℕ) :
    ∀ (ps : List (Sell Account × ℕ)) (b b' : Books Jurisdiction Person Account Security Wrapper)
      (k : Jurisdiction → Person → Change),
      b.run (ps.map fun p => Books.Op.sell p.1.account p.1.slot p.1.shares p.2 exchange) = some (b', k) →
      ∃ gain : Jurisdiction → Person → List (Realized Account),
        ((∀ j, exchange j 0 = 0) → ∀ j m a y, gainsIn (gain j m) a y = soldIn (salesSold date exchange ps b m) j a y) ∧
        ∀ r : Register Jurisdiction Person Account Security,
          Books.runTrades date (ps.map fun p => Books.Trade.sell p.1.account p.1.slot p.1.shares p.2 exchange) b r =
            some (b', ⟨fun j m => r.realized j m ++ gain j m, fun m => r.sold m ++ salesSold date exchange ps b m⟩)
  | [], b, b', k, ran => by
    simp only [List.map_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, -⟩ := ran
    exact ⟨fun _ _ => [], fun _ _ _ _ _ => rfl, fun r => by simp [salesSold, Books.runTrades]⟩
  | p :: rest, b, b', k, ran => by
    simp only [List.map_cons, Books.run, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Prod.exists, Prod.mk.injEq, Books.step] at ran
    obtain ⟨next, first, stepped, after, later, ran, rfl, rfl⟩ := ran
    obtain ⟨G, S, ⟨held, found, rfl⟩, same, made⟩ := make_sell b next date _ _ _ _ _ _ stepped
    obtain ⟨G', same', ok⟩ := runTrades_sells date exchange rest next after later ran
    have parts : salesSold date exchange (p :: rest) b = fun m =>
        soldOf date p.1.account held first m ++ salesSold date exchange rest next m := by
      simp [salesSold, found, stepped]
    refine ⟨fun j m => G j m ++ G' j m, fun zero j m a y => ?_, fun r => ?_⟩
    · rw [parts, gainsIn_append, soldIn_append, same zero, same' zero]
    · simp [Books.runTrades, made, ok, parts]

/-- **A history of purchases is accepted when the books accept it**, and records nothing. -/
theorem runTrades_buys {α : Type} (date : Date) (t : α → Books.Trade Jurisdiction Account Security)
    (buys : ∀ x, ∃ account security shares paid cost, t x = .acquire account security shares paid cost) :
    ∀ (qs : List α) (b b' : Books Jurisdiction Person Account Security Wrapper) (k : Jurisdiction → Person → Change)
      (r : Register Jurisdiction Person Account Security),
      b.run (qs.map fun q => (t q).op date) = some (b', k) → Books.runTrades date (qs.map t) b r = some (b', r)
  | [], b, b', k, r, ran => by
    simp only [List.map_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, -⟩ := ran
    rfl
  | q :: rest, b, b', k, r, ran => by
    simp only [List.map_cons, Books.run, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Prod.exists, Prod.mk.injEq] at ran
    obtain ⟨next, first, stepped, after, later, ran, rfl, rfl⟩ := ran
    obtain ⟨account, security, shares, paid, cost, is⟩ := buys q
    rw [is] at stepped
    simp only [Books.Trade.op, Books.step] at stepped
    simp [Books.runTrades, is, make, stepped, runTrades_buys date t buys rest next after later r ran]

/-! ## The whole basket -/

variable {Item Carry : Type}

variable [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account]

/-- **A basket of plain sales and purchases is accepted when the books accept them.** The basket has
no purchase of a forbidden security; its sales run on the books as operations, the fee is paid in full
from what is left, and the purchases run on the books after that; and no loss of a sale, of the basket or
before it, is barred. Then the specification's all-or-nothing basket (`Household.rebalance`) is accepted,
and the household afterwards is the one before with the books those operations leave and each sale's
parts recorded. -/
theorem rebalance_runs
    (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (identical : Jurisdiction → Security → Security → Bool) (month : Month)
    (quote : Date → Security → ℕ)
    (basket : Rebalance Account Security) (exchange : Date → Jurisdiction → ℕ → ℕ)
    (dated : basket.date.toMonth = month)
    (forbidden : (basket.buys.any fun bu => h.plan.forbidden bu.security) = false)
    (b1 b2 b3 : Books Jurisdiction Person Account Security Wrapper)
    (k1 k2 k3 : Jurisdiction → Person → Change)
    (sales_ran : h.books.run
      ((basket.sells.zip (h.proceeds (quote basket.date) basket.charges basket.sells [] basket.sells)).map
        fun p => Books.Op.sell p.1.account p.1.slot p.1.shares p.2 (exchange basket.date)) = some (b1, k1))
    (fops : List (Books.Op Jurisdiction Person Account Security))
    (fee : b1.fund basket.funding.accounts basket.fee = (fops, 0)) (fee_ran : b1.run fops = some (b2, k2))
    (no_wash : ∀ sold ops, h.trade basket.date (quote basket.date) exchange basket.sells basket.charges [] =
      some (sold, ops) → h.barred law identical sold.register.sold basket.date basket.buys = false)
    (purchases_ran : b2.run
      (basket.buys.map fun bu => Books.Op.acquire bu.account bu.security basket.date bu.shares
        (Share.value bu.shares (quote basket.date bu.security) + bu.charge)
        (fun j => exchange basket.date j (Share.value bu.shares (quote basket.date bu.security) + bu.charge))) =
      some (b3, k3)) :
    ∃ h' ops, h.rebalance law identical month quote basket exchange = some (h', ops) ∧
      h' = { h with books := b3, register := h'.register } ∧
      (∀ m, h'.register.sold m = h.register.sold m ++ salesSold basket.date (exchange basket.date)
        (basket.sells.zip (h.proceeds (quote basket.date) basket.charges basket.sells [] basket.sells)) h.books m) ∧
      ((∀ j, exchange basket.date j 0 = 0) → GrewBySales h.register h'.register) := by
  obtain ⟨G, same, sold_ok⟩ := runTrades_sells basket.date (exchange basket.date) _ h.books b1 k1 sales_ran
  let r₁ : Register Jurisdiction Person Account Security :=
    ⟨fun j m => h.register.realized j m ++ G j m, fun m => h.register.sold m ++ salesSold basket.date
      (exchange basket.date) (basket.sells.zip (h.proceeds (quote basket.date) basket.charges basket.sells []
        basket.sells)) h.books m⟩
  obtain ⟨ops₁, traded⟩ : ∃ ops₁, h.trade basket.date (quote basket.date) exchange basket.sells basket.charges [] =
      some ({ h with books := b1, register := r₁ }, ops₁) := by
    refine ⟨(h.priced (quote basket.date) basket.charges (exchange basket.date) basket.sells []).map
      (Trade.op basket.date), ?_⟩
    simp only [Household.trade, List.any_nil, Bool.false_eq_true, ↓reduceIte, Household.priced, List.map_nil,
      List.append_nil]
    rw [sold_ok h.register]
    rfl
  have spent : ({ h with books := b1, register := r₁ } : Household Jurisdiction Person Account Security Wrapper
      Status Item Carry).spend basket.funding basket.fee =
      ({ h with books := b2, register := r₁ }, fops, 0) := by
    simp [Household.spend, fee, fee_ran]
  obtain ⟨ops₂, bought⟩ : ∃ ops₂, ({ h with books := b2, register := r₁ } : Household Jurisdiction Person Account
      Security Wrapper Status Item Carry).trade basket.date (quote basket.date) exchange []
      (fun _ _ => 0) basket.buys = some ({ h with books := b3, register := r₁ }, ops₂) := by
    refine ⟨(h.priced (quote basket.date) (fun _ _ => 0) (exchange basket.date) [] basket.buys).map
      (Trade.op basket.date), ?_⟩
    simp only [Household.trade, forbidden, Bool.false_eq_true, ↓reduceIte, Household.priced, List.zip_nil_left,
      List.map_nil, List.nil_append]
    rw [runTrades_buys basket.date _ (fun _ => ⟨_, _, _, _, _, rfl⟩) basket.buys b2 b3 k3 r₁ purchases_ran]
    rfl
  have rebalanced : h.rebalance law identical month quote basket exchange =
      some ({ h with books := b3, register := r₁ }, ops₁ ++ fops ++ ops₂) := by
    simp only [Household.rebalance, dated, ne_eq, not_true_eq_false,
      ↓reduceIte, traded, bind, pure, Option.bind_some, spent]
    rw [show h.barred law identical r₁.sold basket.date basket.buys = false from no_wash _ _ traded]
    simp [bought]
  exact ⟨_, _, rebalanced, rfl, fun m => rfl, fun zero => GrewBySales.of_append h.register G _ (same zero)⟩

end Merrillfront.Simulator.Ledger.TieBasket
