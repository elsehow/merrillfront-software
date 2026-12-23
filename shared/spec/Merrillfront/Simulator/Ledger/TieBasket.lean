module

public import Merrillfront.Simulator.Step.Rebalance

/-!
# The all-or-nothing basket as dated trades on the register

The specification's basket (`Household.rebalance`) trades its sales, pays the fee, then trades its
purchases, each leg as a dated history on the books and the register (`Books.runTrades`), every
country settling its wash sales before each trade. Here the settling is shown to do nothing when
nothing can replace a loss, and a basket of plain sales followed by plain purchases is shown to be
accepted whenever the books accept the same sales and purchases as operations.

* Section 1: matching does nothing when no candidate may replace a loss (`matchLoss_none`,
  `matchAll_none`), so a country with nothing to match settles to what it was (`settle_none`,
  `settleAll_none`, and for a clear register, where no acquisition within the period of a loss is
  of a security that could replace it, `Clear.settleAll`).
* Section 2: a history of sales made on a register whose losses, with those the sales leave, are apart
  from its acquisitions (`runTrades_sells`) and a history of purchases made on a clear register that
  replace no loss (`runTrades_buys`) are accepted exactly as the books accept them as operations.
* Section 3: a basket with no transfers, whose sales and purchases the books accept and whose
  sales and purchases leave nothing to match, is accepted (`rebalance_runs`).
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.TieBasket

open Merrillfront Merrillfront.Books

/-! ## 1. Settling with nothing to match -/

section Matching

variable {Account Security Wrapper : Type} [DecidableEq Security]

/-- **A loss nothing may replace is matched to nothing**: no match is made, the loss and the
candidates are as they were. -/
theorem matchLoss_none (told : Matching Account Security) (now : Date) (i : ℕ)
    (l : Loss Account Security Wrapper) :
    ∀ (j : ℕ) (cs : List (Candidate Account Security Wrapper)),
      (∀ c ∈ cs, l.replacedBy told now c = false) → matchLoss told now i l j cs = ([], l, cs)
  | _, [], _ => by simp [matchLoss]
  | j, c :: cs, no => by
    have first := no c List.mem_cons_self
    have rest := matchLoss_none told now i l (j + 1) cs fun c' mem => no c' (List.mem_cons_of_mem _ mem)
    simp [matchLoss, first, Loss.take_zero, rest]

/-- **Losses nothing may replace are matched to nothing.** -/
theorem matchAll_none (told : Matching Account Security) (now : Date) (i : ℕ) :
    ∀ (ls : List (Loss Account Security Wrapper)) (cs : List (Candidate Account Security Wrapper)),
      (∀ l ∈ ls, ∀ c ∈ cs, l.replacedBy told now c = false) → matchAll told now i ls cs = ([], ls, cs)
  | [], _, _ => by simp [matchAll]
  | l :: ls, cs, no => by
    have first := matchLoss_none told now i l 0 cs (no l List.mem_cons_self)
    have rest := matchAll_none told now (i + 1) ls cs fun l' mem => no l' (List.mem_cons_of_mem _ mem)
    simp [matchAll, first, rest]

end Matching

variable {Jurisdiction Person Account Security Wrapper Status : Type} {Rates : Jurisdiction → Type}
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account]
  [DecidableEq Jurisdiction] {year : TaxYear}

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account]
  [DecidableEq Jurisdiction] in
private theorem use_zero (a : Acquisition Person Account Security) : a.use 0 = a := by
  have := a.used_le
  simp only [Acquisition.use, Nat.add_zero, Nat.min_eq_left this]

/-- **A country with nothing to match settles to what it was.** When no acquisition may replace any
of the country's losses, settling on any day changes neither the books nor the register, and runs
nothing. -/
theorem settle_none (b : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) (j : Jurisdiction)
    (now : Date)
    (no : ∀ l ∈ r.losses j, ∀ a ∈ r.acquisitions j, l.replacedBy (told j) now (b.candidate a) = false) :
    b.settle r told j now = some (b, r, []) := by
  have matched : b.matched r told j now = ([], r.losses j, (r.acquisitions j).map b.candidate) :=
    matchAll_none (told j) now 0 _ _ fun l mem c cmem => by
      obtain ⟨a, amem, rfl⟩ := List.mem_map.mp cmem
      exact no l mem a amem
  simp only [settle, matched, List.map_nil, Books.run, Option.map_some, Option.some.injEq,
    Prod.mk.injEq, true_and, and_true]
  have mi : ∀ l : List (Acquisition Person Account Security), l.mapIdx (fun _ a => a.use 0) = l := by
    intro l
    apply List.ext_getElem?
    intro n
    simp [List.getElem?_mapIdx, use_zero]
  cases r with
  | mk acquisitions losses realized =>
    simp only [Match.usedOf_nil, mi, realizedBack, List.filterMap_nil, List.append_nil,
      Function.update_eq_self]

/-- **Every country with nothing to match settles to what it was**, so settling a list of countries
runs nothing and changes neither the books nor the register. -/
theorem settleAll_none (told : Jurisdiction → Matching (Holder Person Account Security) Security)
    (now : Date) (js : List Jurisdiction) (b : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper)
    (no : ∀ j, ∀ l ∈ r.losses j, ∀ a ∈ r.acquisitions j, l.replacedBy (told j) now (b.candidate a) = false) :
    settleAll told now js b r = some (b, r, []) := by
  induction js with
  | nil => rfl
  | cons j rest ih => simp [settleAll, settle_none b r told j now (no j), ih]

/-- **Losses apart from acquisitions**: in no country is an acquisition of `acqs`, made within the
period of a loss of `losses`, of the loss's security or of one identical to it. -/
def Apart (identical : Jurisdiction → Security → Security → Bool)
    (losses : Jurisdiction → List (Loss (Holder Person Account Security) Security Wrapper))
    (acqs : Jurisdiction → List (Acquisition Person Account Security)) : Prop :=
  ∀ j, ∀ l ∈ losses j, ∀ a ∈ acqs j, l.date.within l.replacing.days a.acquired →
    (decide (a.security = l.security) || identical j l.security a.security) = false

/-- **A clear register**: its losses are apart from its acquisitions, so nothing in it can replace
anything, on any day. -/
def Clear (identical : Jurisdiction → Security → Security → Bool)
    (r : Register Jurisdiction Person Account Security Wrapper) : Prop :=
  Apart identical r.losses r.acquisitions

/-- **Settling a clear register changes nothing**, in any countries, on any day. -/
theorem Clear.settleAll {told : Jurisdiction → Matching (Holder Person Account Security) Security}
    {r : Register Jurisdiction Person Account Security Wrapper}
    (clear : Clear (fun j => (told j).identical) r) (now : Date) (js : List Jurisdiction)
    (b : Books Jurisdiction Person Account Security Wrapper) :
    Books.settleAll told now js b r = some (b, r, []) :=
  settleAll_none told now js b r fun j l mem a amem => by
    by_cases w : l.date.within l.replacing.days a.acquired
    · have no := clear j l mem a amem w
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at no
      simp [Loss.replacedBy, candidate, no]
    · simp [Loss.replacedBy, candidate, Replacing.replaces, w]

/-! ## The record beyond the sales -/

/-- The gains of `l` realized in `account` on a date of the tax year `y`. -/
def gainsIn (l : List (Realized Account)) (account : Account) (y : ℕ) : ℤ :=
  ((l.filter fun x => x.account = account ∧ x.date.taxYear.year = y).map (·.gain)).sum

/-- Country `j`'s gains on the parts of sales `l` made in `account` on a date of the tax year `y`. -/
def soldIn (l : List (Sold Jurisdiction Account)) (j : Jurisdiction) (account : Account) (y : ℕ) : ℤ :=
  ((l.filter fun x => x.account = account ∧ x.date.taxYear.year = y).map (·.gain j)).sum

/-- **What a member's record in country `j` holds in `account` in the tax year `y` beyond their
sales there**: the gains the record realized there less the country's gains on their parts of sales.
A sale adds as much to both; a gain deemed at a death, or a loss a match realizes back, to the record
alone. -/
def residual (r : Register Jurisdiction Person Account Security Wrapper) (j : Jurisdiction) (p : Person)
    (account : Account) (y : ℕ) : ℤ :=
  gainsIn (r.realized j p) account y - soldIn (r.sold p) j account y

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
theorem gainsIn_append (l l' : List (Realized Account)) (account : Account) (y : ℕ) :
    gainsIn (l ++ l') account y = gainsIn l account y + gainsIn l' account y := by
  unfold gainsIn
  rw [List.filter_append, List.map_append, List.sum_append]

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
theorem soldIn_append (l l' : List (Sold Jurisdiction Account)) (j : Jurisdiction) (account : Account) (y : ℕ) :
    soldIn (l ++ l') j account y = soldIn l j account y + soldIn l' j account y := by
  unfold soldIn
  rw [List.filter_append, List.map_append, List.sum_append]

/-- **A register grown by sales alone**: each record and each member's sales only grow, and what each
record holds beyond the sales is as it was, in every account and tax year. -/
structure GrewBySales (r r' : Register Jurisdiction Person Account Security Wrapper) : Prop where
  realized : ∀ j p, ∃ g, r'.realized j p = r.realized j p ++ g
  sold : ∀ p, ∃ s, r'.sold p = r.sold p ++ s
  residual : ∀ j p account y, residual r' j p account y = residual r j p account y

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
theorem GrewBySales.refl (r : Register Jurisdiction Person Account Security Wrapper) : GrewBySales r r :=
  ⟨fun _ _ => ⟨[], by simp⟩, fun _ => ⟨[], by simp⟩, fun _ _ _ _ => rfl⟩

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
theorem GrewBySales.trans {r r' r'' : Register Jurisdiction Person Account Security Wrapper}
    (h1 : GrewBySales r r') (h2 : GrewBySales r' r'') : GrewBySales r r'' := by
  refine ⟨fun j p => ?_, fun p => ?_, fun j p a y => (h2.residual j p a y).trans (h1.residual j p a y)⟩
  · obtain ⟨g1, e1⟩ := h1.realized j p
    obtain ⟨g2, e2⟩ := h2.realized j p
    exact ⟨g1 ++ g2, by rw [e2, e1, List.append_assoc]⟩
  · obtain ⟨s1, e1⟩ := h1.sold p
    obtain ⟨s2, e2⟩ := h2.sold p
    exact ⟨s1 ++ s2, by rw [e2, e1, List.append_assoc]⟩

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
theorem GrewBySales.congr {r r' r'' : Register Jurisdiction Person Account Security Wrapper}
    (h : GrewBySales r r') (hr : r''.realized = r'.realized) (hs : r''.sold = r'.sold) : GrewBySales r r'' :=
  ⟨fun j p => by rw [hr]; exact h.realized j p, fun p => by rw [hs]; exact h.sold p,
    fun j p a y => by unfold TieBasket.residual; rw [hr, hs]; exact h.residual j p a y⟩

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
/-- A register whose records and sales grow by `gain` and `parts`, of equal gains in every account and
tax year, has grown by sales alone. -/
theorem GrewBySales.of_append (r : Register Jurisdiction Person Account Security Wrapper)
    (acquisitions : Jurisdiction → List (Acquisition Person Account Security))
    (losses : Jurisdiction → List (Loss (Holder Person Account Security) Security Wrapper))
    (gain : Jurisdiction → Person → List (Realized Account)) (parts : Person → List (Sold Jurisdiction Account))
    (same : ∀ j m a y, gainsIn (gain j m) a y = soldIn (parts m) j a y) :
    GrewBySales r ⟨acquisitions, losses, fun j m => r.realized j m ++ gain j m, fun m => r.sold m ++ parts m⟩ :=
  ⟨fun j p => ⟨gain j p, rfl⟩, fun p => ⟨parts p, rfl⟩, fun j p a y => by
    simp only [TieBasket.residual, gainsIn_append, soldIn_append, same]
    omega⟩

/-! ## 2. Histories of sales and of purchases -/

variable [FinEnum Jurisdiction]

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] in
/-- A sale the books accept is a trade the register accepts, whatever the register holds: it adds
only losses dated on the day of the sale, and realized gains, the same ones on any register. -/
theorem make_sell (b after : Books Jurisdiction Person Account Security Wrapper)
    (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (date : Date) (account : Account) (slot shares paid : ℕ) (proceeds : Jurisdiction → ℕ → ℕ)
    (changes : Jurisdiction → Person → Change)
    (sold : b.sell account slot shares paid proceeds = some (after, changes)) :
    ∃ (fresh : Jurisdiction → List (Loss (Holder Person Account Security) Security Wrapper))
      (gain : Jurisdiction → Person → List (Realized Account)) (parts : Person → List (Sold Jurisdiction Account)),
      (∀ j, ∀ l ∈ fresh j, l.date = date) ∧
      (∃ held, (b.holdings.lots account)[slot]? = some (some held) ∧
        parts = fun member => soldOf date account (heldLong held date) held changes member) ∧
      ((∀ j, proceeds j 0 = 0) → ∀ j m a y, gainsIn (gain j m) a y = soldIn (parts m) j a y) ∧
      ∀ r : Register Jurisdiction Person Account Security Wrapper,
        make b r law date (.sell account slot shares paid proceeds) =
          some (after, ⟨r.acquisitions, fun j => r.losses j ++ fresh j, fun j m => r.realized j m ++ gain j m,
            fun m => r.sold m ++ parts m⟩, [.sell account slot shares paid proceeds]) := by
  have some : (b.sell account slot shares paid proceeds).isSome := by simp [sold]
  obtain ⟨held, found, -⟩ := (b.sell_isSome account slot shares paid proceeds).mp some
  refine ⟨fun j => lossesOf (law j) b.holdings.wrapper date account held shares (changes j),
    fun j member => gained date account changes j member,
    fun member => soldOf date account (heldLong held date) held changes member, ?_, ⟨held, found, rfl⟩,
    fun zero j m a y => ?_, fun r => ?_⟩
  · intro j l mem
    simp only [lossesOf, List.mem_filterMap] at mem
    obtain ⟨_, _, e⟩ := mem
    split at e
    · cases e; rfl
    · cases e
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

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] in
/-- A purchase the books accept is a trade the register accepts: it adds only acquisitions of its
own security on its day, and no loss. -/
theorem make_acquire (b after : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (date : Date) (account : Account) (security : Security) (shares paid : ℕ) (cost : Jurisdiction → ℕ)
    (changes : Jurisdiction → Person → Change) (pos : 0 < shares)
    (bought : b.acquire account security date shares paid cost = some (after, changes)) :
    ∃ r' : Register Jurisdiction Person Account Security Wrapper,
      make b r law date (.acquire account security shares paid cost) =
        some (after, r', [.acquire account security date shares paid cost]) ∧ r'.losses = r.losses ∧
      r'.sold = r.sold ∧ r'.realized = r.realized ∧ ∃ new : List (Acquisition Person Account Security),
        (∀ a ∈ new, a.security = security ∧ a.acquired = date) ∧
        r'.acquisitions = fun j => r.acquisitions j ++ new := by
  refine ⟨{ r with
      acquisitions := fun j => r.acquisitions j ++ arrivals account (b.holdings.lots account).length
        security date ((b.holdings.holding account).ownership.apportion shares pos) }, ?_, rfl, rfl, rfl, _, ?_,
      rfl⟩
  · simp [make, pos, bought]
  intro a mem
  simp only [arrivals, List.mem_map] at mem
  obtain ⟨_, _, rfl⟩ := mem
  exact ⟨rfl, rfl⟩

/-- **Each member's parts of a history of sales**, on `date`, the countries counting the proceeds as
`exchange`: for each sale in turn, out of the block it sells from in the books before it, each member's
part (`soldOf`), held long-term as the block was (`heldLong`). -/
def salesSold (date : Date) (exchange : Jurisdiction → ℕ → ℕ) :
    List (Sell Account × ℕ) → Books Jurisdiction Person Account Security Wrapper → Person →
      List (Sold Jurisdiction Account)
  | [], _ => fun _ => []
  | p :: rest, b =>
    match (b.holdings.lots p.1.account)[p.1.slot]?.join, b.sell p.1.account p.1.slot p.1.shares p.2 exchange with
    | some held, some (next, changes) => fun m =>
      soldOf date p.1.account (heldLong held date) held changes m ++ salesSold date exchange rest next m
    | _, _ => fun _ => []

omit [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] [FinEnum Jurisdiction] in
/-- No owner's part of an amount is more than all of it. -/
theorem partOf_le_amount (o : Ownership Person) (a : ℕ) (m : Person) : o.partOf a m ≤ a := by
  have := Ownership.amountOf_le_sum m (o.divide a)
  rwa [(o.divide_whole a).2.2] at this

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] in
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

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] in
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

omit [FinEnum Jurisdiction] in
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

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] in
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
      have : (soldOf date p.1.account (heldLong held date) held changes m).length ≤ 1 := by
        simp only [soldOf]; split_ifs <;> simp
      omega

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] in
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

/-- **A history of sales is accepted when the books accept it, on a register whose losses, with those
the sales leave, are apart from its acquisitions.** The sales leave the same losses, all dated `date`,
and the same realized gains and parts on any register, the parts each member's of each sale in turn
(`salesSold`), and each is made on the books exactly as the books run it as an operation. -/
theorem runTrades_sells (date : Date) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security)
    (exchange : Jurisdiction → ℕ → ℕ) :
    ∀ (ps : List (Sell Account × ℕ)) (b b' : Books Jurisdiction Person Account Security Wrapper)
      (k : Jurisdiction → Person → Change),
      b.run (ps.map fun p => Books.Op.sell p.1.account p.1.slot p.1.shares p.2 exchange) = some (b', k) →
      ∃ (fresh : Jurisdiction → List (Loss (Holder Person Account Security) Security Wrapper))
        (gain : Jurisdiction → Person → List (Realized Account)) (parts : Person → List (Sold Jurisdiction Account))
        (ops : List (Books.Op Jurisdiction Person Account Security)),
        (∀ j, ∀ l ∈ fresh j, l.date = date) ∧ parts = salesSold date exchange ps b ∧
        ((∀ j, exchange j 0 = 0) → ∀ j m a y, gainsIn (gain j m) a y = soldIn (parts m) j a y) ∧
        ∀ r : Register Jurisdiction Person Account Security Wrapper,
          Apart (fun j => (told j).identical) (fun j => r.losses j ++ fresh j) r.acquisitions →
          Books.runTrades law told
            (ps.map fun p => (date, Books.Trade.sell p.1.account p.1.slot p.1.shares p.2 exchange)) b r =
              some (b', ⟨r.acquisitions, fun j => r.losses j ++ fresh j, fun j m => r.realized j m ++ gain j m,
                fun m => r.sold m ++ parts m⟩, ops)
  | [], b, b', k, ran => by
    simp only [List.map_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, -⟩ := ran
    refine ⟨fun _ => [], fun _ _ => [], fun _ => [], [], fun _ _ mem => by simp at mem, rfl,
      fun _ _ _ _ _ => rfl, fun r _ => ?_⟩
    simp only [List.append_nil]
    rfl
  | p :: rest, b, b', k, ran => by
    simp only [List.map_cons, Books.run, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Prod.exists, Prod.mk.injEq, Books.step] at ran
    obtain ⟨next, first, stepped, after, later, ran, rfl, rfl⟩ := ran
    obtain ⟨L, G, S, dated, hS, same, made⟩ := make_sell b next law date _ _ _ _ _ _ stepped
    obtain ⟨F, G', S', ops, dated', hS', same', ok⟩ :=
      runTrades_sells date law told exchange rest next after later ran
    refine ⟨fun j => L j ++ F j, fun j m => G j m ++ G' j m, fun m => S m ++ S' m,
      [] ++ [Books.Op.sell p.1.account p.1.slot p.1.shares p.2 exchange] ++ ops, fun j l mem => ?_, ?_,
      fun zero j m a y => by rw [gainsIn_append, soldIn_append, same zero, same' zero], fun r apart => ?_⟩
    · rcases List.mem_append.mp mem with m | m
      · exact dated j l m
      · exact dated' j l m
    · obtain ⟨held, found, rfl⟩ := hS
      subst hS'
      funext m
      simp [salesSold, found, stepped]
    have clear : Clear (fun j => (told j).identical) r := fun j l mem a amem =>
      apart j l (List.mem_append_left _ mem) a amem
    have apart₁ : Apart (fun j => (told j).identical)
        (fun j => (⟨r.acquisitions, fun j => r.losses j ++ L j, fun j m => r.realized j m ++ G j m,
          fun m => r.sold m ++ S m⟩ :
          Register Jurisdiction Person Account Security Wrapper).losses j ++ F j) r.acquisitions :=
      fun j l mem a amem => apart j l (by simpa [List.append_assoc] using mem) a amem
    have ok' := ok _ apart₁
    simp only [List.append_assoc] at ok'
    simp [Books.runTrades, Books.trade, clear.settleAll, made, ok']

/-- One purchase: the account, the security, the shares, the cash paid and its cost in each
country. -/
structure Purchase (Jurisdiction Account Security : Type) where
  account : Account
  security : Security
  shares : ℕ
  paid : ℕ
  cost : Jurisdiction → ℕ

/-- **A history of purchases is accepted when the books accept it, on a clear register where no
purchase is of the security of a loss whose period it falls in, or of one identical to it.** Each
purchase, dated `date`, is made on the books exactly as the books run it as an operation, the
register's losses are as they were, and it is still clear. -/
theorem runTrades_buys (date : Date) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) :
    ∀ (qs : List (Purchase Jurisdiction Account Security)) (b b' : Books Jurisdiction Person Account Security Wrapper)
      (k : Jurisdiction → Person → Change) (r : Register Jurisdiction Person Account Security Wrapper),
      (∀ q ∈ qs, 0 < q.shares) → Clear (fun j => (told j).identical) r →
      (∀ j, ∀ l ∈ r.losses j, l.date.within l.replacing.days date → ∀ q ∈ qs,
        (decide (q.security = l.security) || (told j).identical l.security q.security) = false) →
      b.run (qs.map fun q => Books.Op.acquire q.account q.security date q.shares q.paid q.cost) = some (b', k) →
      ∃ r' ops, Books.runTrades law told
          (qs.map fun q => (date, Books.Trade.acquire q.account q.security q.shares q.paid q.cost)) b r =
            some (b', r', ops) ∧ (∀ j, r'.losses j = r.losses j) ∧ r'.sold = r.sold ∧
          r'.realized = r.realized ∧ Clear (fun j => (told j).identical) r'
  | [], b, b', k, r, _, clear, _, ran => by
    simp only [List.map_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, -⟩ := ran
    exact ⟨r, [], rfl, fun _ => rfl, rfl, rfl, clear⟩
  | q :: rest, b, b', k, r, pos, clear, replaces, ran => by
    simp only [List.map_cons, Books.run, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Prod.exists, Prod.mk.injEq, Books.step] at ran
    obtain ⟨next, first, stepped, after, later, ran, rfl, rfl⟩ := ran
    obtain ⟨r₁, made, losses, sold₁, realized₁, new, own, acquisitions⟩ :=
      make_acquire b next r law date q.account q.security q.shares q.paid q.cost _
        (pos q List.mem_cons_self) stepped
    have clear' : Clear (fun j => (told j).identical) r₁ := fun j l mem a amem w => by
      rw [show r₁.losses j = r.losses j from congrFun losses j] at mem
      rw [show r₁.acquisitions j = r.acquisitions j ++ new from congrFun acquisitions j] at amem
      rcases List.mem_append.mp amem with old | fresh
      · exact clear j l mem a old w
      · obtain ⟨sec, day⟩ := own a fresh
        rw [sec]
        exact replaces j l mem (day ▸ w) q List.mem_cons_self
    obtain ⟨r', ops, ok, kept, sold', realized', clear''⟩ := runTrades_buys date law told rest next after later r₁
      (fun q' mem => pos q' (List.mem_cons_of_mem _ mem)) clear'
      (fun j l mem w q' qmem => by
        rw [show r₁.losses j = r.losses j from congrFun losses j] at mem
        exact replaces j l mem w q' (List.mem_cons_of_mem _ qmem)) ran
    refine ⟨r', [] ++ [Books.Op.acquire q.account q.security date q.shares q.paid q.cost] ++ ops, ?_,
      fun j => by rw [kept j]; exact congrFun losses j, sold'.trans sold₁, realized'.trans realized₁, clear''⟩
    simp [Books.runTrades, Books.trade, clear.settleAll, made, ok]

/-! ## 3. The whole basket -/

variable {Item Carry : Type}

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] in
/-- What a basket's sales are paid does not read the register. -/
theorem proceeds_register (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (r : Register Jurisdiction Person Account Security Wrapper) (price : Security → ℕ)
    (charge : Account → Security → ℕ) (all : List (Sell Account)) :
    ∀ earlier rest : List (Sell Account),
      ({ h with register := r } : Household Jurisdiction Person Account Security Wrapper Status Item Carry).proceeds
        price charge all earlier rest = h.proceeds price charge all earlier rest
  | _, [] => rfl
  | earlier, s :: rest => by
    simp only [Household.proceeds, proceeds_register h r price charge all (earlier ++ [s]) rest]
    rfl

/-- **A basket of plain sales and purchases is accepted when the books accept them.** The basket has
no transfers and no purchase of a forbidden security, and the household's register is clear; its
sales run on the books as operations, the fee is paid in full from what is left, and the purchases
run on the books after that. The losses the sales leave (those they leave on a register with nothing
waiting) are apart from the acquisitions waiting, and no purchase is of the security of a loss, waiting
or left by the sales, whose period it falls in, or of one identical to it. Then the specification's
all-or-nothing basket (`Household.rebalance`) is accepted, and the household afterwards is the one
before with the books those operations leave and a register that is still clear. -/
theorem rebalance_runs
    (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (identical : Jurisdiction → Security → Security → Bool) (month : Month)
    (quote : Date → Security → ℕ) (policy : Permissions Account Security)
    (basket : Rebalance Account Security) (exchange : Date → Jurisdiction → ℕ → ℕ)
    (dated : basket.date.toMonth = month) (allowed : basket.allowed policy = true)
    (transfers : basket.transfers = [])
    (forbidden : (basket.buys.any fun bu => h.plan.forbidden bu.security) = false)
    (pos : ∀ bu ∈ basket.buys, 0 < bu.shares)
    (clear : Clear identical h.register)
    (b1 b2 b3 : Books Jurisdiction Person Account Security Wrapper)
    (k1 k2 k3 : Jurisdiction → Person → Change)
    (sales_ran : h.books.run
      ((basket.sells.zip (h.proceeds (quote basket.date) basket.charges basket.sells [] basket.sells)).map
        fun p => Books.Op.sell p.1.account p.1.slot p.1.shares p.2 (exchange basket.date)) = some (b1, k1))
    (fops : List (Books.Op Jurisdiction Person Account Security))
    (fee : b1.fundBy .ordered basket.funding basket.fee = (fops, 0)) (fee_ran : b1.run fops = some (b2, k2))
    (no_wash : ∀ sold sales,
      ({ h with register := Register.empty } : Household Jurisdiction Person Account Security Wrapper Status Item
        Carry).trade law identical basket.date (quote basket.date) exchange basket.sells basket.charges [] =
        some (sold, sales) →
      Apart identical sold.register.losses h.register.acquisitions ∧
      ∀ j, ∀ l ∈ h.register.losses j ++ sold.register.losses j, l.date.within l.replacing.days basket.date →
        ∀ bu ∈ basket.buys, (decide (bu.security = l.security) || identical j l.security bu.security) = false)
    (purchases_ran : b2.run
      (basket.buys.map fun bu => Books.Op.acquire bu.account bu.security basket.date bu.shares
        (Share.value bu.shares (quote basket.date bu.security) + bu.charge)
        (fun j => exchange basket.date j (Share.value bu.shares (quote basket.date bu.security) + bu.charge))) =
      some (b3, k3)) :
    ∃ h' ops, h.rebalance law identical month quote policy basket exchange = some (h', ops) ∧
      h' = { h with books := b3, register := h'.register } ∧ Clear identical h'.register ∧
      (∀ m, h'.register.sold m = h.register.sold m ++ salesSold basket.date (exchange basket.date)
        (basket.sells.zip (h.proceeds (quote basket.date) basket.charges basket.sells [] basket.sells)) h.books m) ∧
      ((∀ j, exchange basket.date j 0 = 0) → GrewBySales h.register h'.register) := by
  obtain ⟨F, G, S, ops₁, -, hS, same, sold_ok⟩ := runTrades_sells basket.date law (h.matching law identical)
    (exchange basket.date) _ h.books b1 k1 sales_ran
  have trade_on : ∀ r : Register Jurisdiction Person Account Security Wrapper,
      Apart identical (fun j => r.losses j ++ F j) r.acquisitions →
      ({ h with register := r } : Household Jurisdiction Person Account Security Wrapper Status Item Carry).trade
        law identical basket.date (quote basket.date) exchange basket.sells basket.charges [] =
        some ({ h with books := b1, register :=
          ⟨r.acquisitions, fun j => r.losses j ++ F j, fun j m => r.realized j m ++ G j m,
            fun m => r.sold m ++ S m⟩ }, ops₁) := by
    intro r apart
    simp only [Household.trade, List.any_nil, Bool.false_eq_true, ↓reduceIte]
    have pr : ({ h with register := r } : Household Jurisdiction Person Account Security Wrapper Status Item
        Carry).priced (quote basket.date) basket.charges (exchange basket.date) basket.sells [] =
        h.priced (quote basket.date) basket.charges (exchange basket.date) basket.sells [] := by
      simp only [Household.priced, proceeds_register]
    have : (h.priced (quote basket.date) basket.charges (exchange basket.date) basket.sells []).map
        (basket.date, ·) = (basket.sells.zip
          (h.proceeds (quote basket.date) basket.charges basket.sells [] basket.sells)).map
          fun p => (basket.date, Books.Trade.sell p.1.account p.1.slot p.1.shares p.2 (exchange basket.date)) := by
      simp [Household.priced, List.map_map, Function.comp_def]
    have same : ({ h with register := r } : Household Jurisdiction Person Account Security Wrapper Status Item
        Carry).matching law identical = h.matching law identical := rfl
    rw [pr, this, same, sold_ok r apart]
    rfl
  obtain ⟨fresh_apart, no_wash'⟩ := no_wash _ _ (trade_on Register.empty (fun _ _ _ _ mem => by
    simp [Register.empty] at mem))
  simp only [Register.empty, List.nil_append] at fresh_apart no_wash'
  have apart₁ : Apart identical (fun j => h.register.losses j ++ F j) h.register.acquisitions :=
    fun j l mem a amem w => by
      rcases List.mem_append.mp mem with old | new
      · exact clear j l old a amem w
      · exact fresh_apart j l new a amem w
  let r₁ : Register Jurisdiction Person Account Security Wrapper :=
    ⟨h.register.acquisitions, fun j => h.register.losses j ++ F j, fun j m => h.register.realized j m ++ G j m,
      fun m => h.register.sold m ++ S m⟩
  have traded : h.trade law identical basket.date (quote basket.date) exchange basket.sells basket.charges [] =
      some ({ h with books := b1, register := r₁ }, ops₁) := trade_on h.register apart₁
  have spent : ({ h with books := b1, register := r₁ } : Household Jurisdiction Person Account Security Wrapper
      Status Item Carry).spend basket.funding basket.fee =
      ({ h with books := b2, register := r₁ }, fops, 0) := by
    simp [Household.spend, fee, fee_ran]
  let qs : List (Purchase Jurisdiction Account Security) := basket.buys.map fun bu =>
    ⟨bu.account, bu.security, bu.shares, Share.value bu.shares (quote basket.date bu.security) + bu.charge,
      fun j => exchange basket.date j (Share.value bu.shares (quote basket.date bu.security) + bu.charge)⟩
  obtain ⟨r₂, ops₂, bought_ok, -, sold₂, realized₂, clear₂⟩ := runTrades_buys basket.date law (h.matching law identical)
    qs b2 b3 k3 r₁ (fun q mem => by
      obtain ⟨bu, bmem, rfl⟩ := List.mem_map.mp mem
      exact pos bu bmem)
    apart₁
    (fun j l mem w q qmem => by
      obtain ⟨bu, bmem, rfl⟩ := List.mem_map.mp qmem
      exact no_wash' j l mem w bu bmem)
    (by simp only [qs, List.map_map]; exact purchases_ran)
  have bought : ({ h with books := b2, register := r₁ } : Household Jurisdiction Person Account Security
      Wrapper Status Item Carry).trade law identical basket.date (quote basket.date) exchange []
      (fun _ _ => 0) basket.buys = some ({ h with books := b3, register := r₂ }, ops₂) := by
    have priced : (({ h with books := b2, register := r₁ } : Household Jurisdiction Person Account Security
        Wrapper Status Item Carry).priced (quote basket.date) (fun _ _ => 0) (exchange basket.date) []
        basket.buys).map (basket.date, ·) =
        qs.map fun q => (basket.date, Books.Trade.acquire q.account q.security q.shares q.paid q.cost) := by
      simp [Household.priced, qs, List.map_map, Function.comp_def]
    have same : ∀ (b : Books Jurisdiction Person Account Security Wrapper)
        (r : Register Jurisdiction Person Account Security Wrapper),
        ({ h with books := b, register := r } : Household Jurisdiction Person Account Security Wrapper
          Status Item Carry).matching law identical = h.matching law identical := fun _ _ => rfl
    simp only [Household.trade, forbidden, Bool.false_eq_true, ↓reduceIte, priced, same, bought_ok]
    rfl
  have rebalanced : h.rebalance law identical month quote policy basket exchange =
      some ({ h with books := b3, register := r₂ }, ops₁ ++ [] ++ fops ++ ops₂) := by
    simp only [Household.rebalance, dated, allowed, ne_eq, not_true_eq_false, Bool.true_eq_false, or_self,
      ↓reduceIte, traded, transfers, Household.routes, List.map_nil, Books.run, bind, pure, Option.bind_some, spent]
    rw [bought]
    rfl
  refine ⟨_, _, rebalanced, rfl, clear₂, fun m => by rw [sold₂, ← hS], fun zero => ?_⟩
  exact (GrewBySales.of_append h.register h.register.acquisitions (fun j => h.register.losses j ++ F j) G S
    (same zero)).congr realized₂ sold₂

end Merrillfront.Simulator.Ledger.TieBasket
