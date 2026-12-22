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
  `settleAll_none`, and for a register where no acquisition is of a security that could replace a
  loss, `Quiet.settleAll`).
* Section 2: a history of sales made on a register with no acquisition (`runTrades_sells`) and a
  history of purchases made on a quiet register that replace no loss (`runTrades_buys`) are accepted
  exactly as the books accept them as operations.
* Section 3: a basket with no transfers, whose sales and purchases the books accept and whose
  sales leave no loss a purchase could replace, is accepted (`rebalance_runs`).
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

/-- **A quiet register**: no acquisition is of a security that is, or is identical to, the security
of any loss, in any country. Nothing in it can replace anything. -/
def Quiet (told : Jurisdiction → Matching (Holder Person Account Security) Security) (_now : Date)
    (r : Register Jurisdiction Person Account Security Wrapper) : Prop :=
  ∀ j, ∀ l ∈ r.losses j, ∀ a ∈ r.acquisitions j,
    (decide (a.security = l.security) || (told j).identical l.security a.security) = false

/-- **Settling a quiet register changes nothing**, in any countries, on any day. -/
theorem Quiet.settleAll {told : Jurisdiction → Matching (Holder Person Account Security) Security}
    {now : Date} {r : Register Jurisdiction Person Account Security Wrapper} (quiet : Quiet told now r)
    (js : List Jurisdiction) (b : Books Jurisdiction Person Account Security Wrapper) :
    Books.settleAll told now js b r = some (b, r, []) :=
  settleAll_none told now js b r fun j l mem a amem => by
    have no := quiet j l mem a amem
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at no
    simp [Loss.replacedBy, candidate, no]

/-! ## 2. Histories of sales and of purchases -/

variable [FinEnum Jurisdiction]

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] in
/-- A sale the books accept is a trade the register accepts: it adds only losses. -/
theorem make_sell (b after : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (date : Date) (account : Account) (slot shares paid : ℕ) (proceeds : Jurisdiction → ℕ → ℕ)
    (changes : Jurisdiction → Person → Change)
    (sold : b.sell account slot shares paid proceeds = some (after, changes)) :
    ∃ r', make b r law date (.sell account slot shares paid proceeds) =
        some (after, r', [.sell account slot shares paid proceeds]) ∧ r'.acquisitions = r.acquisitions := by
  have some : (b.sell account slot shares paid proceeds).isSome := by simp [sold]
  obtain ⟨held, found, -⟩ := (b.sell_isSome account slot shares paid proceeds).mp some
  refine ⟨{ r with
    losses := fun j => r.losses j ++ lossesOf (law j) b.holdings.wrapper date account held shares (changes j)
    realized := fun j member => r.realized j member ++ gained date account changes j member }, ?_, rfl⟩
  simp [make, found, sold]

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] in
/-- A purchase the books accept is a trade the register accepts: it adds only acquisitions of its
own security, and no loss. -/
theorem make_acquire (b after : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (date : Date) (account : Account) (security : Security) (shares paid : ℕ) (cost : Jurisdiction → ℕ)
    (changes : Jurisdiction → Person → Change) (pos : 0 < shares)
    (bought : b.acquire account security date shares paid cost = some (after, changes)) :
    ∃ r' : Register Jurisdiction Person Account Security Wrapper,
      make b r law date (.acquire account security shares paid cost) =
        some (after, r', [.acquire account security date shares paid cost]) ∧ r'.losses = r.losses ∧
      ∃ new : List (Acquisition Person Account Security), (∀ a ∈ new, a.security = security) ∧
        r'.acquisitions = fun j => r.acquisitions j ++ new := by
  refine ⟨{ r with
      acquisitions := fun j => r.acquisitions j ++ arrivals account (b.holdings.lots account).length
        security date ((b.holdings.holding account).ownership.apportion shares pos) }, ?_, rfl, _, ?_, rfl⟩
  · simp [make, pos, bought]
  intro a mem
  simp only [arrivals, List.mem_map] at mem
  obtain ⟨_, _, rfl⟩ := mem
  rfl

/-- **A history of sales is accepted when the books accept it, on a register with no acquisition.**
Each sale, dated `date`, is made on the books exactly as the books run it as an operation, and
the register still holds no acquisition afterwards. -/
theorem runTrades_sells (date : Date) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security)
    (exchange : Jurisdiction → ℕ → ℕ) :
    ∀ (ps : List (Sell Account × ℕ)) (b b' : Books Jurisdiction Person Account Security Wrapper)
      (k : Jurisdiction → Person → Change) (r : Register Jurisdiction Person Account Security Wrapper),
      (∀ j, r.acquisitions j = []) →
      b.run (ps.map fun p => Books.Op.sell p.1.account p.1.slot p.1.shares p.2 exchange) = some (b', k) →
      ∃ r' ops, Books.runTrades law told
          (ps.map fun p => (date, Books.Trade.sell p.1.account p.1.slot p.1.shares p.2 exchange)) b r =
            some (b', r', ops) ∧ ∀ j, r'.acquisitions j = []
  | [], b, b', k, r, empty, ran => by
    simp only [List.map_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, -⟩ := ran
    exact ⟨r, [], rfl, empty⟩
  | p :: rest, b, b', k, r, empty, ran => by
    simp only [List.map_cons, Books.run, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Prod.exists, Prod.mk.injEq, Books.step] at ran
    obtain ⟨next, first, stepped, after, later, ran, rfl, rfl⟩ := ran
    obtain ⟨r₁, made, acquisitions⟩ := make_sell b next r law date _ _ _ _ _ _ stepped
    obtain ⟨r', ops, ok, empty'⟩ := runTrades_sells date law told exchange rest next after later r₁
      (fun j => by rw [show r₁.acquisitions j = r.acquisitions j from congrFun acquisitions j]; exact empty j) ran
    refine ⟨r', [] ++ [Books.Op.sell p.1.account p.1.slot p.1.shares p.2 exchange] ++ ops, ?_, empty'⟩
    have none : ∀ j, ∀ l ∈ r.losses j, ∀ a ∈ r.acquisitions j,
        l.replacedBy (told j) date (b.candidate a) = false := fun j l _ a mem => by simp [empty j] at mem
    simp [Books.runTrades, Books.trade, settleAll_none told date _ b r none, made, ok]

/-- One purchase: the account, the security, the shares, the cash paid and its cost in each
country. -/
structure Purchase (Jurisdiction Account Security : Type) where
  account : Account
  security : Security
  shares : ℕ
  paid : ℕ
  cost : Jurisdiction → ℕ

/-- **A history of purchases is accepted when the books accept it, on a quiet register where no
purchase replaces a loss.** Each purchase, dated `date`, is made on the books exactly as the books
run it as an operation, the register's losses are as they were, and it is still quiet. -/
theorem runTrades_buys (date : Date) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) :
    ∀ (qs : List (Purchase Jurisdiction Account Security)) (b b' : Books Jurisdiction Person Account Security Wrapper)
      (k : Jurisdiction → Person → Change) (r : Register Jurisdiction Person Account Security Wrapper),
      (∀ q ∈ qs, 0 < q.shares) → Quiet told date r →
      (∀ j, ∀ l ∈ r.losses j, ∀ q ∈ qs,
        (decide (q.security = l.security) || (told j).identical l.security q.security) = false) →
      b.run (qs.map fun q => Books.Op.acquire q.account q.security date q.shares q.paid q.cost) = some (b', k) →
      ∃ r' ops, Books.runTrades law told
          (qs.map fun q => (date, Books.Trade.acquire q.account q.security q.shares q.paid q.cost)) b r =
            some (b', r', ops) ∧ (∀ j, r'.losses j = r.losses j) ∧ Quiet told date r'
  | [], b, b', k, r, _, quiet, _, ran => by
    simp only [List.map_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, -⟩ := ran
    exact ⟨r, [], rfl, fun _ => rfl, quiet⟩
  | q :: rest, b, b', k, r, pos, quiet, replaces, ran => by
    simp only [List.map_cons, Books.run, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Prod.exists, Prod.mk.injEq, Books.step] at ran
    obtain ⟨next, first, stepped, after, later, ran, rfl, rfl⟩ := ran
    obtain ⟨r₁, made, losses, new, own, acquisitions⟩ :=
      make_acquire b next r law date q.account q.security q.shares q.paid q.cost _
        (pos q List.mem_cons_self) stepped
    have quiet' : Quiet told date r₁ := fun j l mem a amem => by
      rw [show r₁.losses j = r.losses j from congrFun losses j] at mem
      rw [show r₁.acquisitions j = r.acquisitions j ++ new from congrFun acquisitions j] at amem
      rcases List.mem_append.mp amem with old | fresh
      · exact quiet j l mem a old
      · rw [own a fresh]; exact replaces j l mem q List.mem_cons_self
    obtain ⟨r', ops, ok, kept, quiet''⟩ := runTrades_buys date law told rest next after later r₁
      (fun q' mem => pos q' (List.mem_cons_of_mem _ mem)) quiet'
      (fun j l mem q' qmem => by
        rw [show r₁.losses j = r.losses j from congrFun losses j] at mem
        exact replaces j l mem q' (List.mem_cons_of_mem _ qmem)) ran
    refine ⟨r', [] ++ [Books.Op.acquire q.account q.security date q.shares q.paid q.cost] ++ ops, ?_,
      fun j => by rw [kept j]; exact congrFun losses j, quiet''⟩
    simp [Books.runTrades, Books.trade, quiet.settleAll, made, ok]

/-! ## 3. The whole basket -/

variable {Item Carry : Type}

/-- **A basket of plain sales and purchases is accepted when the books accept them.** The basket has
no transfers, no purchase of a forbidden security, and the household holds no acquisition; its
sales run on the books as operations, the fee is paid in full from what is left, and the purchases
run on the books after that. No sale leaves a loss that a purchase may replace. Then the
specification's all-or-nothing basket (`Household.rebalance`) is accepted, and the household
afterwards is the one before with the books those operations leave and a register that is quiet:
nothing in it can replace any of its losses. -/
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
    (empty : ∀ j, h.register.acquisitions j = [])
    (b1 b2 b3 : Books Jurisdiction Person Account Security Wrapper)
    (k1 k2 k3 : Jurisdiction → Person → Change)
    (sales_ran : h.books.run
      ((basket.sells.zip (h.proceeds (quote basket.date) basket.charges basket.sells [] basket.sells)).map
        fun p => Books.Op.sell p.1.account p.1.slot p.1.shares p.2 (exchange basket.date)) = some (b1, k1))
    (fops : List (Books.Op Jurisdiction Person Account Security))
    (fee : b1.fundBy .ordered basket.funding basket.fee = (fops, 0)) (fee_ran : b1.run fops = some (b2, k2))
    (no_wash : ∀ sold sales,
      h.trade law identical basket.date (quote basket.date) exchange basket.sells basket.charges [] =
        some (sold, sales) →
      ∀ j, ∀ l ∈ sold.register.losses j, ∀ bu ∈ basket.buys,
        (decide (bu.security = l.security) || (h.matching law identical j).identical l.security bu.security) = false)
    (purchases_ran : b2.run
      (basket.buys.map fun bu => Books.Op.acquire bu.account bu.security basket.date bu.shares
        (Share.value bu.shares (quote basket.date bu.security) + bu.charge)
        (fun j => exchange basket.date j (Share.value bu.shares (quote basket.date bu.security) + bu.charge))) =
      some (b3, k3)) :
    ∃ h' ops, h.rebalance law identical month quote policy basket exchange = some (h', ops) ∧
      h' = { h with books := b3, register := h'.register } ∧ Quiet (h.matching law identical) basket.date h'.register := by
  obtain ⟨r₁, ops₁, sold_ok, empty₁⟩ := runTrades_sells basket.date law (h.matching law identical)
    (exchange basket.date) _ h.books b1 k1 h.register empty sales_ran
  have traded : h.trade law identical basket.date (quote basket.date) exchange basket.sells basket.charges [] =
      some ({ h with books := b1, register := r₁ }, ops₁) := by
    simp only [Household.trade, List.any_nil, Bool.false_eq_true, ↓reduceIte]
    have : (h.priced (quote basket.date) basket.charges (exchange basket.date) basket.sells []).map
        (basket.date, ·) = (basket.sells.zip
          (h.proceeds (quote basket.date) basket.charges basket.sells [] basket.sells)).map
          fun p => (basket.date, Books.Trade.sell p.1.account p.1.slot p.1.shares p.2 (exchange basket.date)) := by
      simp [Household.priced, List.map_map, Function.comp_def]
    rw [this, sold_ok]
    rfl
  have spent : ({ h with books := b1, register := r₁ } : Household Jurisdiction Person Account Security Wrapper
      Status Item Carry).spend basket.funding basket.fee =
      ({ h with books := b2, register := r₁ }, fops, 0) := by
    simp [Household.spend, fee, fee_ran]
  have no_wash' := no_wash _ _ traded
  let qs : List (Purchase Jurisdiction Account Security) := basket.buys.map fun bu =>
    ⟨bu.account, bu.security, bu.shares, Share.value bu.shares (quote basket.date bu.security) + bu.charge,
      fun j => exchange basket.date j (Share.value bu.shares (quote basket.date bu.security) + bu.charge)⟩
  obtain ⟨r₂, ops₂, bought_ok, -, quiet₂⟩ := runTrades_buys basket.date law (h.matching law identical)
    qs b2 b3 k3 r₁ (fun q mem => by
      obtain ⟨bu, bmem, rfl⟩ := List.mem_map.mp mem
      exact pos bu bmem)
    (fun j l mem a amem => by simp [empty₁ j] at amem)
    (fun j l mem q qmem => by
      obtain ⟨bu, bmem, rfl⟩ := List.mem_map.mp qmem
      exact no_wash' j l mem bu bmem)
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
  exact ⟨_, _, rebalanced, rfl, quiet₂⟩

end Merrillfront.Simulator.Ledger.TieBasket
