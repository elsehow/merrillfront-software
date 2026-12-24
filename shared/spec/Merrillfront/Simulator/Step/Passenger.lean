module

public import Merrillfront.Simulator.Step.Rebalance
public import Merrillfront.Simulator.Step.Gifts

/-! # Cash is a passenger in the month

What a month does to records, lots and holdings after the tax is paid. -/

@[expose] public section

namespace Merrillfront

variable {Jurisdiction Person Account Security Wrapper Status Item Carry Election : Type} {Rates : Jurisdiction → Type}
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]
  [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account]

/-! ## Cash is a passenger

What the month does to records, lots and holdings after the tax is paid does not read the cash: two
households that differ only in cash go through the rest of the month alike. -/

namespace Books

def withCash (b : Books Jurisdiction Person Account Security Wrapper) (c : Account → ℕ) :
    Books Jurisdiction Person Account Security Wrapper :=
  { b with holdings := { b.holdings with cash := c }, agrees := b.agrees }

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [FinEnum Person] [FinEnum Account] in
theorem takeOut_cash (h : Holdings Person Account Security Wrapper) (c : Account → ℕ) (account : Account) (slot shares : ℕ) :
    ({ h with cash := c } : Holdings Person Account Security Wrapper).takeOut account slot shares =
      (h.takeOut account slot shares).map fun (a, t) => ({ a with cash := c }, t) := by
  unfold Holdings.takeOut
  rcases hl : (h.lots account)[slot]? with _ | _ | held
  · simp
  · simp
  · by_cases ok : 0 < shares ∧ shares ≤ held.shares <;> simp [ok]

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [FinEnum Person] [FinEnum Account] in
theorem split_cash (h : Holdings Person Account Security Wrapper) (c : Account → ℕ) (account : Account) (slot shares : ℕ) :
    ({ h with cash := c } : Holdings Person Account Security Wrapper).split account slot shares =
      (h.split account slot shares).map fun (a, t) => ({ a with cash := c }, t) := by
  unfold Holdings.split
  rw [takeOut_cash]
  cases h.takeOut account slot shares <;> simp [Holdings.addBlock]

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] in
omit [FinEnum Person] [FinEnum Account] in
theorem split_withCash (b : Books Jurisdiction Person Account Security Wrapper) (c : Account → ℕ) (account : Account)
    (slot shares : ℕ) :
    (b.withCash c).split account slot shares = (b.split account slot shares).map (·.withCash c) := by
  unfold Books.split
  have e := split_cash b.holdings c account slot shares
  simp only [withCash]
  split <;> split <;> simp_all
  obtain ⟨rfl, rfl⟩ := e; rfl

omit [DecidableEq Security] [Fintype Account] [FinEnum Person] [FinEnum Account] in
theorem passBlock_cash (h : Holdings Person Account Security Wrapper) (c : Account → ℕ) (account : Account) (slot : ℕ)
    (died : Person) (successors : Ownership Person) :
    ({ h with cash := c } : Holdings Person Account Security Wrapper).passBlock account slot died successors =
      { h.passBlock account slot died successors with cash := c } := by
  unfold Holdings.passBlock
  rcases hl : (h.lots account)[slot]? with _ | _ | held <;> simp

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] in
omit [FinEnum Person] [FinEnum Account] in
theorem pass_withCash (b : Books Jurisdiction Person Account Security Wrapper) (c : Account → ℕ) (account : Account)
    (slot : ℕ) (died : Person) (successors : Ownership Person) (valued : Jurisdiction → Option Valued) :
    (b.withCash c).pass account slot died successors valued =
      ((b.pass account slot died successors valued).1.withCash c, (b.pass account slot died successors valued).2) := by
  unfold Books.pass
  split
  · rename_i held found
    split
    · rename_i held' found'
      have same : held' = held := by
        have := found'.symm.trans (show ((b.withCash c).holdings.lots account)[slot]? = _ from found)
        simpa using this
      subst same
      simp only [withCash, passBlock_cash]
      rfl
    · rename_i other
      exact absurd found (other held)
  · rename_i other
    split
    · rename_i held' found'
      exact absurd found' (other held')
    · rfl

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
theorem defer_withCash (b : Books Jurisdiction Person Account Security Wrapper) (c : Account → ℕ) (j : Jurisdiction)
    (seller acquirer : Person) (key : Key Account Security) (amount : ℕ) :
    (b.withCash c).defer j seller acquirer key amount =
      (b.defer j seller acquirer key amount).map fun (a, ch) => (a.withCash c, ch) := by
  unfold Books.defer
  split
  · rename_i none
    split
    · rfl
    · rename_i r found
      exact absurd (none.symm.trans found) (by simp)
  · rename_i r found
    split
    · rename_i none
      exact absurd (none.symm.trans found) (by simp)
    · rename_i r' found'
      have same : r' = r := by
        have := found'.symm.trans found
        simpa using this
      subst same
      rfl

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
theorem rebase_withCash (b : Books Jurisdiction Person Account Security Wrapper) (c : Account → ℕ) (j : Jurisdiction)
    (member : Person) (key : Key Account Security) (shares value : ℕ) :
    (b.withCash c).rebase j member key shares value =
      (b.rebase j member key shares value).map fun (a, cost) => (a.withCash c, cost) := by
  unfold Books.rebase
  split
  · rename_i none
    split
    · rfl
    · rename_i r cost found
      exact absurd (none.symm.trans found) (by simp)
  · rename_i r cost found
    split
    · rename_i none
      exact absurd (none.symm.trans found) (by simp)
    · rename_i r' cost' found'
      have same : (r', cost') = (r, cost) := by
        have := found'.symm.trans found
        simpa using this
      cases same
      rfl

omit [DecidableEq Person] [DecidableEq Security] [Fintype Account] [FinEnum Person] [FinEnum Account] in
theorem holdFrom_cash (h : Holdings Person Account Security Wrapper) (c : Account → ℕ) (account : Account) (slot : ℕ)
    (start : Date) :
    ({ h with cash := c } : Holdings Person Account Security Wrapper).holdFrom account slot start =
      { h.holdFrom account slot start with cash := c } := by
  unfold Holdings.holdFrom
  rcases (h.lots account)[slot]? with _ | _ | held
  · simp
  · simp
  · by_cases lt : start.days < held.acquired.days <;> simp [lt]

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] in
omit [FinEnum Person] [FinEnum Account] in
theorem holdFrom_withCash (b : Books Jurisdiction Person Account Security Wrapper) (c : Account → ℕ) (account : Account)
    (slot : ℕ) (start : Date) :
    (b.withCash c).holdFrom account slot start = (b.holdFrom account slot start).withCash c := by
  unfold Books.holdFrom withCash
  simp only [holdFrom_cash]

/-- An operation that moves no cash and reads none. -/
def Op.cashFree : Op Jurisdiction Person Account Security → Prop
  | .deposit .. | .withdraw .. | .transfer .. | .acquire .. | .sell .. => False
  | _ => True

omit [FinEnum Jurisdiction] in
omit [FinEnum Person] [FinEnum Account] in
theorem step_withCash (b : Books Jurisdiction Person Account Security Wrapper) (c : Account → ℕ)
    (op : Op Jurisdiction Person Account Security) (free : op.cashFree) :
    (b.withCash c).step op = (b.step op).map fun (a, ch) => (a.withCash c, ch) := by
  cases op with
  | deposit account amount => exact absurd free id
  | withdraw account amount => exact absurd free id
  | transfer source target amount => exact absurd free id
  | acquire account security acquired shares paid cost => exact absurd free id
  | sell account slot shares proceeds => exact absurd free id
  | split account slot shares =>
    simp only [Books.step, split_withCash, Option.map_map]; rfl
  | pass account slot died successors valued =>
    simp only [Books.step, pass_withCash]; rfl
  | defer j seller acquirer key amount =>
    simp only [Books.step, defer_withCash]
  | deny j member amount => rfl
  | stepUp j member key shares value =>
    simp only [Books.step, rebase_withCash, Option.map_map]; rfl
  | deemSale j member key shares value =>
    simp only [Books.step, rebase_withCash, Option.map_map]; rfl
  | retitle holding => rfl
  | hold account slot start =>
    simp only [Books.step, holdFrom_withCash, Option.map_some]

omit [FinEnum Jurisdiction] in
omit [FinEnum Person] [FinEnum Account] in
theorem run_withCash (c : Account → ℕ) :
    ∀ (ops : List (Op Jurisdiction Person Account Security)) (_free : ∀ op ∈ ops, op.cashFree)
      (b : Books Jurisdiction Person Account Security Wrapper),
    (b.withCash c).run ops = (b.run ops).map fun (a, ch) => (a.withCash c, ch)
  | [], _, b => rfl
  | op :: rest, free, b => by
    simp only [Books.run, step_withCash b c op (free op List.mem_cons_self)]
    cases b.step op with
    | none => rfl
    | some r =>
      simp only [Option.map_some, Option.bind_some]
      rw [run_withCash c rest (fun op mem => free op (List.mem_cons_of_mem _ mem))]
      cases r.1.run rest <;> rfl

omit [FinEnum Jurisdiction] in
omit [FinEnum Person] [FinEnum Account] in
theorem book_withCash (date : Date) (c : Account → ℕ) :
    ∀ (ops : List (Op Jurisdiction Person Account Security × Account)) (_free : ∀ p ∈ ops, p.1.cashFree)
      (b : Books Jurisdiction Person Account Security Wrapper) (r : Register Jurisdiction Person Account Security Wrapper),
    Books.book date ops (b.withCash c) r = (Books.book date ops b r).map fun (a, r') => (a.withCash c, r')
  | [], _, b, r => rfl
  | (op, account) :: rest, free, b, r => by
    simp only [Books.book, step_withCash b c op (free (op, account) List.mem_cons_self)]
    cases b.step op with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.bind_some]
      rw [book_withCash date c rest (fun p mem => free p (List.mem_cons_of_mem _ mem))]

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
theorem eq_of_parts (x y : Books Jurisdiction Person Account Security Wrapper) (holdings : x.holdings = y.holdings)
    (pools : x.pools = y.pools) (records : x.records = y.records) : x = y := by
  cases x; cases y; simp_all

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
theorem withCash_withCash (b : Books Jurisdiction Person Account Security Wrapper) (c c' : Account → ℕ) :
    (b.withCash c).withCash c' = b.withCash c' := rfl

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
theorem withCash_self (b : Books Jurisdiction Person Account Security Wrapper) : b.withCash b.holdings.cash = b := rfl

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- Deposits and withdrawals change nothing but cash. -/
theorem run_cashOnly :
    ∀ (ops : List (Op Jurisdiction Person Account Security))
      (_shape : ∀ op ∈ ops, ∃ account amount, op = .deposit account amount ∨ op = .withdraw account amount)
      (b a : Books Jurisdiction Person Account Security Wrapper) (ch : Jurisdiction → Person → Change),
      b.run ops = some (a, ch) → a = b.withCash a.holdings.cash
  | [], _, b, a, ch, ran => by
    simp only [Books.run, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, -⟩ := ran
    rfl
  | op :: rest, shape, b, a, ch, ran => by
    obtain ⟨account, amount, is⟩ := shape op List.mem_cons_self
    simp only [Books.run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at ran
    obtain ⟨next, first, stepped, a', later, ran', rfl, -⟩ := ran
    have next_eq : next = b.withCash next.holdings.cash := by
      rcases is with rfl | rfl
      · simp only [Books.step, Option.some.injEq, Prod.mk.injEq] at stepped
        obtain ⟨rfl, -⟩ := stepped
        rfl
      · simp only [Books.step, Option.map_eq_some_iff, Prod.mk.injEq] at stepped
        obtain ⟨after, drawn, rfl, -⟩ := stepped
        obtain ⟨held, pls, recs⟩ := withdraw_accepted _ _ _ _ drawn
        obtain ⟨-, same⟩ := Holdings.withdraw_accepted _ _ _ _ held
        apply eq_of_parts
        · show after.holdings = { b.holdings with cash := after.holdings.cash }
          rw [same]
        · exact pls
        · exact recs
    have rest_eq := run_cashOnly rest (fun op mem => shape op (List.mem_cons_of_mem _ mem)) next a' later ran'
    rw [rest_eq, next_eq]
    rfl

end Books

namespace Household
variable {year : TaxYear}

/-- `h'` is `h` with the cash replaced. -/
def Alike (c : Account → ℕ) (h h' : Household Jurisdiction Person Account Security Wrapper Status Item Carry) : Prop :=
  h'.books = h.books.withCash c ∧ h'.register = h.register ∧ h'.facts = h.facts ∧ h'.heirs = h.heirs ∧ h'.plan = h.plan

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
theorem cashFree_of_setsCost {sh : Jurisdiction → Person → Key Account Security → ℕ}
    {op : Books.Op Jurisdiction Person Account Security} (s : op.SetsCost sh) : op.cashFree := by
  cases op <;> first | exact absurd s id | trivial

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
theorem death_alike (c : Account → ℕ) (h h' : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (alike : Alike c h h') (died : Person) : h'.death died = h.death died := by
  obtain ⟨hb, hr, hf, hh, hp⟩ := alike
  have s : h'.survivor died = h.survivor died := by unfold survivor; rw [hf]
  have e : h'.heirsOf died = h.heirsOf died := by unfold heirsOf; rw [hf, hh]
  unfold death
  congr 1

theorem die_alike (law : Laws Jurisdiction Person Wrapper Status Rates year) (price : Security → ℕ) (exchange : Jurisdiction → ℕ → ℕ) (date : Date)
    (c : Account → ℕ) (h h' : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (alike : Alike c h h') (died : Person) :
    (h.die law price exchange date died = none ∧ h'.die law price exchange date died = none) ∨
      ∃ x x' ops, h.die law price exchange date died = some (x, ops) ∧ h'.die law price exchange date died = some (x', ops) ∧ Alike c x x' := by
  have hd := death_alike c h h' alike died
  obtain ⟨hb, hr, hf, hh, hp⟩ := alike
  unfold die
  rw [hd]
  generalize h.death died = d
  unfold dieWith
  have hrules : ∀ a, h'.rules law d price exchange (a.withCash c) = h.rules law d price exchange a := by
    intro a; unfold rules factsAt successorsAt; rw [hb, hf]; rfl
  have hsteps : ∀ x, h'.steps law d price exchange (x.withCash c) = h.steps law d price exchange x := by
    intro x; unfold steps factsAt successorsAt; rw [hb, hf]; rfl
  have hfirst : h'.firstPasses law d = h.firstPasses law d := by
    unfold firstPasses passesWhere deemedBlock successorsAt factsAt; rw [hb, hf]; rfl
  have hlast : h'.lastPasses law d = h.lastPasses law d := by
    unfold lastPasses passesWhere deemedBlock successorsAt factsAt; rw [hb, hf]; rfl
  have hret : h'.retitling d = h.retitling d := by
    unfold retitling; rw [hb]; rfl
  have hholds : h'.holds law d date = h.holds law d date := by
    unfold holds factsAt successorsAt; rw [hb, hf]; rfl
  have freePass : ∀ (keep : Account → ℕ → Bool), ∀ p ∈ h.passesWhere d keep, p.1.cashFree := by
    intro keep p m
    simp only [Household.passesWhere, List.mem_flatMap, List.mem_map] at m
    obtain ⟨_, -, _, -, rfl⟩ := m
    trivial
  have freeFirst : ∀ p ∈ h.firstPasses law d, p.1.cashFree := freePass _
  have freeLast : ∀ p ∈ h.lastPasses law d, p.1.cashFree := freePass _
  rw [hfirst, hlast, hret, hholds, hb, hr, Books.book_withCash date c _ freeFirst]
  cases Books.book date (h.firstPasses law d) h.books h.register with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some x =>
    obtain ⟨a, r₁⟩ := x
    simp only [Option.map_some, Option.bind_some]
    rw [hrules, Books.book_withCash date c _ (fun p m => cashFree_of_setsCost
      (h.rules_setsCost law d price exchange a p.1 (List.mem_map_of_mem m)))]
    cases Books.book date (h.rules law d price exchange a) a r₁ with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some y =>
      obtain ⟨b, r₂⟩ := y
      simp only [Option.map_some, Option.bind_some]
      rw [Books.book_withCash date c _ freeLast]
      cases Books.book date (h.lastPasses law d) b r₂ with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some z =>
        obtain ⟨c', r₃⟩ := z
        simp only [Option.map_some, Option.bind_some]
        rw [hsteps, Books.book_withCash date c _ (fun p m => cashFree_of_setsCost
          (h.steps_setsCost law d price exchange c' p.1 (List.mem_map_of_mem m)))]
        cases Books.book date (h.steps law d price exchange c') c' r₃ with
        | none => exact Or.inl ⟨rfl, rfl⟩
        | some w =>
          obtain ⟨e, r₄⟩ := w
          simp only [Option.map_some, Option.bind_some]
          have free' : ∀ op ∈ h.holds law d date ++ [h.retitling d], op.cashFree := by
            intro op mem
            rcases List.mem_append.mp mem with held | mem
            · obtain ⟨_, _, _, rfl⟩ := h.holds_hold law d date op held; trivial
            · simp at mem; subst mem; trivial
          rw [Books.run_withCash c _ free']
          cases e.run (h.holds law d date ++ [h.retitling d]) with
          | none => exact Or.inl ⟨rfl, rfl⟩
          | some y =>
            obtain ⟨after, ch⟩ := y
            exact Or.inr ⟨_, _, _, rfl, rfl, rfl, rfl, hf, hh, hp⟩

/-- `h'` is `h` with only its cash changed. -/
def CashOnly (h h' : Household Jurisdiction Person Account Security Wrapper Status Item Carry) : Prop :=
  h'.books = h.books.withCash h'.books.holdings.cash ∧ h'.register = h.register ∧ h'.facts = h.facts ∧
    h'.heirs = h.heirs ∧ h'.plan = h.plan

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
theorem CashOnly.trans {h₁ h₂ h₃ : Household Jurisdiction Person Account Security Wrapper Status Item Carry}
    (a : CashOnly h₁ h₂) (b : CashOnly h₂ h₃) : CashOnly h₁ h₃ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  refine ⟨?_, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩
  rw [b1, a1]; rfl

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
theorem CashOnly.refl (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) : CashOnly h h :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
theorem cashOnly_run (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (ops : List (Books.Op Jurisdiction Person Account Security))
    (shape : ∀ op ∈ ops, ∃ account amount, op = .deposit account amount ∨ op = .withdraw account amount) :
    CashOnly h { h with books := ((h.books.run ops).map (·.1)).getD h.books } := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  show ((h.books.run ops).map (·.1)).getD h.books = h.books.withCash (((h.books.run ops).map (·.1)).getD h.books).holdings.cash
  cases ran : h.books.run ops with
  | none => rfl
  | some x => exact Books.run_cashOnly ops shape h.books x.1 x.2 ran

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
theorem spend_cashOnly (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (order : FundingOrder Account)
    (due : ℕ) (method : FundingMethod) : CashOnly h (h.spend order due method).1 := by
  obtain ⟨after, ran, -, shape, -⟩ := Books.run_fundBy h.books method order due
  exact cashOnly_run h _ (fun op mem => by
    obtain ⟨a, n, rfl⟩ := shape op mem
    exact ⟨a, n, Or.inr rfl⟩)

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
theorem spendFrom_cashOnly (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (order : FundingOrder Account)
    (floor : Account → ℕ) (sources : List Account) (once : sources.Nodup) (due : ℕ) (method : FundingMethod) :
    CashOnly h (h.spendFrom order floor sources due method).1 := by
  set xs := sources.filter fun account => decide (account ∈ order.accounts) with xs_def
  obtain ⟨after, ran, -⟩ := h.books.run_fundAbove floor xs (once.filter _) due
  have first : CashOnly h { h with books := ((h.books.run (h.books.fundAbove floor xs due).1).map (·.1)).getD h.books } :=
    cashOnly_run h _ (fun op mem => by
      obtain ⟨a, n, rfl⟩ := h.books.fundAbove_withdraws floor xs due op mem
      exact ⟨a, n, Or.inr rfl⟩)
  exact first.trans (spend_cashOnly _ order _ method)

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
theorem depositIn_cashOnly (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (order : FundingOrder Account)
    (amount : ℕ) : CashOnly h (h.depositIn order amount).1 :=
  cashOnly_run h _ fun op mem => by
    simp only [List.mem_map, Option.mem_toList] at mem
    obtain ⟨account, -, rfl⟩ := mem
    exact ⟨account, amount, Or.inl rfl⟩

omit [FinEnum Jurisdiction] [FinEnum Person] in
theorem receive_cashOnly (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (pays : List (Pay Jurisdiction Person Account Item)) (payouts : List (Payout Security Item)) :
    CashOnly h (h.receive pays payouts).1 :=
  cashOnly_run h _ fun op mem => by
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at mem
    rcases mem with ⟨p, -, mem⟩ | ⟨x, -, rfl⟩
    · obtain ⟨account, amount, rfl⟩ := p.gross.2 op mem
      exact ⟨account, amount, Or.inl rfl⟩
    · exact ⟨_, _, Or.inl rfl⟩

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
theorem payTax_cashOnly (order : FundingOrder Account) (floor : Account → ℕ) (sources : List Account)
    (once : sources.Nodup) (refundTo : Account) (net : ℤ)
    (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) :
    CashOnly h (h.payTax order floor sources refundTo net).1 :=
  (spendFrom_cashOnly h order floor sources once net.toNat .ordered).trans (depositIn_cashOnly _ _ _)

end Household

end Merrillfront
