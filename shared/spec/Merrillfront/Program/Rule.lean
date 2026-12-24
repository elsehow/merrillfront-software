module

public import Merrillfront.Program.Tax

/-! # A policy for what it owns

Each month: bring the share of stocks back if it has drifted too far, raise the cash that will be needed, and invest what is left
over. Each step looks at the household as the steps before it leave it. Nothing is searched for and nothing is scored. -/

@[expose] public section

namespace Domain.Tax

abbrev Trade := Domain.Trade Word

/-- What the household has chosen. -/
structure Rule where
  facts : Facts
  law : Law Word
  /-- What it will spend this month, first things first. -/
  spends : Household → List (Word × Asset × ℕ)
  /-- The stock fund and the bond fund it buys, and which assets are stocks. -/
  stock : Asset
  bond : Asset
  isStock : Asset → Bool
  /-- The share it wants in stocks, and how far that may drift. -/
  target : ℚ
  drift : ℚ
  /-- The account that pays its bills, all of its accounts, and those that give cash when the bank is short, in order. -/
  bank : Account
  accounts : List Account
  givers : List Account

/-- **The cash it needs** of a country's money: this month's bills and spending. Next month it looks again. -/
def Rule.needs (r : Rule) (h : Household) (x : Asset) : ℚ :=
  (((r.law h).map h.owed).filter (·.asset = x)).foldl (fun sum b => sum + max 0 (b.amount : ℚ)) 0 +
    (((r.spends h).filter (·.2.1 = x)).map (·.2.2)).sum

/-- The rule, once it has worked out the cash it needs this month. -/
structure Plan extends Rule where
  needs : Asset → ℚ

/-- What is left of a purchase: its place in the history, and what each share cost, for the US. -/
structure Lot where
  purchase : ℕ
  account : Account
  asset : Asset
  shares : ℕ
  each : ℚ

namespace Plan
variable (r : Plan) (h : Household)

/-! ## What it looks at -/

def lots : List Lot := h.history.zipIdx.filterMap fun (e, i) => do
  let _ ← r.facts.cost e
  let c ← came e
  let gone := ((h.history.filter (·.word = .sell i)).map fun s => ((went s).map (·.amount)).getD 0).sum
  if 0 < c.amount + gone then some ⟨i, c.account, c.asset, (c.amount + gone).toNat, (r.facts.basis h.history i e c).1 / c.amount⟩ else none

/-- Money is money of either country, in US cents. -/
def cash (a : Account) : ℚ := h.owns a .dollar + h.owns a r.facts.loonie * h.market.sell r.facts.loonie

def worth (which : Asset → Bool) : ℚ := (((r.lots h).filter (which ·.asset)).map fun l => l.shares * h.market.sell l.asset).sum

/-- What an account must keep of a country's money: only the bank keeps any. -/
def keeps (a : Account) (x : Asset) : ℚ := if a = r.bank then r.needs x else 0

/-- Cash an account need not keep. -/
def spare (a : Account) : ℚ := r.cash h a - r.keeps a .dollar - r.keeps a r.facts.loonie * h.market.buy r.facts.loonie

/-- What it has, besides the cash it needs. -/
def wealth : ℚ := r.worth h (fun _ => true) + (r.accounts.map (r.spare h)).sum

/-- How much more it would need in stocks to have the share it wants. Below zero, it has too much. -/
def lacks : ℚ := r.target * r.wealth h - r.worth h r.isStock

/-- How far a lot is from its cost, in billionths of its price: what selling it changes for tax. In a plan, nothing. -/
def far (l : Lot) : ℤ :=
  if r.facts.wrapper l.account = .ordinary then (|h.market.sell l.asset - l.each| / h.market.sell l.asset * 10 ^ 9).floor else 0

/-- A loss does not count if the same thing was bought within the month (IRC § 1091; ITA s. 54), -/
def wasted (l : Lot) : Bool :=
  r.facts.wrapper l.account = .ordinary ∧ h.market.sell l.asset < l.each ∧ r.facts.barred h h.month l.asset

/-- or is bought within the month after. -/
def wastes (x : Asset) : Bool :=
  (r.facts.sales h).any fun s => r.facts.wrapper s.account = .ordinary ∧ s.asset = x ∧ h.month ≤ s.month + 1 ∧ s.us < 0

/-- **Sell what changes least for tax**, until it fetches enough: the nearest its cost first, and a loss that would be wasted last. -/
def sell (enough : ℚ) (which : Lot → Bool) : List Trade :=
  go enough.ceil (((r.lots h).filter which).mergeSort fun a b => if r.wasted h a = r.wasted h b then r.far h a ≤ r.far h b else r.wasted h b)
where go (enough : ℤ) : List Lot → List Trade
  | [] => []
  | l :: rest =>
    if enough ≤ 0 then []
    else
      let shares := min l.shares (enough / h.market.sell l.asset).ceil.toNat
      let fetched := (shares * h.market.sell l.asset).floor.toNat
      ⟨.sell l.purchase, l.account, l.asset, shares, l.account, .dollar, fetched⟩ :: go (enough - fetched) rest

/-! ## What it does -/

/-- Bring the share of stocks back, once it has drifted too far: sell stocks, or sell bonds for what spare cash cannot buy. -/
def restore : List Trade :=
  if |r.lacks h| ≤ r.drift * r.wealth h then []
  else if r.lacks h < 0 then r.sell h (-r.lacks h) (r.isStock ·.asset)
  else r.sell h (r.lacks h - (r.accounts.map (r.spare h)).sum) (!r.isStock ·.asset)

/-- If the bank account is short, an account sells for what is missing, bonds before stocks, -/
def raise (a : Account) (stocks : Bool) : List Trade :=
  r.sell h (-r.spare h r.bank - if a = r.bank then 0 else h.owns a .dollar) fun l => l.account = a ∧ r.isStock l.asset = stocks

/-- and hands it over. -/
def hand (a : Account) : List Trade :=
  let n := min (-r.spare h r.bank).ceil.toNat (h.owns a .dollar).toNat
  if a = r.bank then [] else [⟨.move, a, .dollar, n, r.bank, .dollar, n⟩]

/-- Hold the Canadian dollars that Canadian bills need, or as many as there are dollars for, and no more. -/
def exchange (a : Account) : List Trade :=
  let short := r.keeps a r.facts.loonie - h.owns a r.facts.loonie
  let few := min short.ceil.toNat (h.owns a .dollar / h.market.buy r.facts.loonie).floor.toNat
  let many := (-short).floor.toNat
  if 0 < short then [⟨.other 0, a, .dollar, (few * h.market.buy r.facts.loonie).ceil.toNat, a, r.facts.loonie, few⟩]
  else [⟨.other 0, a, r.facts.loonie, many, a, .dollar, (many * h.market.sell r.facts.loonie).floor.toNat⟩]

/-- Invest an account's spare cash: in stocks as far as they are lacking, and the rest in bonds. -/
def invest (a : Account) : List Trade :=
  let buy := fun (x : Asset) (money : ℚ) =>
    let n := if r.wastes h x then 0 else (max 0 money / h.market.buy x).floor.toNat
    (⟨.buy, a, .dollar, (n * h.market.buy x).ceil.toNat, a, x, n⟩ : Trade)
  let stocks := buy r.stock (min (r.spare h a) (r.lacks h))
  [stocks, buy r.bond (r.spare h a - stocks.given)]

/-- Look, trade, and look again. -/
def inTurn (h : Household) : List (Household → List Trade) → List Trade
  | [] => []
  | step :: rest => step h ++ inTurn ((step h).foldl Household.trade h) rest

end Plan

/-- **The rule.** -/
def Rule.trades (r : Rule) (h : Household) : List Trade :=
  let p : Plan := ⟨r, r.needs h⟩
  (Plan.inTurn h ([p.restore] ++ r.givers.flatMap (fun a => [(p.raise · a false), (p.raise · a true), (p.hand · a)]) ++
    r.accounts.map (fun a => (p.exchange · a)) ++ r.accounts.map (fun a => (p.invest · a)))).filter (0 < ·.given)

/-- **The policy**: the rule for what it owns, and what it spends. -/
def Rule.policy (r : Rule) : Policy Word := fun h => ⟨r.trades h, r.bank, r.spends h, []⟩

end Domain.Tax
