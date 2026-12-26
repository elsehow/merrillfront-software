module

public import Merrillfront.Program.Tax

/-! # A policy for what it owns

It keeps so much cash and so much in bonds, and the rest in stocks. Each month: raise the cash that will be needed, and invest what is
left over. What must be sold is first what there is too much of, and what is bought is first what there is too little of. Nothing is sold
only to come back to what it keeps. Each step looks at the household as the steps before it leave it. Nothing is searched for and nothing
is scored. -/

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
  /-- What it keeps besides stocks: so much of each country's money in the bank, after this month's bills, and so much in bonds, in US cents. -/
  cash : Asset → ℕ
  bonds : ℕ
  /-- The account that pays its bills, all of its accounts, and those that give cash when the bank is short, in order. -/
  bank : Account
  accounts : List Account
  givers : List Account

/-- **The cash it needs** of a country's money: this month's bills and spending, and what it keeps. Next month it looks again. -/
def Rule.needs (r : Rule) (h : Household) (x : Asset) : ℚ :=
  (((r.law h).map h.owed).filter (·.asset = x)).foldl (fun sum b => sum + max 0 (b.amount : ℚ)) 0 +
    (((r.spends h).filter (·.2.1 = x)).map (·.2.2)).sum + r.cash x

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
  let (paid, _) ← r.facts.cost e
  let c ← came e
  let gone := ((h.history.filter (·.word = .sell i)).map fun s => ((went s).map (·.amount)).getD 0).sum
  if 0 < c.amount + gone then some ⟨i, c.account, c.asset, (c.amount + gone).toNat, (r.facts.basis h.history i paid c).1 / c.amount⟩ else none

/-- An account's money, of either country, in US cents. -/
def money (a : Account) : ℚ := h.owns a .dollar + h.owns a r.facts.loonie * h.market r.facts.loonie

def worth (which : Asset → Bool) : ℚ := (((r.lots h).filter (which ·.asset)).map fun l => l.shares * h.market l.asset).sum

/-- What an account must keep of a country's money: only the bank keeps any. -/
def keeps (a : Account) (x : Asset) : ℚ := if a = r.bank then r.needs x else 0

/-- Cash an account need not keep. -/
def spare (a : Account) : ℚ := r.money h a - r.keeps a .dollar - r.keeps a r.facts.loonie * h.market r.facts.loonie

/-- What it has, besides the cash it needs. -/
def wealth : ℚ := r.worth h (fun _ => true) + (r.accounts.map (r.spare h)).sum

/-- How much more it would need in stocks to have no more in bonds than it keeps. Below zero, it has too much. -/
def lacks : ℚ := r.wealth h - r.bonds - r.worth h r.isStock

/-- How far a lot is from its cost, in billionths of its price: what selling it changes for tax. In a plan, nothing. -/
def far (l : Lot) : ℤ :=
  if r.facts.wrapper l.account = .ordinary then (|h.market l.asset - l.each| / h.market l.asset * 10 ^ 9).floor else 0

/-- **Sell what changes least for tax**, until it fetches enough: the nearest its cost first. -/
def sell (enough : ℚ) (which : Lot → Bool) : List Trade :=
  go enough.ceil (((r.lots h).filter which).mergeSort fun a b => r.far h a ≤ r.far h b)
where go (enough : ℤ) : List Lot → List Trade
  | [] => []
  | l :: rest =>
    if enough ≤ 0 then []
    else
      let shares := min l.shares (enough / h.market l.asset).ceil.toNat
      let fetched := (shares * h.market l.asset).floor.toNat
      ⟨.sell l.purchase, l.account, l.asset, shares, l.account, .dollar, fetched⟩ :: go (enough - fetched) rest

/-! ## What it does -/

/-- What the bank is short of, but for the dollars an account has. -/
def missing (a : Account) : ℚ := -r.spare h r.bank - if a = r.bank then 0 else h.owns a .dollar

/-- If the bank is short, an account sells for what is missing: stocks as far as there are too many, -/
def trim (a : Account) : List Trade := r.sell h (min (r.missing h a) (-r.lacks h)) fun l => l.account = a ∧ r.isStock l.asset = true

/-- then bonds, and then any stocks, -/
def raise (a : Account) (stocks : Bool) : List Trade := r.sell h (r.missing h a) fun l => l.account = a ∧ r.isStock l.asset = stocks

/-- and hands it over. -/
def hand (a : Account) : List Trade :=
  let n := min (-r.spare h r.bank).ceil.toNat (h.owns a .dollar).toNat
  if a = r.bank then [] else [⟨.move, a, .dollar, n, r.bank, .dollar, n⟩]

/-- Hold the Canadian dollars that Canadian bills need, or as many as there are dollars for, and no more. -/
def exchange (a : Account) : List Trade :=
  let short := r.keeps a r.facts.loonie - h.owns a r.facts.loonie
  let few := min short.ceil.toNat (h.owns a .dollar / h.market r.facts.loonie).floor.toNat
  let many := (-short).floor.toNat
  if 0 < short then [⟨.other 0, a, .dollar, (few * h.market r.facts.loonie).ceil.toNat, a, r.facts.loonie, few⟩]
  else [⟨.other 0, a, r.facts.loonie, many, a, .dollar, (many * h.market r.facts.loonie).floor.toNat⟩]

/-- Invest an account's spare cash: in stocks as far as they are lacking, and the rest in bonds. -/
def invest (a : Account) : List Trade :=
  let buy := fun (x : Asset) (money : ℚ) =>
    let n := (max 0 money / h.market x).floor.toNat
    (⟨.buy, a, .dollar, (n * h.market x).ceil.toNat, a, x, n⟩ : Trade)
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
  (Plan.inTurn h (r.givers.flatMap (fun a => [(p.trim · a), (p.raise · a false), (p.raise · a true), (p.hand · a)]) ++
    r.accounts.map (fun a => (p.exchange · a)) ++ r.accounts.map (fun a => (p.invest · a)))).filter (0 < ·.given)

/-- **The policy**: the rule for what it owns, and what it spends. -/
def Rule.policy (r : Rule) : Policy Word := fun h => ⟨r.trades h, r.bank, r.spends h, []⟩

end Domain.Tax
