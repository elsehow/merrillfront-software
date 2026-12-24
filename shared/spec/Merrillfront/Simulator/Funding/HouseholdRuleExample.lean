module

public import Merrillfront.Simulator.Funding.HouseholdRuleDecides
public import Merrillfront.Household.OneBasketCompaniesExample

/-!
# An invented household's whole basket

The household of `OneBasketCompaniesExample.lean` has 25,000 cents, 20,000 of them stock, no
bond lots and no sheltered account. Its review finds stock past the upper trigger of its band,
and the least sale that brings it to 76 percent is 1,000 cents.

It sells what that file works out: 4,000 cents of one security, one order. The books charge a
dollar and an allowance of 4 cents, so 3,896 cents may be spent. The 1,000 that were sold for
bonds buy three shares of the bond fund at 300, with 100 left over that pass to stock. The
3,100 for stock would cover six shares of the benchmark fund at 500, but the cash left covers
only five with their charges. 285 cents stay.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice books.companies
open books.decide (Request Answer)
open books.broker_cash (Quote Charges)

namespace Merrillfront.HouseholdRuleExample

open Merrillfront.OneBasket OneBasketCompaniesExample

def bondFund : Quote := ⟨1#usize, 300#u128, 2#u32, 301#u64, 0#u64⟩
def stockFund : Quote := ⟨0#usize, 500#u128, 2#u32, 501#u64, 0#u64⟩

/-- A dollar at least and a cent a share, and an allowance of a thousandth. -/
def charges : Charges := ⟨100#u128, 1#u128, 2#u32, 1#u128, 3#u32, 10#u64⟩

def settings : Settings where
  band := Array.make 4#usize [700000#u32, 740000#u32, 760000#u32, 770000#u32]
  target := 750000#u32
  invest_cash := false
  keep := 0#u64
  charges := charges
  buy_stock_order := .new _
  sell_stock_order := .new _
  cash_first := .new _
  cash_last := .new _

def request : Request where
  unit := 10#u64
  settings := settings
  household := 25000#u64
  stock := 20000#u64
  cash := 0#u64
  review := true
  accounts := .new _
  account_funds := .new _
  bonds := .new _
  stocks := .from lots (by simp [lots]; scalar_tac)
  terms := terms
  companies := household
  stock_fund := some stockFund
  bond_fund := some bondFund

theorem fit : Fit request where
  unit := by simp [request]
  band := by simp [InOrder, bound, request, settings, Array.make]
  target := by simp [request, settings]
  buys := rfl
  bonds := fun a => a.elim0
  stocks := by
    intro a b lt
    change Fin 2 at a b
    show Before (lot a).rank (lot b).rank
    fin_cases a <;> fin_cases b <;>
      simp_all [lot, lots, Before, key, Prod.Lex.toLex_lt_toLex]

def sheltered : Sheltering := ⟨[], 20000, 1000, 0, [], 1000, []⟩
def opening : Opened := ⟨[], 0, 0⟩
def review : Reviewed request :=
  ⟨1000, 0, 0, fun _ => 0, ![10, 0], ![20, 0], ![20, 0], ![20, 0], ![20, 20], fun _ => false⟩
def cash : Raising request := ⟨0, fun _ => 0, fun _ => 0⟩

theorem shelters : Shelters settings [] 25000 20000 true sheltered where
  invests := rfl
  shift := by
    show Shift settings.band 25000 20000 1000 0
    have b0 : bound settings.band 0 = 700000 := by simp [bound, settings, Array.make]
    have b2 : bound settings.band 2 = 760000 := by simp [bound, settings, Array.make]
    have b3 : bound settings.band 3 = 770000 := by simp [bound, settings, Array.make]
    refine ⟨fun _ => ⟨?_, fun n h => ?_⟩, fun h => ?_, fun h => ?_, fun _ => rfl⟩
    · show _ ∧ _ ≤ bound settings.band 2 * _; rw [b2]; norm_num
    · replace h : n ≤ 20000 ∧ 1000000 * (20000 - n) ≤ bound settings.band 2 * 25000 := h
      rw [b2] at h; omega
    · rw [b0] at h; norm_num at h
    · rw [b3] at h; norm_num at h
  exchanges := rfl
  size := rfl
  after := by intro i a b c h; simp at h

theorem opens : Opens settings [] 0 opening :=
  ⟨⟨[], 0, rfl, rfl⟩, rfl, rfl⟩

private theorem no_bonds (sold : Bond request → ℕ) : dollars (bond request) sold = 0 :=
  Finset.sum_eq_zero fun a _ => a.elim0

private theorem same (n : ℕ) (k : Option ℕ) : stands request sheltered opening 0 n k = n := by
  simp [stands, request]

theorem reviews : Reviews request sheltered opening review where
  asks := by
    show Asks 1000 0 0 0 _ 1000 0 0
    constructor <;> simp
  bonds := ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
    ⟨⟨fun a => a.elim0, fun a => a.elim0⟩, Or.inr fun a => a.elim0,
      fun z _ _ ne => absurd (funext fun a => a.elim0) ne⟩, funext fun a => a.elim0⟩
  stocks := by
    show ∃ c : Companies, _
    have none_ : review.askCash + dollars (bond request) review.bonds / cent = 0 := by
      rw [no_bonds]; rfl
    refine ⟨household, rfl, rfl, rfl, rfl, rfl, ?_, ?_, trims⟩
    · intro k h h' e e'
      rw [none_, same]
      exact congrArg _ (Option.some.inj (e'.symm.trans e))
    · rw [none_, same]; rfl

/-- The one order: four shares of ten units, of 1,000 cents each. -/
def orders : Fin request.companies.of.val.length → Sold :=
  fun _ => ⟨40#u64, 4000000000000000000000000#u128⟩

theorem order_is : Orders request (fun _ => 0) ![20, 20] orders := by
  intro s
  change Fin 1 at s
  obtain rfl : s = 0 := Subsingleton.elim _ _
  have none_ : ∀ v, ofSecurity (bond request) 0 v (fun _ => 0) = 0 := fun v =>
    Finset.sum_eq_zero fun a _ => a.elim0
  constructor
  · show 40 = ofSecurity (bond request) 0 _ _ + ofSecurity lot 0 (fun _ => 1) ![20, 20]
    rw [none_]; simp [ofSecurity, Fin.sum_univ_two, lot, lots]
  · show 4000000000000000000000000 = ofSecurity (bond request) 0 _ _ +
      ofSecurity lot 0 (fun a => (lot a).price.val) ![20, 20]
    rw [none_]; simp [ofSecurity, Fin.sum_univ_two, lot, lots]

theorem keeps : Keeps request 0 review cash where
  aside := ⟨orders, order_is, rfl, rfl⟩
  stocks := ⟨orders, order_is, rfl⟩

theorem pays : Pays request 0 review cash 3896 where
  booked := by
    refine ⟨orders, order_is, ?_⟩
    show 3896 + ∑ s : Fin 1, charge charges 40 4000000000000000000000000 =
      0 + ∑ s : Fin 1, gross 4000000000000000000000000
    simp [charge, gross, nearest, charges, cent]
  enough := Nat.zero_le _

def spend : Spend :=
  ⟨4000000000000000000000000#u128, 0#u128, 1000#u64, 0#u64, 0#u64, 3896#u64, 0#u64⟩

private theorem bond_mark : mark bondFund = 300 * cent := by simp [mark, inUnits, bondFund, cent]
private theorem stock_mark : mark stockFund = 500 * cent := by
  simp [mark, inUnits, stockFund, cent]
private theorem bond_bill : bill bondFund charges 3 = 1004 := by
  simp [bill, costs, inUnits, nearest, bondFund, charges]
private theorem stock_bill : bill stockFund charges 5 = 2607 := by
  simp [bill, costs, inUnits, nearest, stockFund, charges]

private theorem dear {n : ℕ} (h : 6 ≤ n) : 2892 < bill stockFund charges n := by
  have : n * 501 ≤ costs stockFund charges n := by
    unfold costs
    simp only [stockFund]
    simp
    omega
  rw [bill, ite_eq_right (by omega)]
  omega

theorem purchased : Purchased spend (some bondFund) (some stockFund) charges 3 5 285 := by
  refine ⟨1004, 100 * cent, 2607, 600 * cent, ⟨by simp, ?_⟩, ⟨by simp, ?_⟩, by simp [spend]⟩
  · rintro q h
    cases h
    rw [bond_mark, bond_bill]
    refine ⟨⟨⟨by simp [forBonds, spend, cent], by rw [bond_bill]; simp [spend]⟩, ?_⟩, rfl,
      by simp [forBonds, spend, cent]⟩
    rintro n ⟨h, -⟩
    simp [forBonds, spend, cent] at h
    omega
  · rintro q h
    cases h
    rw [stock_mark, stock_bill]
    refine ⟨⟨⟨by simp [forBonds, spend, cent], by rw [stock_bill]; simp [spend]⟩, ?_⟩, rfl,
      by simp [forBonds, spend, cent]⟩
    rintro n ⟨-, h⟩
    by_contra more
    have := dear (n := n) (by simp at more; omega)
    simp [spend] at h
    omega

def bought : Bought := ⟨spend, 0, 0, 3, 5, 285, [], 0⟩

theorem buys : Buys request sheltered opening review 0 3896 bought where
  spare := ⟨rfl, rfl⟩
  spend := by
    refine ⟨?_, (no_bonds _).symm, rfl, rfl, rfl, rfl, rfl⟩
    show 4000000000000000000000000 = dollars lot ![20, 20]
    simp [dollars, Fin.sum_univ_two, lot, lots]
  buys := purchased
  last := ⟨[], rfl, rfl⟩

/-- **The basket**: two shares of each lot sold, three of the bond fund and five of the
benchmark fund bought. -/
def whole : Basket request :=
  ⟨fun _ => 0, ![20, 20], 3, 5, [], [], [], [], fun _ => false, 0⟩

theorem right_ : Right request whole := by
  refine ⟨sheltered, opening, review, cash, 3896, bought, shelters, opens, reviews, keeps, pays,
    buys, ?_⟩
  rfl

/-- The translated rule does not refuse this request, and gives no other basket. -/
theorem decide_answers {x : Answer} (h : books.decide.decide request = ok x) :
    x = .TooLarge ∨ ∃ d, x = .Basket request d ∧ basketOf request d = whole := by
  have one := one_basket request
  rw [h, WP.spec_ok] at one
  cases x with
  | Basket q d =>
    obtain ⟨rfl, one⟩ := one
    exact Or.inr ⟨d, rfl, (one.2.2 _ right_).symm⟩
  | Unfit => exact absurd fit one
  | Charges => exact absurd right_ (one.2 _)
  | TooLarge => exact Or.inl rfl

end Merrillfront.HouseholdRuleExample
