module

public import Merrillfront.Program.Rule
public import Merrillfront.Program.Proof.Note

/-! # The rule is the page's

Whatever `trades` returns is what the page's rule does, for the household that the history says. It may refuse. -/

@[expose] public section

namespace Domain.Tax.Proof.Rules
open Aeneas.Std Merrillfront.Law Merrillfront.Law.RustTaxes.Returned household

/-! ## Numbers -/

section Numbers
variable {x y z : I128}

theorem idiv_inv (hx : 0 ≤ x.val) (hy : 0 ≤ y.val) : (x / y : Result _) = .ok z ↔ y.val ≠ 0 ∧ z.val = x.val / y.val := by
  by_cases h : y.val = 0
  · have : (x / y : Result _) = .fail .divisionByZero := by
      show IScalar.div x y = _
      simp [IScalar.div, IScalar.eq_of_val_eq (h.trans (by rfl : 0 = (0#i128).val))]
    simp [this, h]
  · have small : ¬ (x.val = I128.min ∧ y.val = -1) := by omega
    have := IScalar.div_spec (x := x) (y := y) h (by simpa using small)
    cases k : (x / y : Result I128) <;> simp [k] at this
    rename_i w
    simp only [Result.ok.injEq, IScalar.eq_equiv, this, ne_eq, h, not_false_eq_true, true_and, Int.tdiv_eq_ediv_of_nonneg hx, eq_comm]

theorem made {n : ℤ} : IScalar.tryMk .I128 n = .ok z ↔ z.val = n := by
  have := IScalar.tryMk_eq .I128 n; have := z.hBounds
  constructor <;> intro h <;> split at * <;> simp_all [IScalar.inBounds, IScalar.eq_equiv]
theorem imul_inv : (x * y : Result _) = .ok z ↔ z.val = x.val * y.val := made

theorem larger_inv : rule.larger x y = .ok z ↔ z.val = max x.val y.val := by unfold rule.larger; back; omega
theorem smaller_inv : rule.smaller x y = .ok z ↔ z.val = min x.val y.val := by unfold rule.smaller; back; omega
theorem cent_inv : rule.CENT = .ok z ↔ z.val = 10 ^ 12 := by
  unfold rule.CENT SCALE; back; rw [show (UScalar.hcast .I128 1000000000000#u128 : I128).val = 10 ^ 12 by decide, eq_comm]

theorem whole_at : rule.WHOLE.val = 10 ^ 6 := by unfold rule.WHOLE; rfl
theorem billion_at : rule.BILLION.val = 10 ^ 9 := by unfold rule.BILLION; rfl

theorem floor_is (q : ℚ) : q.floor = ⌊q⌋ := rfl
theorem ceil_is (q : ℚ) : q.ceil = ⌈q⌉ := by rw [Rat.ceil_eq_neg_floor_neg]; rfl

theorem ceil_div {n d : ℤ} (pos : 0 < d) : ⌈(n : ℚ) / d⌉ = (n - 1) / d + 1 := by
  rw [Int.ceil_eq_iff]
  have : (0 : ℚ) < d := by exact_mod_cast pos
  have l := Int.lt_ediv_add_one_mul_self (n - 1) pos
  have u := Int.ediv_mul_le (n - 1) pos.ne'
  constructor
  · rw [lt_div_iff₀ this]; norm_cast; linarith
  · rw [div_le_iff₀ this]; norm_cast; linarith

theorem floor_div {n d : ℤ} (pos : 0 < d) : ⌊(n : ℚ) / d⌋ = n / d := by
  lift d to ℕ using pos.le; exact_mod_cast Rat.floor_intCast_div_natCast n d

theorem up_is (pos : 0 < y.val) (run : rule.up x y = .ok z) : z.val = max 0 ⌈(x.val : ℚ) / y.val⌉ := by
  rw [ceil_div pos]
  revert run; unfold rule.up; back
  rintro (⟨h, hz⟩ | ⟨h, a, ha, b, hb, hz⟩)
  · have := Int.ediv_neg_of_neg_of_pos (show x.val - 1 < 0 by omega) pos; omega
  · rw [idiv_inv (by omega) pos.le] at hb
    have := Int.ediv_nonneg (show 0 ≤ x.val - 1 by omega) pos.le; rw [hz, hb.2, ha]; omega

end Numbers

theorem slice_inv {α : Type} {v : Slice α} {i : Usize} {a : α} : Slice.index_usize v i = .ok a ↔ v.val[i.val]? = some a := by
  show (match v.val[i.val]? with | none => _ | some x => _) = _ ↔ _
  split <;> simp_all

/-- `back`, and then what the rule adds. -/
macro "back!" : tactic => `(tactic| (back; try simp only [slice_inv, at_inv, imul_inv, larger_inv, smaller_inv, cent_inv, whole_at, billion_at, lift,
  bind_inv, Result.ok.injEq]))

/-! ## Cash -/

variable {c : rule.Rule} {g : household.Facts} {r : household.Household} {p : Plan} {k : Household} {now now' : rule.Now}

/-- What the rule keeps of an asset, by account: only money. -/
def purse (now : rule.Now) : ℕ → List I128
  | 0 => now.dollars.val
  | 1 => now.loonies.val
  | _ => []

/-- The rule's cash and prices are those of `k`, the household as the trades so far leave it. -/
structure Cash (r : household.Household) (p : Plan) (now : rule.Now) (k : Household) : Prop where
  needs : ∀ x v, now.needs.val[x]? = some v → p.needs (asset x) = v.val ∧ 0 ≤ v.val
  buy : Prices r.market.buy k.market.buy
  sell : Prices r.market.sell k.market.sell
  dollar : k.market.buy .dollar = 1 ∧ k.market.sell .dollar = 1
  had : ∀ a x, 0 ≤ k.owns a x
  money : ∀ x a v, (purse now x)[a]? = some v → k.owns a (asset x) = v.val

theorem add_is {a x : Usize} {n : I128} (run : rule.Now.add now a x n = .ok now') :
    now' = { now with dollars := now'.dollars, loonies := now'.loonies } ∧ ∀ y b u, (purse now' y)[b]? = some u →
      ∃ v, (purse now y)[b]? = some v ∧ u.val = v.val + if b = a.val ∧ y = x.val then n.val else 0 := by
  have set : ∀ {l : List I128} {i u : I128} {b : ℕ} {w : I128}, l[a.val]? = some i → w.val = i.val + n.val →
      (l.set a w)[b]? = some u → ∃ v, l[b]? = some v ∧ u.val = v.val + if b = a.val then n.val else 0 := by
    intro l i u b w hi hw h; rw [List.getElem?_set] at h; grind
  revert run; unfold rule.Now.add; back!; simp only [UScalar.eq_equiv, dollar, Proof.loonie]
  rintro (⟨h, i, _, ⟨hi, rfl⟩, w, hw, rfl⟩ | ⟨h, ⟨h', i, _, ⟨hi, rfl⟩, w, hw, rfl⟩ | ⟨h', rfl⟩⟩) <;>
    refine ⟨rfl, fun y b u hu => ?_⟩ <;> rcases y with _ | _ | y <;> simp [purse, *] at hu ⊢ <;>
    first | exact set hi hw hu | exact ⟨u, hu, rfl⟩

/-- What a trade adds to the history. -/
def swapped (k : Household) (t : Trade) : Event := ⟨k.month, k.market, t.word, [⟨t.payer, t.give, -t.given⟩, ⟨t.into, t.take, t.taken⟩]⟩

/-- What a trade that is made leaves of everything. -/
def Leaves (k : Household) (t : Trade) : Prop := ∀ a x, (k.trade t).owns a x =
  k.owns a x - (if t.payer = a ∧ t.give = x then (t.given : ℤ) else 0) + if t.into = a ∧ t.take = x then (t.taken : ℤ) else 0

theorem performed {t : Trade} (has : t.given ≤ k.owns t.payer t.give)
    (fair : (t.taken : ℚ) * k.market.buy t.take ≤ t.given * k.market.sell t.give) :
    k.trade t = { k with history := k.history ++ [swapped k t] } ∧ Leaves k t := by
  have : k.trade t = _ := ite_eq_left ⟨has, fair⟩
  refine ⟨this, fun a x => ?_⟩
  rw [this, Household.owns_add]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; split <;> split <;> ring

/-- **A trade the rule makes is made**, and what it leaves is what the rule goes on with. -/
theorem swap_is {w : household.Word} {a x b y : Usize} {m n : I128} (cash : Cash r p now k)
    (run : rule.Now.swap now w (a, x, m) (b, y, n) = .ok now') (hm : 0 ≤ m.val) (hn : 0 ≤ n.val)
    (has : m.val ≤ k.owns a.val (asset x.val)) (fair : (n.val : ℚ) * k.market.buy (asset y.val) ≤ m.val * k.market.sell (asset x.val))
    {t : Trade} (is : t = ⟨word w, a.val, asset x.val, m.val.toNat, b.val, asset y.val, n.val.toNat⟩) :
    Cash r p now' (k.trade t) ∧ (k.trade t).history = k.history ++ [swapped k t] ∧
      now' = { now with dollars := now'.dollars, loonies := now'.loonies, trades := now'.trades } ∧
      now'.trades.val.map trade = now.trades.val.map trade ++ [t].filter (0 < ·.given) ∧ Leaves k t := by
  have hm' : (t.given : ℤ) = m.val := by rw [is]; exact Int.toNat_of_nonneg hm
  have hn' : (t.taken : ℤ) = n.val := by rw [is]; exact Int.toNat_of_nonneg hn
  obtain ⟨made, owns⟩ := performed (k := k) (t := t) (by rw [hm', is]; exact has) (by
    rw [← Int.cast_natCast t.taken, ← Int.cast_natCast t.given, hm', hn', is]; exact fair)
  revert run; unfold rule.Now.swap; back!
  rintro ⟨m', hm'', now₁, h₁, now₂, h₂, h₃⟩
  obtain ⟨e₁, one⟩ := add_is h₁; obtain ⟨e₂, two⟩ := add_is h₂
  have three : purse now' = purse now₂ ∧ now' = { now₂ with trades := now'.trades } ∧
      now'.trades.val.map trade = now₂.trades.val.map trade ++ [t].filter (0 < ·.given) := by
    rcases h₃ with ⟨pos, u, hu, v, hv, ts, hts, rfl⟩ | ⟨pos, rfl⟩
    · refine ⟨by funext x; rcases x with _ | _ | x <;> rfl, rfl, ?_⟩
      have : 0 < t.given := by omega
      rw [List.filter_cons, decide_eq_true this]; simp [hts, trade, is, hu, hv]
    · have : t.given = 0 := by omega
      simp [this]
  have rest : now' = { now with dollars := now'.dollars, loonies := now'.loonies, trades := now'.trades } := by
    rw [three.2.1, e₂, e₁]
  refine ⟨⟨by rw [rest]; exact cash.needs, by rw [made]; exact cash.buy, by rw [made]; exact cash.sell, by rw [made]; exact cash.dollar,
    fun a' x' => ?_, fun x' a' v h => ?_⟩, by rw [made], rest, by rw [three.2.2, e₂, e₁], owns⟩
  · have : (t.given : ℤ) ≤ k.owns t.payer t.give := by rw [hm', is]; exact has
    have := cash.had a' x'; rw [owns]; split <;> split <;> rename_i h _ <;> (try obtain ⟨rfl, rfl⟩ := h) <;> omega
  · rw [three.1] at h
    obtain ⟨u, hu, eq⟩ := two _ _ _ h; obtain ⟨z, hz, eq'⟩ := one _ _ _ hu
    rw [owns, cash.money _ _ _ hz, eq, eq', hm', hn']
    simp only [is, asset_inj, hm'']
    split_ifs <;> grind

/-! ## Lots -/

variable {f : Facts} {H : List Event} {e : Event}

/-- What lots come to, at so much a share. -/
def total (L : List Lot) (each : Account → Asset → ℚ) : ℚ := (L.map fun l => l.left * each l.account l.asset).sum

/-- The page's lot. -/
def held (l : Lot) : Tax.Lot := ⟨l.purchase, l.account, l.asset, l.left.toNat, l.cost / l.bought⟩

theorem lots_are : p.lots k = (lots p.facts k.history).map held := by
  unfold Plan.lots lots
  rw [List.map_filterMap]
  refine List.filterMap_congr fun ⟨e, i⟩ _ => ?_
  dsimp only; rcases p.facts.cost e with _ | _ <;> rcases came e with _ | c <;> try rfl
  simp only [Option.bind_eq_bind, Option.bind_some]; split <;> simp [held]

/-- What a share of an asset is worth, if it is one of `which`. -/
def fetches (k : Household) (which : Asset → Bool) : Account → Asset → ℚ := fun _ x => if which x then k.market.sell x else 0

theorem worth_total (which : Asset → Bool) : p.worth k which = total (lots p.facts k.history) (fetches k which) := by
  unfold Plan.worth total; rw [lots_are]
  have : ∀ l ∈ lots p.facts k.history, 0 < l.left := fun _ => lots_left
  revert this; generalize lots p.facts k.history = L; intro this
  induction L with
  | nil => rfl
  | cons l L ih =>
    have ih := ih fun l m => this l (List.mem_cons_of_mem _ m)
    have pos : (l.left.toNat : ℚ) = l.left := by exact_mod_cast Int.toNat_of_nonneg (this l List.mem_cons_self).le
    rw [List.map_cons, List.map_cons, List.sum_cons, ← ih, List.filter_cons]
    by_cases w : which l.asset <;> simp [w, held, fetches, pos]

/-- An event that is no sale and no death leaves the lots, and may add one. -/
theorem lots_grow (sold : ∀ x ∈ H, ∀ i, x.word = .sell i → i < H.length) (sale : ∀ i, e.word ≠ .sell i) (alive : ∀ p, e.word ≠ .died p) :
    lots f (H ++ [e]) = lots f H ++ (bought f H e).toList := by
  rw [lots_next sold (fun i h => absurd h (sale i))]
  congr 1; conv_rhs => rw [← List.filterMap_some (l := lots f H)]
  exact List.filterMap_congr fun l mem => by simp [kept, sale, alive, lots_left mem]

/-- What a purchase adds. -/
theorem total_buy {t : Trade} (sold : ∀ x ∈ H, ∀ i, x.word = .sell i → i < H.length) (buy : t.word = .buy) (each : Account → Asset → ℚ) :
    total (lots f (H ++ [swapped k t])) each = total (lots f H) each + t.taken * each t.into t.take := by
  rw [lots_grow sold (by simp [swapped, buy]) (by simp [swapped, buy])]
  rcases Nat.eq_zero_or_pos t.taken with z | pos <;> simp [total, bought, Facts.cost, swapped, came, *]

/-- Money only moves. -/
theorem total_move {t : Trade} (sold : ∀ x ∈ H, ∀ i, x.word = .sell i → i < H.length) (move : t.word = .move ∨ t.word = .other 0) :
    lots f (H ++ [swapped k t]) = lots f H := by
  rcases move with w | w <;> rw [lots_grow sold (by simp [swapped, w]) (by simp [swapped, w])] <;> simp [bought, Facts.cost, swapped, w]

/-! ## The household the rule looks at -/

/-- The rule is the page's. -/
structure Chosen (c : rule.Rule) (p : Rule) : Prop where
  stock : p.stock = asset c.stock.val
  bond : p.bond = asset c.bond.val
  isStock : ∀ x b, c.is_stock.val[x]? = some b → p.isStock (asset x) = b
  target : p.target = c.target.val / 10 ^ 6
  drift : p.drift = c.drift.val / 10 ^ 6
  bank : p.bank = c.bank.val
  accounts : p.accounts = c.accounts.val.map (·.val)
  givers : p.givers = c.givers.val.map (·.val)

/-- What the rule has before it is what the page looks at. -/
structure At (r : household.Household) (p : Plan) (now : rule.Now) (k : Household) : Prop extends Cash r p now k where
  sold : ∀ e ∈ k.history, ∀ i, e.word = .sell i → i < k.history.length
  worth : p.worth k (fun _ => true) * 10 ^ 12 = now.worth.val
  stocks : p.worth k p.isStock * 10 ^ 12 = now.stocks.val

theorem sell_price_is {x : Usize} {n : I128} (cash : Cash r p now k) (run : rule.sell_price r x = .ok n) :
    k.market.sell (asset x.val) = n.val / 10 ^ 12 ∧ 0 ≤ n.val := by
  revert run; unfold rule.sell_price; back!; rintro ⟨m, hm, hn⟩; rw [cash.sell _ _ hm, price, hn]; simp
theorem buy_price_is {x : Usize} {n : I128} (cash : Cash r p now k) (run : rule.buy_price r x = .ok n) :
    k.market.buy (asset x.val) = n.val / 10 ^ 12 ∧ 0 ≤ n.val := by
  revert run; unfold rule.buy_price; back!; rintro ⟨m, hm, hn⟩; rw [cash.buy _ _ hm, price, hn]; simp

theorem count_is {x a : Usize} {n : I128} (chosen : Chosen c p.toRule) (cash : Cash r p now k) (run : rule.count c r now x n = .ok now') :
    now' = { now with worth := now'.worth, stocks := now'.stocks } ∧
      (now'.worth.val : ℚ) = now.worth.val + n.val * fetches k (fun _ => true) a.val (asset x.val) * 10 ^ 12 ∧
      (now'.stocks.val : ℚ) = now.stocks.val + n.val * fetches k p.isStock a.val (asset x.val) * 10 ^ 12 := by
  revert run; unfold rule.count; back!
  rintro ⟨m, hm, a, ha, b, hb, s, hs, h⟩
  have := (sell_price_is cash hm).1
  have := chosen.isStock _ _ hs
  rcases h with ⟨h, i, hi, j, hj, rfl⟩ | ⟨h, rfl⟩ <;> refine ⟨rfl, ?_, ?_⟩ <;> simp_all [fetches] <;> ring

/-! ## What it looks at -/

section Looks
variable (chosen : Chosen c p.toRule) (told : Told g p.facts)
include chosen told

theorem spare_is {a : Usize} {v : I128} (cash : Cash r p now k) (run : rule.spare c r now a = .ok v) :
    p.spare k a.val * 10 ^ 12 = v.val := by
  revert run; unfold rule.spare; back!
  rintro ⟨d, hd, s, hs, i, hi, l, hl, m, hm, j, hj, n, hn, h⟩
  have hd := cash.money 0 a.val d hd; have hl := cash.money 1 a.val l hl
  have hm := (sell_price_is cash hm).1; rw [Proof.loonie] at hm
  unfold Plan.spare Plan.cash Plan.keeps
  rw [told.loonie, chosen.bank]
  change k.owns a.val .dollar = _ at hd; change k.owns a.val _ = _ at hl
  rcases h with ⟨h, u, hu, w, hw, x, hx, y, hy, b, hb, z, hz, hv⟩ | ⟨h, hv⟩
  · have hu := (cash.needs _ _ hu).1; have hy := (cash.needs _ _ hy).1; have hb := (buy_price_is cash hb).1
    rw [dollar] at hu; rw [Proof.loonie] at hy hb
    simp only [asset] at hu hy hb hl hm ⊢
    subst h; simp only [ite_true, *]; push_cast; ring
  · have : a.val ≠ c.bank.val := by simpa [UScalar.eq_equiv] using h
    simp only [asset] at hl hm ⊢
    simp only [ite_false, ← hv, *]; push_cast; ring

/-- An account with no more Canadian dollars than it keeps can spare no more than its dollars. -/
theorem spare_le {a : Usize} {v : I128} (cash : Cash r p now k) (run : rule.spare c r now a = .ok v)
    (few : k.owns a.val p.facts.loonie ≤ p.keeps a.val p.facts.loonie) : p.spare k a.val ≤ k.owns a.val .dollar := by
  revert run; unfold rule.spare; back!
  rintro ⟨_, -, _, -, _, -, _, -, m, hm, _, -, _, -, h⟩
  have hm := sell_price_is cash hm; rw [Proof.loonie] at hm
  have sell0 : 0 ≤ k.market.sell (asset 1) := by rw [hm.1]; exact div_nonneg (by exact_mod_cast hm.2) (by norm_num)
  have fair := k.market.fair (asset 1)
  have keeps0 : 0 ≤ p.keeps a.val .dollar ∧ 0 ≤ p.keeps a.val (asset 1) := by
    unfold Plan.keeps; rw [chosen.bank]
    rcases h with ⟨rfl, u, hu, _, -, _, -, y, hy, -⟩ | ⟨h, -⟩
    · have hu := cash.needs _ _ hu; have hy := cash.needs _ _ hy
      rw [dollar] at hu; rw [Proof.loonie] at hy; change p.needs .dollar = _ ∧ _ at hu
      simp only [ite_true, hu.1, hy.1]; exact ⟨by exact_mod_cast hu.2, by exact_mod_cast hy.2⟩
    · have : a.val ≠ c.bank.val := by simpa [UScalar.eq_equiv] using h
      simp [this]
  rw [told.loonie] at few; unfold Plan.spare Plan.cash; rw [told.loonie]
  change (_ : ℚ) + _ * k.market.sell (asset 1) - _ - _ * k.market.buy (asset 1) ≤ _
  nlinarith [mul_le_mul_of_nonneg_right few sell0, mul_le_mul_of_nonneg_left fair keeps0.2]

theorem spares_is {v : I128} (cash : Cash r p now k) (run : rule.spares c r now = .ok v) :
    (p.accounts.map (p.spare k)).sum * 10 ^ 12 = v.val := by
  have := sum_loop c.accounts.val (·.2.val) (fun s => (s.1.val : ℚ)) (·.val) (fun a => p.spare k a.val * 10 ^ 12) (by
    rintro ⟨_, _⟩ o; unfold rule.spares_loop.body; back!
    rintro (⟨-, a, ha, n, hn, s, hs, j, hj, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨a, ha, hj, by rw [hs, spare_is chosen told cash hn]; push_cast; rfl⟩
    · exact ⟨by simpa using h, rfl⟩) run
  rw [this, chosen.accounts, List.map_map, ← List.sum_map_mul_right]; simp

theorem wealth_is {v : I128} (at_ : At r p now k) (run : rule.wealth c r now = .ok v) : p.wealth k * 10 ^ 12 = v.val := by
  revert run; unfold rule.wealth; back!
  rintro ⟨s, hs, h⟩; rw [Plan.wealth, add_mul, at_.worth, spares_is chosen told at_.toCash hs, h]; push_cast; ring

theorem lacks_is {v : I128} (at_ : At r p now k) (run : rule.lacks c r now = .ok v) : p.lacks k * 10 ^ 18 = v.val := by
  revert run; unfold rule.lacks; back!
  rintro ⟨w, hw, i, hi, j, hj, h⟩
  have hw := wealth_is chosen told at_ hw; have := at_.stocks
  rw [Plan.lacks, chosen.target, h, hi, hj]; push_cast; rw [← hw, ← this]; ring

theorem short_is {v : I128} (cash : Cash r p now k) (run : rule.short c r now = .ok v) : v.val = max 0 ⌈-p.spare k p.bank⌉ := by
  revert run; unfold rule.short; back!
  rintro ⟨s, hs, i, hi, d, hd, h⟩
  have hs := spare_is chosen told cash hs
  rw [up_is (by omega) h, chosen.bank, hi, hd, ← mul_div_cancel_right₀ (-p.spare k c.bank.val) (by norm_num : (10 : ℚ) ^ 12 ≠ 0), neg_mul, hs]
  push_cast; congr 3; ring

/-! ## What it does -/

/-- From `now` to `now'` the rule makes the trades `l`, and `A` still holds. -/
def Does (A : rule.Now → Household → Prop) (now now' : rule.Now) (k : Household) (l : List Trade) : Prop :=
  A now' (l.foldl Household.trade k) ∧ now'.trades.val.map trade = now.trades.val.map trade ++ l.filter (0 < ·.given)

omit chosen told in
theorem sold_too {t : Trade} (sold : ∀ e ∈ k.history, ∀ i, e.word = .sell i → i < k.history.length)
    (here : ∀ i, t.word = .sell i → i < k.history.length) (hist : (k.trade t).history = k.history ++ [swapped k t]) :
    ∀ e ∈ (k.trade t).history, ∀ i, e.word = .sell i → i < (k.trade t).history.length := by
  rw [hist, List.length_append]
  intro e m i w
  rcases List.mem_append.mp m with m | m
  · have := sold e m i w; omega
  · rw [List.mem_singleton.mp m] at w; have := here i w; omega

omit chosen told in
/-- What the lots are worth after a trade. -/
theorem worth_after {t : Trade} (hist : (k.trade t).history = k.history ++ [swapped k t]) (which : Asset → Bool) :
    p.worth (k.trade t) which = total (lots p.facts (k.history ++ [swapped k t])) (fetches k which) := by
  rw [worth_total, hist]; unfold fetches; rw [(k.trade_now t).2]

omit chosen told in
/-- Moving money leaves the lots alone. -/
theorem moved {t : Trade} (at_ : At r p now k) (w : t.word = .move ∨ t.word = .other 0) (cash : Cash r p now' (k.trade t))
    (hist : (k.trade t).history = k.history ++ [swapped k t])
    (rest : now' = { now with dollars := now'.dollars, loonies := now'.loonies, trades := now'.trades }) : At r p now' (k.trade t) where
  toCash := cash
  sold := sold_too at_.sold (fun i h => by rcases w with w | w <;> simp [w] at h) hist
  worth := by rw [worth_after hist, total_move at_.sold w, ← worth_total, at_.worth, rest]
  stocks := by rw [worth_after hist, total_move at_.sold w, ← worth_total, at_.stocks, rest]

omit chosen told in
/-- What it gives for `n` of something, and that `D` cents are enough. -/
theorem afford {n P u C v : I128} {price : ℚ} {D : ℤ} (hp : price = P.val / 10 ^ 12) (hu : u.val = n.val * P.val) (hC : C.val = 10 ^ 12)
    (run : rule.up u C = .ok v) (h0 : 0 ≤ n.val) (p0 : 0 ≤ price) (has : n.val * price ≤ D) :
    (⌈(n.val.toNat : ℚ) * price⌉.toNat = v.val.toNat ∧ 0 ≤ v.val) ∧ v.val ≤ D ∧ n.val * price ≤ v.val := by
  have hn : (n.val.toNat : ℚ) = n.val := by exact_mod_cast Int.toNat_of_nonneg h0
  have hv : v.val = max 0 ⌈n.val * price⌉ := by rw [up_is (by omega) run, hu, hC, hp]; push_cast; congr 2; ring
  have : 0 ≤ ⌈n.val * price⌉ := Int.ceil_nonneg (mul_nonneg (by exact_mod_cast h0) p0)
  rw [max_eq_right this] at hv; rw [hn, hv]
  exact ⟨⟨rfl, this⟩, Int.ceil_le.mpr has, Int.le_ceil _⟩

theorem exchange_is {a : Usize} (at_ : At r p now k) (run : rule.exchange c r now a = .ok now') :
    Does (At r p) now now' k (p.exchange k a.val) ∧ let k' := (p.exchange k a.val).foldl Household.trade k
      k'.owns a.val p.facts.loonie ≤ p.keeps a.val p.facts.loonie ∧
        ∀ b, b ≠ a.val → k'.owns b p.facts.loonie = k.owns b p.facts.loonie := by
  have loonie : p.facts.loonie = asset 1 := told.loonie
  revert run; unfold rule.exchange; back!
  rintro ⟨n₁, keeps, hk, l, hl, short, hs, h⟩
  have hk : n₁ = now ∧ p.keeps a.val p.facts.loonie = keeps.val ∧ 0 ≤ keeps.val := by
    rw [Plan.keeps, chosen.bank, loonie]
    rcases hk with ⟨ha, v, hv, rfl, hv'⟩ | ⟨ha, rfl, h0⟩
    · rw [Proof.loonie] at hv; subst ha; simpa [← hv'] using at_.needs _ _ hv
    · have : a.val ≠ c.bank.val := by simpa [UScalar.eq_equiv] using ha
      simp [this, ← h0]
  obtain ⟨rfl, hk, k0⟩ := hk
  have hl := at_.money 1 a.val l hl; change k.owns a.val _ = _ at hl
  have l0 := at_.had a.val (asset 1); rw [hl] at l0
  have hshort : p.keeps a.val p.facts.loonie - k.owns a.val p.facts.loonie = short.val := by rw [hk, loonie, hl, hs]; push_cast; rfl
  rw [loonie] at hshort
  have fits : ∀ {t : Trade} {x y : ℕ}, t.give = asset x → t.take = asset y → t.payer = a.val → t.into = a.val →
      Leaves k t →
      (x = 0 ∧ y = 1 ∧ (t.taken : ℤ) ≤ short.val ∨ x = 1 ∧ y = 0 ∧ (t.given : ℤ) = -short.val) →
      ((k.trade t).owns a.val p.facts.loonie ≤ p.keeps a.val p.facts.loonie ∧
        ∀ b, b ≠ a.val → (k.trade t).owns b p.facts.loonie = k.owns b p.facts.loonie) := by
    intro t x y hx hy ha hb owns h
    rw [owns, hk, loonie, hx, hy, ha, hb]; rw [hl]
    refine ⟨?_, fun b other => by rw [owns, ha, hb]; simp [other.symm]⟩
    rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;> simp [asset] <;> exact_mod_cast (by omega)
  rcases h with ⟨pos, P, hP, d, hd, C, hC, i, hi, j, hj, n, hn, u, hu, v, hv, run⟩ | ⟨neg, n, hn, P, hP, u, hu, C, hC, v, hv, run⟩
  · obtain ⟨hP, P0⟩ := buy_price_is at_.toCash hP
    have hd := at_.money 0 a.val d hd; change k.owns a.val .dollar = _ at hd
    have d0 := at_.had a.val .dollar; rw [hd] at d0
    rw [Proof.loonie] at hP
    rw [idiv_inv (by rw [hi, hC]; positivity) P0, hi, hC] at hj
    have P0 : 0 < P.val := by omega
    have price0 : 0 < k.market.buy (asset 1) := by rw [hP]; positivity
    have most : ⌊(k.owns a.val .dollar : ℚ) / k.market.buy (asset 1)⌋ = j.val := by
      rw [hj.2, ← floor_div P0, hd, hP]; congr 1; push_cast; field_simp; norm_num
    have j0 : 0 ≤ j.val := by rw [hj.2]; positivity
    have := Int.floor_le ((k.owns a.val .dollar : ℚ) / k.market.buy (asset 1))
    rw [most, le_div_iff₀ price0] at this
    have hnj : (n.val : ℚ) ≤ j.val := by exact_mod_cast (by omega : n.val ≤ j.val)
    obtain ⟨⟨given, v0⟩, has, fair⟩ := afford (D := k.owns a.val .dollar) hP hu hC hv (by omega) price0.le (by nlinarith)
    obtain ⟨cash, hist, rest, trades, owns⟩ := swap_is at_.toCash run v0 (by omega) (by rw [dollar]; exact has) (by
      rw [dollar, Proof.loonie]; change _ ≤ _ * k.market.sell .dollar; rw [at_.dollar.2, mul_one]; exact fair) rfl
    have page : p.exchange k a.val = [⟨word (.Other 0#u32), a.val, asset DOLLAR.val, v.val.toNat, a.val, asset LOONIE.val, n.val.toNat⟩] := by
      have few : min short.val.toNat j.val.toNat = n.val.toNat := by omega
      simp only [Plan.exchange, floor_is, ceil_is, loonie, hshort, Int.cast_pos, pos, ite_true, Int.ceil_intCast, most, few, given, dollar, Proof.loonie]; rfl
    rw [page]
    exact ⟨⟨moved at_ (.inr rfl) cash hist rest, trades⟩, fits rfl rfl rfl rfl owns (.inl ⟨dollar, Proof.loonie, by simp; omega⟩)⟩
  · obtain ⟨hP, P0⟩ := sell_price_is at_.toCash hP
    rw [Proof.loonie] at hP
    have n0 : 0 ≤ n.val := by omega
    rw [idiv_inv (by rw [hu]; positivity) (by omega), hu, hC] at hv
    have hv : ⌊(n.val : ℚ) * k.market.sell (asset 1)⌋ = v.val := by
      rw [hv.2, ← floor_div (by norm_num), hP]; congr 1; push_cast; ring
    have v0 : 0 ≤ v.val := by rw [← hv, hP]; positivity
    obtain ⟨cash, hist, rest, trades, owns⟩ := swap_is at_.toCash run n0 v0 (by rw [Proof.loonie, hl]; omega) (by
      rw [dollar, Proof.loonie, ← hv]; change _ * k.market.buy .dollar ≤ _; rw [at_.dollar.1, mul_one]; exact Int.floor_le _) rfl
    have page : p.exchange k a.val = [⟨word (.Other 0#u32), a.val, asset LOONIE.val, n.val.toNat, a.val, asset DOLLAR.val, v.val.toNat⟩] := by
      have many : ⌊-(short.val : ℚ)⌋ = n.val := by rw [← Int.cast_neg, Int.floor_intCast]; omega
      have hn : (n.val.toNat : ℚ) = n.val := by exact_mod_cast Int.toNat_of_nonneg n0
      simp only [Plan.exchange, floor_is, ceil_is, loonie, hshort, Int.cast_pos, neg, ite_false, many, hn, hv, dollar, Proof.loonie]; rfl
    rw [page]
    exact ⟨⟨moved at_ (.inr rfl) cash hist rest, trades⟩, fits rfl rfl rfl rfl owns (.inr ⟨Proof.loonie, dollar, by simp; omega⟩)⟩

/-- What so much money buys. -/
def purchase (k : Household) (a : Account) (x : Asset) (money : ℚ) : Trade :=
  let n := (max 0 money / k.market.buy x).floor.toNat
  ⟨.buy, a, .dollar, (n * k.market.buy x).ceil.toNat, a, x, n⟩

theorem buy_is {a x : Usize} {given money : I128} {m : ℚ} (at_ : At r p now k) (run : rule.buy c r now a x money = .ok (given, now'))
    (is : m * 10 ^ 18 = money.val) (has : max 0 m ≤ k.owns a.val .dollar) :
    Does (At r p) now now' k [purchase k a.val (asset x.val) m] ∧ given.val = (purchase k a.val (asset x.val) m).given ∧
      (k.trade (purchase k a.val (asset x.val) m)).owns a.val .dollar = k.owns a.val .dollar - given.val ∧
      ∀ b, (k.trade (purchase k a.val (asset x.val) m)).owns b p.facts.loonie = k.owns b p.facts.loonie := by
  revert run; unfold rule.buy; back!
  rintro ⟨-, hx, P, hP, M, hM, i, hi, n, hn, j, hj, C, hC, v, hv, n₁, h₁, n₂, h₂, eq, rfl⟩
  obtain rfl := IScalar.eq_of_val_eq eq
  obtain ⟨hP, P0⟩ := buy_price_is at_.toCash hP
  rw [idiv_inv (by rw [hM]; simp) (by rw [hi]; positivity), hi] at hn
  have P0 : 0 < P.val := by have := hn.1; omega
  have price0 : 0 < k.market.buy (asset x.val) := by rw [hP]; positivity
  have most : ⌊max 0 m / k.market.buy (asset x.val)⌋ = n.val := by
    have : max 0 m = (M.val : ℚ) / 10 ^ 18 := by
      rw [hM, eq_div_iff (by norm_num), max_mul_of_nonneg _ _ (by norm_num), is]; simp
    rw [hn.2, ← floor_div (by positivity), this, hP]; congr 1; push_cast; field_simp; norm_num
  have n0 : 0 ≤ n.val := by rw [← most]; positivity
  have := Int.floor_le (max 0 m / k.market.buy (asset x.val))
  rw [most, le_div_iff₀ price0] at this
  obtain ⟨⟨given, v0⟩, has, fair⟩ := afford hP hj hC hv n0 price0.le (this.trans has)
  obtain ⟨e₁, worth, stocks⟩ := count_is (a := a) chosen at_.toCash h₁
  have cash : Cash r p n₁ k := by rw [e₁]; exact { at_.toCash with }
  obtain ⟨cash, hist, rest, trades, owns⟩ := swap_is cash h₂ v0 n0 (by rw [dollar]; exact has) (by
    rw [dollar]; change _ ≤ _ * k.market.sell .dollar; rw [at_.dollar.2, mul_one]; exact fair) rfl
  have page : purchase k a.val (asset x.val) m = ⟨word .Buy, a.val, asset DOLLAR.val, v.val.toNat, a.val, asset x.val, n.val.toNat⟩ := by
    simp only [purchase, floor_is, ceil_is, most, given, dollar]; rfl
  have hn : (n.val.toNat : ℚ) = n.val := by exact_mod_cast Int.toNat_of_nonneg n0
  rw [page]
  refine ⟨⟨⟨cash, sold_too at_.sold (by simp [word]) hist, ?_, ?_⟩, by rw [trades, e₁]⟩, by simp; omega, ?_, fun b => ?_⟩
  · simp only [List.foldl_cons, List.foldl_nil]
    rw [worth_after hist, total_buy at_.sold rfl, ← worth_total, add_mul, at_.worth, rest, worth, hn]
  · simp only [List.foldl_cons, List.foldl_nil]
    rw [worth_after hist, total_buy at_.sold rfl, ← worth_total, add_mul, at_.stocks, rest, stocks, hn]
  all_goals rw [Proof.loonie] at hx; obtain ⟨y, hy⟩ : ∃ y, x.val = y + 2 := ⟨x.val - 2, by omega⟩
  · rw [owns]; simp [hy, dollar, asset]; omega
  · rw [owns]; simp only [told.loonie, dollar]
    simp [hy, asset]

theorem invest_is {a : Usize} (at_ : At r p now k) (run : rule.invest c r now a = .ok now')
    (few : k.owns a.val p.facts.loonie ≤ p.keeps a.val p.facts.loonie) :
    Does (At r p) now now' k (p.invest k a.val) ∧
      ∀ b, ((p.invest k a.val).foldl Household.trade k).owns b p.facts.loonie = k.owns b p.facts.loonie := by
  revert run; unfold rule.invest; back!
  rintro ⟨v, hv, s, hs, l, hl, m, hm, g₁, n₁, h₁, C, hC, i, hi, j, hj, m₂, hm₂, _, n₂, h₂, rfl⟩
  have enough := spare_le chosen told at_.toCash hv few
  have hv := spare_is chosen told at_.toCash hv; have hl := lacks_is chosen told at_ hl
  have hs : p.spare k a.val * 10 ^ 18 = s.val := by rw [hs]; push_cast; rw [← hv]; ring
  have h0 : (0 : ℚ) ≤ k.owns a.val .dollar := by exact_mod_cast at_.had _ _
  obtain ⟨⟨at₁, trades₁⟩, given, left, same₁⟩ := buy_is chosen told at_ h₁ (m := min (p.spare k a.val) (p.lacks k))
    (by rw [hm, Int.cast_min, ← hs, ← hl, min_mul_of_nonneg _ _ (by norm_num)]) (max_le h0 ((min_le_left _ _).trans enough))
  rw [← chosen.stock] at at₁ trades₁ given left same₁
  set t := purchase k a.val p.stock (min (p.spare k a.val) (p.lacks k)) with ht
  obtain ⟨⟨at₂, trades₂⟩, -, -, same₂⟩ := buy_is chosen told at₁ h₂ (m := p.spare k a.val - t.given)
    (by rw [hm₂, hj, hi, hC]; push_cast; rw [given, ← hs]; push_cast; ring)
    (max_le (by exact_mod_cast at₁.had _ _) (by change _ ≤ ((k.trade t).owns _ _ : ℚ); rw [left, given]; push_cast; linarith))
  rw [← chosen.bond] at at₂ trades₂ same₂
  have page : p.invest k a.val = [t, purchase (k.trade t) a.val p.bond (p.spare k a.val - t.given)] := by
    unfold purchase; rw [(k.trade_now t).2]; rfl
  rw [page]
  exact ⟨⟨at₂, by rw [trades₂, trades₁, List.append_assoc, ← List.filter_append]; rfl⟩, fun b => (same₂ b).trans (same₁ b)⟩

end Looks

/-! ## Selling -/

/-- What the rule has left of the lot at a place. -/
def left (now : rule.Now) (i : ℕ) : ℤ := (now.left.val[i]?.map (·.val)).getD 0

/-- The lots with something left, by place. -/
def opened (ls : List household.Lot) (left : ℕ → ℤ) : List Lot :=
  ls.zipIdx.filterMap fun (l, i) => if 0 < left i then some { lot l with left := left i } else none

/-- Before anything is bought, the lots are those of the household, with what is left of each. -/
structure Old (r : household.Household) (p : Plan) (now : rule.Now) (k : Household) : Prop extends At r p now k where
  len : now.left.val.length = r.lots.val.length
  lots : lots p.facts k.history = opened r.lots.val (left now)
  there : ∀ a x, 2 ≤ x → total (Proof.lots p.facts k.history) (fun b y => if b = a ∧ y = asset x then 1 else 0) ≤ k.owns a (asset x)
  shares : ∀ l ∈ r.lots.val, 2 ≤ l.asset.val
  apart : r.lots.val.Pairwise fun a b => a.purchase.val < b.purchase.val

theorem total_opened {ls : List household.Lot} {left : ℕ → ℤ} (each : Account → Asset → ℚ) :
    total (opened ls left) each = (ls.zipIdx.map fun (l, i) => max 0 (left i : ℚ) * each l.account.val (asset l.asset.val)).sum := by
  unfold opened total
  induction ls.zipIdx with
  | nil => rfl
  | cons q L ih =>
    obtain ⟨l, i⟩ := q
    rw [List.map_cons, List.sum_cons, ← ih, List.filterMap_cons]
    by_cases h : 0 < left i
    · have : (0 : ℚ) ≤ left i := by exact_mod_cast h.le
      simp [h, lot, this]
    · have : (left i : ℚ) ≤ 0 := by exact_mod_cast not_lt.mp h
      simp [h, this]

/-- A sum in which one term changes. -/
theorem sum_but_one {α : Type} {L : List α} {q : α} (once : L.Nodup) (mem : q ∈ L) {f g : α → ℚ} {d : ℚ} (here : g q = f q - d)
    (rest : ∀ z ∈ L, z ≠ q → g z = f z) : (L.map g).sum = (L.map f).sum - d := by
  classical
  rw [← List.sum_map_erase f mem, ← List.sum_map_erase g mem, here,
    List.map_congr_left fun z m => rest z (List.mem_of_mem_erase m) (once.mem_erase_iff.mp m).1]
  ring

/-- A lot is a purchase in the history. -/
theorem lots_here {l : Lot} (mem : l ∈ lots f H) : l.purchase < H.length := by
  obtain ⟨⟨x, i⟩, at_, h⟩ := List.mem_filterMap.mp mem
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, h⟩ := h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  subst h; have := (List.mem_zipIdx at_).2.1; simpa using this

section Sale
variable {l : household.Lot} {j : ℕ} {s : ℕ} {n : ℕ} (old : Old r p now k) (at_ : r.lots.val[j]? = some l) (some : (s : ℤ) ≤ left now j)
include old at_ some

/-- Selling `s` shares of the lot at a place. -/
def sale_of_lot (l : household.Lot) (s n : ℕ) : Trade := ⟨.sell l.purchase.val, l.account.val, asset l.asset.val, s, l.account.val, .dollar, n⟩

theorem opened_sale (is_open : 0 < left now j) : lots p.facts (k.history ++ [swapped k (sale_of_lot l s n)]) =
    opened r.lots.val (Function.update (left now) j (left now j - s)) ∧ l.purchase.val < k.history.length := by
  have mem : (l, j) ∈ r.lots.val.zipIdx := List.mem_zipIdx_iff_getElem?.mpr at_
  have here : l.purchase.val < k.history.length := lots_here (l := { lot l with left := left now j })
    (by rw [old.lots]; exact List.mem_filterMap.mpr ⟨_, mem, by simp [is_open]⟩)
  refine ⟨?_, here⟩
  rw [lots_next old.sold (by simpa [swapped, sale_of_lot] using here), old.lots]
  simp only [bought, Facts.cost, swapped, sale_of_lot, Option.bind_eq_bind, Option.bind_none, Option.toList_none, List.append_nil]
  unfold opened; rw [List.filterMap_filterMap]
  refine List.filterMap_congr fun ⟨l', i⟩ m => ?_
  have m := List.mem_zipIdx_iff_getElem?.mp m; simp only at m
  have gone : ((went ⟨k.month, k.market, .sell l.purchase.val, [⟨l.account.val, asset l.asset.val, -s⟩,
      ⟨l.account.val, .dollar, n⟩]⟩).map (·.amount)).getD 0 = -(s : ℤ) := by
    rcases Nat.eq_zero_or_pos s with z | z <;> simp [went, z]
  by_cases same : i = j
  · subst same; obtain rfl : l' = l := by simp_all
    simp [is_open, kept, lot, gone, sub_eq_add_neg]
  · have apart : l'.purchase.val ≠ l.purchase.val := by
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp m; obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp at_
      have := List.pairwise_iff_getElem.mp old.apart
      rcases Nat.lt_or_gt_of_ne same with h | h
      · exact (this _ _ hi hj h).ne
      · exact (this _ _ hj hi h).ne'
    dsimp only; rw [Function.update_of_ne same]
    by_cases h : 0 < left now i <;> simp [h, kept, lot, apart.symm]

omit old in
theorem total_sale (each : Account → Asset → ℚ) : total (opened r.lots.val (Function.update (left now) j (left now j - s))) each =
    total (opened r.lots.val (left now)) each - s * each l.account.val (asset l.asset.val) := by
  have mem : (l, j) ∈ r.lots.val.zipIdx := List.mem_zipIdx_iff_getElem?.mpr at_
  rw [total_opened, total_opened]
  refine sum_but_one (List.Nodup.of_map Prod.snd (by rw [List.zipIdx_map_snd]; exact List.nodup_range')) mem ?_ ?_
  · have : (s : ℚ) ≤ left now j := by exact_mod_cast some
    have : (0 : ℚ) ≤ s := by positivity
    simp only [Function.update_self]; push_cast; rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rintro ⟨l', i⟩ m ne
    have : i ≠ j := by
      rintro rfl; have := List.mem_zipIdx_iff_getElem?.mp m; simp_all
    simp [Function.update_of_ne this]

theorem after_sale (is_open : 0 < left now j) (cash : Cash r p now' (k.trade (sale_of_lot l s n)))
    (hist : (k.trade (sale_of_lot l s n)).history = k.history ++ [swapped k (sale_of_lot l s n)])
    (owns : Leaves k (sale_of_lot l s n)) (len : now'.left.val.length = now.left.val.length) (now_left : left now' = Function.update (left now) j (left now j - s))
    (worth : (now'.worth.val : ℚ) = now.worth.val - s * fetches k (fun _ => true) l.account.val (asset l.asset.val) * 10 ^ 12)
    (stocks : (now'.stocks.val : ℚ) = now.stocks.val - s * fetches k p.isStock l.account.val (asset l.asset.val) * 10 ^ 12) :
    Old r p now' (k.trade (sale_of_lot l s n)) := by
  obtain ⟨after, here⟩ := opened_sale (n := n) old at_ some is_open
  refine ⟨⟨cash, sold_too old.sold (fun i h => by simp only [sale_of_lot, Word.sell.injEq] at h; omega) hist, ?_, ?_⟩,
    len.trans old.len, ?_, ?_, old.shares, old.apart⟩
  · rw [worth_after hist, after, total_sale at_ some, ← old.lots, ← worth_total, sub_mul, old.worth, worth]
  · rw [worth_after hist, after, total_sale at_ some, ← old.lots, ← worth_total, sub_mul, old.stocks, stocks]
  · rw [now_left, ← after, hist]
  · intro a x hx
    have := old.there a x hx
    rw [hist, after, total_sale at_ some, ← old.lots, owns]
    have : Asset.dollar ≠ asset x := by obtain ⟨y, rfl⟩ : ∃ y, x = y + 2 := ⟨x - 2, by omega⟩; simp [asset]
    simp only [sale_of_lot, this, and_false, ite_false, add_zero]
    by_cases h : l.account.val = a ∧ asset l.asset.val = asset x <;> simp only [h, and_self, ite_true, ite_false] <;> push_cast <;> linarith

omit some in
/-- What is left of a lot is owned. -/
theorem owned : left now j ≤ k.owns l.account.val (asset l.asset.val) := by
  have := old.there l.account.val l.asset.val (old.shares l (List.mem_of_getElem? at_))
  rw [old.lots, total_opened] at this
  have le := List.single_le_sum (l := r.lots.val.zipIdx.map fun (m, i) => max 0 (left now i : ℚ) *
      if m.account.val = l.account.val ∧ asset m.asset.val = asset l.asset.val then 1 else 0) (by
    intro x m; obtain ⟨_, -, rfl⟩ := List.mem_map.mp m; dsimp only; split <;> simp) _
    (List.mem_map.mpr ⟨(l, j), List.mem_zipIdx_iff_getElem?.mpr at_, rfl⟩)
  simp only [and_self, ite_true, mul_one] at le
  exact_mod_cast (le_max_right _ _).trans (le.trans this)

end Sale

variable (chosen : Chosen c p.toRule) (told : Told g p.facts)

/-- What the page sells of a lot to fetch `enough` cents. -/
def sells (k : Household) (enough : ℤ) (l : Tax.Lot) : Trade :=
  let shares := min l.shares (enough / k.market.sell l.asset).ceil.toNat
  ⟨.sell l.purchase, l.account, l.asset, shares, l.account, .dollar, (shares * k.market.sell l.asset).floor.toNat⟩

/-- The lot at a place, as the page has it. -/
def shown (left : ℕ → ℤ) (q : household.Lot × ℕ) : Tax.Lot := held { lot q.1 with left := left q.2 }

include chosen in
theorem sell_lot_is {l : household.Lot} {j : Usize} {E taken : I128} (old : Old r p now k) (at_ : r.lots.val[j.val]? = some l)
    (is_open : 0 < left now j.val) (priced : 0 < k.market.sell (asset l.asset.val)) (pos : 0 < E.val)
    (run : rule.sell_lot c r now j E = .ok (taken, now')) :
    let t := sells k E.val (shown (left now) (l, j.val))
    Does (Old r p) now now' k [t] ∧ taken.val = t.taken ∧ left now' = Function.update (left now) j.val (left now j.val - t.given) := by
  have owned := owned old at_
  revert run; unfold rule.sell_lot; back!
  rintro ⟨l', hl', P, hP, i, hi, C, hC, e, he, u, hu, s, hs, w, hw, f, hf, i', b, ⟨hi', rfl⟩, v, hv, m, hm, n₁, h₁, n₂, h₂, ft, rfl⟩
  obtain rfl := IScalar.eq_of_val_eq ft
  obtain rfl : l' = l := by simp_all
  obtain rfl : i' = i := by simp_all
  have hl : left now j.val = i'.val := by simp [left, hi]
  obtain ⟨hP, P0⟩ := sell_price_is old.toCash hP
  have P0 : 0 < P.val := by
    rcases P0.lt_or_eq with h | h
    · exact h
    · rw [hP, ← h] at priced; simp at priced
  have hu : u.val = max 0 ⌈(E.val : ℚ) / k.market.sell (asset l'.asset.val)⌉ := by
    rw [up_is P0 hu, he, hC, hP]; congr 2; push_cast; field_simp; norm_num
  rw [hl] at owned; have open' := is_open; rw [hl] at open'
  have s0 : 0 ≤ s.val := by omega
  have hs' : (s.val.toNat : ℚ) = s.val := by exact_mod_cast Int.toNat_of_nonneg s0
  rw [idiv_inv (by rw [hw]; positivity) (by omega), hw, hC] at hf
  have hf : ⌊(s.val : ℚ) * k.market.sell (asset l'.asset.val)⌋ = f.val := by
    rw [hf.2, ← floor_div (by norm_num), hP]; congr 1; push_cast; ring
  have f0 : 0 ≤ f.val := by rw [← hf]; exact Int.floor_nonneg.mpr (by positivity)
  have page : sells k E.val (shown (left now) (l', j.val)) = sale_of_lot l' s.val.toNat f.val.toNat := by
    have : min i'.val.toNat ⌈(E.val : ℚ) / k.market.sell (asset l'.asset.val)⌉.toNat = s.val.toNat := by omega
    simp only [sells, shown, held, lot, hl, floor_is, ceil_is, this, hs', hf, sale_of_lot]
  obtain ⟨e₁, worth, stocks⟩ := count_is (a := l'.account) chosen (now := { now with left := now.left.set j v }) { old.toCash with } h₁
  have cash : Cash r p n₁ k := by rw [e₁]; exact { old.toCash with }
  obtain ⟨cash, hist, rest, trades, owns⟩ := swap_is cash h₂ s0 f0 (by omega) (by
    rw [dollar, ← hf]; change _ * k.market.buy .dollar ≤ _; rw [old.dollar.1, mul_one]; exact Int.floor_le _)
    (t := sale_of_lot l' s.val.toNat f.val.toNat) (by rw [dollar]; rfl)
  have some : (s.val.toNat : ℤ) ≤ left now j.val := by rw [hl]; omega
  have now_left : left n₂ = Function.update (left now) j.val (left now j.val - s.val.toNat) := by
    funext i; change (n₂.left.val[i]?.map (·.val)).getD 0 = _; rw [rest, e₁]; simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set, Function.update_apply]
    have := (List.getElem?_eq_some_iff.mp hi).1
    by_cases h : i = j.val
    · subst h; simp only [this, ite_true, Option.map_some, Option.getD_some, hl, hv]; omega
    · simp only [h, Ne.symm h, ite_false]; rfl
  rw [page]
  have m0 : (m.val : ℚ) = -(s.val.toNat : ℚ) := by rw [hm, hs']; push_cast; ring
  exact ⟨⟨after_sale old at_ some is_open cash hist owns (by rw [rest, e₁]; simp) now_left
    (by rw [rest, worth, m0]; ring) (by rw [rest, stocks, m0]; ring), by rw [trades, e₁]⟩,
    by simp [sale_of_lot]; omega, by simpa [sale_of_lot] using now_left⟩

/-- The best of the offers looked at so far that have something left: the nearest its cost, and of those the oldest. -/
def Best (live : rule.Offer → Prop) (seen : List rule.Offer) : Option rule.Offer → Prop
  | none => ∀ q ∈ seen, ¬live q
  | some m => m ∈ seen ∧ live m ∧ ∀ q ∈ seen, live q → m.far.val < q.far.val ∨ m.far.val = q.far.val ∧ m.place.val ≤ q.place.val

theorem best_next {live : rule.Offer → Prop} {seen : List rule.Offer} {e : rule.Offer} {best b : Option rule.Offer}
    (older : ∀ q ∈ seen, q.place.val < e.place.val) (was : Best live seen best)
    (next : live e ∧ (rule.nearer e best = .ok true ∧ some e = b ∨ rule.nearer e best = .ok false ∧ best = b) ∨ ¬live e ∧ best = b) :
    Best live (seen ++ [e]) b := by
  rcases next with ⟨pos, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ | ⟨pos, rfl⟩ <;> rcases best with _ | m <;>
    try simp only [rule.nearer, Result.ok.injEq, decide_eq_true_eq, decide_eq_false_iff_not, IScalar.lt_equiv, reduceCtorEq] at h
  all_goals simp only [Best, List.mem_append, List.mem_singleton] at was ⊢; grind

theorem nearest_is {os : Slice rule.Offer} {ls : Slice I128} {o : Option rule.Offer} (order : os.val.Pairwise fun a b => a.place.val < b.place.val)
    (run : rule.nearest os ls = .ok o) : Best (fun q => 0 < (ls.val[q.place.val]?.map (·.val)).getD 0) os.val o := by
  have := list_loop os.val (·.2.val) (fun s l y => ∀ seen, os.val = seen ++ l →
    Best (fun q => 0 < (ls.val[q.place.val]?.map (·.val)).getD 0) seen s.1 → Best (fun q => 0 < (ls.val[q.place.val]?.map (·.val)).getD 0) os.val y) (by
      rintro ⟨best, i⟩ o; unfold rule.nearest_loop.body; back!
      rintro (⟨-, e, he, n, hn, b, hb, j, hj, rfl⟩ | ⟨h, rfl⟩)
      · refine ⟨e, he, hj, fun l y next seen split was => next (seen ++ [e]) (by simp [split]) ?_⟩
        rw [split] at order
        have older : ∀ q ∈ seen, q.place.val < e.place.val := fun q m => (List.pairwise_append.mp order).2.2 q m e List.mem_cons_self
        refine best_next older was ?_
        rcases hb with ⟨pos, t, ht, h⟩ | ⟨pos, rfl⟩
        · exact .inl ⟨by simpa [hn] using pos, by cases t <;> simp_all⟩
        · exact .inr ⟨by simpa [hn] using pos, rfl⟩
      · refine ⟨by simpa using h, fun seen all was => ?_⟩
        rw [all, List.append_nil]; exact was) run
  exact this [] (by simp) (by simp [Best])

/-- A sort by one thing keeps those that are equal in the order they were. -/
theorem in_order {α : Type} {L : List α} {place : α → ℕ} (far : α → ℤ) (order : L.Pairwise fun a b => place a < place b) :
    (L.mergeSort fun a b => far a ≤ far b).Pairwise fun a b => far a < far b ∨ far a = far b ∧ place a < place b := by
  have trans : ∀ a b c : α, decide (far a ≤ far b) = true → decide (far b ≤ far c) = true → decide (far a ≤ far c) = true := by
    intro a b c; simp only [decide_eq_true_eq]; omega
  have total : ∀ a b : α, (decide (far a ≤ far b) || decide (far b ≤ far a)) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have same : ∀ v, (L.mergeSort fun a b => far a ≤ far b).filter (far · = v) = L.filter (far · = v) := fun v => by
    have sub := List.sublist_mergeSort trans total (List.pairwise_of_forall_mem_list (l := L.filter (far · = v)) fun a ha b hb => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb ⊢; omega) List.filter_sublist
    have := (sub.filter (far · = v)).eq_of_length (by
      rw [List.filter_filter]; simpa using ((List.mergeSort_perm L _).filter _).length_eq.symm)
    simpa using this.symm
  refine List.pairwise_iff_forall_sublist.mpr fun {a b} sub => ?_
  have le := List.pairwise_iff_forall_sublist.mp (List.pairwise_mergeSort trans total L) sub
  simp only [decide_eq_true_eq] at le
  rcases le.lt_or_eq with h | h
  · exact .inl h
  · have := sub.filter (far · = far a); rw [same] at this
    exact .inr ⟨h, List.pairwise_iff_forall_sublist.mp order ((by simpa [h] using this : [a, b].Sublist _).trans List.filter_sublist)⟩

/-- A lot that would fetch nothing is not sold. -/
theorem nothing {l : household.Lot} {j : ℕ} (old : Old r p now k) (at_ : r.lots.val[j]? = some l) (is_open : 0 < left now j) :
    Old r p now (k.trade (sale_of_lot l 0 0)) := by
  obtain ⟨made, owns⟩ := performed (k := k) (t := sale_of_lot l 0 0) (by simpa [sale_of_lot] using old.had _ _) (by simp [sale_of_lot])
  exact after_sale old at_ (by simpa using is_open.le) is_open
    ⟨old.needs, by rw [made]; exact old.buy, by rw [made]; exact old.sell, by rw [made]; exact old.dollar,
      fun a x => by rw [owns]; simpa [sale_of_lot] using old.had a x, fun x a v h => by rw [owns]; simpa [sale_of_lot] using old.money x a v h⟩
    (by rw [made]) owns rfl (by simp) (by simp) (by simp)

theorem Does.append {A B : rule.Now → Household → Prop} {now₁ : rule.Now} {l₁ l₂ : List Trade} (one : Does A now now₁ k l₁)
    (two : Does B now₁ now' (l₁.foldl Household.trade k) l₂) : Does B now now' k (l₁ ++ l₂) :=
  ⟨by rw [List.foldl_append]; exact two.1, by rw [two.2, one.2, List.append_assoc, ← List.filter_append]⟩

theorem go_none {E : ℤ} (none : E ≤ 0) (L : List Tax.Lot) : Plan.sell.go k E L = [] := by
  cases L <;> simp [Plan.sell.go, none]

theorem go_next {E : ℤ} (pos : 0 < E) (l : Tax.Lot) (L : List Tax.Lot) :
    Plan.sell.go k E (l :: L) = sells k E l :: Plan.sell.go k (E - (sells k E l).taken) L := by
  rw [Plan.sell.go, ite_eq_right (by omega)]; rfl

/-- A lot of which something is left has fetched enough. -/
theorem fetched_enough {E : ℤ} {l : Tax.Lot} (priced : 0 < k.market.sell l.asset) (some : (sells k E l).given < l.shares) :
    E ≤ (sells k E l).taken := by
  simp only [sells, floor_is, ceil_is] at some ⊢
  have few : min l.shares ⌈(E : ℚ) / k.market.sell l.asset⌉.toNat = ⌈(E : ℚ) / k.market.sell l.asset⌉.toNat := by omega
  rw [few]
  refine le_trans (Int.le_floor.mpr ?_) (Int.self_le_toNat _)
  rw [← div_le_iff₀ priced]
  exact (Int.le_ceil _).trans (by exact_mod_cast Int.self_le_toNat _)

section Sell
variable (chosen : Chosen c p.toRule) (told : Told g p.facts)
include chosen told

omit chosen in
theorem far_is {l : household.Lot} {v : I128} {i : ℕ} (cash : Cash r p now k)
    (run : rule.far g r l = .ok v) (L : ℕ → ℤ) : v.val = p.far k (shown L (l, i)) := by
  have taxed : ∀ {b : Bool}, rule.taxed g l.account = .ok b → b = decide (p.facts.wrapper l.account.val = .ordinary) := by
    intro b; unfold rule.taxed; back!
    rintro ⟨w, hw, hb⟩; rw [told.wrapper _ _ hw]
    cases w <;> simp_all [RustTaxes.wrapper]
  revert run; unfold rule.far; back!
  rintro ⟨b, hb, ⟨h, B, hB, P, hP, W, hW, K, hK, C, hC, co, hco, d, hd, d', hd', M, hM, T, hT, hv⟩ | ⟨h, hv⟩⟩ <;> have hb := taxed hb
  · obtain ⟨hP, P0⟩ := sell_price_is cash hP
    have hM : M.val = |W.val - co.val| := by rw [abs_eq_max_neg]; omega
    rw [idiv_inv (by rw [hT, hM]; positivity) (by rw [hW, hB]; positivity)] at hv
    have W0 : 0 < W.val := by have : 0 ≤ W.val := (by rw [hW, hB]; positivity); omega
    have P0 : 0 < P.val := by rcases P0.lt_or_eq with h | h; exacts [h, by simp [hW, ← h] at W0]
    have B0 : 0 < B.val := by rw [hW] at W0; exact pos_of_mul_pos_left W0 P0.le
    have hb : p.facts.wrapper l.account.val = .ordinary := by simpa [h] using hb
    have P0' : (0 : ℚ) < P.val := by exact_mod_cast P0
    have B0' : (0 : ℚ) < B.val := by exact_mod_cast B0
    simp only [Plan.far, shown, held, lot, hb, ite_true, floor_is]
    rw [hv.2, ← floor_div W0, hP, hT, hM, ← hB, ← hK]
    congr 1
    rw [div_sub_div _ _ (by norm_num) B0'.ne', abs_div, abs_of_pos (by positivity : (0 : ℚ) < 10 ^ 12 * B.val)]
    push_cast [hW, hco, hC]
    field_simp
    ring_nf
  · have hb : ¬ p.facts.wrapper l.account.val = .ordinary := by simpa [h] using hb
    simp [Plan.far, shown, held, lot, hb, ← hv]

/-- The rule may sell the lot at a place, and how far that is from its cost. -/
def offer (p : Plan) (k : Household) (left : ℕ → ℤ) (from_ : Option Usize) (stocks : Bool) (q : household.Lot × ℕ) : Option (ℕ × ℤ) :=
  if 0 < left q.2 ∧ 0 < k.market.sell (asset q.1.asset.val) ∧ p.isStock (asset q.1.asset.val) = stocks ∧ from_.all (· = q.1.account) then
    some (q.2, p.far k (shown left q)) else none

theorem offers_is {v : alloc.vec.Vec rule.Offer} {from_ : Option Usize} {stocks : Bool} (old : Old r p now k)
    (run : rule.offers c g r now from_ stocks = .ok v) :
    v.val.map (fun o => (o.place.val, o.far.val)) = r.lots.val.zipIdx.filterMap (offer p k (left now) from_ stocks) := by
  have := list_loop r.lots.val.zipIdx (·.2.2.val) (fun s l y => s.1 = c → y.val.map (fun o => (o.place.val, o.far.val)) =
    s.2.1.val.map (fun o => (o.place.val, o.far.val)) ++ l.filterMap (offer p k (left now) from_ stocks)) (by
      rintro ⟨c', all, i⟩ o; unfold rule.offers_loop.body; back!
      rintro (⟨-, m, hm, n, hn, c₁, b, h, j, hj, rfl⟩ | ⟨h, rfl⟩)
      · refine ⟨m, i.val, by simp [List.getElem?_zipIdx, hm], hj, fun l y next same => ?_⟩
        obtain rfl : c' = c := same
        have hl : left now i.val = n.val := by simp [left, hn]
        have : c₁ = c' ∧ b.val.map (fun o => (o.place.val, o.far.val)) =
            all.val.map (fun o => (o.place.val, o.far.val)) ++ [(m, i.val)].filterMap (offer p k (left now) from_ stocks) := by
          rcases h with ⟨pos, s, hs, b', h, rfl, rfl⟩ | ⟨neg, rfl, rfl⟩
          · have hs := chosen.isStock _ _ hs
            have among : ∀ t, rule.among from_ m.account = .ok t → t = from_.all (· = m.account) := by
              intro t; unfold rule.among; cases from_ <;> simp [eq_comm]
            rcases h with ⟨hst, t, ht, ⟨ht', P, hP, ⟨P0, v, hv, hb⟩ | ⟨P0, rfl⟩⟩ | ⟨ht', rfl⟩⟩ | ⟨hst, rfl⟩
            · have hP := sell_price_is old.toCash hP
              have P1 : 0 < k.market.sell (asset m.asset.val) := by rw [hP.1]; exact div_pos (by exact_mod_cast P0) (by norm_num)
              simp [offer, hl, pos, P1, hs, hst, ← among t ht, ht', hb, far_is told old.toCash hv (left now) (i := i.val)]
            · have hP := sell_price_is old.toCash hP
              have : ¬ 0 < k.market.sell (asset m.asset.val) := by
                rw [hP.1, show P.val = 0 by omega]; simp
              simp [offer, this]
            · simp [offer, ← among t ht, ht']
            · simp [offer, hs, hst]
          · simp [offer, hl, neg]
        rw [next this.1, this.2, List.append_assoc, ← List.filterMap_append]; rfl
      · have := old.len; exact ⟨by simp; omega, by simp⟩) run rfl
  simpa [alloc.vec.Vec.with_capacity] using this

/-- How far the lot at a place is from its cost, whatever is left of it. -/
def away (p : Plan) (k : Household) (q : household.Lot × ℕ) : ℤ := p.far k (shown (fun _ => 0) q)

omit chosen told in
theorem loop_step {os : alloc.vec.Vec rule.Offer} {E : I128} (order : os.val.Pairwise fun a b => a.place.val < b.place.val)
    (run : rule.sell_loop c r now E os = .ok now') : E.val ≤ 0 ∧ now' = now ∨ 0 < E.val ∧
      ∃ best, Best (fun q => 0 < left now q.place.val) os.val best ∧ match best with
        | none => now' = now
        | some o => ∃ taken now₁ E₁, rule.sell_lot c r now o.place E = .ok (taken, now₁) ∧ E₁.val = E.val - taken.val ∧
            rule.sell_loop c r now₁ E₁ os = .ok now' := by
  rw [rule.sell_loop, loop, bind_inv] at run; obtain ⟨o, ho, run⟩ := run
  revert ho; unfold rule.sell_loop.body; back!
  rintro (⟨pos, best, hbest, h⟩ | ⟨neg, rfl⟩)
  · refine .inr ⟨pos, best, by simpa [alloc.vec.Vec.deref, left] using nearest_is (by simpa [alloc.vec.Vec.deref] using order) hbest, ?_⟩
    rcases best with _ | best
    · simp only [Result.ok.injEq] at h; subst h; simpa [eq_comm] using run
    · revert h; back!; rintro ⟨t, n₁, h₁, E₁, hE, rfl⟩; exact ⟨t, n₁, E₁, h₁, hE, run⟩
  · exact .inl ⟨by simpa using neg, by simpa [eq_comm] using run⟩

omit told in
theorem loop_is {os : alloc.vec.Vec rule.Offer} {k₀ : Household} (order : os.val.Pairwise fun a b => a.place.val < b.place.val) :
    ∀ (Q : List (household.Lot × ℕ)) (now : rule.Now) (k : Household) (E : I128), Old r p now k → k.market = k₀.market →
      (∀ q ∈ Q, q ∈ r.lots.val.zipIdx ∧ 0 < left now q.2) →
      (Q.Pairwise fun a b => away p k₀ a < away p k₀ b ∨ away p k₀ a = away p k₀ b ∧ a.2 < b.2) →
      (0 < E.val → ∀ o ∈ os.val, 0 < left now o.place.val →
        ∃ q ∈ Q, q.2 = o.place.val ∧ away p k₀ q = o.far.val ∧ 0 < k₀.market.sell (asset q.1.asset.val)) →
      (∀ q ∈ Q, 0 < k₀.market.sell (asset q.1.asset.val) → ∃ o ∈ os.val, o.place.val = q.2 ∧ o.far.val = away p k₀ q) →
      rule.sell_loop c r now E os = .ok now' → Does (Old r p) now now' k (Plan.sell.go k₀ E.val (Q.map (shown (left now)))) := by
  intro Q
  induction Q with
  | nil =>
    intro now k E old same real sorted listed offered run
    rcases loop_step order run with ⟨-, rfl⟩ | ⟨pos, best, hbest, h⟩
    · exact ⟨old, by simp [Plan.sell.go]⟩
    · rcases best with _ | o
      · subst h; exact ⟨old, by simp [Plan.sell.go]⟩
      · obtain ⟨_, m, -⟩ := listed pos o hbest.1 hbest.2.1; simp at m
  | cons q Q ih =>
    intro now k E old same real sorted listed offered run
    rcases loop_step order run with ⟨neg, rfl⟩ | ⟨pos, best, hbest, h⟩
    · rw [go_none neg]; exact ⟨old, by simp⟩
    obtain ⟨l, j⟩ := q
    obtain ⟨⟨mem, is_open⟩, others⟩ := List.forall_mem_cons.mp real
    obtain ⟨first, later⟩ := List.pairwise_cons.mp sorted
    have at_ : r.lots.val[j]? = some l := List.mem_zipIdx_iff_getElem?.mp mem
    have apart : ∀ q ∈ Q, q.2 ≠ j := fun q m e => by
      have : r.lots.val[q.2]? = some q.1 := List.mem_zipIdx_iff_getElem?.mp (others q m).1
      obtain rfl : q = (l, j) := Prod.ext (by simp_all) e
      have := first _ m; omega
    have sells_same : sells k₀ E.val (shown (left now) (l, j)) = sells k E.val (shown (left now) (l, j)) := by unfold sells; rw [same]
    rw [List.map_cons, go_next pos]
    rcases le_or_gt (k₀.market.sell (asset l.asset.val)) 0 with free | priced
    · have : sells k₀ E.val (shown (left now) (l, j)) = sale_of_lot l 0 0 := by
        have : ⌈(E.val : ℚ) / k₀.market.sell (asset l.asset.val)⌉.toNat = 0 :=
          Int.toNat_of_nonpos (Int.ceil_le.mpr (by simpa using div_nonpos_of_nonneg_of_nonpos (by exact_mod_cast pos.le) free))
        simp [sells, shown, held, lot, ceil_is, floor_is, this, sale_of_lot]
      rw [this]
      have old' := nothing old at_ is_open
      refine Does.append (l₁ := [_]) (A := Old r p) ⟨old', by simp [sale_of_lot]⟩ ?_
      simp only [sale_of_lot, Nat.cast_zero, sub_zero]
      refine ih now _ E old' (((k.trade_now _).2).trans same) others later (fun pos o m live => ?_) (fun q m => offered q (List.mem_cons_of_mem _ m)) run
      obtain ⟨q, m, e, f, p⟩ := listed pos o m live
      rcases List.mem_cons.mp m with rfl | m
      · exact absurd p free.not_gt
      · exact ⟨q, m, e, f, p⟩
    · obtain ⟨o', mo', pl', fr'⟩ := offered _ List.mem_cons_self priced
      rcases best with _ | o
      · exact absurd (show 0 < left now o'.place.val by rw [pl']; exact is_open) (hbest o' mo')
      obtain ⟨mo, live, least⟩ := hbest
      obtain ⟨taken, now₁, E₁, sold, hE, run⟩ := h
      have place : o.place.val = j := by
        have := least o' mo' (show 0 < left now o'.place.val by rw [pl']; exact is_open)
        obtain ⟨q, m, e, f, -⟩ := listed pos o mo live
        rcases List.mem_cons.mp m with rfl | m
        · exact e.symm
        · have := first q m; omega
      subst place
      obtain ⟨does, htaken, hleft⟩ := sell_lot_is chosen old at_ is_open (by rw [same]; exact priced) pos sold
      rw [sells_same]
      refine does.append ?_
      rw [← htaken, ← hE]
      have other : ∀ i, i ≠ o.place.val → left now₁ i = left now i := fun i ne => by rw [hleft, Function.update_of_ne ne]
      rw [List.map_congr_left (g := shown (left now₁)) fun q m => by unfold shown; rw [other _ (apart q m)]]
      refine ih now₁ _ E₁ does.1 (((k.trade_now _).2).trans same) (fun q m => by rw [other _ (apart q m)]; exact others q m) later
        (fun pos' o₂ m live₂ => ?_) (fun q m => offered q (List.mem_cons_of_mem _ m)) run
      have ne : o₂.place.val ≠ o.place.val := fun e => by
        rw [e, hleft, Function.update_self] at live₂
        have := fetched_enough (k := k) (E := E.val) (l := shown (left now) (l, o.place.val)) (by rw [same]; exact priced)
          (by simp only [shown, held] at live₂ ⊢; omega)
        omega
      rw [other _ ne] at live₂
      obtain ⟨q, m, e, f, p⟩ := listed pos o₂ m live₂
      rcases List.mem_cons.mp m with rfl | m
      · exact absurd e.symm ne
      · exact ⟨q, m, e, f, p⟩

/-- **What the rule sells is what the page sells**, for as many cents. -/
theorem sell_is {E : I128} {from_ : Option Usize} {stocks : Bool} {enough : ℚ} {which : Tax.Lot → Bool} (old : Old r p now k)
    (run : rule.sell c g r now E from_ stocks = .ok now') (same : max 0 ⌈enough⌉ = max 0 E.val)
    (these : ∀ L q, which (shown L q) = decide (p.isStock (asset q.1.asset.val) = stocks ∧ from_.all (· = q.1.account))) :
    Does (Old r p) now now' k (p.sell k enough which) := by
  revert run; unfold rule.sell Plan.sell; rw [ceil_is]; back!
  rintro (⟨neg, rfl⟩ | ⟨pos, v, hv, run⟩)
  · rw [go_none (by omega)]; exact ⟨old, by simp⟩
  rw [show ⌈enough⌉ = E.val by omega]
  have hv := offers_is chosen told old hv
  have at_place : ∀ o ∈ v.val, ∃ q ∈ r.lots.val.zipIdx, offer p k (left now) from_ stocks q = .some (o.place.val, o.far.val) := fun o m =>
    List.mem_filterMap.mp (hv ▸ List.mem_map_of_mem m)
  have places : r.lots.val.zipIdx.Pairwise fun a b => a.2 < b.2 := by
    rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]; exact List.pairwise_lt_range'
  have order : v.val.Pairwise fun a b => a.place.val < b.place.val := by
    have : (v.val.map fun o => (o.place.val, o.far.val)).Pairwise fun a b => a.1 < b.1 := by
      rw [hv, List.pairwise_filterMap]
      refine places.imp fun {a b} lt x hx y hy => ?_
      unfold offer at hx hy; split at hx <;> split at hy <;> simp_all
      rw [← hx, ← hy]; exact lt
    simpa [List.pairwise_map] using this
  let keep := fun q : household.Lot × ℕ => decide (0 < left now q.2) && which (shown (left now) q)
  have page : ((p.lots k).filter which).mergeSort (fun a b => p.far k a ≤ p.far k b) =
      ((r.lots.val.zipIdx.filter keep).mergeSort fun a b => away p k a ≤ away p k b).map (shown (left now)) := by
    refine Eq.trans ?_ (List.map_mergeSort (s := fun a b => p.far k a ≤ p.far k b) (fun _ _ _ _ => rfl)).symm; congr 1
    rw [lots_are, old.lots, opened, List.map_filterMap, List.filter_filterMap, ← List.filterMap_eq_filter, List.map_filterMap]
    refine List.filterMap_congr fun q _ => ?_
    by_cases h : 0 < left now q.2 <;> by_cases w : which (shown (left now) q) = true <;>
      simp [keep, h, w, Option.guard, Option.filter] <;> simpa [shown] using w
  rw [page]
  have mine : ∀ q, q ∈ (r.lots.val.zipIdx.filter keep).mergeSort (fun a b => away p k a ≤ away p k b) ↔ q ∈ r.lots.val.zipIdx ∧ keep q = true := by
    simp
  refine loop_is chosen order _ now k E old rfl (fun q m => ?_) (in_order (away p k) (places.filter _)) (fun _ o m live => ?_) (fun q m priced => ?_) run
  · have := (mine q).mp m; simp only [keep, Bool.and_eq_true, decide_eq_true_eq] at this; exact ⟨this.1, this.2.1⟩
  · obtain ⟨q, m, h⟩ := at_place o m
    unfold offer at h; split at h <;> simp only [Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at h
    rename_i ok
    exact ⟨q, (mine q).mpr ⟨m, by simp [keep, ok.1, these, ok.2.2]⟩, h.1, h.2, ok.2.1⟩
  · obtain ⟨m, open_⟩ := (mine q).mp m
    simp only [keep, these, Bool.and_eq_true, decide_eq_true_eq] at open_
    have : (q.2, away p k q) ∈ v.val.map fun o => (o.place.val, o.far.val) := by
      rw [hv]; refine List.mem_filterMap.mpr ⟨q, m, ?_⟩
      rw [offer, ite_eq_left ⟨open_.1, priced, open_.2⟩]; rfl
    obtain ⟨o, m, e⟩ := List.mem_map.mp this
    simp only [Prod.mk.injEq] at e; exact ⟨o, m, e.1, e.2⟩

omit chosen told in
theorem account_at {a b : Usize} : a.val = b.val ↔ a = b := by simp [UScalar.eq_equiv]

theorem raise_is {a : Usize} {stocks : Bool} (old : Old r p now k) (run : rule.raise c g r now a stocks = .ok now') :
    Does (Old r p) now now' k (p.raise k a.val stocks) := by
  revert run; unfold rule.raise Plan.raise; back!
  rintro ⟨n₁, has, h, s, hs, E, hE, run⟩
  have h : n₁ = now ∧ (if a.val = p.bank then 0 else k.owns a.val .dollar) = has.val ∧ 0 ≤ has.val := by
    rw [chosen.bank]; simp only [account_at]
    rcases h with ⟨h, rfl, h0⟩ | ⟨h, v, hv, rfl, hv'⟩
    · simp [h, ← h0]
    · have := old.money 0 a.val v hv; change k.owns a.val .dollar = _ at this
      have := old.had a.val .dollar; simp [h]; omega
  obtain ⟨rfl, hh, h0⟩ := h
  have hs := short_is chosen told old.toCash hs
  refine sell_is chosen told old run ?_ fun L q => ?_
  · rw [hh, Int.ceil_sub_intCast]; omega
  · simp [shown, held, lot, account_at, and_comm, eq_comm]

theorem hand_is {a : Usize} (old : Old r p now k) (run : rule.hand c r now a = .ok now') :
    Does (Old r p) now now' k (p.hand k a.val) := by
  revert run; unfold rule.hand Plan.hand; back!; simp only [bne_iff_ne, ne_eq]
  simp only [chosen.bank, account_at]
  rintro (⟨h, s, hs, d, hd, n, hn, run⟩ | ⟨h, rfl⟩)
  · have hs := short_is chosen told old.toCash hs
    have hd := old.money 0 a.val d hd; change k.owns a.val .dollar = _ at hd
    have d0 := old.had a.val .dollar
    simp only [h, ite_false, ceil_is]
    rw [show min ⌈-p.spare k c.bank.val⌉.toNat (k.owns a.val .dollar).toNat = n.val.toNat by rw [← chosen.bank]; omega]
    obtain ⟨cash, hist, rest, trades, owns⟩ := swap_is old.toCash run (by omega) (by omega) (by rw [dollar]; change _ ≤ k.owns _ .dollar; omega)
      (by rw [dollar]; change _ * k.market.buy .dollar ≤ _ * k.market.sell .dollar; rw [old.dollar.1, old.dollar.2])
      (t := ⟨.move, a.val, .dollar, n.val.toNat, c.bank.val, .dollar, n.val.toNat⟩) (by rw [dollar]; rfl)
    have still := total_move (f := p.facts) (k := k) (t := ⟨.move, a.val, .dollar, n.val.toNat, c.bank.val, .dollar, n.val.toNat⟩) old.sold (.inl rfl)
    refine ⟨{ moved old.toAt (.inl rfl) cash hist rest with
      len := by rw [rest]; exact old.len
      lots := by simp only [List.foldl_cons, List.foldl_nil]; rw [hist, still, old.lots, rest]; rfl
      there := fun a x hx => ?_
      shares := old.shares
      apart := old.apart }, trades⟩
    simp only [List.foldl_cons, List.foldl_nil]
    have : Asset.dollar ≠ asset x := by obtain ⟨y, rfl⟩ : ∃ y, x = y + 2 := ⟨x - 2, by omega⟩; simp [asset]
    rw [hist, still, owns]; simpa [this] using old.there a x hx
  · simp only [not_not] at h; simp only [h, ite_true]; exact ⟨old, by simp⟩

theorem restore_is (old : Old r p now k) (run : rule.restore c g r now = .ok now') :
    Does (Old r p) now now' k (p.restore k) := by
  revert run; unfold rule.restore Plan.restore; back!
  rintro ⟨l, hl, m, hm, x, hx, w, hw, d, hd, h⟩
  have hl := lacks_is chosen told old.toAt hl; have hw := wealth_is chosen told old.toAt hw
  have big : |p.lacks k| ≤ p.drift * p.wealth k ↔ x.val ≤ d.val := by
    have a : |p.lacks k| * 10 ^ 18 = x.val := by
      rw [← abs_of_pos (by norm_num : (0 : ℚ) < 10 ^ 18), ← abs_mul, hl, hx, hm, abs_eq_max_neg]; push_cast; simp
    have b : p.drift * p.wealth k * 10 ^ 18 = d.val := by rw [chosen.drift, hd]; push_cast; rw [← hw]; ring
    rw [← Int.cast_le (R := ℚ), ← a, ← b, mul_le_mul_iff_left₀ (by norm_num)]
  have low : p.lacks k < 0 ↔ l.val < 0 := by
    rw [← Int.cast_lt (R := ℚ), ← hl]; constructor <;> intro h <;> simp at h ⊢ <;> linarith
  rcases h with ⟨h, rfl⟩ | ⟨h, ⟨neg, C, hC, i, hi, E, hE, run⟩ | ⟨neg, S, hS, i, hi, s, hs, C, hC, j, hj, E, hE, run⟩⟩
  · simp only [big, h, ite_true]; exact ⟨old, by simp⟩
  · simp only [big, h, low, neg, ite_true, ite_false]
    refine sell_is chosen told old run ?_ fun L q => by simp [shown, held, lot]
    rw [up_is (by omega) hE, hm, hi, hC]; push_cast; rw [← hl]
    simp only [le_max_left, max_eq_right]; congr 2; ring
  · simp only [big, h, low, neg, ite_false]
    have hS := spares_is chosen told old.toCash hS
    refine sell_is chosen told old run ?_ fun L q => by simp [shown, held, lot]
    rw [up_is (by omega) hE, hs, hi, hj, hC]; push_cast; rw [← hl, ← hS]
    simp only [le_max_left, max_eq_right]; congr 2; ring

end Sell

/-! ## The whole rule -/

theorem needs_is {R : Rule} {H : Household} {os : Slice household.Bill} {ss : Slice (household.Word × Usize × U128)} {x : Usize} {v : I128}
    (owed : os.val.map bill = (R.law H).map H.owed) (spends : ss.val.map (fun (w, x, n) => (word w, asset x.val, n.val)) = R.spends H)
    (run : rule.needs os ss x = .ok v) : R.needs H (asset x.val) = v.val ∧ 0 ≤ v.val := by
  revert run; unfold rule.needs; back!; rintro ⟨s, h₀, h₁⟩
  have one := sum_loop os.val (·.2.val) (·.1.val) (·.val) (fun b => if b.asset.val = x.val then max 0 b.amount.val else 0) (by
    rintro ⟨_, _⟩ o; unfold rule.needs_loop0.body; back!; simp only [UScalar.eq_equiv]; grind) h₀
  have two := sum_loop ss.val (·.2.val) (·.1.val) (·.val) (fun e => if e.2.1.val = x.val then (e.2.2.val : ℤ) else 0) (by
    rintro ⟨_, _⟩ o; unfold rule.needs_loop1.body; back!; simp only [UScalar.eq_equiv]; grind) h₁
  have bills : ∀ (L : List household.Bill) (t : ℚ), ((L.map bill).filter (·.asset = asset x.val)).foldl (fun sum b => sum + max 0 (b.amount : ℚ)) t =
      t + ((L.map fun b => if b.asset.val = x.val then max 0 b.amount.val else 0).sum : ℤ) := by
    intro L; induction L with
    | nil => simp
    | cons b L ih => intro t; by_cases h : b.asset.val = x.val <;> simp [bill, asset_inj, h, ih]; ring
  have wants : ∀ L : List (household.Word × Usize × U128),
      ((((L.map fun (w, x, n) => (word w, asset x.val, n.val)).filter (·.2.1 = asset x.val)).map (·.2.2)).sum : ℕ) =
      (L.map fun e => if e.2.1.val = x.val then (e.2.2.val : ℤ) else 0).sum := by
    intro L; induction L with
    | nil => rfl
    | cons e L ih => by_cases h : e.2.1.val = x.val <;> simp [asset_inj, h, ← ih]
  simp only [List.drop_zero, UScalar.ofNatCore_val_eq, show (0#i128 : I128).val = 0 from rfl, zero_add] at one two
  constructor
  · rw [Rule.needs, ← owed, ← spends, bills, two, one, ← wants]; simp only [Int.cast_add, Int.cast_natCast, zero_add]
  · rw [two, one]
    have := List.sum_nonneg (l := os.val.map fun b => if b.asset.val = x.val then max 0 b.amount.val else 0) (by
      intro z m; obtain ⟨b, -, rfl⟩ := List.mem_map.mp m; split <;> omega)
    have := List.sum_nonneg (l := ss.val.map fun e => if e.2.1.val = x.val then (e.2.2.val : ℤ) else 0) (by
      intro z m; obtain ⟨b, -, rfl⟩ := List.mem_map.mp m; split <;> omega)
    omega

theorem turn_append (L₁ L₂ : List (Household → List Trade)) : ∀ k : Household, Plan.inTurn k (L₁ ++ L₂) =
    Plan.inTurn k L₁ ++ Plan.inTurn ((Plan.inTurn k L₁).foldl Household.trade k) L₂ := by
  induction L₁ with
  | nil => intro k; rfl
  | cons s L ih => intro k; simp only [List.cons_append, Plan.inTurn, ih, List.append_assoc, List.foldl_append]

/-- **A loop that takes some steps for each account.** `A seen` is what holds once the accounts `seen` have had theirs. -/
theorem each_is {β : Type} {xs : List Usize} {body : rule.Now × Usize → Result (ControlFlow (rule.Now × Usize) β)} {i : Usize} {y : β}
    (out : β → rule.Now) (A : List Usize → rule.Now → Household → Prop) (steps : Usize → List (Household → List Trade))
    (step : ∀ s o, body s = .ok o → match o with
      | .done y => xs[s.2.val]? = none ∧ out y = s.1
      | .cont s' => ∃ a, xs[s.2.val]? = some a ∧ s'.2.val = s.2.val + 1 ∧
        ∀ seen k, A seen s.1 k → Does (A (seen ++ [a])) s.1 s'.1 k (Plan.inTurn k (steps a)))
    (run : loop body (now, i) = .ok y) (start : i.val = 0) (at_ : A [] now k) : Does (A xs) now (out y) k (Plan.inTurn k (xs.flatMap steps)) := by
  have := list_loop xs (·.2.val) (fun s l y => ∀ seen k, A seen s.1 k → Does (A (seen ++ l)) s.1 (out y) k (Plan.inTurn k (l.flatMap steps)))
    (fun s o h => by
      have := step s o h
      cases o with
      | done y => exact ⟨this.1, fun seen k a => ⟨by simpa [Plan.inTurn, this.2] using a, by simp [Plan.inTurn, this.2]⟩⟩
      | cont s' =>
        obtain ⟨a, ha, hi, one⟩ := this
        refine ⟨a, ha, hi, fun l y rest seen k at_ => ?_⟩
        have one := one seen k at_
        have := one.append (rest _ _ one.1)
        rwa [List.flatMap_cons, turn_append, List.append_cons]) run [] k at_
  simpa [start] using this

section Whole
variable (chosen : Chosen c p.toRule) (told : Told g p.facts)
include chosen

/-- **What it starts from.** -/
theorem start_is {H : Household} {needs : Array I128 2#usize} (is : Is p.facts r H)
    (enough : ∀ x v, needs.val[x]? = some v → p.needs (asset x) = v.val ∧ 0 ≤ v.val) (run : rule.start c r needs = .ok now) :
    Old r p now H ∧ now.trades.val = [] := by
  revert run; unfold rule.start; back!
  rintro ⟨d, l, h₀, h₁⟩
  have rows (out : alloc.vec.Vec I128 × alloc.vec.Vec I128 → List ℤ) (x : ℕ)
      (which : x = 0 ∧ out = (·.1.val.map (·.val)) ∨ x = 1 ∧ out = (·.2.val.map (·.val))) :
      out (d, l) = r.owns.val.map fun row => (amount row.val[x]? : ℤ) := by
    have := push_loop r.owns.val (·.2.2.val) (fun s => out (s.1, s.2.1)) out (fun row => (amount row.val[x]? : ℤ)) (by
      rintro ⟨_, _, _⟩ o; unfold rule.start_loop0.body; back!
      rintro (⟨-, row, hrow, n, hn, s, hs, v, hv, m, hm, t, ht, w, hw, j, hj, rfl⟩ | ⟨h, rfl⟩)
      · refine ⟨row, hrow, hj, ?_⟩
        rw [dollar] at hn; rw [Proof.loonie] at hm
        rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hv, hs, hw, ht, amount, hn, hm]
      · exact ⟨by simpa using h, rfl⟩) h₀
    rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [alloc.vec.Vec.with_capacity] using this
  have dollars := rows _ 0 (.inl ⟨rfl, rfl⟩); have loonies := rows _ 1 (.inr ⟨rfl, rfl⟩)
  have cash : Cash r p ⟨needs, d, l, alloc.vec.Vec.with_capacity I128 r.lots.len, 0#i128, 0#i128, .new _⟩ H := by
    have one : price SCALE = 1 := by unfold price SCALE; norm_num
    have read : ∀ {x a : ℕ} {v : I128} {L : List I128}, (L.map (·.val)) = (r.owns.val.map fun row => (amount row.val[x]? : ℤ)) →
        L[a]? = some v → H.owns a (asset x) = v.val := by
      intro x a v L eq h
      have := congrArg (·[a]?) eq
      simp only [List.getElem?_map, h, Option.map_some] at this
      obtain ⟨row, hr, e⟩ := Option.map_eq_some_iff.mp this.symm
      rw [is.owns, entry, hr]; exact e
    refine ⟨enough, is.buy, is.sell, ⟨(is.buy 0 _ is.dollar.1).trans one, (is.sell 0 _ is.dollar.2).trans one⟩, fun a x => ?_, fun x a v h => ?_⟩
    · rw [← asset_place x, is.owns]; positivity
    · rcases x with _ | _ | x
      · exact read dollars h
      · exact read loonies h
      · simp [purse] at h
  have lots := list_loop r.lots.val (·.2.val) (fun s l y => Cash r p s.1 H → y = { s.1 with left := y.left, worth := y.worth, stocks := y.stocks } ∧
      y.left.val.map (fun n : I128 => n.val) = s.1.left.val.map (fun n : I128 => n.val) ++ l.map (fun m => (m.left.val : ℤ)) ∧
      (y.worth.val : ℚ) = s.1.worth.val + total (l.map lot) (fetches H fun _ => true) * 10 ^ 12 ∧
      (y.stocks.val : ℚ) = s.1.stocks.val + total (l.map lot) (fetches H p.isStock) * 10 ^ 12) (by
    rintro ⟨n₀, _⟩ o; unfold rule.start_loop1.body; back!
    rintro (⟨-, m, hm, s, hs, v, hv, t, ht, n₁, h₁, j, hj, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨m, hm, hj, fun l y next cash => ?_⟩
      have cash : Cash r p { n₀ with left := v } H := { cash with }
      obtain ⟨e₁, worth, stocks⟩ := count_is (r := r) (a := m.account) chosen cash h₁
      obtain ⟨a, b, c, d⟩ := next (by rw [e₁]; exact { cash with })
      dsimp only at a b c d ⊢
      refine ⟨by rw [a, e₁], by rw [b, e₁]; simp [hv, hs], ?_, ?_⟩
      · rw [c, worth]; simp [total, lot, ht]; ring
      · rw [d, stocks]; simp [total, lot, ht]; ring
    · exact ⟨by simpa using h, fun _ => ⟨rfl, by simp, by simp [total], by simp [total]⟩⟩) h₁ cash
  obtain ⟨e, lefts, worth, stocks⟩ := lots
  simp only [alloc.vec.Vec.with_capacity, List.drop_zero, UScalar.ofNatCore_val_eq] at lefts worth stocks
  have same : ∀ i, left now i = ((r.lots.val[i]?.map fun m => (m.left.val : ℤ))).getD 0 := fun i => by
    rw [left, ← List.getElem?_map, ← List.getElem?_map]; simp [lefts]
  have some_left : ∀ m ∈ r.lots.val, 0 < (m.left.val : ℤ) := fun m mem =>
    lots_left (f := p.facts) (H := H.history) (l := lot m) (is.lots ▸ List.mem_map_of_mem mem)
  refine ⟨{ (by rw [e]; exact { cash with } : Cash r p now H) with
    sold := is.sold
    worth := by rw [worth_total, ← is.lots, worth]; simp
    stocks := by rw [worth_total, ← is.lots, stocks]; simp
    len := by simpa using congrArg List.length lefts
    lots := ?_
    there := fun a x hx => ?_
    shares := is.shares
    apart := ?_ }, by rw [e]; rfl⟩
  · rw [← is.lots]
    refine Eq.symm ((List.filterMap_congr (g := some ∘ (lot ∘ Prod.fst)) fun ⟨m, i⟩ mem => ?_).trans ?_)
    · rw [List.filterMap_eq_map, ← List.map_map, List.zipIdx_map_fst]
    · have mem : r.lots.val[i]? = some m := List.mem_zipIdx_iff_getElem?.mp mem
      have : left now i = m.left.val := by simp [same, mem]
      simp only [this, some_left m (List.mem_of_getElem? mem), ite_true]; rfl
  · rw [← is.lots, is.owns, Int.cast_natCast]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr (is.there a x))
    unfold total; induction r.lots.val with
    | nil => rfl
    | cons m L ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.filter_cons]
      by_cases h : m.account.val = a ∧ m.asset.val = x <;> simp [lot, asset_inj, h]
  · have := lots_apart (f := p.facts) (H := H.history); rw [← is.lots, List.pairwise_map] at this; exact this

omit chosen in
/-- **The rule is the page's**: whatever it returns is what the page's rule does. -/
theorem trades_is {R : Rule} {H : Household} {os : Slice household.Bill} {ss : Slice (household.Word × Usize × U128)} {ts : alloc.vec.Vec household.Trade}
    (chosen : Chosen c R) (told : Told g R.facts) (is : Is R.facts r H)
    (owed : os.val.map bill = (R.law H).map H.owed) (spends : ss.val.map (fun (w, x, n) => (word w, asset x.val, n.val)) = R.spends H)
    (run : rule.trades c g r os ss = .ok ts) : ts.val.map trade = R.trades H := by
  let p : Plan := ⟨R, R.needs H⟩
  revert run; unfold rule.trades; back!
  rintro ⟨n₀, h₀, n₁, h₁, now₀, hs, now₁, hr, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, now₂, hg, now₃, he, now₄, hi, rfl⟩
  have h₀ := needs_is owed spends h₀; have h₁ := needs_is owed spends h₁
  rw [dollar] at h₀; rw [Proof.loonie] at h₁
  obtain ⟨old, none⟩ := start_is (p := p) chosen is (fun x v h => by
    rcases x with _ | _ | x <;> simp [Array.make] at h <;> subst h <;> assumption) hs
  have one := restore_is chosen told old hr
  have fields : (x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, now₂) =
      (c.stock, c.bond, c.is_stock, c.target, c.drift, c.bank, c.accounts, c.givers, now₂) :=
    list_loop c.givers.val (·.2.val) (fun _ _ y => y = (c.stock, c.bond, c.is_stock, c.target, c.drift, c.bank, c.accounts, c.givers, y.2.2.2.2.2.2.2.2)) (by
      rintro ⟨_, _⟩ o; unfold rule.trades_loop0.body; back!
      rintro (⟨-, a, ha, _, -, _, -, _, -, j, hj, rfl⟩ | ⟨h, rfl⟩)
      · exact ⟨a, ha, hj, fun _ _ same => same⟩
      · exact ⟨by simpa using h, rfl⟩) hg
  simp only [Prod.mk.injEq] at fields; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := fields
  have two := one.append (each_is (xs := c.givers.val) (·.2.2.2.2.2.2.2.2) (fun _ => Old r p)
    (fun a => [(p.raise · a.val false), (p.raise · a.val true), (p.hand · a.val)]) (by
      rintro ⟨n₀, _⟩ o; unfold rule.trades_loop0.body; back!
      rintro (⟨-, a, ha, n₁, h₁, n₂, h₂, n₃, h₃, j, hj, rfl⟩ | ⟨h, rfl⟩)
      · refine ⟨a, ha, hj, fun _ k old => ?_⟩
        have one := raise_is chosen told old h₁
        have two := one.append (raise_is chosen told one.1 h₂)
        have three := two.append (hand_is chosen told two.1 h₃)
        simpa [Plan.inTurn] using three
      · exact ⟨by simpa using h, rfl⟩) hg rfl one.1)
  let few := fun (seen : List Usize) (k : Household) => ∀ a ∈ seen, (k.owns a.val p.facts.loonie : ℚ) ≤ p.keeps a.val p.facts.loonie
  have three := two.append (each_is (xs := c.accounts.val) id (fun seen now k => At r p now k ∧ few seen k) (fun a => [(p.exchange · a.val)]) (by
      rintro ⟨n₀, _⟩ o; unfold rule.trades_loop1.body; back!
      rintro (⟨-, a, ha, n₁, h₁, j, hj, rfl⟩ | ⟨h, rfl⟩)
      · refine ⟨a, ha, hj, fun seen k ⟨at_, before⟩ => ?_⟩
        obtain ⟨does, here, others⟩ := exchange_is chosen told at_ h₁
        simp only [Plan.inTurn, List.append_nil]
        refine ⟨⟨does.1, fun b m => ?_⟩, does.2⟩
        by_cases same : b = a
        · rw [same]; exact here
        · rw [others b.val (by simpa [UScalar.eq_equiv] using same)]
          exact before b (by simpa [same] using m)
      · exact ⟨by simpa using h, rfl⟩) he rfl ⟨two.1.toAt, by simp [few]⟩)
  have four := three.append (each_is (xs := c.accounts.val) id (fun _ now k => At r p now k ∧ few c.accounts.val k) (fun a => [(p.invest · a.val)]) (by
      rintro ⟨n₀, _⟩ o; unfold rule.trades_loop2.body; back!
      rintro (⟨-, a, ha, n₁, h₁, j, hj, rfl⟩ | ⟨h, rfl⟩)
      · refine ⟨a, ha, hj, fun seen k ⟨at_, before⟩ => ?_⟩
        obtain ⟨does, same⟩ := invest_is chosen told at_ h₁ (before a (List.mem_of_getElem? ha))
        simp only [Plan.inTurn, List.append_nil]
        exact ⟨⟨does.1, fun b m => by rw [same]; exact before b m⟩, does.2⟩
      · exact ⟨by simpa using h, rfl⟩) hi rfl three.1)
  have made := four.2
  simp only [id, none, List.map_nil, List.nil_append] at made
  rw [made, Rule.trades, turn_append, turn_append, turn_append, chosen.givers, chosen.accounts, List.flatMap_map, List.map_map, List.map_map,
    List.map_eq_flatMap, List.map_eq_flatMap]
  simp only [Plan.inTurn, List.append_nil]; rfl

end Whole

end Domain.Tax.Proof.Rules
