module

public import Merrillfront.Household.OneBasketBuys

/-!
# One basket: the sheltered accounts first

What the sheltered accounts do before the taxable account trades. The cash of each, in
the order they are listed, buys its stock fund while the household's stock is under its
target, and its bond fund with the rest (S2, `Invests`). Then the accounts a review's
order names exchange toward the band's shift, each as far as it reaches (S3,
`Exchanges`). An account buys no fund that a recent loss bars (S1): that part of its cash
stays cash, and it takes no part in an exchange that would buy one. There is one such
answer, and the translated Rust gives it (`invest_spec`, `exchange_spec`).

Not stated here: that a fund is barred when the proved purchase check refuses it alone
(`BrokerBasketCheck.lean`), which the caller asks of each fund.
`Household/OneBasketShelteredExample.lean` works three invented accounts through it.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice

namespace Merrillfront.OneBasket

/-! ## One after another -/

/-- Each of a list acts in turn on what the one before it left: `step a s b t` says that
`a`, finding `s`, does `b` and leaves `t`. -/
def InTurn {α β : Type} (step : α → ℕ → β → ℕ → Prop) : List α → ℕ → List β → ℕ → Prop
  | [], s, [], e => e = s
  | a :: xs, s, b :: bs, e => ∃ t, step a s b t ∧ InTurn step xs t bs e
  | _, _, _, _ => False

/-- If each has one thing to do, so have all. -/
theorem in_turn_unique {α β : Type} {step : α → ℕ → β → ℕ → Prop}
    (one : ∀ a s b c t u, step a s b t → step a s c u → b = c ∧ t = u) :
    ∀ {xs : List α} {s : ℕ} {bs cs : List β} {e f : ℕ},
      InTurn step xs s bs e → InTurn step xs s cs f → bs = cs ∧ e = f
  | [], _, [], [], _, _, h, h' => ⟨rfl, h.trans h'.symm⟩
  | [], _, [], _ :: _, _, _, _, h' => h'.elim
  | [], _, _ :: _, _, _, _, h, _ => h.elim
  | _ :: _, _, [], _, _, _, h, _ => h.elim
  | _ :: _, _, _ :: _, [], _, _, _, h' => h'.elim
  | _ :: _, _, _ :: _, _ :: _, _, _, h, h' => by
    obtain ⟨t, h1, h2⟩ := h
    obtain ⟨u, h1', h2'⟩ := h'
    obtain ⟨rfl, rfl⟩ := one _ _ _ _ _ _ h1 h1'
    obtain ⟨rfl, rfl⟩ := in_turn_unique one h2 h2'
    exact ⟨rfl, rfl⟩

private theorem in_turn_more {α β : Type} {step : α → ℕ → β → ℕ → Prop} :
    ∀ {xs : List α} {s : ℕ} {bs : List β} {e : ℕ} {a : α} {b : β} {t : ℕ},
      InTurn step xs s bs e → step a e b t → InTurn step (xs ++ [a]) s (bs ++ [b]) t
  | [], _, [], _, _, _, _, h, k => by cases h; exact ⟨_, k, rfl⟩
  | [], _, _ :: _, _, _, _, _, h, _ => h.elim
  | _ :: _, _, [], _, _, _, _, h, _ => h.elim
  | _ :: _, _, _ :: _, _, _, _, _, ⟨u, h1, h2⟩, k => ⟨u, h1, in_turn_more h2 k⟩

/-- A loop that goes down a list, noting what each does and what it leaves. -/
theorem in_turn_loop {α β : Type} (step : α → ℕ → β → ℕ → Prop) (xs : List α) (start : U64)
    (body : alloc.vec.Vec β × U64 × Usize → Result (ControlFlow
      (alloc.vec.Vec β × U64 × Usize) (Option (alloc.vec.Vec β × U64))))
    (each : ∀ (bs : alloc.vec.Vec β) (s : U64) (i : Usize), i.val ≤ xs.length →
      bs.val.length = i.val → body (bs, s, i) ⦃ r => match r with
        | .cont x => x.2.2.val = i.val + 1 ∧ ∃ a b, xs[i.val]? = some a ∧
            x.1.val = bs.val ++ [b] ∧ step a s.val b x.2.1.val
        | .done none => True
        | .done (some x) => xs.length ≤ i.val ∧ x = (bs, s) ⦄) :
    loop body (alloc.vec.Vec.new β, start, 0#usize) ⦃ r => ∀ bs e, r = some (bs, e) →
      InTurn step xs start.val bs.val e.val ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec β × U64 × Usize) => xs.length - x.2.2.val)
    (inv := fun (x : alloc.vec.Vec β × U64 × Usize) => x.2.2.val ≤ xs.length ∧
      x.1.val.length = x.2.2.val ∧
      InTurn step (xs.take x.2.2.val) start.val x.1.val x.2.1.val)
  · rintro ⟨bs, s, i⟩ ⟨le, size, so_far⟩
    refine WP.spec_mono (each bs s i le size) ?_
    rintro (⟨bs', s', i'⟩ | (_ | ⟨bs', s'⟩)) h
    · obtain ⟨hi, a, b, at_, hb, hs⟩ := h
      simp only at hi hb hs so_far size ⊢
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      refine ⟨⟨by omega, by simp [hb, size, hi], ?_⟩, by omega⟩
      rw [hb, hi, List.take_add_one, at_]
      exact in_turn_more so_far hs
    · simp
    · rintro bs2 e h2
      obtain ⟨ge, same⟩ := h
      cases h2
      cases same
      simp only at so_far
      rwa [List.take_of_length_le ge] at so_far
  · exact ⟨by simp, by simp, rfl⟩

/-! ## What their cash buys -/

/-- **What the cash of the sheltered accounts buys** (S2), in cents: each account's is
split between its two funds as spare cash is, given the household's stock with what the
accounts before it bought; `after` is that stock after all of them. -/
def Invests (household target : ℕ) : List Sheltered → ℕ → List (U64 × U64) → ℕ → Prop :=
  InTurn fun a stock b after => after = stock + b.1.val ∧ Splits household stock target
    a.cash.val (a.buys_stock = true) (a.buys_bonds = true) b.1.val b.2.val

theorem invests_unique {household target : ℕ} {xs : List Sheltered} {s : ℕ}
    {bs cs : List (U64 × U64)} {e f : ℕ} (h : Invests household target xs s bs e)
    (h' : Invests household target xs s cs f) : bs = cs ∧ e = f := by
  refine in_turn_unique ?_ h h'
  rintro a s ⟨b1, b2⟩ ⟨c1, c2⟩ t u ⟨rfl, hb⟩ ⟨rfl, hc⟩
  obtain ⟨e1, e2⟩ := splits_unique hb hc
  obtain rfl := UScalar.eq_of_val_eq e1
  obtain rfl := UScalar.eq_of_val_eq e2
  exact ⟨rfl, rfl⟩

/-- **The purchases are those**, for a target no more than the whole. The function never
fails, and gives nothing only when the household's stock would not fit. -/
theorem invest_spec (accounts : Slice Sheltered) (household stock : U64) (target : U32)
    (whole : target.val ≤ 1000000) :
    invest accounts household stock target ⦃ r => ∀ bought after, r = some (bought, after) →
      Invests household.val target.val accounts.val stock.val bought.val after.val ⦄ := by
  unfold invest invest_loop
  apply in_turn_loop
  intro bs now i le size
  simp only [invest_loop.body]
  split
  · rename_i lt
    have hi : i.val < accounts.val.length := by simpa using lt
    have most : accounts.val.length ≤ Usize.max := accounts.property
    apply WP.spec_bind (Slice.index_usize_spec accounts i hi)
    intro a ha
    apply WP.spec_bind (split_spare_spec household now target a.cash a.buys_stock a.buys_bonds whole)
    rintro ⟨s, b⟩ split_
    simp only [lift, bind_ok]
    have sum := U64.checked_add_bv_spec now s
    cases e : now.checked_add s with
    | none => simp [e]
    | some after =>
    rw [e] at sum
    show (match now.checked_add s with
      | none => _
      | some after => _) ⦃ _ ⦄
    rw [e]
    dsimp only
    apply WP.spec_bind (alloc.vec.Vec.push_spec bs (s, b) (by omega))
    intro bs1 h1
    apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    intro i1 hi1
    simp only [WP.spec_ok]
    exact ⟨by simpa using hi1, a, (s, b), by rw [ha]; exact List.getElem?_eq_getElem hi, h1,
      sum.2.1, split_⟩
  · rename_i ge
    simp only [WP.spec_ok]
    exact ⟨by simpa using ge, by simp⟩

/-! ## What they exchange toward the band's shift -/

/-- The most an account can exchange toward a shift, its cash having bought `bought`: all
its stock for bonds when the band sells, all its bonds for stock when not; nothing when
the fund it would buy cannot be bought. -/
def reaches (sells : Bool) (a : Sheltered) (bought : U64 × U64) : ℕ :=
  if sells then (if a.buys_bonds then a.stock.val + bought.1.val else 0)
  else if a.buys_stock then a.bond.val + bought.2.val else 0

/-- **The accounts of a review's order fill the band's shift in turn** (S3), in cents:
each exchanges all that is left of the shift, or as much as it can. -/
def Exchanges (accounts : List Sheltered) (bought : List (U64 × U64)) (sells : Bool) :
    List Usize → ℕ → List U64 → ℕ → Prop :=
  InTurn fun place left gives rest => ∃ a b, accounts[place.val]? = some a ∧
    bought[place.val]? = some b ∧ gives.val = min left (reaches sells a b) ∧
    rest + gives.val = left

theorem exchanges_unique {accounts : List Sheltered} {bought : List (U64 × U64)} {sells : Bool}
    {order : List Usize} {shift : ℕ} {g g' : List U64} {e f : ℕ}
    (h : Exchanges accounts bought sells order shift g e)
    (h' : Exchanges accounts bought sells order shift g' f) : g = g' ∧ e = f := by
  refine in_turn_unique ?_ h h'
  rintro p s b c t u ⟨a, k, ha, hk, hb, ht⟩ ⟨a', k', ha', hk', hc, hu⟩
  rw [ha] at ha'
  rw [hk] at hk'
  cases ha'
  cases hk'
  exact ⟨UScalar.eq_of_val_eq (hb.trans hc.symm), by omega⟩

private theorem reach_spec (a : Sheltered) (bought : U64 × U64) (sells : Bool) :
    reach a bought sells ⦃ r => ∀ n, r = some n → n.val = reaches sells a bought ⦄ := by
  obtain ⟨s, b⟩ := bought
  have h1 := U64.checked_add_bv_spec a.stock s
  have h2 := U64.checked_add_bv_spec a.bond b
  unfold reach reaches
  cases sells <;> cases ha : a.buys_stock <;> cases hb : a.buys_bonds <;>
    simp only [Bool.false_eq_true, ite_true, ite_false] <;> first
      | (rw [WP.spec_ok]; intro n hn; cases hn; rfl)
      | (show ok (a.stock.checked_add s) ⦃ _ ⦄; rw [WP.spec_ok]; intro n hn; rw [hn] at h1
         exact h1.2.1)
      | (show ok (a.bond.checked_add b) ⦃ _ ⦄; rw [WP.spec_ok]; intro n hn; rw [hn] at h2
         exact h2.2.1)

/-- **The exchanges are those.** The function never fails, and gives nothing only when the
order names no account, `bought` is not of the accounts, or a sum does not fit. -/
theorem exchange_spec (accounts : Slice Sheltered) (bought : Slice (U64 × U64))
    (order : Slice Usize) (sells : Bool) (shift : U64) :
    exchange accounts bought order sells shift ⦃ r => ∀ gives rest, r = some (gives, rest) →
      Exchanges accounts.val bought.val sells order.val shift.val gives.val rest.val ⦄ := by
  unfold exchange exchange_loop
  apply in_turn_loop
  intro gs left i le size
  simp only [exchange_loop.body]
  split
  · rename_i lt
    have hi : i.val < order.val.length := by simpa using lt
    have most : order.val.length ≤ Usize.max := order.property
    apply WP.spec_bind (Slice.index_usize_spec order i hi)
    intro place hp
    split
    · simp
    split
    · simp
    rename_i in1 in2
    have in1 : place.val < accounts.val.length := by simpa using in1
    have in2 : place.val < bought.val.length := by simpa using in2
    apply WP.spec_bind (Slice.index_usize_spec accounts place in1)
    intro a ha
    apply WP.spec_bind (Slice.index_usize_spec bought place in2)
    intro b hb
    apply WP.spec_bind (reach_spec a b sells)
    rintro (_ | m) hm
    · simp
    have hm := hm m rfl
    simp only
    have least : (if left < m then ok left else ok m : Result U64) ⦃ g =>
        g.val = min left.val m.val ⦄ := by
      split
      · rename_i l
        have : left.val < m.val := l
        simp only [WP.spec_ok]; omega
      · rename_i l
        have : ¬ left.val < m.val := l
        simp only [WP.spec_ok]; omega
    apply WP.spec_bind least
    intro g hg
    apply WP.spec_bind (alloc.vec.Vec.push_spec gs g (by omega))
    intro gs1 h1
    apply WP.spec_bind (U64.sub_spec (x := left) (y := g) (by omega))
    rintro rest ⟨hr, -⟩
    apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    intro i1 hi1
    simp only [WP.spec_ok]
    exact ⟨by simpa using hi1, place, g, by rw [hp]; exact List.getElem?_eq_getElem hi, h1, a, b,
      by rw [ha]; exact List.getElem?_eq_getElem in1,
      by rw [hb]; exact List.getElem?_eq_getElem in2, by rw [hg, hm], by omega⟩
  · rename_i ge
    simp only [WP.spec_ok]
    exact ⟨by simpa using ge, by simp⟩

end Merrillfront.OneBasket
