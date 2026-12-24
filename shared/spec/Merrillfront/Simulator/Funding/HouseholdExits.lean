module

public import Merrillfront.Simulator.Funding.HouseholdAnswer

/-!
# A part of a share is sold only when its security is exited

`sells_means` says this of one walk. A basket joins several: the band's, the excess, one other
security's, the company limit's and the cash to keep's. `sold_whole` proves it of the whole of
a right basket, with that no more is sold of a lot than is left. So the order review does not
check either again. A lot that is not offered, or is held back, is not `entire`: its security
is then sold in whole shares alone.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice
open books.decide (Request)

namespace Merrillfront.OneBasket

variable {n : ℕ} {o p : Fin n → Offer} {c : books.companies.Companies} {unit : ℕ}

/-- No more is sold of a lot than is left; and when a part of a share is sold of one, every lot
of its security may go entire, and all that is left of each is sold. -/
structure Exits (o : Fin n → Offer) (unit : ℕ) (s : Fin n → ℕ) : Prop where
  within : ∀ a, s a ≤ (o a).left.val
  whole : ∀ a, ¬ unit ∣ s a → ∀ b, Same o b a → (o b).entire = true ∧ s b = (o b).left.val

private theorem exits_none : Exits o unit fun _ => 0 :=
  ⟨fun _ => Nat.zero_le _, fun _ h => absurd (dvd_zero _) h⟩

private theorem exits_sells {enough : (Fin n → ℕ) → Prop} {s : Fin n → ℕ} (pos : 0 < unit)
    (up : ∀ a b : Fin n, a < b → Before (o a).rank (o b).rank) (h : Sells o unit enough s) :
    Exits o unit s :=
  ⟨(sells_means pos up h).1, (sells_means pos up h).2.2.1⟩

private theorem exits_units {t : Fin n → ℕ} (pos : 0 < unit)
    (count : ∀ a, t a ≤ (o a).left.val / unit) : Exits o unit (unitsOf o unit t) := by
  constructor
  · intro a
    unfold unitsOf
    split
    · exact le_rfl
    · exact (Nat.le_div_iff_mul_le pos).mp (count a)
  · intro a part b same
    have g : Gone o unit t a := by
      by_contra no
      exact part (by rw [unitsOf, ite_eq_right no]; exact Dvd.intro_left _ rfl)
    have g' : Gone o unit t b := by
      obtain ⟨all, d, sd, some_⟩ := g
      exact ⟨fun e se => all e (se.trans same), d, sd.trans same.symm, some_⟩
    exact ⟨(g.1 b same).1, by rw [unitsOf, ite_eq_left g']⟩

/-- `p` are the lots `o` with nothing left of some securities. -/
private structure Part (o p : Fin n → Offer) : Prop where
  same : ∀ a, (p a).security = (o a).security ∧ (p a).entire = (o a).entire
  left : ∀ a, (∀ b, Same o b a → (p b).left = (o b).left) ∨
    ∀ b, Same o b a → (p b).left.val = 0

private theorem part_self : Part o o := ⟨fun _ => ⟨rfl, rfl⟩, fun _ => Or.inl fun _ _ => rfl⟩

private theorem part_only {meant : ℕ → Prop} [DecidablePred meant] : Part o (onlyOf o meant) := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun a => ?_⟩
  by_cases m : meant (o a).security.val
  · exact Or.inl fun b s => ite_eq_left (show meant (o b).security.val from
      (show (o b).security = (o a).security from s) ▸ m)
  · exact Or.inr fun b s => congrArg UScalar.val (ite_eq_right (show ¬ meant (o b).security.val from
      (show (o b).security = (o a).security from s) ▸ m))

/-- Sold `s` of the lots `o`, and then `t` of what is left of `p`: `t` sells nothing where
nothing of `p` is, and the two together are as each is. -/
private theorem exits_add {s t : Fin n → ℕ} (w : Part o p) (h : Exits o unit s)
    (k : Exits (leftOf p s) unit t) :
    Exits o unit (fun a => s a + t a) ∧ ∀ a, (p a).left.val = 0 → s a + t a = s a := by
  have most : ∀ a, t a ≤ (p a).left.val - s a := fun a => left_of p s a ▸ k.within a
  have here : ∀ a, (p a).left.val ≤ (o a).left.val := fun a => by
    rcases w.left a with e | e
    · exact (congrArg _ (e a rfl)).le
    · exact (e a rfl).le.trans (Nat.zero_le _)
  refine ⟨⟨fun a => ?_, fun a part b same => ?_⟩, fun a z => ?_⟩
  · have := most a; have := here a; have := h.within a
    omega
  · by_cases d : unit ∣ s a
    · have d' : ¬ unit ∣ t a := fun d' => part (dvd_add d d')
      obtain ⟨e, all⟩ := k.whole a d' b ((w.same b).1.trans (same.trans (w.same a).1.symm))
      have eq : (p b).left.val = (o b).left.val := by
        rcases w.left a with l | l
        · exact congrArg _ (l b same)
        · exact absurd (by have := most a; rw [l a rfl] at this; simp_all) d'
      rw [left_of, eq] at all
      have := h.within b
      exact ⟨(w.same b).2 ▸ e, by omega⟩
    · obtain ⟨e, all⟩ := h.whole a d b same
      have := most b; have := here b
      exact ⟨e, by omega⟩
  · have := most a; omega

/-- What the steps of a review keep, of the lots `p` that they sell from: `s` is as it should be,
and is `start` where nothing of `p` is. -/
private def Keeps' (o p : Fin n → Offer) (unit : ℕ) (start s : Fin n → ℕ) : Prop :=
  Exits o unit s ∧ ∀ a, (p a).left.val = 0 → s a = start a

private theorem keeps_add {start s t : Fin n → ℕ} (w : Part o p) (h : Keeps' o p unit start s)
    (k : Exits (leftOf p s) unit t) : Keeps' o p unit start fun a => s a + t a :=
  have both := exits_add w h.1 k
  ⟨both.1, fun a z => (both.2 a z).trans (h.2 a z)⟩

private theorem keeps_one {start s : Fin n → ℕ} (w : Part o p) (pos : 0 < unit)
    (h : Keeps' o p unit start s) (a : Fin n) (worth : ℕ) :
    Keeps' o p unit start (sellOne p unit s a worth) := by
  refine keeps_add w h (exits_units pos fun b => ?_)
  split
  · rename_i e
    rw [e, left_of]; exact Nat.min_le_right _ _
  · exact Nat.zero_le _

private theorem keeps_until {α : Type} {step : α → α → Prop} {P : α → Prop}
    (keep : ∀ a b, P a → step a b → P b) {a b : α} (h : Until step a b) (start : P a) : P b := by
  induction h with
  | stop _ => exact start
  | next s _ ih => exact ih (keep _ _ start s)

private theorem keeps_excess {t : books.companies.Terms} {need : ℕ} {price : Option ℕ}
    {start : Fin n → ℕ} (w : Part o p) (pos : 0 < unit) (s s' : Fin n → ℕ)
    (h : Keeps' o p unit start s) (step : ExcessStep p c unit t need price s s') :
    Keeps' o p unit start s' := by
  obtain ⟨-, a, -, -, rfl⟩ := step
  exact keeps_one w pos h a _

private theorem keeps_band {t : books.companies.Terms} {need : ℕ} {start sold : Fin n → ℕ}
    (w : Part o p) (pos : 0 < unit) (up : ∀ a b : Fin n, a < b → Before (p a).rank (p b).rank)
    (h : BandSells p c unit t need start sold) (s : Exits o unit start) :
    Keeps' o p unit start sold := by
  obtain ⟨first, steps, rest⟩ := h
  have k := keeps_until (keeps_excess w pos) steps ⟨s, fun _ _ => rfl⟩
  rcases rest with ⟨-, rfl⟩ | ⟨-, more, sells, rfl⟩
  · exact k
  · exact keeps_add w k (exits_sells pos up sells)

/-- Nothing is sold of a security that is sold for nothing, when every lot has a price. -/
private theorem none_sold {s : Fin n → ℕ} (priced : ∀ a, 0 < (o a).price.val) {a b : Fin n}
    (z : worthOf o s (o a).security.val = 0) (same : Same o b a) : s b = 0 := by
  unfold worthOf ofSecurity at z
  have := Finset.sum_eq_zero_iff.mp z b (Finset.mem_univ _)
  rw [ite_eq_left (show (o b).security.val = _ from congrArg _ same)] at this
  exact (Nat.mul_eq_zero.mp this).resolve_left (priced b).ne'

private theorem exits_trims {t : books.companies.Terms} {need : ℕ}
    {band chosen excess enough sold : Fin n → ℕ} {beyond : ℕ → Bool} (pos : 0 < unit)
    (up : ∀ a b : Fin n, a < b → Before (o a).rank (o b).rank)
    (priced : ∀ a, 0 < (o a).price.val)
    (h : Trims o c unit t need band chosen excess enough sold beyond) : Exits o unit sold := by
  obtain ⟨h1, h2, h3, ⟨more, h4, h5⟩, h6⟩ := h
  have b1 := (keeps_band part_self pos up h1 exits_none).1
  have b2 : Exits o unit chosen := by
    split at h2
    · exact (keeps_until (keeps_excess part_self pos) h2 ⟨b1, fun _ _ => rfl⟩).1
    · exact h2 ▸ b1
  have b3 : Exits o unit excess := by
    subst h3
    refine ⟨fun a => ?_, fun a part b same => ?_⟩
    · unfold withoutSmall
      split
      · exact Nat.zero_le _
      · exact b2.within a
    · unfold withoutSmall at part ⊢
      rw [show (o b).security = (o a).security from same]
      split at part
      · exact absurd (dvd_zero _) part
      · rename_i no
        rw [ite_eq_right no]
        exact b2.whole a part b same
  have b4 := keeps_band part_only pos up h4 b3
  have b5 : Exits o unit enough := by
    rcases h5 with ⟨-, rfl⟩ | ⟨a, x, most, sells, rfl⟩
    · exact b4.1
    · have z : worthOf o excess (o a).security.val = 0 := by
        by_contra some_
        exact absurd most.some_ (by simp [brings, Nat.pos_of_ne_zero some_])
      -- Of the security that is sold now, nothing was before.
      have before : ∀ b, Same o b a → more b = 0 := fun b same => by
        have no : ¬ 0 < worthOf o excess (o b).security.val := by
          rw [show (o b).security = (o a).security from same, z]; exact lt_irrefl 0
        rw [b4.2 b (congrArg UScalar.val (ite_eq_right no))]
        exact none_sold priced z same
      have k := exits_sells pos (o := onlyOf o _) up sells
      refine (exits_add (p := onlyOf o (· = (o a).security.val)) part_only b4.1 ?_).1
      have eq : leftOf (onlyOf o (· = (o a).security.val)) more =
          onlyOf o (· = (o a).security.val) := by
        funext b
        have : (leftOf (onlyOf o (· = (o a).security.val)) more b).left =
            (onlyOf o (· = (o a).security.val) b).left := by
          apply UScalar.eq_of_val_eq
          rw [left_of]
          by_cases same : (o b).security.val = (o a).security.val
          · rw [before b (UScalar.eq_of_val_eq same), Nat.sub_zero]
          · simp [onlyOf, same]
        exact congrArg (fun l => { onlyOf o (· = (o a).security.val) b with left := l }) this
      rw [eq]
      exact k
  split at h6
  · exact h6.1 ▸ b5
  · refine keeps_until (P := fun x => Exits o unit x.1) ?_ h6 b5
    rintro x y hx ⟨k, -, ⟨-, -, a, -, e⟩ | ⟨-, e, -⟩⟩
    · exact e ▸ (keeps_one part_self pos ⟨hx, fun _ _ => rfl⟩ a _).1
    · exact e ▸ hx

/-- **What a right basket sells of a lot is whole shares or a full exit**, and no more than is
left. `priced`: `choice::rank` ranks no lot that is worth nothing, so the request lists none. -/
theorem sold_whole {q : Request} (fit : Fit q) (priced : ∀ a, 0 < (stock q a).price.val)
    {x : Basket q} (h : Right q x) :
    Exits (bond q) q.unit.val x.soldBonds ∧ Exits (stock q) q.unit.val x.soldStocks := by
  obtain ⟨s, o, v, c, after, b, -, -, h3, h4, -, -, rfl⟩ := h
  have v1 : Exits (bond q) q.unit.val v.bonds := exits_sells fit.unit fit.bonds h3.bonds
  have v2 : Exits (stock q) q.unit.val v.stocks := by
    have k := h3.stocks
    split at k
    · obtain ⟨_, -, -, -, -, -, -, -, k⟩ := k
      exact exits_trims fit.unit fit.stocks priced k
    · rw [k.2.2.2.2.1]; exact exits_none
  obtain ⟨⟨_, -, -, c1⟩, ⟨_, -, c2⟩⟩ := h4
  constructor
  · refine (exits_add part_self v1 ?_).1
    split at c1
    · exact exits_sells fit.unit fit.bonds c1
    · rw [c1]; exact exits_none
  · refine (exits_add part_self v2 ?_).1
    split at c2
    · exact exits_sells fit.unit fit.stocks c2
    · rw [c2]; exact exits_none

end Merrillfront.OneBasket
