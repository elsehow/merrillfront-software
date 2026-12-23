module

public import Merrillfront.Core.Books.Spec

/-!
# Operations that leave every block's date

A block's date is what its sale's term reads (`Books.heldLong`). Every operation but an
acquisition, a split and a holding from a start (`Op.hold`) leaves each slot's block dated as it was,
and opens no slot: a slot that holds a block after such an operation held one before, of the same
date (`Books.run_datesKept`).
-/

@[expose] public section

namespace Merrillfront.Books

variable {Jurisdiction Person Account Security Wrapper : Type}

/-- The operation leaves every block's date as it was and opens no slot. -/
def Op.KeepsDates : Op Jurisdiction Person Account Security → Prop
  | .acquire .. => False
  | .split .. => False
  | .hold .. => False
  | _ => True

/-- Every block of the lots `l'` is in the same slot of `l`, of the same date. -/
def DatesKept (l l' : Account → List (Option (Block Person Security))) : Prop :=
  ∀ (a : Account) (n : ℕ) (y' : Block Person Security), (l' a)[n]? = some (some y') →
    ∃ y : Block Person Security, (l a)[n]? = some (some y) ∧ y.acquired = y'.acquired

theorem DatesKept.refl (l : Account → List (Option (Block Person Security))) : DatesKept l l :=
  fun _ _ y' h => ⟨y', h, rfl⟩

theorem DatesKept.trans {l l' l'' : Account → List (Option (Block Person Security))}
    (h1 : DatesKept l l') (h2 : DatesKept l' l'') : DatesKept l l'' := fun a n y'' h => by
  obtain ⟨y', h', e'⟩ := h2 a n y'' h
  obtain ⟨y, hy, e⟩ := h1 a n y' h'
  exact ⟨y, hy, e.trans e'⟩

variable [DecidableEq Account]

/-- A slot set to what is left of its block keeps its date. -/
theorem datesKept_less (l : Account → List (Option (Block Person Security))) (account : Account) (slot : ℕ)
    (held : Block Person Security) (found : (l account)[slot]? = some (some held)) (shares : ℕ) :
    DatesKept l (Function.update l account ((l account).set slot (held.less shares))) := by
  unfold DatesKept
  intro a n y' h
  by_cases ha : a = account
  · subst ha
    rw [Function.update_self, List.getElem?_set] at h
    split_ifs at h with hn
    · subst hn
      refine ⟨held, found, ?_⟩
      simp only [Option.some.injEq, Block.less, Option.map_eq_some_iff] at h
      obtain ⟨_, -, rfl⟩ := h
      rfl
    · exact ⟨y', h, rfl⟩
  · rw [Function.update_of_ne ha] at h
    exact ⟨y', h, rfl⟩

variable [DecidableEq Person] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]

/-- **An operation that keeps dates keeps them.** -/
theorem step_datesKept (b after : Books Jurisdiction Person Account Security Wrapper)
    (op : Op Jurisdiction Person Account Security) (keeps : op.KeepsDates)
    (changes : Jurisdiction → Person → Change) (accepted : b.step op = some (after, changes)) :
    DatesKept b.holdings.lots after.holdings.lots := by
  cases op with
  | acquire => exact keeps.elim
  | split => exact keeps.elim
  | hold => exact keeps.elim
  | deposit account amount =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    rw [← accepted.1]; exact DatesKept.refl _
  | withdraw account amount =>
    simp only [step, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', drawn, rfl, -⟩ := accepted
    obtain ⟨drawn, -, -⟩ := withdraw_accepted _ _ _ _ drawn
    rw [Holdings.lots_withdraw _ _ _ _ drawn]; exact DatesKept.refl _
  | transfer source target amount =>
    simp only [step, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', moved, rfl, -⟩ := accepted
    obtain ⟨mid, drawn, -, -, rfl⟩ := transfer_accepted _ _ _ _ _ moved
    show DatesKept b.holdings.lots mid.holdings.lots
    rw [Holdings.lots_withdraw _ _ _ _ drawn]; exact DatesKept.refl _
  | sell account slot shares paid proceeds =>
    simp only [step, sell] at accepted
    split at accepted
    · cases accepted
    · rename_i after' taken sold
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, -⟩ := accepted
      obtain ⟨taking, took, rfl⟩ := Holdings.sell_accepted _ _ _ _ _ _ _ sold
      obtain ⟨held, _, found, _, _, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
      exact datesKept_less _ account slot held found shares
  | pass account slot died successors valued =>
    simp only [step, pass, Option.some.injEq] at accepted
    split at accepted <;> simp only [Prod.mk.injEq] at accepted <;> obtain ⟨rfl, -⟩ := accepted
    · rename_i held found
      simp only [Holdings.passBlock, found]
      unfold DatesKept
      intro a n y' h
      by_cases ha : a = account
      · subst ha
        rw [Function.update_self, List.getElem?_set] at h
        split_ifs at h with hn
        · subst hn
          refine ⟨held, found, ?_⟩
          simp only [Option.some.injEq] at h
          rw [← h]; rfl
        · exact ⟨y', h, rfl⟩
      · rw [Function.update_of_ne ha] at h
        exact ⟨y', h, rfl⟩
    · exact DatesKept.refl _
  | defer j seller acquirer key amount =>
    simp only [step, defer] at accepted
    split at accepted
    · cases accepted
    · simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, -⟩ := accepted
      exact DatesKept.refl _
  | deny j member amount =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    rw [← accepted.1]; exact DatesKept.refl _
  | stepUp j member key shares value | deemSale j member key shares value =>
    simp only [step, rebase, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨after', cost, rebased, rfl, -⟩ := accepted
    split at rebased
    · cases rebased
    · simp only [Option.some.injEq, Prod.mk.injEq] at rebased
      obtain ⟨rfl, -⟩ := rebased
      exact DatesKept.refl _
  | retitle holding =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, -⟩ := accepted
    exact DatesKept.refl _

/-- **A history of operations that keep dates keeps them.** -/
theorem run_datesKept (b after : Books Jurisdiction Person Account Security Wrapper)
    (history : List (Op Jurisdiction Person Account Security)) (keeps : ∀ op ∈ history, op.KeepsDates)
    (changes : Jurisdiction → Person → Change) (accepted : b.run history = some (after, changes)) :
    DatesKept b.holdings.lots after.holdings.lots := by
  induction history generalizing b changes with
  | nil =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, -⟩ := accepted
    exact DatesKept.refl _
  | cons op rest ih =>
    simp only [run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨next, first, stepped, after', later, ran, rfl, -⟩ := accepted
    exact (step_datesKept b next op (keeps op (by simp)) first stepped).trans
      (ih next (fun o h => keeps o (by simp [h])) later ran)

omit [DecidableEq Person] [DecidableEq Security] [DecidableEq Jurisdiction] [Fintype Account] in
/-- **Holding a block from `start`, at each slot**: the block in the slot held from `start` takes it as
its date, if that is before the date it has; every other block is as it was. -/
theorem holdFrom_at (h : Holdings Person Account Security Wrapper) (account : Account) (slot : ℕ) (start : Date)
    (acc : Account) (s : ℕ) : ((h.holdFrom account slot start).lots acc)[s]? =
      ((h.lots acc)[s]?).map (Option.map fun blk =>
        if acc = account ∧ s = slot ∧ start.days < blk.acquired.days then { blk with acquired := start }
        else blk) := by
  unfold Holdings.holdFrom
  split
  · rename_i held found
    split
    · rename_i lt
      by_cases at_ : acc = account ∧ s = slot
      · obtain ⟨rfl, rfl⟩ := at_
        rw [found]
        simp only [Function.update_self, Option.map_some, lt, and_self, ↓reduceIte]
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1]
      · have same : ((Function.update h.lots account ((h.lots account).set slot
            (some { held with acquired := start }))) acc)[s]? = (h.lots acc)[s]? := by
          by_cases e : acc = account
          · subst e
            have : s ≠ slot := fun e' => at_ ⟨rfl, e'⟩
            simp only [Function.update_self]
            exact List.getElem?_set_ne (Ne.symm this)
          · simp [Function.update_of_ne e]
        rw [same]
        rcases (h.lots acc)[s]? with _ | _ | blk <;> simp only [Option.map_none, Option.map_some]
        rw [ite_eq_right (fun c => absurd ⟨c.1, c.2.1⟩ at_)]
    · rename_i nlt
      rcases e : (h.lots acc)[s]? with _ | _ | blk <;> simp only [Option.map_none, Option.map_some]
      refine congrArg (some ∘ some) (ite_eq_right fun c => ?_).symm
      obtain ⟨e1, e2, lt⟩ := c
      subst e1 e2
      rw [found] at e
      cases e
      exact absurd lt nlt
  · rename_i none
    rcases e : (h.lots acc)[s]? with _ | _ | blk <;> simp only [Option.map_none, Option.map_some]
    refine congrArg (some ∘ some) (ite_eq_right fun c => ?_).symm
    obtain ⟨e1, e2, -⟩ := c
    subst e1 e2
    exact absurd e (none blk)

open Classical in
/-- **Holding blocks from dates**: a history of holdings is never refused, reports nothing, and leaves
each slot that the history holds only from `start` (if at all) held from `start` if the history holds
it and that is before its date, and as it was otherwise; nothing else changes. -/
theorem run_holdsAt (ops : List (Op Jurisdiction Person Account Security))
    (each : ∀ op ∈ ops, ∃ account slot start, op = .hold account slot start) :
    ∀ b : Books Jurisdiction Person Account Security Wrapper,
      ∃ after, b.run ops = some (after, 0) ∧ after.pools = b.pools ∧ after.records = b.records ∧
        after.holdings.cash = b.holdings.cash ∧ after.holdings.wrapper = b.holdings.wrapper ∧
        after.holdings.holding = b.holdings.holding ∧
        ∀ (acc : Account) (s : ℕ) (start : Date), (∀ st, Op.hold acc s st ∈ ops → st = start) →
          (after.holdings.lots acc)[s]? = ((b.holdings.lots acc)[s]?).map
            (Option.map fun blk => if Op.hold acc s start ∈ ops ∧ start.days < blk.acquired.days then
              { blk with acquired := start } else blk) := by
  induction ops with
  | nil =>
    intro b
    refine ⟨b, rfl, rfl, rfl, rfl, rfl, rfl, fun acc s _ _ => ?_⟩
    rcases (b.holdings.lots acc)[s]? with _ | _ | _ <;> simp
  | cons op rest ih =>
    intro b
    obtain ⟨account, slot, st0, rfl⟩ := each _ List.mem_cons_self
    obtain ⟨after, ran, hp, hr, hc, hw, hh, hl⟩ :=
      ih (fun op mem => each op (List.mem_cons_of_mem _ mem)) (b.holdFrom account slot st0)
    obtain ⟨fc, fw, fh⟩ := b.holdings.holdFrom_frame account slot st0
    refine ⟨after, by simp [run, step, ran, Change.zero_add'], hp, hr, hc.trans fc, hw.trans fw, hh.trans fh,
      fun acc s start only => ?_⟩
    rw [hl acc s start (fun st mem => only st (List.mem_cons_of_mem _ mem))]
    change (((b.holdings.holdFrom account slot st0).lots acc)[s]?).map _ = _
    rw [holdFrom_at]
    rcases (b.holdings.lots acc)[s]? with _ | _ | blk
    · rfl
    · rfl
    · simp only [Option.map_some, Option.some.injEq, List.mem_cons, Op.hold.injEq]
      by_cases at_ : acc = account ∧ s = slot
      · obtain ⟨rfl, rfl⟩ := at_
        have e := only st0 List.mem_cons_self
        subst e
        by_cases lt : st0.days < blk.acquired.days <;> simp [lt]
      · have : ¬ (acc = account ∧ s = slot ∧ start = st0) := fun c => at_ ⟨c.1, c.2.1⟩
        simp only [this, false_or]
        rw [ite_eq_right (fun c : acc = account ∧ s = slot ∧ _ => absurd ⟨c.1, c.2.1⟩ at_)]

end Merrillfront.Books
