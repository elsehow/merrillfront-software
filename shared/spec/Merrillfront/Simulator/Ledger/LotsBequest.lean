module

public import Merrillfront.Simulator.Ledger.LotsReading
public import Merrillfront.Simulator.Ledger.Month

/-!
# The death's passing of the real lots, at the household level

The ledger holds the two sleeves' lots (`books::lots::Held`); a death passes each by the sleeve's
`lots::pass`. `BequestJournal` is proved of it from `pass_spec`, under the layout of the household's books (`Reading`): every operation of the scripts the shards run is the
same operation on the household with its keys renamed (`Reading.Agree.compose`).
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month

/-- One sleeve of the real lots, as the proofs read it: its index and its shards. -/
structure Sleeve where
  index : books.lots.Index
  shards : Slice books.Books

/-- The taxable lots as the ledger holds them (`books::lots::Held`), over the books' own records. -/
abbrev Inheriting := books.lots.Held books.Books

/-- The sleeve `s` of the lots, stock (0) or bond (1). -/
def Inheriting.sleeves (lots : Inheriting) (s : Fin 2) : Sleeve :=
  ⟨(lots.pair.val[s.val]'(by simp; omega)).index, (lots.pair.val[s.val]'(by simp; omega)).shards.slice⟩

/-- The lots after sleeve `s` has its index and shards replaced, and the days its pools last lost on. -/
def Inheriting.withSleeve (lots : Inheriting) (s : Fin 2) (index : books.lots.Index) (shards : Slice books.Books)
    (losses : alloc.vec.Vec (Option U64) := (lots.pair.val[s.val]'(by simp; omega)).losses) : Inheriting :=
  { lots with pair := .from (lots.pair.val.set s.val ⟨index, ⟨shards⟩, losses⟩) (by simp) }

@[simp] theorem Inheriting.sleeves_withSleeve (lots : Inheriting) (s : Fin 2) (index shards losses) :
    (lots.withSleeve s index shards losses).sleeves s = ⟨index, shards⟩ := by
  simp [Inheriting.sleeves, Inheriting.withSleeve]

@[simp] theorem Inheriting.sleeves_withSleeve_ne (lots : Inheriting) {s t : Fin 2} (ne : t ≠ s) (index shards losses) :
    (lots.withSleeve s index shards losses).sleeves t = lots.sleeves t := by
  have : s.val ≠ t.val := fun e => ne (Fin.ext e.symm)
  simp [Inheriting.sleeves, Inheriting.withSleeve, this]

theorem Inheriting.withSleeve_self (lots : Inheriting) (s : Fin 2) :
    lots.withSleeve s (lots.sleeves s).index (lots.sleeves s).shards = lots := by
  have same : lots.pair.val.set s.val (lots.pair.val[s.val]'(by simp; omega)) = lots.pair.val :=
    List.set_getElem_self _
  have : (Std.Array.from (lots.pair.val.set s.val (lots.pair.val[s.val]'(by simp; omega))) (by simp) :
      Std.Array _ 2#usize) = lots.pair := by
    apply (Std.Array.eq_iff _ _).mpr
    rw [Std.Array.from_val, same]
  exact congrArg (fun p => ({ lots with pair := p } : Inheriting)) this

@[simp] theorem Inheriting.withSleeve_fx (lots : Inheriting) (s index shards losses) :
    (lots.withSleeve s index shards losses).fx = lots.fx := rfl

@[simp] theorem Inheriting.withSleeve_steps (lots : Inheriting) (s index shards losses) :
    (lots.withSleeve s index shards losses).steps = lots.steps := rfl

/-- **The ledger's lots `held` are `lots`** but for what an order sets before it reads them (`ledger::carry_out`):
the day, and the year's gains and rows. -/
def Same (held lots : Inheriting) : Prop :=
  ∃ day gains rows, held = { lots with day, gains, rows }

theorem Same.fx {held lots : Inheriting} (same : Same held lots) : held.fx = lots.fx := by
  obtain ⟨_, _, _, rfl⟩ := same; rfl

theorem Same.sleeves {held lots : Inheriting} (same : Same held lots) : lots.sleeves = held.sleeves := by
  obtain ⟨day, gains, rows, rfl⟩ := same
  rfl

/-- The gains and rows lent the lots are no part of a sleeve. -/
theorem Inheriting.sleeves_lent (lots : Inheriting) (gains rows) (s : Fin 2) :
    Inheriting.sleeves { lots with gains := gains, rows := rows } s = lots.sleeves s := rfl

/-- A sleeve's passing (`Bequest for Held`). -/
abbrev inheritingPass (lots : Inheriting) (sleeve died : Usize) (deemed : Bool) (quote : U64) :
    Result (I64 × Inheriting) :=
  books.lots.Held.Insts.BooksLedgerBequest.pass inheritBook poolBook lots sleeve died deemed quote

/-- The bequest of the real lots. -/
abbrev inheritingBI : books.ledger.Bequest Inheriting := books.lots.Held.Insts.BooksLedgerBequest inheritBook poolBook

theorem pair_index (lots : Inheriting) (sleeve : Usize) (hs : sleeve.val < 2) :
    Std.Array.index_mut_usize lots.pair sleeve =
      .ok (lots.pair.val[sleeve.val]'(by simpa using hs), Std.Array.set lots.pair sleeve) := by
  simp [Std.Array.index_mut_usize, Std.Array.index_usize, hs]

/-- An element of a vector, to be written. -/
theorem vec_mut {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i = .ok (v.val[i.val], v.set i) := by
  obtain ⟨⟨x, back⟩, e, hx, hb⟩ := spec_ok_val (alloc.vec.Vec.index_mut_usize_spec v i h)
  rw [e, hx, hb]

/-- A sleeve's passing is `lots::pass` of its index and shards. -/
theorem inheritingPass_eq (lots : Inheriting) (sleeve died : Usize) (hs : sleeve.val < 2) (deemed : Bool)
    (quote : U64) : inheritingPass lots sleeve died deemed quote = (do
      let (gain, index', shards') ← books.lots.pass inheritBook poolBook (lots.sleeves ⟨sleeve.val, hs⟩).index
        (lots.sleeves ⟨sleeve.val, hs⟩).shards died lots.steps deemed quote lots.fx
      Result.ok (gain, lots.withSleeve ⟨sleeve.val, hs⟩ index' shards')) := by
  simp only [inheritingPass, books.lots.Held.Insts.BooksLedgerBequest.pass, pair_index lots sleeve hs, bind_ok,
    lift, alloc.vec.Vec.deref_mut]
  rfl

variable {W Z : Type}

/-- Both sleeves' lots stand for books. -/
def Inheriting.Stand (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) : Prop :=
  ∀ s, LotsInv (lots.sleeves s).index (lots.sleeves s).shards (bs s)

/-- **Each lot is dated as the household's block it stands for**: every ticket of a sleeve carries, as its
day, the date of the block in the household's slot that `slotOf` puts its lot in. The sale's term reads
the ticket's day (`lots::Terms`); the specification's reads the block's date (`Books.heldLong`). At a
death the books hold a lot from the inherited start when its ticket's holding period restarts. -/
def Dated {J P Sec : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ} (R : Reading J P Sec N) (lots : Inheriting)
    (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (b : Books J P (Fin N) Sec W) : Prop :=
  ∀ s, ∀ t ∈ (lots.sleeves s).index.lots.val, ∀ y : Block P Sec,
    (b.holdings.lots R.taxable)[slotOf s (t.pool.val / 8) (Acct.of t.holding) t.slot.val]? = some (some y) →
      y.acquired.days = t.metadata.day.val

/-- What each country counts a sale's cents as in the lots' rows: one for one in the US, and in Canada
converted at the lots' rate `fx`, cents too many to convert counted as the most cents
(`books::year::gain_of` of what `convert` returned or `u64::MAX`). -/
def rowsEx {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} (R : Reading J P Sec N)
    (fx : ℕ) : J → ℕ → ℕ :=
  R.proceeds fun i : Fin 2 => fun x => if i = 0 then x else (Merrillfront.Simulator.Ledger.convertV x fx).getD
    Merrillfront.Simulator.Ledger.top

/-- **The rows of term `t`** (0 short, 1 long) **of the parts of sales `l`**, as the ledger records
them: each part's US and Canadian gains, each held to the range, and a part with neither left out. -/
def soldRows {J A S : Type} (us ca : J) (t : ℕ) (l : List (Books.Sold J A S)) : List (List ℤ) :=
  l.filterMap fun x =>
    if (if x.long then 1 else 0) = t ∧ ¬(Merrillfront.Simulator.Ledger.clampV (x.gain us) = 0 ∧
        Merrillfront.Simulator.Ledger.clampV (x.gain ca) = 0) then
      some [Merrillfront.Simulator.Ledger.clampV (x.gain us), Merrillfront.Simulator.Ledger.clampV (x.gain ca)]
    else none

theorem soldRows_append {J A S : Type} (us ca : J) (t : ℕ) (l1 l2 : List (Books.Sold J A S)) :
    soldRows us ca t (l1 ++ l2) = soldRows us ca t l1 ++ soldRows us ca t l2 :=
  List.filterMap_append

theorem soldRows_length {J A S : Type} (us ca : J) (t : ℕ) (l : List (Books.Sold J A S)) :
    (soldRows us ca t l).length ≤ l.length :=
  List.length_filterMap_le _ _

/-- **The rows of the real lots `lots'` are those of `lots` and the rows of `parts`**, in some order,
owner by owner and term by term, each owner the household's person for them: at the same exchange rate,
when it is not zero and the rows fit a vector. -/
def RowsGrow {J P Sec : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ} (R : Reading J P Sec N)
    (lots lots' : Inheriting) (parts : P → List (Books.Sold J (Fin N) Sec)) : Prop :=
  lots'.fx = lots.fx ∧ (lots.fx.val ≠ 0 →
    (∀ k t, k < 2 → t < 2 → (Year.rowsOf lots.rows k t).length + (parts (R.who k)).length ≤ Usize.max) →
    ∀ k t, k < 2 → t < 2 →
      (Year.rowsOf lots'.rows k t).Perm (Year.rowsOf lots.rows k t ++ soldRows R.us R.canada t (parts (R.who k))))

theorem RowsGrow.trans {J P Sec : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ} {R : Reading J P Sec N}
    {a b c : Inheriting} {p q : P → List (Books.Sold J (Fin N) Sec)} (h1 : RowsGrow R a b p)
    (h2 : RowsGrow R b c q) : RowsGrow R a c fun m => p m ++ q m := by
  refine ⟨h2.1.trans h1.1, fun fx0 fit k t hk ht => ?_⟩
  have fit1 : ∀ k t, k < 2 → t < 2 → (Year.rowsOf a.rows k t).length + (p (R.who k)).length ≤ Usize.max :=
    fun k t hk ht => by
      have := fit k t hk ht
      simp only [List.length_append] at this
      omega
  have pb := h1.2 fx0 fit1
  have fit2 : ∀ k t, k < 2 → t < 2 → (Year.rowsOf b.rows k t).length + (q (R.who k)).length ≤ Usize.max :=
    fun k t hk ht => by
      have l := (pb k t hk ht).length_eq
      have f := fit k t hk ht
      have := soldRows_length R.us R.canada t (p (R.who k))
      simp only [List.length_append] at l f
      omega
  have pc := h2.2 (by rw [h1.1]; exact fx0) fit2 k t hk ht
  rw [soldRows_append, ← List.append_assoc]
  exact pc.trans ((pb k t hk ht).append_right _)

/-- The sum of column `c` of rows (0 the US gains, 1 the Canadian). -/
def colSum (c : ℕ) (l : List (List ℤ)) : ℤ := (l.map fun r => r.getD c 0).sum

/-- The sum of the sizes of column `c` of rows. -/
def colAbs (c : ℕ) (l : List (List ℤ)) : ℤ := (l.map fun r => |r.getD c 0|).sum

theorem colSum_append (c : ℕ) (l l' : List (List ℤ)) : colSum c (l ++ l') = colSum c l + colSum c l' := by
  simp [colSum]

theorem colAbs_append (c : ℕ) (l l' : List (List ℤ)) : colAbs c (l ++ l') = colAbs c l + colAbs c l' := by
  simp [colAbs]

theorem colAbs_nonneg (c : ℕ) (l : List (List ℤ)) : 0 ≤ colAbs c l :=
  List.sum_nonneg fun _ m => by obtain ⟨r, -, rfl⟩ := List.mem_map.mp m; exact abs_nonneg _

theorem abs_colSum_le (c : ℕ) : ∀ l : List (List ℤ), |colSum c l| ≤ colAbs c l
  | [] => by simp [colSum, colAbs]
  | r :: l => by
    have := abs_colSum_le c l
    simp only [colSum, colAbs, List.map_cons, List.sum_cons] at this ⊢
    exact (abs_add_le _ _).trans (by omega)

theorem colSum_perm (c : ℕ) {l l' : List (List ℤ)} (p : l.Perm l') : colSum c l = colSum c l' :=
  (p.map _).sum_eq

theorem colAbs_perm (c : ℕ) {l l' : List (List ℤ)} (p : l.Perm l') : colAbs c l = colAbs c l' :=
  (p.map _).sum_eq

/-- **The gain tallies `g'` are `g` with the gains of the rows of `parts`**, owner by owner, each
owner the household's person for them: the US tally of each term takes the US gains of that term's
rows and the Canadian tally the Canadian gains of both terms', when none of those sums leaves the
range a tally holds. -/
def CellsGrow {J P Sec : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ} (R : Reading J P Sec N)
    (g g' : Array (Array I64 3#usize) 2#usize) (parts : P → List (Books.Sold J (Fin N) Sec)) : Prop :=
  (∀ k, k < 2 → (∀ t, t < 2 → |Year.cell g k t| + colAbs 0 (soldRows R.us R.canada t (parts (R.who k))) ≤
      Merrillfront.Simulator.Ledger.hi) ∧
    |Year.cell g k 2| + colAbs 1 (soldRows R.us R.canada 0 (parts (R.who k))) +
      colAbs 1 (soldRows R.us R.canada 1 (parts (R.who k))) ≤ Merrillfront.Simulator.Ledger.hi) →
  ∀ k, k < 2 → (∀ t, t < 2 → Year.cell g' k t =
      Year.cell g k t + colSum 0 (soldRows R.us R.canada t (parts (R.who k)))) ∧
    Year.cell g' k 2 = Year.cell g k 2 + colSum 1 (soldRows R.us R.canada 0 (parts (R.who k))) +
      colSum 1 (soldRows R.us R.canada 1 (parts (R.who k)))

theorem CellsGrow.refl {J P Sec : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ} (R : Reading J P Sec N)
    (g : Array (Array I64 3#usize) 2#usize) : CellsGrow R g g fun _ => [] := fun _ k _ =>
  ⟨fun t _ => by simp [soldRows, colSum], by simp [soldRows, colSum]⟩

theorem CellsGrow.trans {J P Sec : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ} {R : Reading J P Sec N}
    {a b c : Array (Array I64 3#usize) 2#usize} {p q : P → List (Books.Sold J (Fin N) Sec)} (h1 : CellsGrow R a b p)
    (h2 : CellsGrow R b c q) : CellsGrow R a c fun m => p m ++ q m := by
  intro fit
  simp only [soldRows_append, colAbs_append] at fit
  have e1 := h1 fun k hk => ⟨fun t ht => by
      have := (fit k hk).1 t ht
      have := colAbs_nonneg 0 (soldRows R.us R.canada t (q (R.who k)))
      omega, by
      have := (fit k hk).2
      have := colAbs_nonneg 1 (soldRows R.us R.canada 0 (q (R.who k)))
      have := colAbs_nonneg 1 (soldRows R.us R.canada 1 (q (R.who k)))
      omega⟩
  have e2 := h2 fun k hk => ⟨fun t ht => by
      rw [(e1 k hk).1 t ht]
      have := (fit k hk).1 t ht
      have := abs_colSum_le 0 (soldRows R.us R.canada t (p (R.who k)))
      have := abs_add_le (Year.cell a k t) (colSum 0 (soldRows R.us R.canada t (p (R.who k))))
      omega, by
      rw [(e1 k hk).2]
      have := (fit k hk).2
      have := abs_colSum_le 1 (soldRows R.us R.canada 0 (p (R.who k)))
      have := abs_colSum_le 1 (soldRows R.us R.canada 1 (p (R.who k)))
      have := abs_add_le (Year.cell a k 2 + colSum 1 (soldRows R.us R.canada 0 (p (R.who k))))
        (colSum 1 (soldRows R.us R.canada 1 (p (R.who k))))
      have := abs_add_le (Year.cell a k 2) (colSum 1 (soldRows R.us R.canada 0 (p (R.who k))))
      omega⟩
  intro k hk
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [(e2 k hk).1 t ht, (e1 k hk).1 t ht, soldRows_append, colSum_append]
    ring
  · rw [(e2 k hk).2, (e1 k hk).2, soldRows_append, soldRows_append, colSum_append, colSum_append]
    ring

/-- **The real lots' rows and gain tallies grow by the rows of `parts`** (`RowsGrow`, and `CellsGrow` at
an exchange rate that is not zero). -/
def SalesGrow {J P Sec : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ} (R : Reading J P Sec N)
    (lots lots' : Inheriting) (parts : P → List (Books.Sold J (Fin N) Sec)) : Prop :=
  RowsGrow R lots lots' parts ∧ (lots.fx.val ≠ 0 → CellsGrow R lots.gains lots'.gains parts)

theorem SalesGrow.trans {J P Sec : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ} {R : Reading J P Sec N}
    {a b c : Inheriting} {p q : P → List (Books.Sold J (Fin N) Sec)} (h1 : SalesGrow R a b p)
    (h2 : SalesGrow R b c q) : SalesGrow R a c fun m => p m ++ q m :=
  ⟨h1.1.trans h2.1, fun fx0 => (h1.2 fx0).trans (h2.2 (by rw [h1.1.1]; exact fx0))⟩

/-- The specification of the real lots at the household level. The security of sleeve `s` (what its
purchases buy) is the security of its purchase pool `pool s`, in the household's naming. The taxable
account's holding apportions a purchase as each sleeve's purchase holding does (`MapsParts`). A listed
sale sells each pick's units out of the household's slot that a reading of the lots puts the pick's lot
in (`Picked`), shard by shard; two slots alike in their security, owners and records can each be the
one a reading names, and either is right, since nothing the law or the household's books read can tell
them apart. Each lot is dated as the block it stands for (`Dated`). -/
def inheritingSpec {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    (R : Reading J P Sec N) (pool : Fin 2 → ℕ) : Spec J P Sec W N Inheriting where
  LInv lots := ∃ bs : Fin 2 → ℕ → RustSpecBooks 2 Z, lots.Stand bs ∧
    ∀ s, (lots.sleeves s).index.purchase_pool.val = pool s
  Rep lots b := ∃ (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ),
    lots.Stand bs ∧ R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b ∧
    (∀ s, Ownership.MapsParts R.who (b.holdings.holding R.taxable).ownership
      ((bs s (pool s / 8)).holdings.holding (Acct.of books.lots.PURCHASE_HOLDING)).ownership) ∧
    Dated R lots slotOf b
  rep_cash lots b c := by
    have h : ∀ (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z),
        R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs (withCash b c) ↔
        R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b := fun slotOf bs =>
      ⟨fun ag => ag.congr (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        rfl rfl rfl rfl, fun ag => ag.congr (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ _ => rfl) rfl rfl rfl rfl⟩
    constructor
    · rintro ⟨bs, sl, h1, a, o, d⟩; exact ⟨bs, sl, h1, (h sl bs).mp a, o, d⟩
    · rintro ⟨bs, sl, h1, a, o, d⟩; exact ⟨bs, sl, h1, (h sl bs).mpr a, o, d⟩
  taxable := R.taxable
  rep_frame lots b b' hrep hl hh hw hp hr := by
    obtain ⟨bs, sl, h1, a, o, d⟩ := hrep
    exact ⟨bs, sl, h1, a.frame hl hw hp hr, fun s => by rw [hh]; exact o s,
      fun s t mem y e => d s t mem y (by rw [← hl]; exact e)⟩
  sleeve := fun s => R.secOf s (pool s)
  held := R.held
  InSleeve s sec := ∃ p, R.secOf s p = sec
  apart sec := by
    rintro ⟨p, rfl⟩ ⟨p', e⟩
    exact absurd (R.secOf_inj _ _ _ _ e).1 (by decide)
  Priced lots s picks q charge := ∃ hs : s < 2, ∀ p ∈ picks.val, ∀ t,
    (lots.sleeves ⟨s, hs⟩).index.lots.val[p.place.val]? = some t →
      p.charge.val = charge (R.secOf ⟨s, hs⟩ t.pool.val) ∧
      p.order.val = ((picks.val.filter fun p' =>
        ((lots.sleeves ⟨s, hs⟩).index.lots.val[p'.place.val]?).map (·.pool.val) = some t.pool.val).map
          (·.units.val)).sum ∧
      p.order.val * q ≤ Merrillfront.Simulator.Ledger.perCent * Merrillfront.Simulator.Ledger.top
  Picked lots s picks b slots := ∃ hs : s < 2, ∃ (bs : Fin 2 → ℕ → RustSpecBooks 2 Z)
      (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ), lots.Stand bs ∧
      R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b ∧
      ∃ tickets : List (books.lots.Ticket books.lots.Scheduling × ℕ),
        tickets.map (fun x => (some x.1, x.2)) =
          picks.val.map (fun p => ((lots.sleeves ⟨s, hs⟩).index.lots.val[p.place.val]?, p.units.val)) ∧
        slots = ((List.range (lots.sleeves ⟨s, hs⟩).shards.length).flatMap fun i =>
          tickets.filter fun x => x.1.pool.val / 8 = i).map
            fun x => (slotOf ⟨s, hs⟩ (x.1.pool.val / 8) (Acct.of x.1.holding) x.1.slot.val, x.2)
  day lots := lots.day.val
  counted lots x := R.proceeds fun i : Fin 2 =>
    if i = 0 then x else (Merrillfront.Simulator.Ledger.convertV x lots.fx.val).getD 0
  PassRange lots s died _ quote := ∀ bs : Fin 2 → ℕ → RustSpecBooks 2 Z, lots.Stand bs → ∀ h : s.val < 2,
    PassFits (lots.sleeves ⟨s.val, h⟩).index (lots.sleeves ⟨s.val, h⟩).shards.length (bs ⟨s.val, h⟩) died.val
      quote.val lots.fx.val
  lend lots t := { lots with gains := t.gains, rows := t.rows }
  kept lots t := { t with gains := lots.gains, rows := lots.rows }
  lend_inv _ _ h := h
  lend_rep _ _ _ h := h
  kept_other lots _ := ⟨lots.gains, lots.rows, rfl⟩
  rowsExchange lots := rowsEx R lots.fx.val
  SoldRows lots lots' parts := SalesGrow R lots lots' parts
  dated lots fx day := { lots with fx := fx, day := day }
  stepped lots fx steps := { lots with fx := fx, steps := steps }
  dated_inv _ _ _ h := h
  dated_rep _ _ _ _ h := h
  stepped_inv _ _ _ h := h
  stepped_rep _ _ _ _ h := h
  owned lots s := Array.make 2#usize [(lots.sleeves s).index.totals.val[0]!.1, (lots.sleeves s).index.totals.val[1]!.1]
  titles lots := lots.titles
  steps lots := lots.steps
  marks lots quote fx := (Month.given? (books.ledger.unrealized lots.pair quote fx))
  sold_refl lots := ⟨⟨rfl, fun _ _ k t _ _ => by
    simp only [soldRows, List.filterMap_nil, List.append_nil]
    exact List.Perm.refl _⟩, fun _ => CellsGrow.refl R lots.gains⟩
  sold_trans _ _ _ _ _ h1 h2 := h1.trans h2

/-- **A passing restarts the lots' days**: each ticket after it is a ticket of the sleeve before it, its
day restarted as its holding's step says (`restarted`). -/
def Restarted (steps : Array (Option books.lots.Step) 3#usize) (before after : Sleeve) : Prop :=
  ∀ t' ∈ after.index.lots.val, ∃ t ∈ before.index.lots.val, t'.holding = t.holding ∧ t'.slot = t.slot ∧
    t'.pool = t.pool ∧ t'.metadata.day.val = restarted (stepOf steps (Acct.of t.holding)) t.metadata.day.val

/-- **The death's holdings of the lots from their restarted days**: each ticket's household block held from
the day its holding's step restarts it at (`restarted`), sleeve 0's first. -/
def restartOps {J P Sec : Type} {N : ℕ} (R : Reading J P Sec N) (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ)
    (lots : Inheriting) : List (Books.Op J P (Fin N) Sec) :=
  [(0 : Fin 2), 1].flatMap fun s => (lots.sleeves s).index.lots.val.map fun t =>
    .hold R.taxable (slotOf s (t.pool.val / 8) (Acct.of t.holding) t.slot.val)
      (Date.epoch.addDays (restarted (stepOf lots.steps (Acct.of t.holding)) t.metadata.day.val))

theorem restarted_le (step : Option books.lots.Step) (day : ℕ) : restarted step day ≤ day := by
  unfold restarted
  split
  · split_ifs with h
    · exact h.2.le
    · exact le_rfl
  · exact le_rfl

/-- What the sleeve's passing does. -/
theorem inheritingPass_spec (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (st : lots.Stand bs)
    (sleeve died : Usize) (hs : sleeve.val < 2) (hd : died.val < 2) (deemed : Bool) (quote : U64)
    (fits : PassFits (lots.sleeves ⟨sleeve.val, hs⟩).index (lots.sleeves ⟨sleeve.val, hs⟩).shards.length (bs ⟨sleeve.val, hs⟩) died.val quote.val lots.fx.val) :
    inheritingPass lots sleeve died deemed quote ⦃ out =>
      ∃ (bm : ℕ → RustSpecBooks 2 Z) (e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)) (k : ℕ → Fin 2 → ℕ → Change),
        Walk Kind (out.2.sleeves ⟨sleeve.val, hs⟩).shards (bs ⟨sleeve.val, hs⟩) bm e k ∧
        (∀ s, s ≠ (⟨sleeve.val, hs⟩ : Fin 2) → out.2.sleeves s = lots.sleeves s) ∧
        LotsInv (out.2.sleeves ⟨sleeve.val, hs⟩).index (out.2.sleeves ⟨sleeve.val, hs⟩).shards bm ∧
        out.1.val = ∑ i ∈ Finset.range (lots.sleeves ⟨sleeve.val, hs⟩).shards.length, (k i 1 died.val).gain ∧
        ((∀ i, (bm i).holdings.cash = (bs ⟨sleeve.val, hs⟩ i).holdings.cash) ∧
        out.2.fx = lots.fx ∧
        (out.2.sleeves ⟨sleeve.val, hs⟩).shards.length =
          (lots.sleeves ⟨sleeve.val, hs⟩).shards.length ∧
        (out.2.sleeves ⟨sleeve.val, hs⟩).index.purchase_pool = (lots.sleeves ⟨sleeve.val, hs⟩).index.purchase_pool ∧
        (bm ((lots.sleeves ⟨sleeve.val, hs⟩).index.purchase_pool.val / 8)).holdings.holding
          (Acct.of books.lots.PURCHASE_HOLDING) = Holding.inCommon (sole (1 - died.val)) ∧
        Passed (lots.sleeves ⟨sleeve.val, hs⟩).shards.length (bs ⟨sleeve.val, hs⟩) bm died.val (1 - died.val)
          (passTarget (lots.sleeves ⟨sleeve.val, hs⟩).index (bs ⟨sleeve.val, hs⟩) lots.steps deemed died.val
            (1 - died.val) quote.val lots.fx.val) ∧
        out.2.steps = lots.steps ∧
        Restarted lots.steps (lots.sleeves ⟨sleeve.val, hs⟩) (out.2.sleeves ⟨sleeve.val, hs⟩)) ⦄ := by
  rw [inheritingPass_eq _ _ _ hs]
  step with pass_spec' (st ⟨sleeve.val, hs⟩) died hd lots.steps deemed quote lots.fx fits as
    ⟨gain, index', shards', bm, e, k, w, li, hg, hc, hlen, hp, hho, hpassed, hdays, _⟩
  refine ⟨bm, e, k, ?_, ?_, ?_, hg, hc, ?_⟩
  · simpa using w
  · intro s hne; simp [hne]
  · simpa using li
  · exact ⟨rfl, by simpa using hlen, by simpa using hp, by simpa using hho, hpassed, rfl,
      by simpa [Restarted] using hdays⟩

/-- **The gain of a sleeve's passing**: at a deemed sale, each pool the decedent holds a part of at its
value less the cost it carried (`deemDelta`), added up; nothing otherwise. -/
theorem inheritingPass_gain (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (st : lots.Stand bs)
    (sleeve died : Usize) (hs : sleeve.val < 2) (hd : died.val < 2) (deemed : Bool) (quote : U64)
    (fits : PassFits (lots.sleeves ⟨sleeve.val, hs⟩).index (lots.sleeves ⟨sleeve.val, hs⟩).shards.length (bs ⟨sleeve.val, hs⟩) died.val quote.val lots.fx.val)
    {gain : I64} {lots' : Inheriting} (h : inheritingPass lots sleeve died deemed quote = Result.ok (gain, lots')) :
    gain.val = if deemed then ∑ p ∈ Finset.range (lots.sleeves ⟨sleeve.val, hs⟩).index.pools.val.length,
      deemDelta (lots.sleeves ⟨sleeve.val, hs⟩).index died.val
        (deemValue (lots.sleeves ⟨sleeve.val, hs⟩).index died.val quote.val lots.fx.val) p else 0 := by
  have spec : inheritingPass lots sleeve died deemed quote ⦃ out => out.1.val = if deemed then
      ∑ p ∈ Finset.range (lots.sleeves ⟨sleeve.val, hs⟩).index.pools.val.length,
        deemDelta (lots.sleeves ⟨sleeve.val, hs⟩).index died.val
          (deemValue (lots.sleeves ⟨sleeve.val, hs⟩).index died.val quote.val lots.fx.val) p else 0 ⦄ := by
    rw [inheritingPass_eq _ _ _ hs]
    step with pass_spec' (st ⟨sleeve.val, hs⟩) died hd lots.steps deemed quote lots.fx fits as
      ⟨gain, index', shards', bm, e, k, w, li, hg, hc, hlen, hp, hho, hpassed, hdays, hgain⟩
    exact hgain
  obtain ⟨out, hout, hpost⟩ := spec_ok_val spec
  rw [h] at hout
  cases Result.ok_injective hout
  exact hpost

/-- One sleeve's passing, on the books `b` that agree with the lots: the household's script, the books
after it and the shards they read. -/
theorem inheritingPass_reads {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    (R : Reading J P Sec N) (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (st : lots.Stand bs)
    (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (b : Books J P (Fin N) Sec W)
    (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b)
    (sleeve died : Usize) (hs : sleeve.val < 2) (hd : died.val < 2) (deemed : Bool) (quote : U64)
    (fits : PassFits (lots.sleeves ⟨sleeve.val, hs⟩).index (lots.sleeves ⟨sleeve.val, hs⟩).shards.length (bs ⟨sleeve.val, hs⟩) died.val quote.val lots.fx.val)
    (gain : I64) (lots' : Inheriting) (hpass : inheritingPass lots sleeve died deemed quote = Result.ok (gain, lots')) :
    ∃ (bm : ℕ → RustSpecBooks 2 Z) (e' : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W)
      (k' : J → P → Change),
      lots'.Stand (Function.update bs ⟨sleeve.val, hs⟩ bm) ∧
      R.Agree slotOf (fun s => (lots'.sleeves s).shards.length) (Function.update bs ⟨sleeve.val, hs⟩ bm) b' ∧
      b.run e' = some (b', k') ∧ b'.holdings.cash = b.holdings.cash ∧
      (∀ s, s ≠ (⟨sleeve.val, hs⟩ : Fin 2) → lots'.sleeves s = lots.sleeves s) ∧
      (lots'.sleeves ⟨sleeve.val, hs⟩).index.purchase_pool = (lots.sleeves ⟨sleeve.val, hs⟩).index.purchase_pool ∧
      (bm ((lots.sleeves ⟨sleeve.val, hs⟩).index.purchase_pool.val / 8)).holdings.holding
        (Acct.of books.lots.PURCHASE_HOLDING) = Holding.inCommon (sole (1 - died.val)) ∧
      (k' R.canada (R.who died.val)).gain = gain.val ∧
      Passed (lots.sleeves ⟨sleeve.val, hs⟩).shards.length (bs ⟨sleeve.val, hs⟩) bm died.val (1 - died.val)
        (passTarget (lots.sleeves ⟨sleeve.val, hs⟩).index (bs ⟨sleeve.val, hs⟩) lots.steps deemed died.val
          (1 - died.val) quote.val lots.fx.val) ∧
      (∀ op ∈ e', op.KeepsDates) ∧ lots'.steps = lots.steps ∧
      Restarted lots.steps (lots.sleeves ⟨sleeve.val, hs⟩) (lots'.sleeves ⟨sleeve.val, hs⟩) := by
  obtain ⟨out, hout, bm, e, k, w, other, li, hg, hc⟩ :=
    spec_ok_val (inheritingPass_spec lots bs st sleeve died hs hd deemed quote fits)
  obtain ⟨gain0, lots0⟩ := out
  rw [hout] at hpass
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpass)
  obtain ⟨e', b', k', hrun, kd, ag', hcash, hgain⟩ := ag.compose ⟨sleeve.val, hs⟩ bm e k
    (fun i _ => w.2.1 i) w.2.2
  have hcnt : (fun s => (lots0.sleeves s).shards.length) = fun s => (lots.sleeves s).shards.length := by
    funext s'
    by_cases h : s' = ⟨sleeve.val, hs⟩
    · subst h; exact hc.2.2.1
    · rw [other s' h]
  refine ⟨bm, e', b', k', ?_, ?_, hrun, hcash, other, hc.2.2.2.1, hc.2.2.2.2.1, ?_, hc.2.2.2.2.2.1, kd,
    hc.2.2.2.2.2.2⟩
  · intro s'
    by_cases h : s' = ⟨sleeve.val, hs⟩
    · subst h; simpa using li
    · rw [Function.update_of_ne h, other s' h]; exact st s'
  · rw [hcnt]; exact ag'
  · rw [hgain died.val hd]; exact hg.symm

theorem mem_restartOps {J P Sec : Type} {N : ℕ} (R : Reading J P Sec N) (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ)
    (lots : Inheriting) (op : Books.Op J P (Fin N) Sec) :
    op ∈ restartOps R slotOf lots ↔ ∃ s, ∃ t ∈ (lots.sleeves s).index.lots.val,
      op = .hold R.taxable (slotOf s (t.pool.val / 8) (Acct.of t.holding) t.slot.val)
        (Date.epoch.addDays (restarted (stepOf lots.steps (Acct.of t.holding)) t.metadata.day.val)) := by
  unfold restartOps
  simp only [List.mem_flatMap, List.mem_cons, List.mem_map, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨s, -, t, ht, rfl⟩
    exact ⟨s, t, ht, rfl⟩
  · rintro ⟨s, t, ht, rfl⟩
    exact ⟨s, Reading.fin2_cases s, t, ht, rfl⟩

/-- **The death holds each household slot from one day**: two tickets whose blocks are the one household
block have one restarted day, since the slots of the shards are slots of the household and each lot is
dated as its block (`Dated`). -/
theorem restartOps_at {J P Sec : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ} (R : Reading J P Sec N)
    (lots : Inheriting) {bs : Fin 2 → ℕ → RustSpecBooks 2 Z} (st : lots.Stand bs)
    {slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ} {b : Books J P (Fin N) Sec W}
    (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b) (d : Dated R lots slotOf b)
    {x : ℕ} {st1 st2 : Date} (h1 : .hold R.taxable x st1 ∈ restartOps R slotOf lots)
    (h2 : .hold R.taxable x st2 ∈ restartOps R slotOf lots) : st1 = st2 := by
  obtain ⟨s1, u1, m1, e1⟩ := (mem_restartOps R slotOf lots _).mp h1
  obtain ⟨s2, u2, m2, e2⟩ := (mem_restartOps R slotOf lots _).mp h2
  simp only [Books.Op.hold.injEq, true_and] at e1 e2
  obtain ⟨x1, rfl⟩ := e1
  obtain ⟨x2, rfl⟩ := e2
  obtain ⟨blk1, f1, -, -⟩ := (st s1).live u1 m1
  obtain ⟨blk2, f2, -, -⟩ := (st s2).live u2 m2
  have l1 := (List.getElem?_eq_some_iff.mp f1).1
  have l2 := (List.getElem?_eq_some_iff.mp f2).1
  obtain ⟨rfl, -, ea, -⟩ := ag.slot_inj s1 _ _ _ s2 _ _ _ ((st s1).ticketShard u1 m1).1
    ((st s2).ticketShard u2 m2).1 l1 l2 (x1.symm.trans x2)
  have rel := ag.blocks s1 _ _ _ ((st s1).ticketShard u1 m1).1 l1
  rw [f1] at rel
  obtain ⟨y, hy, -, -⟩ := rel
  have d1 := d s1 u1 m1 y hy
  have d2 := d s1 u2 m2 y (by rw [← x2, x1]; exact hy)
  rw [ea, ← d1.symm.trans d2]

/-- **The bequest of the real lots meets its contract.** -/
theorem inheritingBequest {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    (R : Reading J P Sec N) (pool : Fin 2 → ℕ) :
    BequestJournal inheritingBI (inheritingSpec (W := W) (Z := Z) R pool) R.canada R.person := by
  constructor
  · intro lots ⟨bs, st, hpool⟩ sleeve' died deemed quote hs hd hr
    have fits := hr bs st hs
    obtain ⟨out, hout, bm, e, k, w, other, li, hg, hc⟩ :=
      spec_ok_val (inheritingPass_spec lots bs st sleeve' died hs hd deemed quote fits)
    obtain ⟨gain, lots'⟩ := out
    refine ⟨gain, lots', hout, Function.update bs ⟨sleeve'.val, hs⟩ bm, fun s' => ?_, fun s' => ?_⟩
    · by_cases h : s' = ⟨sleeve'.val, hs⟩
      · subst h; simpa using li
      · rw [Function.update_of_ne h, other s' h]; exact st s'
    · by_cases h : s' = ⟨sleeve'.val, hs⟩
      · subst h; rw [hc.2.2.2.1]; exact hpool _
      · rw [other s' h]; exact hpool s'
  · intro lots ⟨bs0, st0, hpool⟩ died deemed q0 q1 hd hr0 g0 l1 h0 hr1 g1 l2 h1 b ⟨bs, slotOf, st, ag, own, dt⟩
    have z : (0#usize).val < 2 := by simp
    have o : (1#usize).val < 2 := by simp
    obtain ⟨bm0, e0, b1, k0, st1, ag1, run0, cash0, other0, pool0, hold0, gain0, -, kd0, steps0, rs0⟩ :=
      inheritingPass_reads R lots bs st slotOf b ag 0#usize died z hd deemed q0 (hr0 bs st z) g0 l1 h0
    obtain ⟨bm1, e1, b2, k1, st2, ag2, run1, cash1, other1, pool1, hold1, gain1, -, kd1, steps1, rs1⟩ :=
      inheritingPass_reads R l1 _ st1 slotOf b1 ag1 1#usize died o hd deemed q1 (hr1 _ st1 o) g1 l2 h1
    let heir : Holding P := Holding.inCommon (Ownership.sole (R.who (1 - died.val)))
    let rt : Books.Op J P (Fin N) Sec :=
      Books.Op.retitle (Function.update b2.holdings.holding R.taxable heir)
    let b3 := b2.retitle (Function.update b2.holdings.holding R.taxable heir)
    have run2 : b2.run [rt] = some (b3, 0 + 0) := by
      simp [Books.run, Books.step, b3, rt, change_add_zero]
    have hh3 : b3.holdings.holding R.taxable = heir := by simp [b3, Books.retitle]
    have ag3 : R.Agree slotOf (fun s => (l2.sleeves s).shards.length)
        (Function.update (Function.update bs ⟨(0#usize).val, z⟩ bm0) ⟨(1#usize).val, o⟩ bm1) b3 :=
      ag2.congr (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl rfl rfl rfl
    have mapsHeir : ∀ x : Holding ℕ, x = Holding.inCommon (sole (1 - died.val)) →
        Ownership.MapsParts R.who heir.ownership x.ownership := by
      intro x hx; subst hx; exact Ownership.MapsTo.parts rfl
    have run012 : b.run (e0 ++ e1 ++ [rt]) = some (b3, (k0 + k1) + (0 + 0)) := by
      rw [Books.run_append, Books.run_append, run0]
      simp [run1, run2]
    have kept := Books.run_datesKept b b3 _ (fun op mem => by
      simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with (m | m) | rfl
      · exact kd0 op m
      · exact kd1 op m
      · trivial) _ run012
    let ho := restartOps R slotOf lots
    obtain ⟨b4, run3, p4, r4, c4, w4, h4, l4⟩ := Books.run_holdsAt ho (fun op mem => by
      obtain ⟨s, t, -, rfl⟩ := (mem_restartOps R slotOf lots op).mp mem
      exact ⟨_, _, _, rfl⟩) b3
    have onlyAt : ∀ x st1 st2, Books.Op.hold R.taxable x st1 ∈ ho → Books.Op.hold R.taxable x st2 ∈ ho →
        st1 = st2 := fun x st1 st2 m1 m2 => restartOps_at R lots st ag dt m1 m2
    have redate : ∀ x : ℕ, ∃ f : Date → Date, (b4.holdings.lots R.taxable)[x]? =
        ((b3.holdings.lots R.taxable)[x]?).map
          (Option.map fun (blk : Block P Sec) => { blk with acquired := f blk.acquired }) := by
      intro x
      by_cases ex : ∃ st, Books.Op.hold R.taxable x st ∈ ho
      · obtain ⟨st0, m0⟩ := ex
        refine ⟨fun d => if st0.days < d.days then st0 else d, ?_⟩
        rw [l4 R.taxable x st0 (fun st m => onlyAt x st st0 m m0)]
        rcases (b3.holdings.lots R.taxable)[x]? with _ | _ | blk
        · rfl
        · rfl
        · simp only [Option.map_some, Option.some.injEq]
          by_cases lt : st0.days < blk.acquired.days <;> simp [lt, m0]
      · refine ⟨id, ?_⟩
        rw [l4 R.taxable x Date.epoch (fun st m => absurd ⟨st, m⟩ ex)]
        rcases (b3.holdings.lots R.taxable)[x]? with _ | _ | blk
        · rfl
        · rfl
        · simp only [Option.map_some, Option.some.injEq]
          split_ifs with c
          · exact absurd ⟨_, c.1⟩ ex
          · rfl
    have origin : ∀ s, Restarted lots.steps (lots.sleeves s) (l2.sleeves s) := by
      have ne10 : (⟨(1#usize).val, o⟩ : Fin 2) ≠ ⟨(0#usize).val, z⟩ := Fin.ne_of_val_ne (by simp)
      intro s
      rcases Reading.fin2_cases s with rfl | rfl
      · have e : l2.sleeves 0 = l1.sleeves ⟨(0#usize).val, z⟩ := other1 _ (Ne.symm ne10)
        rw [e]; exact rs0
      · have e : l1.sleeves ⟨(1#usize).val, o⟩ = lots.sleeves 1 := other0 _ ne10
        have := rs1
        rw [steps0, e] at this
        exact this
    refine ⟨e0 ++ e1 ++ [rt] ++ ho, b4, (k0 + k1) + (0 + 0) + 0, ?_,
      ⟨_, slotOf, st2, ag3.redate redate w4 p4 r4, ?_, ?_⟩, ?_, ?_⟩
    · rw [Books.run_append, run012]
      simp [run3]
    · have hp0 : (lots.sleeves ⟨(0#usize).val, z⟩).index.purchase_pool.val = pool ⟨(0#usize).val, z⟩ := hpool _
      have hp1 : (l1.sleeves ⟨(1#usize).val, o⟩).index.purchase_pool.val = pool ⟨(1#usize).val, o⟩ := by
        rw [other0 ⟨(1#usize).val, o⟩ (by simp)]; exact hpool _
      rw [hp0] at hold0
      rw [hp1] at hold1
      intro s'
      rcases Reading.fin2_cases s' with rfl | rfl
      · have e : (Function.update (Function.update bs ⟨(0#usize).val, z⟩ bm0) ⟨(1#usize).val, o⟩ bm1) 0 = bm0 := by
          rw [Function.update_of_ne (by simp)]
          exact Function.update_self ..
        rw [e, h4, hh3]
        exact mapsHeir _ hold0
      · have e : (Function.update (Function.update bs ⟨(0#usize).val, z⟩ bm0) ⟨(1#usize).val, o⟩ bm1) 1 = bm1 :=
          Function.update_self ..
        rw [e, h4, hh3]
        exact mapsHeir _ hold1
    · intro s t' mem y4 hy4
      obtain ⟨t, tmem, eh, esl, ep, eday⟩ := origin s t' mem
      rw [eh, esl, ep] at hy4
      rw [eday]
      set x := slotOf s (t.pool.val / 8) (Acct.of t.holding) t.slot.val
      set start := Date.epoch.addDays (restarted (stepOf lots.steps (Acct.of t.holding)) t.metadata.day.val)
      have mine : Books.Op.hold R.taxable x start ∈ ho := (mem_restartOps R slotOf lots _).mpr ⟨s, t, tmem, rfl⟩
      have hs : start.days = restarted (stepOf lots.steps (Acct.of t.holding)) t.metadata.day.val := by
        have e0 : Date.epoch.days = 0 := rfl
        rw [Date.days_addDays, e0, Nat.zero_add]
      rw [l4 R.taxable x start (fun st m => onlyAt x st start m mine)] at hy4
      simp only [Option.map_eq_some_iff] at hy4
      obtain ⟨o3, h3, y3, rfl, rfl⟩ := hy4
      obtain ⟨y, hy, eacq⟩ := kept R.taxable x y3 h3
      have dy := dt s t tmem y hy
      have le := restarted_le (stepOf lots.steps (Acct.of t.holding)) t.metadata.day.val
      split_ifs with c
      · exact hs
      · rw [eacq] at dy
        have : ¬ start.days < y3.acquired.days := fun lt => c ⟨mine, lt⟩
        omega
    · rw [c4]; exact cash1.trans cash0
    · have := R.who_eq hd
      rw [← this]
      have g0' := gain0
      have g1' := gain1
      simp [g0', g1']

/-- **The range at a death, read at the state before**: each sleeve's passing is in range at the real
lots as they are when the death comes (the second sleeve's range does not depend on the first sleeve's
passing, which leaves it alone). -/
theorem deathPre_of {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    (R : Reading J P Sec N) (pool : Fin 2 → ℕ)
    (s : MState (inheritingSpec (W := W) (Z := Z) R pool)) (a : DeathArgs)
    (h : ∀ ev, a.death = some ev → ev.decedent.val < 2 ∧ ∀ q0 q1, a.quote.val = [q0, q1] →
      (inheritingSpec (W := W) (Z := Z) R pool).PassRange s.lots 0#usize ev.decedent ev.deemed q0 ∧
      (inheritingSpec (W := W) (Z := Z) R pool).PassRange s.lots 1#usize ev.decedent ev.deemed q1) :
    DeathPre inheritingBI (inheritingSpec (W := W) (Z := Z) R pool) s a := by
  intro ev hev
  obtain ⟨hd, hr⟩ := h ev hev
  refine ⟨hd, fun q0 q1 hq => ⟨(hr q0 q1 hq).1, fun g0 l1 h0 => ?_⟩⟩
  obtain ⟨bs0, st0, -⟩ := s.inv
  have z : (0#usize).val < 2 := by simp
  have fits0 := (hr q0 q1 hq).1 bs0 st0 z
  obtain ⟨out, hout, bm, e, k, w, other, li, hg, hc⟩ :=
    spec_ok_val (inheritingPass_spec s.lots bs0 st0 0#usize ev.decedent z hd ev.deemed q0 fits0)
  have h0' : inheritingPass s.lots 0#usize ev.decedent ev.deemed q0 = Result.ok (g0, l1) := h0
  rw [hout] at h0'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h0')
  intro bs' st' h1
  have sl1 : out.2.sleeves ⟨(1#usize).val, h1⟩ = s.lots.sleeves ⟨(1#usize).val, h1⟩ :=
    other _ (by simp)
  have stand : s.lots.Stand (Function.update bs' ⟨(0#usize).val, z⟩ (bs0 ⟨(0#usize).val, z⟩)) := by
    intro s'
    fin_cases s'
    · simpa using st0 ⟨0, by omega⟩
    · rw [Function.update_of_ne (by simp)]
      have := st' ⟨(1#usize).val, h1⟩
      rw [sl1] at this
      exact this
  have := (hr q0 q1 hq).2 _ stand h1
  rw [Function.update_of_ne (by simp)] at this
  rw [sl1, hc.2.1]
  exact this

end Merrillfront.Simulator.Ledger.Lots
