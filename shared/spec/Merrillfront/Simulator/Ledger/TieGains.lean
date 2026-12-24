module

public import Merrillfront.Simulator.Ledger.TieRows
public import Merrillfront.Simulator.Ledger.TieDeemed

/-!
# The year's gain tallies through the month

The ledger's gain tallies (`tallies.gains`) hold, for each owner, the year's US gains of each term and
the year's Canadian gains. They take each taxable sale's row as the lots record it
(`Lots.CellsGrow`, in `Spec.SoldRows`), a death's deemed Canadian gain (`ledger::pass`), and nothing
else; the year's close clears them with the rows.

On the specification's side, what each record realized in the taxable account beyond its sales
(`TieBasket.residual`) grows only at a death (`TieBasket.GrewBySales` for the basket). So, while no sum
leaves the range a tally holds (`YearFits`), each owner's US tallies are the US gains of their year's
rows, and their Canadian tally is the Canadian gains of their year's rows and what their Canadian record
realized beyond their sales that year; the US record realizes nothing beyond the sales (`GainsCorr`).

* Section 1: the correspondence and its fit (`GainsCorr`, `YearFits`), kept by the month's settlement
  (`GainsCorr.grow`), a death (`GainsCorr.death`) and the year's close (`GainsCorr.turn`), and holding of
  nothing yet sold (`GainsCorr.empty`).
* Section 2: the ledger's death against the specification's (`died_gains`).
* Section 3: what the engine reads (`residual_read`): the Canadian tally less the Canadian gains of the
  year's rows is what the Canadian record realized beyond the sales.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieGains

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Lots

variable {J P Sec W Status Item Carry Election : Type} {Rates : J → Type} {N : ℕ} {L S Z : Type}

/-! ## 1. The correspondence -/

section Corr

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec]

/-- The taxable sales of `p` dated in the tax year `Y`. -/
def yearSold (Rl : Reading J P Sec N) (Y : TaxYear) (sold : P → List (Books.Sold J (Fin N))) (p : P) :
    List (Books.Sold J (Fin N)) :=
  (sold p).filter fun y => y.account = Rl.taxable ∧ y.date.taxYear.year = Y.year

/-- The sum of the sizes of the Canadian gains of the parts of sales `l`. -/
def soldAbs (Rl : Reading J P Sec N) (l : List (Books.Sold J (Fin N))) : ℤ :=
  (l.map fun x => |x.gain Rl.canada|).sum

/-- The sum of the sizes of what the Canadian record of `p` realized in the taxable account in the tax
year `Y`. -/
def recAbs (Rl : Reading J P Sec N) (Y : TaxYear) (r : Books.Register J P (Fin N) Sec W) (p : P) : ℤ :=
  (((r.realized Rl.canada p).filter fun x => x.account = Rl.taxable ∧ x.date.taxYear.year = Y.year).map
    fun x => |x.gain|).sum

/-- **The year's sums fit a tally**: for each person, the sizes of the US gains of each term of the
year's taxable sales, and those of the Canadian gains of the year's taxable sales, counted twice, with
those of what the Canadian record realized in the taxable account in the year, are each within the
range a tally holds. -/
def YearFits (Rl : Reading J P Sec N) (Y : TaxYear) (r : Books.Register J P (Fin N) Sec W) : Prop :=
  ∀ p, (∀ t, t < 2 → colAbs 0 (soldRows Rl.us Rl.canada t (yearSold Rl Y r.sold p)) ≤ hi) ∧
    colAbs 1 (soldRows Rl.us Rl.canada 0 (yearSold Rl Y r.sold p)) +
      colAbs 1 (soldRows Rl.us Rl.canada 1 (yearSold Rl Y r.sold p)) + soldAbs Rl (yearSold Rl Y r.sold p) +
      recAbs Rl Y r p ≤ hi

/-- **The tallies are the rows' gains and the record beyond the sales**: for each owner, the US tally of
each term is the US gains of that term's rows, and the Canadian tally the Canadian gains of both terms'
rows and what the owner's Canadian record realized in the taxable account beyond their sales in the tax
year `Y`. -/
def Tallied (Rl : Reading J P Sec N) (Y : TaxYear) (gains : Array (Array I64 3#usize) 2#usize)
    (rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize)
    (r : Books.Register J P (Fin N) Sec W) : Prop :=
  ∀ k, k < 2 → (∀ t, t < 2 → Year.cell gains k t = colSum 0 (Year.rowsOf rows k t)) ∧
    Year.cell gains k 2 = colSum 1 (Year.rowsOf rows k 0) + colSum 1 (Year.rowsOf rows k 1) +
      TieBasket.residual r Rl.canada (Rl.who k) Rl.taxable Y.year

/-- **The gain tallies stand for the household's year in the taxable account**: no record holds anything
beyond its sales in a later tax year, the US records nothing beyond the sales in `Y`, and when the year's
sums fit a tally the tallies are the rows' gains and the record beyond the sales (`Tallied`). -/
def GainsCorr (Rl : Reading J P Sec N) (Y : TaxYear) (gains : Array (Array I64 3#usize) 2#usize)
    (rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize)
    (r : Books.Register J P (Fin N) Sec W) : Prop :=
  (∀ j p y, Y.year < y → TieBasket.residual r j p Rl.taxable y = 0) ∧
  (∀ p, TieBasket.residual r Rl.us p Rl.taxable Y.year = 0) ∧
  (YearFits Rl Y r → Tallied Rl Y gains rows r)

theorem abs_sum_le : ∀ l : List ℤ, |l.sum| ≤ (l.map abs).sum
  | [] => by simp
  | x :: l => by
    have := abs_sum_le l
    simp only [List.sum_cons, List.map_cons]
    exact (abs_add_le _ _).trans (by omega)

theorem sum_abs_nonneg {α : Type} (f : α → ℤ) (l : List α) : 0 ≤ (l.map fun x => |f x|).sum :=
  List.sum_nonneg fun _ m => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp m; exact abs_nonneg _

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- What a record holds beyond its sales is no more in size than what it realized and the sales' gains. -/
theorem abs_residual_le (Rl : Reading J P Sec N) (Y : TaxYear) (r : Books.Register J P (Fin N) Sec W) (p : P) :
    |TieBasket.residual r Rl.canada p Rl.taxable Y.year| ≤ recAbs Rl Y r p + soldAbs Rl (yearSold Rl Y r.sold p) := by
  unfold TieBasket.residual TieBasket.gainsIn TieBasket.soldIn recAbs soldAbs yearSold
  have a := abs_sum_le (((r.realized Rl.canada p).filter fun x => x.account = Rl.taxable ∧
    x.date.taxYear.year = Y.year).map (·.gain))
  have b := abs_sum_le (((r.sold p).filter fun x => x.account = Rl.taxable ∧
    x.date.taxYear.year = Y.year).map (·.gain Rl.canada))
  simp only [List.map_map, Function.comp_def] at a b
  exact (abs_sub _ _).trans (by omega)

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- **The fit of a later register gives the fit of an earlier**, whose year's taxable sales and Canadian
records the later's extend. -/
theorem YearFits.mono {Rl : Reading J P Sec N} {Y : TaxYear} {r r' : Books.Register J P (Fin N) Sec W}
    (hs : ∀ p, ∃ e, yearSold Rl Y r'.sold p = yearSold Rl Y r.sold p ++ e)
    (hr : ∀ p, ∃ e, r'.realized Rl.canada p = r.realized Rl.canada p ++ e) (f : YearFits Rl Y r') :
    YearFits Rl Y r := by
  intro p
  obtain ⟨e, he⟩ := hs p
  obtain ⟨g, hg⟩ := hr p
  have fp := f p
  rw [he] at fp
  simp only [recAbs, hg, List.filter_append, List.map_append, List.sum_append, soldRows_append, colAbs_append,
    soldAbs] at fp
  have := sum_abs_nonneg (fun x => x.gain Rl.canada) e
  have := sum_abs_nonneg (fun x : Realized (Fin N) => x.gain)
    (g.filter fun x => x.account = Rl.taxable ∧ x.date.taxYear.year = Y.year)
  have := colAbs_nonneg 1 (soldRows Rl.us Rl.canada 0 e)
  have := colAbs_nonneg 1 (soldRows Rl.us Rl.canada 1 e)
  refine ⟨fun t ht => ?_, ?_⟩
  · have := fp.1 t ht
    have := colAbs_nonneg 0 (soldRows Rl.us Rl.canada t e)
    omega
  · simp only [recAbs, soldAbs]
    omega

omit [DecidableEq J] in
/-- **The month's settlement keeps the correspondence**: the rows grow by those of some fresh parts of
sales, the year's taxable sales by those parts, the tallies by the parts' rows' gains (`CellsGrow`), and
the register by sales alone. -/
theorem GainsCorr.grow {Rl : Reading J P Sec N} {Y : TaxYear} {g g' : Array (Array I64 3#usize) 2#usize}
    {rows rows' : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize}
    {r r' : Books.Register J P (Fin N) Sec W} {fresh : P → List (Books.Sold J (Fin N))}
    (c : GainsCorr Rl Y g rows r) (rc : TieRows.RowsCorr Rl Y rows r.sold) (cells : CellsGrow Rl g g' fresh)
    (perm : ∀ k t, k < 2 → t < 2 → (Year.rowsOf rows' k t).Perm
      (Year.rowsOf rows k t ++ soldRows Rl.us Rl.canada t (fresh (Rl.who k))))
    (sold : ∀ p, yearSold Rl Y r'.sold p = yearSold Rl Y r.sold p ++ fresh p)
    (grew : TieBasket.GrewBySales r r') : GainsCorr Rl Y g' rows' r' := by
  refine ⟨fun j p y hy => by rw [grew.residual]; exact c.1 j p y hy, fun p => by rw [grew.residual]; exact c.2.1 p,
    fun f' => ?_⟩
  have f := YearFits.mono (fun p => ⟨fresh p, sold p⟩) (fun p => grew.realized Rl.canada p) f'
  have e := c.2.2 f
  have rowsAbs : ∀ k t c', k < 2 → t < 2 → colAbs c' (Year.rowsOf rows k t) =
      colAbs c' (soldRows Rl.us Rl.canada t (yearSold Rl Y r.sold (Rl.who k))) :=
    fun k t c' hk ht => colAbs_perm c' (rc.2 k t hk ht)
  have grows := cells fun k hk => by
    have fp := f' (Rl.who k)
    rw [sold] at fp
    simp only [soldRows_append, colAbs_append, soldAbs, List.map_append, List.sum_append] at fp
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [(e k hk).1 t ht]
      have := abs_colSum_le 0 (Year.rowsOf rows k t)
      have := rowsAbs k t 0 hk ht
      have := fp.1 t ht
      omega
    · rw [(e k hk).2]
      have := abs_colSum_le 1 (Year.rowsOf rows k 0)
      have := abs_colSum_le 1 (Year.rowsOf rows k 1)
      have := rowsAbs k 0 1 hk (by omega)
      have := rowsAbs k 1 1 hk (by omega)
      have := abs_residual_le Rl Y r (Rl.who k)
      have := sum_abs_nonneg (fun x => x.gain Rl.canada) (fresh (Rl.who k))
      have := fp.2
      have mono : recAbs Rl Y r (Rl.who k) ≤ recAbs Rl Y r' (Rl.who k) := by
        obtain ⟨g, hg⟩ := grew.realized Rl.canada (Rl.who k)
        simp only [recAbs, hg, List.filter_append, List.map_append, List.sum_append]
        have := sum_abs_nonneg (fun x : Realized (Fin N) => x.gain)
          (g.filter fun x => x.account = Rl.taxable ∧ x.date.taxYear.year = Y.year)
        omega
      have a3 := abs_add_le (colSum 1 (Year.rowsOf rows k 0) + colSum 1 (Year.rowsOf rows k 1))
        (TieBasket.residual r Rl.canada (Rl.who k) Rl.taxable Y.year)
      have a2 := abs_add_le (colSum 1 (Year.rowsOf rows k 0)) (colSum 1 (Year.rowsOf rows k 1))
      simp only [soldAbs] at *
      omega
  intro k hk
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [(grows k hk).1 t ht, (e k hk).1 t ht, colSum_perm 0 (perm k t hk ht), colSum_append]
  · rw [(grows k hk).2, (e k hk).2, colSum_perm 1 (perm k 0 hk (by omega)), colSum_perm 1 (perm k 1 hk (by omega)),
      colSum_append, colSum_append, grew.residual]
    ring

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- **The year's close keeps the correspondence into the next year**: the tallies and rows cleared, the
register as it was. -/
theorem GainsCorr.turn {Rl : Reading J P Sec N} {Y : TaxYear} {g g' : Array (Array I64 3#usize) 2#usize}
    {rows rows' : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize}
    {r : Books.Register J P (Fin N) Sec W} (c : GainsCorr Rl Y g rows r) (hg : ∀ i j, Year.cell g' i j = 0)
    (hr : ∀ k t, Year.rowsOf rows' k t = []) : GainsCorr Rl ⟨Y.year + 1⟩ g' rows' r :=
  ⟨fun j p y hy => c.1 j p y (by simp at hy; omega), fun p => c.1 Rl.us p (Y.year + 1) (by omega),
    fun _ k _ => ⟨fun t _ => by rw [hg, hr]; rfl, by
      rw [hg, hr, hr, c.1 Rl.canada (Rl.who k) (Y.year + 1) (by omega)]; rfl⟩⟩

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- **Nothing yet sold, nothing tallied**: with no sale and no record, no row and no gain tallied, the
tallies stand for the year. -/
theorem GainsCorr.empty (Rl : Reading J P Sec N) (Y : TaxYear) {g : Array (Array I64 3#usize) 2#usize}
    {rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize}
    {r : Books.Register J P (Fin N) Sec W} (hrec : ∀ j p, r.realized j p = []) (hs : ∀ p, r.sold p = [])
    (hg : ∀ i j, i < 2 → j < 3 → Year.cell g i j = 0) (hr : ∀ k t, k < 2 → t < 2 → Year.rowsOf rows k t = []) :
    GainsCorr Rl Y g rows r := by
  have z : ∀ j p y, TieBasket.residual r j p Rl.taxable y = 0 := fun j p y => by
    simp [TieBasket.residual, TieBasket.gainsIn, TieBasket.soldIn, hrec, hs]
  exact ⟨fun j p y _ => z j p y, fun p => z _ p _, fun _ k hk => ⟨fun t ht => by
    rw [hg k t hk (by omega), hr k t hk ht]; rfl, by
    rw [hg k 2 hk (by omega), hr k 0 hk (by omega), hr k 1 hk (by omega), z]; rfl⟩⟩

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- Tallies all zero tally nothing. -/
theorem cell_new (i j : ℕ) : Year.cell (Array.repeat 2#usize (Array.repeat 3#usize 0#i64)) i j = 0 := by
  unfold Year.cell
  rcases i with _ | _ | i <;> rcases j with _ | _ | _ | j <;> simp [Array.repeat, List.replicate]

private theorem clamp_fit {x : ℤ} (h : |x| ≤ hi) : clampV x = x := by
  have h' := abs_le.mp h
  have : lo ≤ -hi := by simp [lo, hi]
  rw [clampV, min_eq_right h'.2, max_eq_right (this.trans h'.1)]

omit [DecidableEq Sec] in
/-- **A death keeps the correspondence**: the rows as they were, the dead owner's Canadian tally taking
`g0` and then `g1` (each sum held to the range, and fitting it), every other tally as it was; the
register's sales as they were, its records extended, and the dead person's Canadian record holding
`g0 + g1` more beyond the sales in the year `Y`, every other record in the taxable account as it was
beyond the sales. -/
theorem GainsCorr.death {Rl : Reading J P Sec N} {Y : TaxYear} {g g' : Array (Array I64 3#usize) 2#usize}
    {rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize}
    {r r' : Books.Register J P (Fin N) Sec W} (dead : Fin 2) (g0 g1 : ℤ) (c : GainsCorr Rl Y g rows r)
    (hcell : ∀ i j, Year.cell g' i j = if i = dead.val ∧ j = 2 then
      clampV (clampV (Year.cell g dead.val 2 + g0) + g1) else Year.cell g i j)
    (fit : |Year.cell g dead.val 2 + g0| ≤ hi ∧ |Year.cell g dead.val 2 + g0 + g1| ≤ hi)
    (res : ∀ j p y, TieBasket.residual r' j p Rl.taxable y = TieBasket.residual r j p Rl.taxable y +
      if j = Rl.canada ∧ p = Rl.person dead ∧ y = Y.year then g0 + g1 else 0)
    (sold : r'.sold = r.sold) (real : ∀ p, ∃ e, r'.realized Rl.canada p = r.realized Rl.canada p ++ e) :
    GainsCorr Rl Y g' rows r' := by
  refine ⟨fun j p y hy => ?_, fun p => ?_, fun f' => ?_⟩
  · rw [res, c.1 j p y hy, ite_eq_right (by omega)]; rfl
  · rw [res, c.2.1 p, ite_eq_right (fun h => Rl.us_ne_canada h.1)]; rfl
  have e := c.2.2 (YearFits.mono (fun p => ⟨[], by rw [sold, List.append_nil]⟩) real f')
  intro k hk
  refine ⟨fun t ht => by rw [hcell, ite_eq_right (by omega)]; exact (e k hk).1 t ht, ?_⟩
  by_cases hd : k = dead.val
  · subst hd
    rw [hcell, ite_eq_left ⟨rfl, rfl⟩, clamp_fit fit.1, clamp_fit fit.2, (e _ hk).2, res,
      ite_eq_left ⟨rfl, by rw [Reading.who_eq Rl hk], rfl⟩]
    ring
  · rw [hcell, ite_eq_right (by omega), (e k hk).2, res, ite_eq_right]
    · ring
    · rintro ⟨-, hp, -⟩
      rw [Reading.who_eq Rl hk] at hp
      exact hd (congrArg Fin.val (Rl.person_inj hp))

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- The year's taxable sales after a month are those before and its fresh parts, all taxable and in
the year. -/
theorem yearSold_grow {Rl : Reading J P Sec N} {Y : TaxYear} {sold sold' fresh : P → List (Books.Sold J (Fin N))}
    (grew : ∀ m, (sold' m).filter (fun y => y.account = Rl.taxable) =
      (sold m).filter (fun y => y.account = Rl.taxable) ++ fresh m)
    (dated : ∀ m, ∀ y ∈ fresh m, y.date.taxYear.year = Y.year ∧ y.account = Rl.taxable) (p : P) :
    yearSold Rl Y sold' p = yearSold Rl Y sold p ++ fresh p := by
  have split : ∀ l : List (Books.Sold J (Fin N)), (l.filter fun y => y.account = Rl.taxable ∧
      y.date.taxYear.year = Y.year) = (l.filter fun y => y.account = Rl.taxable).filter
        fun y => y.date.taxYear.year = Y.year := fun l => by
    rw [List.filter_filter]
    congr 1
    funext y
    simp [Bool.and_comm]
  unfold yearSold
  rw [split, split, grew p, List.filter_append,
    (List.filter_eq_self (l := fresh p)).mpr fun y hy => by simpa using (dated p y hy).1]

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- The taxable sales of another year after a month are those before: the month's fresh parts are all in
its own year. -/
theorem yearSold_other {Rl : Reading J P Sec N} {Y Y' : TaxYear} {sold sold' fresh : P → List (Books.Sold J (Fin N))}
    (grew : ∀ m, (sold' m).filter (fun y => y.account = Rl.taxable) =
      (sold m).filter (fun y => y.account = Rl.taxable) ++ fresh m)
    (dated : ∀ m, ∀ y ∈ fresh m, y.date.taxYear.year = Y.year ∧ y.account = Rl.taxable) (ne : Y'.year ≠ Y.year)
    (p : P) : yearSold Rl Y' sold' p = yearSold Rl Y' sold p := by
  have split : ∀ l : List (Books.Sold J (Fin N)), (l.filter fun y => y.account = Rl.taxable ∧
      y.date.taxYear.year = Y'.year) = (l.filter fun y => y.account = Rl.taxable).filter
        fun y => y.date.taxYear.year = Y'.year := fun l => by
    rw [List.filter_filter]
    congr 1
    funext y
    simp [Bool.and_comm]
  unfold yearSold
  rw [split, split, grew p, List.filter_append,
    (List.filter_eq_nil_iff (l := fresh p)).mpr fun y hy => by simpa [(dated p y hy).1] using Ne.symm ne,
    List.append_nil]

end Corr

/-! ## 2. The ledger's death against the specification's -/

section Death

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]

/-- **The month without its life events has the register the month settles**: with that register clear,
the matching has nothing to do. -/
theorem step_register_nil (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (clear : TieBasket.Clear identical (TieDied.received plans identical assess month law before h a o).register) :
    (Merrillfront.step plans identical assess month law before h a { o with events := [] }).1.register =
      (TieDied.received plans identical assess month law before h a o).register := by
  set g := TieDied.received plans identical assess month law before h a o
  have s0 := TieMonth.settle_nothing (g.liveAll law o.quote o.counted []).1 law identical (month + 1).first
    (TieDeathMonth.clear_liveAll law o.quote o.counted [] g clear)
  have e2 : (Merrillfront.step plans identical assess month law before h a { o with events := [] }).1.register =
      ((g.liveAll law o.quote o.counted []).1.settle law identical (month + 1).first).1.register := rfl
  rw [e2, s0]
  rfl

omit [FinEnum J] [FinEnum P] in
/-- **A death with no event keeps the gain tallies and the rows.** -/
theorem deathPhase_none_tallies {M : Spec J P Sec W N L} {BI : books.ledger.Bequest L} {s s' : MState M S}
    {a : DeathArgs} (hn : a.death = none) (h : deathPhase BI s a = Result.ok s') :
    s'.g.tallies.gains = s.g.tallies.gains ∧ s'.g.tallies.rows = s.g.tallies.rows := by
  refine ⟨?_, congrArg Prod.fst (TieRows.deathPhase_rows h)⟩
  unfold deathPhase at h
  rw [hn] at h
  obtain ⟨out, hout, hpost⟩ := spec_ok_val (Closes.ledger_pass_spec BI s.g.who s.g.tallies.gains s.lots
    a.month a.quote)
  rw [hout] at h
  subst hpost
  simp only [bind_ok] at h
  obtain ⟨-, _, -, hg, -, -⟩ := finish_spec h
  rw [hg]

/-- **The ledger's death keeps the correspondence of the gain tallies with the specification's.** From
the state `s4` the death phase is called on, its lots read by the household `g` the month gives of the
events before it, the death's gain told as `TieDied.DeathGain` says and the law's facts at the death: the ledger's
death phase and the specification's death of the same person leave tallies standing for the register
after, the deemed gain being the same figure on the two sides (`Tie.deemed_residual`). -/
theorem died_gains (Rl : Reading J P Sec N) (pool : Fin 2 → ℕ)
    {s4 s5 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S} {year : TaxYear}
    {law : Laws J P W Status Rates year} {g x' : Household J P (Fin N) Sec W Status Item Carry}
    {o : Outside J P (Fin N) Sec W Status Rates Item} {da : DeathArgs} {ev : books.ledger.Death}
    {e : LifeEvent P Status} {dead : Fin 2} {ops : List (Books.Op J P (Fin N) Sec)}
    (din : TieDied.DeathGain Rl pool s4 law g o da ev e dead)
    (rep : (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).Rep s4.lots g.books)
    (nodeem : ∀ st sp, (law Rl.us).atDeath st sp ≠ .deemSale)
    (counts : ∀ holding owners surv, (law Rl.canada).counts holding owners (Rl.person dead) surv = owners)
    (countries : ∀ j, j = Rl.us ∨ j = Rl.canada)
    (hs5 : deathPhase Lots.inheritingBI s4 da = Result.ok s5)
    (hd : g.die law (o.quote e.date) (o.counted e.date) e.date (Rl.person dead) = some (x', ops))
    (c : GainsCorr Rl year s4.g.tallies.gains s4.g.tallies.rows g.register) :
    GainsCorr Rl year s5.g.tallies.gains s5.g.tallies.rows x'.register := by
  obtain ⟨hdl, hrange⟩ := din.pre ev din.told
  have hlen : da.quote.val.length = 2 := by simp
  obtain ⟨q0, q1, hq⟩ : ∃ q0 q1, da.quote.val = [q0, q1] := by
    rcases hv : da.quote.val with _ | ⟨q0, _ | ⟨q1, _ | ⟨x, t⟩⟩⟩ <;> simp [hv] at hlen
    exact ⟨q0, q1, rfl⟩
  obtain ⟨hp0, hp1⟩ := hrange q0 q1 hq
  have hb := Lots.inheritingBequest (W := W) (Z := Z) Rl pool
  obtain ⟨g0, l1, h0, i1⟩ := hb.pass s4.lots s4.inv 0#usize ev.decedent ev.deemed q0 (by simp) hdl hp0
  obtain ⟨g1, l2, h1, -⟩ := hb.pass l1 i1 1#usize ev.decedent ev.deemed q1 (by simp) hdl (hp1 g0 l1 h0)
  have hcell : ∀ i j, Year.cell s5.g.tallies.gains i j = if i = dead.val ∧ j = 2 then
      clampV (clampV (Year.cell s4.g.tallies.gains dead.val 2 + g0.val) + g1.val)
      else Year.cell s4.g.tallies.gains i j := by
    unfold deathPhase at hs5
    obtain ⟨out, hpass, h2⟩ := bind_returned hs5
    obtain ⟨out', hout, hpost⟩ := spec_ok_val (Closes.ledger_pass_death_spec Lots.inheritingBI s4.g.who
      s4.g.tallies.gains s4.lots da.month ev da.quote hdl q0 q1 hq g0 g1 l1 l2 h0 h1)
    rw [din.told, hout] at hpass
    have := Result.ok_injective hpass
    subst this
    obtain ⟨-, -, -, -, -, hc⟩ := hpost
    obtain ⟨-, p, -, hg, -, -⟩ := finish_spec h2
    intro i j
    rw [hg]
    have := hc i j
    rw [din.decedent] at this
    exact this
  obtain ⟨after, ops', hd', ⟨changes, -, each, -⟩, -⟩ := g.die_spec law (o.quote e.date) (o.counted e.date)
    e.date (Rl.person dead)
  rw [hd] at hd'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hd')
  have hr5 := TieRows.deathPhase_rows hs5
  simp only [TieRows.deathKept, Prod.mk.injEq] at hr5
  rw [hr5.1]
  exact GainsCorr.death dead g0.val g1.val c hcell (din.fits q0 q1 g0 g1 l1 l2 hq h0 h1)
    (Tie.deemed_residual Rl pool din rep nodeem counts countries hq h0 h1 hd) (Household.dieWith_sold _ _ _ _ _ _ hd)
    fun p => by obtain ⟨added, h, -⟩ := each Rl.canada p; exact ⟨added, h⟩

end Death

/-! ## 3. What the engine reads -/

section Read

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec]

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- **What the tallies hold beyond the rows is what the records realized beyond the sales**: when the
tallies stand for the year and its sums fit a tally, each owner's US tally of each term less that term's
rows' US gains is what their US record holds beyond their sales in the year, nothing, and their Canadian
tally less the rows' Canadian gains is what their Canadian record realized beyond their sales in the
year: the gains deemed at a death. -/
theorem residual_read {Rl : Reading J P Sec N} {Y : TaxYear} {g : Array (Array I64 3#usize) 2#usize}
    {rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize}
    {r : Books.Register J P (Fin N) Sec W} (c : GainsCorr Rl Y g rows r) (f : YearFits Rl Y r) (k : ℕ) (hk : k < 2) :
    (∀ t, t < 2 → Year.cell g k t - colSum 0 (Year.rowsOf rows k t) =
      TieBasket.residual r Rl.us (Rl.who k) Rl.taxable Y.year) ∧
    Year.cell g k 2 - (colSum 1 (Year.rowsOf rows k 0) + colSum 1 (Year.rowsOf rows k 1)) =
      TieBasket.residual r Rl.canada (Rl.who k) Rl.taxable Y.year :=
  ⟨fun t ht => by rw [(c.2.2 f k hk).1 t ht, c.2.1]; ring, by rw [(c.2.2 f k hk).2]; ring⟩

end Read

end Merrillfront.Simulator.Ledger.TieGains
