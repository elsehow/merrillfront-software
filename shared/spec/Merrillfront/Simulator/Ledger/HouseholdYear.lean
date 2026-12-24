module

public import Merrillfront.Simulator.Ledger.ShellAssessor
public import Merrillfront.Simulator.Ledger.TieGains
public import Merrillfront.Simulator.Ledger.RealSales

/-!
# The household's year, as the forecast's law reads it

The specification's household keeps its records as they were made; the forecast's law of a year reads
them as the engine's year (`AccountYear`). This file says how (`householdYear`), and proves that the
year the shell's assessor reads at a close is that year, but for the order of each owner's sales
(`shell_year`), an order the engine does not read (`alike_figures`, from `Returns.of_perm`).

* Section 1: two years alike but for the order of each owner's sales (`Alike`) give the engine the same
  input but for that order (`toInput_alike`), so the same five figures and the same carries
  (`alike_figures`), under the forecast's law of each year and number of filers (`ForecastLaw`).
* Section 2: the household's year (`householdYear`). Each owner's figures are the household's records of
  the year as the readings read them, the same readings the correspondences use (`Tie.FigureCorr`,
  `Tie.PayoutCorr`); their gains the household's taxable sales of the year and what its Canadian record
  realized beyond them (`TieGains.Tallied`); their sales those sales' rows at their real gains
  (`TieRows.RowsCorr`, `Year.realTerm`); what they carry in the household's carry (`CarryN`). The run
  gives the rest (`Run`, class (a)): the two owners, the readings, each owner's birth date and the date
  of their death, each year's price level, the rate and Canada's table of each year. Who has died is the
  household's own record (`Facts.member`); when, the run's date of the death, read for the years from
  the death's on only, so that no year is assessed on a death after it and no month on a death to come.
* Section 3: the shell's year is the household's (`shell_year`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.HouseholdYear

open Merrillfront Merrillfront.Law Merrillfront.Law.Engine Merrillfront.Law.RustTaxes
open Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.AccountReturn
  Merrillfront.Simulator.Ledger.ForecastTax Merrillfront.Simulator.Ledger.ShellAssessor

/-! ## 1. A year up to the order of each owner's sales -/

/-- An owner's year without their sales. -/
def strip (o : AccountOwner) : AccountOwner := { o with sales := [] }

/-- A year with other owners. -/
def withOwners (Y : AccountYear) (os : List AccountOwner) : AccountYear := { Y with owners := os }

/-- **Two years alike but for the order of each owner's sales.** -/
def Alike (Y Y' : AccountYear) : Prop :=
  Y' = withOwners Y Y'.owners ∧
    List.Forall₂ (fun o o' => strip o' = strip o ∧ o.sales.Perm o'.sales) Y.owners Y'.owners

/-- **The forecast's law of each year**, as a function of the year and of the number of filers: the US
figures of the year and each country's treatment of it. -/
structure ForecastLaw where
  us : TaxYear → taxes.us.Figures
  ust : (yr : TaxYear) → (n : ℕ) → TaxTreatment yr (Fin n) Wrapper Status US.Rates
  ca : (yr : TaxYear) → (n : ℕ) → TaxTreatment yr (Fin n) Wrapper Status Canada.Rates

/-- What the forecast's household gives an engine input (`AccountYear.given`, read off the input). -/
def givenOf (e : Input) (joint : TaxYear → Bool) : Given (Fin e.people) ℕ :=
  { facts := e.facts, born := e.born, wrapper := e.wrapper, joint, claims := e.claims,
    usShort := fun _ p => (e.usShortGain p : ℤ) - e.usShortLoss p }

theorem given_eq (Y : AccountYear) (us : US.Figures) (joint : TaxYear → Bool) :
    Y.given us joint = givenOf (Y.toInput us) joint := by
  unfold AccountYear.given givenOf
  congr 1
  funext _ p
  exact (Int.toNat_sub_toNat_neg _).symm

/-- The year's household's election to file jointly, as the ledger reads it: in the years before
which no owner died. -/
def jointOf (Y : AccountYear) : TaxYear → Bool := fun T => Y.bothBefore T.year

/-- The engine's assessments of an input, with and without its gains, under the forecast's law. -/
def pairOf (L : ForecastLaw) (joint : TaxYear → Bool) (e : Input) :
    Engine.Assessed (Fin e.people) × Engine.Assessed (Fin e.people) :=
  (e.assess (givenOf e joint) (L.ust e.year e.people) (L.ca e.year e.people),
    e.withoutCapital.assess (givenOf e joint).withoutShort (L.ust e.year e.people) (L.ca e.year e.people))

/-- **The forecast's five figures of a year** (`ForecastTax.assessed`, under the forecast's law). -/
def figuresOf (L : ForecastLaw) (Y : AccountYear) : ℤ × ℤ × ℤ × ℕ × ℕ :=
  Y.assessment (pairOf L (jointOf Y) (Y.toInput (figures (L.us ⟨Y.year⟩)))).1
    (pairOf L (jointOf Y) (Y.toInput (figures (L.us ⟨Y.year⟩)))).2

/-- **What each owner keeps of a year**, under the forecast's law (`AccountYear.kept`). -/
def keptBy (L : ForecastLaw) (Y : AccountYear) : List (ℕ × ℕ × ℕ × ℕ) :=
  Y.kept (pairOf L (jointOf Y) (Y.toInput (figures (L.us ⟨Y.year⟩)))).1

theorem figuresOf_eq (L : ForecastLaw) (Y : AccountYear) :
    figuresOf L Y = Merrillfront.Simulator.Ledger.ForecastTax.assessed Y (L.us ⟨Y.year⟩) (jointOf Y)
      (L.ust (Y.toInput (figures (L.us ⟨Y.year⟩))).year (Y.toInput (figures (L.us ⟨Y.year⟩))).people)
      (L.ca (Y.toInput (figures (L.us ⟨Y.year⟩))).year (Y.toInput (figures (L.us ⟨Y.year⟩))).people) := by
  unfold figuresOf Merrillfront.Simulator.Ledger.ForecastTax.assessed pairOf
  rw [given_eq]

theorem keptBy_eq (L : ForecastLaw) (Y : AccountYear) :
    keptBy L Y = Y.kept ((Y.toInput (figures (L.us ⟨Y.year⟩))).assess (Y.given (figures (L.us ⟨Y.year⟩)) (jointOf Y))
      (L.ust (Y.toInput (figures (L.us ⟨Y.year⟩))).year (Y.toInput (figures (L.us ⟨Y.year⟩))).people)
      (L.ca (Y.toInput (figures (L.us ⟨Y.year⟩))).year (Y.toInput (figures (L.us ⟨Y.year⟩))).people)) := by
  unfold keptBy pairOf
  rw [given_eq]

theorem forall₂_filter {R : AccountOwner → AccountOwner → Prop} {p : AccountOwner → Bool}
    (hp : ∀ a b, R a b → p a = p b) :
    ∀ {l l' : List AccountOwner}, List.Forall₂ R l l' → List.Forall₂ R (l.filter p) (l'.filter p)
  | [], [], .nil => .nil
  | a :: l, b :: l', .cons hab rest => by
    simp only [List.filter_cons, hp a b hab]
    split
    · exact .cons hab (forall₂_filter hp rest)
    · exact forall₂_filter hp rest

theorem forall₂_map_strip {P : List StockSales.Disposition → List StockSales.Disposition → Prop} :
    ∀ {l l' : List AccountOwner}, List.Forall₂ (fun o o' => strip o' = strip o ∧ P o.sales o'.sales) l l' →
      l'.map strip = l.map strip
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hab rest => by
    simp only [List.map_cons, hab.1, forall₂_map_strip rest]

theorem finRange_flatMap_cast {α : Type} {m m' : ℕ} (h : m = m') (g : Fin m' → List α) :
    (List.finRange m).flatMap (fun p => g (p.cast h)) = (List.finRange m').flatMap g := by
  subst h
  rfl

theorem pay_cast (Y : AccountYear) {n n' : ℕ} (h : n = n') (p : Fin n) (amount place : ℕ) (flow : Flow ℕ Item) :
    (Y.pay p amount place flow).map (castPayment h) = Y.pay (p.cast h) amount place flow := by
  unfold AccountYear.pay
  split <;> rfl

theorem payments_cast (Y : AccountYear) {n n' : ℕ} (h : n = n') (p : Fin n) (o : AccountOwner) :
    (Y.payments p o).map (castPayment h) = Y.payments (p.cast h) o := by
  simp only [AccountYear.payments, AccountYear.income, List.map_append, pay_cast]

theorem spouse_cast (Y : AccountYear) {n n' : ℕ} (h : n = n') (p : Fin n) (o other o' other' : AccountOwner)
    (ho : Y.diedOn o' = Y.diedOn o) (hother : Y.diedOn other' = Y.diedOn other) :
    castOpt h (Y.spouse p o other) = Y.spouse (p.cast h) o' other' := by
  subst h
  unfold AccountYear.spouse
  simp only [ho, hother, castOpt_rfl, Fin.cast_eq_self]

/-- **Years alike but for the order of the sales give the engine one input but for that order.** -/
theorem toInput_alike (us : US.Figures) {Y Y' : AccountYear} (a : Alike Y Y') :
    ∃ hn : (Y.toInput us).people = (Y'.toInput us).people,
      Y'.toInput us = { Y.toInput us with sales := fun p => (Y'.toInput us).sales (p.cast hn) } ∧
      ∀ p, ((Y.toInput us).sales p).Perm ((Y'.toInput us).sales (p.cast hn)) := by
  obtain ⟨eY, F⟩ := a
  generalize hos : Y'.owners = os' at eY F
  subst eY
  set Y2 := withOwners Y os' with hY2
  have hf : ∀ a b : AccountOwner, (strip b = strip a ∧ a.sales.Perm b.sales) → Y.files a = Y2.files b := by
    intro a b hab
    show a.died.all (Y.year ≤ ·.year) = b.died.all (Y.year ≤ ·.year)
    rw [show b.died = (strip b).died from rfl, hab.1]
    rfl
  have F2 : List.Forall₂ (fun o o' => strip o' = strip o ∧ o.sales.Perm o'.sales) Y.filers Y2.filers :=
    forall₂_filter (p := Y.files) (fun a b hab => (hf a b hab)) F
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp F2
  have hn : (Y.toInput us).people = (Y2.toInput us).people := hlen
  have key : ∀ {β : Type} (F : AccountOwner → β), (∀ o, F (strip o) = F o) → ∀ (i : ℕ) (h1 : i < Y.filers.length)
      (h2 : i < Y2.filers.length), F (Y2.filers[i]'h2) = F (Y.filers[i]'h1) := by
    intro β F hF i h1 h2
    have e := (hget i h1 h2).1
    simp only [List.get_eq_getElem] at e
    rw [← hF, e, hF]
  have yo : os'.map strip = Y.owners.map strip := forall₂_map_strip F
  have hany : ∀ g : AccountOwner → Bool, (∀ o, g (strip o) = g o) → os'.any g = Y.owners.any g := by
    intro g hg
    have e1 := List.any_map (l := os') (f := strip) (p := g)
    have e2 := List.any_map (l := Y.owners) (f := strip) (p := g)
    rw [yo] at e1
    have e3 := e1.symm.trans e2
    have hc : g ∘ strip = g := funext hg
    rwa [hc] at e3
  have hsp : ∀ p : Fin Y.filers.length,
      castOpt hn (Y.spouse p (Y.filers[p.val]'p.isLt) (Y.filers[Y.filers.length - 1 - p.val]'(by omega))) =
        Y2.spouse (p.cast hn) (Y2.filers[p.val]'(hlen ▸ p.isLt))
          (Y2.filers[Y2.filers.length - 1 - p.val]'(by omega)) := by
    intro p
    have e := key Y.diedOn (fun _ => rfl) (Y.filers.length - 1 - p.val) (by omega) (by omega)
    refine spouse_cast Y hn p _ _ _ _ (key Y.diedOn (fun _ => rfl) p.val p.isLt (hlen ▸ p.isLt)) ?_
    rw [← e]
    simp only [← hlen]
  refine ⟨hn, ?_, fun p => by
    exact (hget p.val p.isLt (by rw [← hlen]; exact p.isLt)).2⟩
  symm
  refine input_ext (e := { Y.toInput us with sales := fun p => (Y2.toInput us).sales (p.cast hn) })
    (e' := Y2.toInput us) hn rfl ?facts (fun p => (key (·.born) (fun _ => rfl) p.val p.isLt (hlen ▸ p.isLt)).symm)
    ?wrapper ?joint ?jointBefore (fun _ => rfl) ?usView ?canadaView rfl rfl rfl rfl ?paid
    (fun p => (key (fun o => Y.record o.usLong p.val) (fun _ => rfl) p.val p.isLt (hlen ▸ p.isLt)).symm)
    (fun _ => rfl) (fun _ => rfl)
    (fun p => (key (fun o => o.usShort.toNat) (fun _ => rfl) p.val p.isLt (hlen ▸ p.isLt)).symm)
    (fun p => (key (fun o => (-o.usShort).toNat) (fun _ => rfl) p.val p.isLt (hlen ▸ p.isLt)).symm)
    (fun p => (key (fun o => Y.record (Y.gainAt o.canadaGain) p.val) (fun _ => rfl) p.val p.isLt
      (hlen ▸ p.isLt)).symm)
    (fun _ => rfl)
    (fun p => (key Y.carried (fun _ => rfl) p.val p.isLt (hlen ▸ p.isLt)).symm)
    (fun p => (key (·.withheld) (fun _ => rfl) p.val p.isLt (hlen ▸ p.isLt)).symm)
  case wrapper => simp only [AccountYear.toInput]; rw [hlen]
  case joint => simp only [AccountYear.toInput]; rw [hlen]
  case jointBefore =>
    have ey : Y2.year = Y.year := rfl
    simp only [AccountYear.toInput]
    rw [hlen, show Y2.owners = os' from hos, ey, hany _ (fun _ => rfl)]
  case facts =>
    intro p
    simp only [castFacts, AccountYear.toInput]
    congr 1
    · exact congrArg (fun d : Option Date => d.all (Y.year < ·.year))
        (key Y.diedOn (fun _ => rfl) p.val p.isLt (hlen ▸ p.isLt)).symm
    · exact hsp p
  case usView =>
    intro p
    simp only [castLegal, AccountYear.toInput]
    congr 1
    exact hsp p
  case canadaView =>
    intro p
    simp only [castLegal, AccountYear.toInput]
    congr 1
    exact hsp p
  case paid =>
    show ((List.finRange Y.filers.length).flatMap fun p => Y.payments p Y.filers[p]).map (castPayment hlen) =
      (List.finRange Y2.filers.length).flatMap fun p => Y2.payments p Y2.filers[p]
    rw [List.map_flatMap]
    simp only [payments_cast]
    rw [← finRange_flatMap_cast hlen]
    congr 1
    funext p
    exact (key (Y.payments (p.cast hlen)) (fun _ => rfl) p.val p.isLt (hlen ▸ p.isLt)).symm

theorem alike_at {os os' : List AccountOwner} (yo : os'.map strip = os.map strip) (g : AccountOwner → Bool)
    (hg : ∀ o, g (strip o) = g o) (i : ℕ) : (os'[i]?).any g = (os[i]?).any g ∧ (os'[i]?).all g = (os[i]?).all g := by
  have e := congrArg (·[i]?) yo
  simp only [List.getElem?_map] at e
  cases h1 : os'[i]? <;> cases h2 : os[i]? <;> rw [h1, h2] at e <;>
    simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at e
  · exact ⟨rfl, rfl⟩
  · rename_i a b
    simp only [Option.any_some, Option.all_some]
    rw [← hg a, ← hg b, e]
    exact ⟨rfl, rfl⟩

/-- **The engine does not read the order of an input's sales.** -/
theorem pair_perm (L : ForecastLaw) (joint : TaxYear → Bool) (e : Input) (σ : Fin e.people → List StockSales.Disposition)
    (h : ∀ p, (e.sales p).Perm (σ p)) : pairOf L joint { e with sales := σ } = pairOf L joint e := by
  unfold pairOf
  congr 1
  show e.settle (L.ca e.year e.people).rates (Returns.of (givenOf e joint) (L.ust e.year e.people) (L.ca e.year e.people)
      e.paid e.usGains e.canadaGains σ e.carried) =
    e.settle (L.ca e.year e.people).rates (Returns.of (givenOf e joint) (L.ust e.year e.people) (L.ca e.year e.people)
      e.paid e.usGains e.canadaGains e.sales e.carried)
  rw [Returns.of_perm (sales := σ) (sales' := e.sales) (h := fun p => (h p).symm)]

/-- **Years alike but for the order of the sales have the same five figures and carries** under the
forecast's law. -/
theorem alike_figures (L : ForecastLaw) {Y Y' : AccountYear} (a : Alike Y Y') :
    figuresOf L Y' = figuresOf L Y ∧ keptBy L Y' = keptBy L Y := by
  obtain ⟨hn, he, hp⟩ := toInput_alike (figures (L.us ⟨Y.year⟩)) a
  obtain ⟨eY, F⟩ := a
  generalize hos : Y'.owners = os' at eY F
  subst eY
  have yo : os'.map strip = Y.owners.map strip := forall₂_map_strip F
  have hl : os'.length = Y.owners.length := by
    have := congrArg List.length yo
    simpa only [List.length_map] using this
  have hfa : (withOwners Y os').filesAt = Y.filesAt := funext fun i => (alike_at yo Y.files (fun _ => rfl) i).1
  have hal : (withOwners Y os').aliveAt = Y.aliveAt := funext fun i => (alike_at yo _ (fun _ => rfl) i).2
  have hj : jointOf (withOwners Y os') = jointOf Y := by
    funext T
    unfold jointOf AccountYear.bothBefore
    have e1 := List.all_map (l := os') (f := strip) (p := fun o => o.died.all (T.year ≤ ·.year))
    have e2 := List.all_map (l := Y.owners) (f := strip) (p := fun o => o.died.all (T.year ≤ ·.year))
    rw [yo] at e1
    exact e1.symm.trans e2
  have hfil : (withOwners Y os').filing = Y.filing := by
    unfold AccountYear.filing
    rw [hfa]
    show (List.range os'.length).filter _ = _
    rw [hl]
  unfold figuresOf keptBy
  rw [hj]
  show (withOwners Y os').assessment (pairOf L (jointOf Y) ((withOwners Y os').toInput (figures (L.us ⟨Y.year⟩)))).1
      (pairOf L (jointOf Y) ((withOwners Y os').toInput (figures (L.us ⟨Y.year⟩)))).2 = _ ∧
    (withOwners Y os').kept (pairOf L (jointOf Y) ((withOwners Y os').toInput (figures (L.us ⟨Y.year⟩)))).1 = _
  rw [he, pair_perm L _ _ _ hp]
  constructor
  · unfold AccountYear.assessment
    rw [hfil]
  · unfold AccountYear.kept AccountYear.rank AccountYear.keptOf
    rw [hfa, hal]
    show (List.range os'.length).map _ = _
    rw [hl]
    rfl

/-! ## 2. The household's year -/

theorem realTerm_cons (long : Bool) (level fx : ℕ) (r : List ℤ) (l : List (List ℤ)) :
    Year.realTerm long level fx (r :: l) =
      (Year.realTerm long level fx [r]).bind fun x => (Year.realTerm long level fx l).map (x ++ ·) :=
  Year.realTerm_append long level fx [r] l

/-- **Rows told in another order are the same sales in another order.** -/
theorem realTerm_perm (long : Bool) (level fx : ℕ) {l l' : List (List ℤ)} (p : l.Perm l') :
    ∀ {t}, Year.realTerm long level fx l = some t → ∃ t', Year.realTerm long level fx l' = some t' ∧ t.Perm t' := by
  induction p with
  | nil => intro t h; exact ⟨t, h, .refl _⟩
  | @cons x l₁ l₂ _ ih =>
    intro t h
    rw [realTerm_cons] at h ⊢
    cases hx : Year.realTerm long level fx [x] <;>
      simp only [hx, Option.bind_none, Option.bind_some, reduceCtorEq] at h ⊢
    cases hl : Year.realTerm long level fx l₁ <;>
      simp only [hl, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h
    obtain ⟨t', ht', hp⟩ := ih hl
    subst h
    exact ⟨_, by rw [ht']; rfl, hp.append_left _⟩
  | swap x y l =>
    intro t h
    rw [realTerm_cons long level fx y (x :: l), realTerm_cons long level fx x l] at h
    rw [realTerm_cons long level fx x (y :: l), realTerm_cons long level fx y l]
    cases hx : Year.realTerm long level fx [x] <;> cases hy : Year.realTerm long level fx [y] <;>
      cases hl : Year.realTerm long level fx l <;>
      simp only [hx, hy, hl, Option.bind_none, Option.bind_some, Option.map_none, Option.map_some,
        reduceCtorEq, Option.some.injEq] at h ⊢
    subst h
    refine ⟨_, rfl, ?_⟩
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := _) (l₂ := _)).append_right _
  | trans _ _ ih1 ih2 =>
    intro t h
    obtain ⟨t1, h1, p1⟩ := ih1 h
    obtain ⟨t2, h2, p2⟩ := ih2 h1
    exact ⟨t2, h2, p1.trans p2⟩

/-- A sale as the engine reads it, from its row. -/
def dispOf (x : ℤ × ℤ × ℤ × Option ℕ × Bool × ℕ) : StockSales.Disposition :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩

theorem disposition_sale (s : books.taxes.returns.sales.Sale) : disposition (Bridge.sale s) = dispOf (Year.engineRow s) :=
  rfl

/-- **An owner's year in real cents, from its nominal figures** (`AccountReturn.ownerOf`, read off the
arrays): the pay in each currency, the payout tallies (dividends, interest), the leave figures, the
benefit figures (CPP, OAS, Social Security, governmental plan), the gain tallies (US short, US long,
Canadian), the carried losses (US short, US long, Canadian), the Canadian withholding, the Canadian tax
owing, and the sales. -/
def ownerN (level fx : ℕ) (born : books.taxes.Date) (died : Option books.taxes.Date)
    (pay0 pay1 div int lv0 lv1 b0 b1 b2 b3 : ℕ) (g0 g1 g2 : ℤ) (k0 k1 k2 held owing : ℕ)
    (sales : List StockSales.Disposition) : Option AccountOwner := do
  let w0 ← Year.deflateU pay0 level
  let w1 ← Year.deflateU pay1 level
  let interest ← payoutV int level fx
  let dividends ← payoutV div level fx
  let parental ← Year.deflateU lv0 level
  let topUp ← Year.deflateU lv1 level
  let social ← Year.deflateU b2 level
  let cpp ← Year.deflateU b0 level
  let oas ← Year.deflateU b1 level
  let governmental ← Year.deflateU b3 level
  let usShort ← Year.deflate g0 level
  let usLong ← Year.deflate g1 level
  let canadaGain ← Year.deflate g2 level
  let shortLoss ← Year.deflateU k0 level
  let longLoss ← Year.deflateU k1 level
  let canadaLoss ← Year.deflateU k2 level
  let held' ← Year.deflateU held level
  let owed ← Year.deflateU owing level
  some ⟨RustTaxes.date (Bridge.date born), (died.map Bridge.date).map RustTaxes.date, (w0, w1), interest,
    dividends, parental, topUp, social, cpp, oas, governmental, usShort, usLong, canadaGain, shortLoss, longLoss,
    canadaLoss, held', owed, sales⟩

theorem ownerOf_eq (level fx : ℕ) (born : books.taxes.Date) (died : Option books.taxes.Date)
    (pay payouts leave : Array U64 2#usize) (benefits : Array U64 4#usize) (gains : Array I64 3#usize)
    (banks : Array U64 3#usize) (withheld : Array U64 2#usize) (owing : U64)
    (sales : alloc.vec.Vec books.taxes.returns.sales.Sale) :
    ownerOf level fx born died pay payouts leave benefits gains banks withheld owing sales =
      ownerN level fx born died pay.val[0]!.val pay.val[1]!.val payouts.val[0]!.val payouts.val[1]!.val
        leave.val[0]!.val leave.val[1]!.val benefits.val[0]!.val benefits.val[1]!.val benefits.val[2]!.val
        benefits.val[3]!.val gains.val[0]!.val gains.val[1]!.val gains.val[2]!.val banks.val[0]!.val
        banks.val[1]!.val banks.val[2]!.val withheld.val[1]!.val owing.val
        ((sales.val.map Year.engineRow).map dispOf) := by
  have : (Bridge.vmap Bridge.sale sales).val.map disposition = (sales.val.map Year.engineRow).map dispOf := by
    rw [Bridge.vmap_val, List.map_map, List.map_map]
    rfl
  unfold ownerOf ownerN
  rw [this]

/-- **The sales do not change the rest of an owner's year.** -/
theorem ownerN_sales {level fx : ℕ} {born : books.taxes.Date} {died : Option books.taxes.Date}
    {pay0 pay1 div int lv0 lv1 b0 b1 b2 b3 : ℕ} {g0 g1 g2 : ℤ} {k0 k1 k2 held owing : ℕ}
    {sales : List StockSales.Disposition} {o : AccountOwner}
    (h : ownerN level fx born died pay0 pay1 div int lv0 lv1 b0 b1 b2 b3 g0 g1 g2 k0 k1 k2 held owing sales = some o)
    (sales' : List StockSales.Disposition) :
    ownerN level fx born died pay0 pay1 div int lv0 lv1 b0 b1 b2 b3 g0 g1 g2 k0 k1 k2 held owing sales' =
      some { o with sales := sales' } := by
  have e : ∀ s, ownerN level fx born died pay0 pay1 div int lv0 lv1 b0 b1 b2 b3 g0 g1 g2 k0 k1 k2 held owing s =
      (ownerN level fx born died pay0 pay1 div int lv0 lv1 b0 b1 b2 b3 g0 g1 g2 k0 k1 k2 held owing []).map
        fun o => { o with sales := s } := by
    intro s
    unfold ownerN
    generalize Year.deflateU pay0 level = x0
    generalize Year.deflateU pay1 level = x1
    generalize payoutV int level fx = x2
    generalize payoutV div level fx = x3
    generalize Year.deflateU lv0 level = x4
    generalize Year.deflateU lv1 level = x5
    generalize Year.deflateU b2 level = x6
    generalize Year.deflateU b0 level = x7
    generalize Year.deflateU b1 level = x8
    generalize Year.deflateU b3 level = x9
    generalize Year.deflate g0 level = x10
    generalize Year.deflate g1 level = x11
    generalize Year.deflate g2 level = x12
    generalize Year.deflateU k0 level = x13
    generalize Year.deflateU k1 level = x14
    generalize Year.deflateU k2 level = x15
    generalize Year.deflateU held level = x16
    generalize Year.deflateU owing level = x17
    cases x0 <;> try rfl
    cases x1 <;> try rfl
    cases x2 <;> try rfl
    cases x3 <;> try rfl
    cases x4 <;> try rfl
    cases x5 <;> try rfl
    cases x6 <;> try rfl
    cases x7 <;> try rfl
    cases x8 <;> try rfl
    cases x9 <;> try rfl
    cases x10 <;> try rfl
    cases x11 <;> try rfl
    cases x12 <;> try rfl
    cases x13 <;> try rfl
    cases x14 <;> try rfl
    cases x15 <;> try rfl
    cases x16 <;> try rfl
    cases x17 <;> rfl
  rw [e] at h ⊢
  obtain ⟨o0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [h0]
  rfl

/-- **The household's carry, as the forecast's law reads it**: each owner's carried losses (US short, US
long, Canadian), nominal cents, then each owner's Canadian tax owing. -/
abbrev CarryN := ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)

/-- **The ledger's carry read as the household's** (`TieMonth.Carried`, the tallies' `banks` and
`canada_owing`). -/
def carryRead (c : TieMonth.Carried) : CarryN :=
  (((Tie.figureAt c.1 0 0, Tie.figureAt c.1 0 1, Tie.figureAt c.1 0 2),
    (Tie.figureAt c.1 1 0, Tie.figureAt c.1 1 1, Tie.figureAt c.1 1 2)), (c.2.val[0]!.val, c.2.val[1]!.val))

/-- Owner `i`'s carried losses in a carry. -/
def banksOf (c : CarryN) (i : Fin 2) : ℕ × ℕ × ℕ := if i.val = 0 then c.1.1 else c.1.2

/-- Owner `i`'s Canadian tax owing in a carry. -/
def owingOf (c : CarryN) (i : Fin 2) : ℕ := if i.val = 0 then c.2.1 else c.2.2

/-- **What the run gives the forecast's law besides the household** (class (a)): the ledger's two
owners as the household's persons, for the figures (`person`) and for the lots (`Rl`), the readings of
the records, the run's calendar (its start and each owner's birth date), the date of each owner's death, if
they die, each year's price level, the exchange rate each year is
read at, and Canada's table of each year. -/
structure Run (J P Sec : Type) (N : ℕ) (Item : Type) where
  person : Fin 2 → P
  R : Tie.Readings J P (Fin N) Item
  Rl : Lots.Reading J P Sec N
  calendar : books.ledger.Calendar
  death : Fin 2 → books.taxes.Date
  level : TaxYear → ℕ
  fx : TaxYear → ℕ
  canada : TaxYear → books.taxes.canada.Rates

/-- Owner `i`'s birth date. -/
def Run.born {J P Sec : Type} {N : ℕ} {Item : Type} (c : Run J P Sec N Item) (i : Fin 2) : books.taxes.Date :=
  c.calendar.born.val[i.val]'(by simpa using i.isLt)

section Household

variable {J P Sec W Status Item : Type} {N : ℕ} [DecidableEq J] [DecidableEq P] [DecidableEq Sec]

/-- **When owner `i` died, as the year `Y` reads it**: the run's date of their death, if the household
no longer counts them a member and the death is in `Y` or before; none otherwise. So a month reads only
the deaths before it, and a year none after it. -/
def diedOf (c : Run J P Sec N Item) (h : Household J P (Fin N) Sec W Status Item CarryN) (Y : TaxYear) (i : Fin 2) :
    Option books.taxes.Date :=
  if (h.facts (c.Rl.person i)).member = false ∧ (c.death i).year.val ≤ Y.year then some (c.death i) else none

/-- **The ledger dates each owner's death as the year reads it**: the days of the months it keeps
(`ledger::deaths`) are the run's dates (`diedOf`). -/
def DeathsRead (c : Run J P Sec N Item) (h : Household J P (Fin N) Sec W Status Item CarryN) (Y : TaxYear)
    (who : books.ledger.Who) : Prop :=
  ∃ died, books.ledger.deaths c.calendar who = .ok died ∧
    ∀ k : Fin 2, died.val[k.val]'(by simpa using k.isLt) = diedOf c h Y k

/-- The household's taxable sales of person `p` in the year `Y`, of term `t`, as rows. -/
abbrev rowsH (c : Run J P Sec N Item) (h : Household J P (Fin N) Sec W Status Item CarryN) (Y : TaxYear)
    (t i : ℕ) : List (List ℤ) :=
  Lots.soldRows c.Rl.us c.Rl.canada t (TieGains.yearSold c.Rl Y h.register.sold (c.Rl.who i))

/-- **Owner `i`'s sales of the year, as the engine reads them**: the household's taxable sales of the
year, short-term then long-term, each at its real gains. -/
def salesH (c : Run J P Sec N Item) (h : Household J P (Fin N) Sec W Status Item CarryN) (Y : TaxYear) (i : ℕ) :
    Option (List StockSales.Disposition) :=
  (Year.realTerm false (c.level Y) (c.fx Y) (rowsH c h Y 0 i)).bind fun a =>
    (Year.realTerm true (c.level Y) (c.fx Y) (rowsH c h Y 1 i)).map fun b => (a ++ b).map dispOf

/-- **Owner `i`'s year, as the forecast's law reads the household's records of the year `Y`.** -/
def ownerH (c : Run J P Sec N Item) (h : Household J P (Fin N) Sec W Status Item CarryN) (Y : TaxYear) (i : Fin 2) :
    Option AccountOwner :=
  (salesH c h Y i.val).bind fun s =>
    ownerN (c.level Y) (c.fx Y) (c.born i) (diedOf c h Y i)
      (Tie.paidFigure (c.R.pay 0) Y (c.person i) h.paid) (Tie.paidFigure (c.R.pay 1) Y (c.person i) h.paid)
      (Tie.receivedFigure (c.R.payout 0) Y (c.person i) h.paid)
      (Tie.receivedFigure (c.R.payout 1) Y (c.person i) h.paid)
      (Tie.paidFigure (c.R.leave 0) Y (c.person i) h.paid) (Tie.paidFigure (c.R.leave 1) Y (c.person i) h.paid)
      (Tie.paidFigure (c.R.benefit 0) Y (c.person i) h.paid + Tie.drawnFigure (c.R.drawn 0) Y (c.person i) h.paid)
      (Tie.paidFigure (c.R.benefit 1) Y (c.person i) h.paid + Tie.drawnFigure (c.R.drawn 1) Y (c.person i) h.paid)
      (Tie.paidFigure (c.R.benefit 2) Y (c.person i) h.paid + Tie.drawnFigure (c.R.drawn 2) Y (c.person i) h.paid)
      (Tie.paidFigure (c.R.benefit 3) Y (c.person i) h.paid + Tie.drawnFigure (c.R.drawn 3) Y (c.person i) h.paid)
      (Lots.colSum 0 (rowsH c h Y 0 i)) (Lots.colSum 0 (rowsH c h Y 1 i))
      (Lots.colSum 1 (rowsH c h Y 0 i) + Lots.colSum 1 (rowsH c h Y 1 i) +
        TieBasket.residual h.register c.Rl.canada (c.Rl.who i) c.Rl.taxable Y.year)
      (banksOf h.carried i).1 (banksOf h.carried i).2.1 (banksOf h.carried i).2.2
      (Tie.withheldFigure (c.R.withheld 1) Y (c.person i) h.withheld) (owingOf h.carried i) s

/-- **The household's year `Y`, as the forecast's law reads it**: both owners' years, no estate, the
run's rate of the year over the ledger's `RATE`, and Canada's table of the year. None if an amount does not deflate
within the ledger's cents or a sale's gains do not fit. -/
def householdYear (c : Run J P Sec N Item) (h : Household J P (Fin N) Sec W Status Item CarryN) (Y : TaxYear) :
    Option AccountYear := do
  let o0 ← ownerH c h Y 0
  let o1 ← ownerH c h Y 1
  some ⟨Y.year, [o0, o1], none, c.fx Y, books.postings.RATE.val, canadaRates (Bridge.rates (c.canada Y))⟩

/-! ## 3. The shell's year is the household's -/

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
theorem figureAt_at {n m : Usize} (t : Array (Array U64 n) m) (i k : ℕ) (hi : i < t.val.length) :
    Tie.figureAt t i k = ((t.val[i]'hi).val[k]!).val := by
  unfold Tie.figureAt Figures.rowsOf
  rw [getElem!_pos (List.map _ t.val) i (by simpa using hi), List.getElem_map]
  by_cases hk : k < (t.val[i]'hi).val.length
  · rw [getElem!_pos _ k (by simpa using hk), getElem!_pos _ k hk, List.getElem_map]
  · rw [getElem!_neg _ k (by simpa using hk), getElem!_neg _ k hk]
    rfl

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
theorem cell_at (g : Array (Array I64 3#usize) 2#usize) (i j : ℕ) (hi : i < g.val.length) :
    Year.cell g i j = ((g.val[i]'hi).val[j]!).val := by
  unfold Year.cell
  rw [List.getElem?_eq_getElem hi]
  simp only [Option.bind_some]
  by_cases hj : j < (g.val[i]'hi).val.length
  · rw [List.getElem?_eq_getElem hj, getElem!_pos _ j hj]
    rfl
  · rw [List.getElem?_eq_none (by omega), getElem!_neg _ j hj]
    rfl

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
theorem colSum_perm (col : ℕ) {l l' : List (List ℤ)} (p : l.Perm l') : Lots.colSum col l = Lots.colSum col l' := by
  unfold Lots.colSum
  exact (p.map _).sum_eq

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- **Owner `k`'s year in the ledger's figures**: `realOwner` of the year's ledger figures of a state
(`returnOf`), read off its tables. -/
theorem realOwner_shell (day : books.taxes.Date) (born : Array books.taxes.Date 2#usize)
    (died : Array (Option books.taxes.Date) 2#usize)
    (sales : Array (alloc.vec.Vec books.taxes.returns.sales.Sale) 2#usize) (st : books.ledger.State) (g : Array (Array I64 3#usize) 2#usize)
    (level fx : U64) (k : Fin 2) :
    realOwner (returnOf day born died sales false st g level fx) k.val =
      ownerN level.val fx.val (born.val[k.val]'(by simpa using k.isLt)) (died.val[k.val]'(by simpa using k.isLt))
        (Tie.figureAt st.pay.total k 0) (Tie.figureAt st.pay.total k 1)
        (Tie.figureAt st.tallies.payouts k 0) (Tie.figureAt st.tallies.payouts k 1)
        (Tie.figureAt st.annual.leave k 0) (Tie.figureAt st.annual.leave k 1)
        (Tie.figureAt st.annual.benefits k 0) (Tie.figureAt st.annual.benefits k 1)
        (Tie.figureAt st.annual.benefits k 2) (Tie.figureAt st.annual.benefits k 3)
        (Year.cell g k 0) (Year.cell g k 1) (Year.cell g k 2)
        (Tie.figureAt st.tallies.banks k 0) (Tie.figureAt st.tallies.banks k 1) (Tie.figureAt st.tallies.banks k 2)
        (Tie.figureAt st.annual.withheld k 1) (st.tallies.canada_owing.val[k.val]'(by simpa using k.isLt)).val
        (((sales.val[k.val]'(by simpa using k.isLt)).val.map Year.engineRow).map dispOf) := by
  rw [realOwner_at _ _ k.isLt, ownerOf_eq]
  simp (disch := simpa using k.isLt) only [figureAt_at, cell_at]
  rfl

omit [DecidableEq J] in
/-- **The year's sales as the engine reads them stand for the household's, up to order**: the
engine's rows of the year's sale rows (`Year.realSalesV`) are each owner's, and the household's taxable
sales of the year at their real gains are them, in another order. -/
theorem sales_alike (c : Run J P Sec N Item) (h : Household J P (Fin N) Sec W Status Item CarryN) (Y : TaxYear)
    (rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize) (hr : TieRows.RowsCorr c.Rl Y rows h.register.sold)
    {S : List (List (ℤ × ℤ × ℤ × Option ℕ × Bool × ℕ))} (hS : Year.realSalesV rows (c.level Y) (c.fx Y) = some S) (k : Fin 2) :
    ∃ s, salesH c h Y k.val = some s ∧ ((S[k.val]!).map dispOf).Perm s := by
  unfold Year.realSalesV at hS
  split at hS
  · rename_i a b c' d ha hb hc hd
    cases hS
    have pk : ∀ t, t < 2 → (Year.rowsOf rows k.val t).Perm (rowsH c h Y t k.val) := fun t ht =>
      hr.2 k.val t k.isLt ht
    have key : ∀ (x y : List (ℤ × ℤ × ℤ × Option ℕ × Bool × ℕ)),
        Year.realTerm false (c.level Y) (c.fx Y) (Year.rowsOf rows k.val 0) = some x →
        Year.realTerm true (c.level Y) (c.fx Y) (Year.rowsOf rows k.val 1) = some y →
        ∃ s, salesH c h Y k.val = some s ∧ ((x ++ y).map dispOf).Perm s := by
      intro x y hx hy
      obtain ⟨x', hx', px⟩ := realTerm_perm false _ _ (pk 0 (by decide)) hx
      obtain ⟨y', hy', py⟩ := realTerm_perm true _ _ (pk 1 (by decide)) hy
      refine ⟨(x' ++ y').map dispOf, ?_, (px.append py).map _⟩
      unfold salesH
      rw [hx', hy']
      rfl
    have k01 : k.val = 0 ∨ k.val = 1 := by omega
    rcases k01 with e | e
    · simp only [e] at key ⊢; exact key a b ha hb
    · simp only [e] at key ⊢; exact key c' d hc hd
  · cases hS

omit [DecidableEq J] in
/-- The dates of the figures the shell assesses are the run's. -/
theorem _root_.Merrillfront.Simulator.Ledger.ShellAssessor.ShellTold.return_dates {c : Run J P Sec N Item}
    {h : Household J P (Fin N) Sec W Status Item CarryN} {Y : TaxYear} {a : ShellArgs} {us : taxes.us.Figures}
    {canada : books.taxes.canada.Rates} (told : ShellTold a c.calendar Y us canada) {st : books.ledger.State}
    (dead : DeathsRead c h Y st.who) {estate : Bool} {gains : Array (Array I64 3#usize) 2#usize} {level fx : U64}
    {r : books.ledger.Return}
    (hr : books.ledger.year_return a.calendar st a.month estate gains level fx = .ok (.Ok r)) :
    r.born = c.calendar.born ∧ ∀ k : Fin 2, r.died.val[k.val]'(by simpa using k.isLt) = diedOf c h Y k := by
  obtain ⟨_, died, _, -, hdied, -, rfl⟩ := year_return_read hr
  obtain ⟨died', hdied', dates⟩ := dead
  rw [told.run, hdied'] at hdied
  cases Result.ok_injective hdied
  exact ⟨by rw [told.run]; rfl, dates⟩

omit [DecidableEq J] in
/-- **The year the shell's assessor reads is the household's, but for the order of the sales.** Of the
year's figures `r` of a current close of the tax year `Y` (`ledger::year_return`), with what the shell tells
its assessor (`ShellTold`, class (b)), its tables Canada's of the run, its rate the run's, and the state's
price level the run's of the year (class (a)); the state's deaths dated as the year reads them
(`DeathsRead`), its pay and income figures and payout tallies standing for the household's
records of the year (`Tie.FigureCorr`, `Tie.PayoutCorr`), its sale rows for the household's taxable
sales of the year (`TieRows.RowsCorr`), its gain tallies for those rows' gains and what the household's
Canadian record realized beyond them (`TieGains.Tallied`), and its carried losses and Canadian tax owing,
read, for the household's carry; and each owner's rows fitting a vector: when the year's ledger figures
deflate (`realYear`), the household's year does too (`householdYear`), alike but for the order of the
sales. -/
theorem shell_year (c : Run J P Sec N Item) (h : Household J P (Fin N) Sec W Status Item CarryN) (Y : TaxYear)
    (a : ShellArgs) (st : books.ledger.State) (level fx : U64) {us : taxes.us.Figures}
    {canada : books.taxes.canada.Rates} (told : ShellTold a c.calendar Y us canada) (dead : DeathsRead c h Y st.who)
    {r : books.ledger.Return}
    (hr' : books.ledger.year_return a.calendar st a.month false st.tallies.gains level fx = .ok (.Ok r)) (hca : canada = c.canada Y)
    (hfx : fx.val = c.fx Y) (hlv : level.val = c.level Y)
    (fig : Tie.FigureCorr c.person Y c.R st.pay st.annual h) (po : Tie.PayoutCorr c.person Y c.R st.tallies h)
    (hr : TieRows.RowsCorr c.Rl Y st.tallies.rows h.register.sold)
    (tal : TieGains.Tallied c.Rl Y st.tallies.gains st.tallies.rows h.register)
    (cc : carryRead (st.tallies.banks, st.tallies.canada_owing) = h.carried)
    (room : ∀ k, k < 2 → (Year.rowsOf st.tallies.rows k 0).length + (Year.rowsOf st.tallies.rows k 1).length ≤
      Usize.max)
    {Yl : AccountYear} (hY : realYear r a.canada = some Yl) :
    ∃ Yh, householdYear c h Y = some Yh ∧ Alike Yl Yh := by
  obtain ⟨day, died, sales, hday, hdied, hsales, rfl⟩ := year_return_read hr'
  obtain ⟨died', hdied', dates⟩ := dead
  rw [told.run, hdied'] at hdied
  cases Result.ok_injective hdied
  have hyear : day.year.val = Y.year := by
    rw [hday.1, told.run]; exact congrArg TaxYear.year told.dated
  have hs := Year.real_sales_spec st.tallies.rows level fx room
  rw [hsales, WP.spec_ok] at hs
  have hS := Year.got_ok hs
  rw [hlv, hfx] at hS
  have owner : ∀ k : Fin 2, ∀ o, realOwner (returnOf day a.calendar.born died sales false st st.tallies.gains level fx) k.val = some o →
      ∃ o', ownerH c h Y k = some o' ∧ strip o' = strip o ∧ o.sales.Perm o'.sales := by
    intro k o ho
    obtain ⟨s, hs', ps⟩ := sales_alike c h Y st.tallies.rows hr hS k
    rw [realOwner_shell] at ho
    have e1 : ((sales.val.map fun v => v.val.map Year.engineRow)[k.val]!) =
        (sales.val[k.val]'(by simpa using k.isLt)).val.map Year.engineRow := by
      rw [getElem!_pos _ k.val (by simpa using k.isLt), List.getElem_map]
    rw [e1] at ps
    have born : a.calendar.born.val[k.val]'(by simpa using k.isLt) = c.born k := by
      simp only [told.run]; rfl
    have hb : banksOf h.carried k = (Tie.figureAt st.tallies.banks k 0, Tie.figureAt st.tallies.banks k 1,
        Tie.figureAt st.tallies.banks k 2) := by
      rw [← cc]; fin_cases k <;> rfl
    have ho' : owingOf h.carried k = (st.tallies.canada_owing.val[k.val]'(by simpa using k.isLt)).val := by
      rw [← cc]; fin_cases k <;> simp [owingOf, carryRead, getElem!_pos]
    obtain ⟨tg, tc⟩ := tal k.val k.isLt
    have pk : ∀ t, t < 2 → (Year.rowsOf st.tallies.rows k.val t).Perm (rowsH c h Y t k.val) := fun t ht =>
      hr.2 k.val t k.isLt ht
    have g0 : Lots.colSum 0 (rowsH c h Y 0 k) = Year.cell st.tallies.gains k 0 := by
      rw [tg 0 (by decide), colSum_perm 0 (pk 0 (by decide))]
    have g1 : Lots.colSum 0 (rowsH c h Y 1 k) = Year.cell st.tallies.gains k 1 := by
      rw [tg 1 (by decide), colSum_perm 0 (pk 1 (by decide))]
    have g2 : Lots.colSum 1 (rowsH c h Y 0 k) + Lots.colSum 1 (rowsH c h Y 1 k) +
        TieBasket.residual h.register c.Rl.canada (c.Rl.who k) c.Rl.taxable Y.year = Year.cell st.tallies.gains k 2 := by
      rw [tc, colSum_perm 1 (pk 0 (by decide)), colSum_perm 1 (pk 1 (by decide))]
    rw [born, dates k] at ho
    refine ⟨{ o with sales := s }, ?_, rfl, ?_⟩
    · unfold ownerH
      rw [hs']
      simp only [Option.bind_some]
      rw [← fig.pay k 0, ← fig.pay k 1, ← po.payouts k 0, ← po.payouts k 1, ← fig.leave k 0, ← fig.leave k 1,
        ← fig.benefits k 0, ← fig.benefits k 1, ← fig.benefits k 2, ← fig.benefits k 3, g0, g1, g2, hb, ho',
        ← fig.withheld k 1, ← hlv, ← hfx]
      exact ownerN_sales ho s
    · have e := ownerN_sales ho (((sales.val[k.val]'(by simpa using k.isLt)).val.map Year.engineRow).map dispOf)
      rw [ho] at e
      have e' := congrArg AccountOwner.sales (Option.some.inj e)
      rw [e']
      exact ps
  unfold realYear at hY
  cases h0 : realOwner (returnOf day a.calendar.born died sales false st st.tallies.gains level fx) 0 with
  | none => rw [h0] at hY; cases hY
  | some o0 =>
    cases h1 : realOwner (returnOf day a.calendar.born died sales false st st.tallies.gains level fx) 1 with
    | none => rw [h0, h1] at hY; cases hY
    | some o1 =>
      rw [h0, h1] at hY
      cases hY
      obtain ⟨o0', e0, s0, p0⟩ := owner 0 o0 h0
      obtain ⟨o1', e1, s1, p1⟩ := owner 1 o1 h1
      refine ⟨⟨Y.year, [o0', o1'], none, c.fx Y, books.postings.RATE.val, canadaRates (Bridge.rates (c.canada Y))⟩,
        ?_, ?_⟩
      · unfold householdYear
        rw [e0, e1]
        rfl
      · refine ⟨?_, .cons ⟨s0, p0⟩ (.cons ⟨s1, p1⟩ .nil)⟩
        unfold withOwners
        simp only [returnOf, hyear, told.canada, hca, hfx]
        rfl

end Household

end Merrillfront.Simulator.Ledger.HouseholdYear
