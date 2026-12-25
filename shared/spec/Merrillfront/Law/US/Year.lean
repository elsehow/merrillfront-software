module

public import Merrillfront.Law.US.Return
public import Merrillfront.Law.US.StockSales
public import Merrillfront.Law.US.Carryover

/-!
# A US return for a year: what anyone asks the US

`homeTax` is the US tax on what a person was paid in the US, before any credit; `assess` is a US return, with credit for the tax they paid
abroad. Both read their members' years (`Member`) and nothing of how another country taxes them but that tax (`Foreign`).
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **What one person carries from year to year in the US**: their unused foreign tax in each separate limitation (§904(c)), and their capital
losses, short-term and long-term (§1212(b)(1)). -/
structure Carry where
  foreign : Category → Source → Carried
  losses : Losses

/-- Nothing carried. -/
def Carry.none : Carry := ⟨fun _ _ => .none, .none⟩

/-- **One person's year as the US reads it**: what they received, the gains placed in the US until the tax paid abroad on them is known; and the
unused foreign tax they carry in. -/
structure Member where
  received : Received
  foreign : Category → Source → Carried

/-- **Income tax paid abroad** on income of each kind from each source (§901(b)); that on gains under `.canada`. A levy falls on each item in
proportion to the income it is imposed on, at its amount under the foreign country's law, less the deductions that law allocates to it
(Treas. Reg. §1.904-6(a); §1.861-20(d)(1), (e)(1), (f)): for Canada, half a gain (s. 38(a)), and income from property less its s. 20(11)
deduction. A foreign credit allowed only against the tax on some of the income comes off the tax on that income ((f), last sentence). Each
levy, and each member's tax, is allocated on its own ((c)). -/
abbrev Foreign := Kind → Source → ℕ

/-! ## Before any credit -/

/-- What a US return counts of a person's income of a kind arising in the US: wages, interest and dividends, and what is included of a
distribution. -/
def Received.inUS (m : Received) (k : Kind) : ℕ :=
  m.income.amount k .us + if k = .pensions then sumOf (m.distributions.filter (·.source = .us)) Distribution.taxable else 0

/-- **The US tax a person's income of each kind arising in the US bears**, before any credit, on the return of `members`: its share by gross
income, the gains net of the losses that absorb them. A gain's is not asked: where it arises depends on the tax paid abroad on it. -/
def homeTax (y : Rates) (filing : Filing) (members : List Received) (m : Received) (k : Kind) : ℕ :=
  let t := totals members
  if k = .gains then 0 else share (regularTax y filing t) (m.inUS k) (gross filing t - t.capital.absorbed)

/-! ## Gains and losses, by where they arise -/

namespace Member

variable (m : Member) (paid : Foreign)

/-- The year's gains, long-term and short-term, before any loss. -/
def gains : ℕ := m.received.income.amount .gains .us + m.received.shortGain

/-- **Where a person's gains of the year arise** (§865(a), (g)(2)): abroad, if they live there and paid at least 10% of the gains in tax there;
otherwise in the US, from where a treaty re-sources those of someone who lives abroad.

**Simpler than the statute**, which asks this of each sale: we ask it once, of a person's gains of the year together. US tax can come out too
low when gains the other country taxes and gains it does not are realized in one year. -/
def gainsArise : Source :=
  if saleAtHome true m.received.abroad m.gains (paid .gains .canada) then (if m.received.abroad then .resourced else .us) else .canada

/-- **A person's gains and losses where each arises.** A loss, with those carried in, arises where the person lives, whatever becomes of the
gains: where a gain on the stock would have been taxed, at a highest rate of at least 10% (Treas. Reg. §1.865-2(a)(3)(i)), which we take of
any other country. -/
def sourced : StockSales.Sourced :=
  let r := m.received
  let there := fun n s => if s = m.gainsArise paid then n else 0
  let loss := r.loss + r.shortLoss + r.carried.short + r.carried.long
  ⟨there m.gains, there (r.income.amount .gains .us), if r.abroad then loss else 0, if r.abroad then 0 else loss⟩

/-- **The foreign tax on a person's income in each separate limitation** (§904(d)), that on gains where they arise. An item goes
where the US puts the income from the same sale or payment, even where the two countries' amounts differ
(Treas. Reg. §1.861-20(d)(1); a foreign gain over the US's goes with the shares' earnings, (d)(3)(i)(D), passive too). -/
def taxed (c : Category) (s : Source) : ℕ :=
  sumOf (Kind.all.filter (category · = c)) fun k =>
    if k = .gains then (if s = m.gainsArise paid then paid .gains .canada else 0) else paid k s

/-- A person's income in each separate limitation before any loss, their gains where they arise. -/
def opening (c : Category) (s : Source) : ℕ :=
  m.received.totals.foreign c s - (if c = .passive ∧ s = .us then m.gains else 0) + if c = .passive then (m.sourced paid).gain s else 0

/-- **What a return reads of a person**, with their income in each separate limitation after the return's losses, `foreign`. -/
def totals (foreign : Category → Source → ℕ) : Totals :=
  let sales := m.sourced paid
  { m.received.totals with
    foreign, preferredIn := fun c s => if c = .passive then m.received.qualified s + sales.long s else 0
    foreignLoss := sales.foreignLoss, ownGain := sales.gain .canada }

end Member

/-! ## A return -/

/-- **A US return for the year**: its members and how it is filed, its tax in parts, its adjusted gross income (§62), what the year did with
each member's carried tax in each separate limitation, and the capital losses each carries out (§1212(b)). -/
structure Assessed (Person : Type) where
  members : List Person
  filing : Filing
  owed : Owed
  agi : ℕ
  carried : List (Person × (Category → Source → Carried × Moved))
  losses : List (Person × Losses)

section
variable {Person : Type} (y : Rates) (filing : Filing) (members : List Person)

namespace Assessed

/-- What each member's year is on the return, after the losses of all of them (`StockSales.allocate`). -/
def each (of : Person → Member) (paid : Person → Foreign) : List (Person × Totals) :=
  let basis := StockSales.allocate filing (members.map fun p => ((of p).sourced (paid p), (of p).opening (paid p)))
  (members.zip basis).map fun (p, basis) => (p, (of p).totals (paid p) basis)

/-- **What the year does with each member's carried tax**, `foreign`, on a
return that reads `each` of its members so, whose limit on each separate
limitation is `limit c s` (none on income arising in the US), with each
member's tax on their income in it `paid m c s`: one member's alone
(`Carried.year`), or two spouses' on a joint return, each part of the limit by
their foreign-source taxable income (`limitShares`; `Carried.couple`). -/
def carriedOn (foreign : Person → Category → Source → Carried) (each : List (Person × Totals)) (limit : Category → Source → ℕ)
    (paid : Person → Category → Source → ℕ) : List (Person × (Category → Source → Carried × Moved)) :=
  match each with
  | [(a, _)] => [(a, fun c s => (foreign a c s).year ⟨limit c s, paid a c s⟩)]
  | [(a, t), (b, u)] =>
    let both := fun c s =>
      let shares := limitShares (limit c s) (t.foreign c s) (u.foreign c s)
      Carried.couple (foreign a c s) (foreign b c s) ⟨shares.1, paid a c s⟩ ⟨shares.2, paid b c s⟩
    [(a, fun c s => ((both c s).1.1, (both c s).2.1)), (b, fun c s => ((both c s).1.2, (both c s).2.2))]
  | _ => []

/-- **What each member carries out** of the capital losses `out` the return
carries out (§1212(b)): one member all of it; two spouses on a joint return
each their part, by their own losses (`Losses.split`). -/
def lossesOn (each : List (Person × Totals)) (out : Losses) : List (Person × Losses) :=
  match each with
  | [(a, _)] => [(a, out)]
  | [(a, t), (b, u)] => [(a, (out.split t.capital u.capital).1), (b, (out.split t.capital u.capital).2)]
  | _ => []

/-- What the return owes for the year. -/
def due (r : Assessed Person) : ℕ := r.owed.total

/-- **What it refunds of the year before's tax**: its members' unused foreign tax of the year carried back to it (§904(c); `Moved.back`), which
the year before credits. -/
def refund (r : Assessed Person) : ℕ := sumOf r.carried fun x => sumOf baskets fun b => (x.2 b.1 b.2).2.back

end Assessed

open Assessed in
/-- **A US return for the year** of the `members`, whose years are `of`: with credit for the foreign tax each `paid` (§904), and for what a
treaty has it credit each besides, `treaty`. -/
def assess (of : Person → Member) (paid : Person → Foreign) (treaty : Person → ℕ) : Assessed Person :=
  let each := each filing members of paid
  let t := (each.map (·.2)).foldr Totals.add Totals.zero
  let tax := fun p => (of p).taxed (paid p)
  let carried := carriedOn (fun p => (of p).foreign) each (basketLimit y filing t) fun p c s =>
    if s = .us then 0 else tax p c s + if s = .canada then tax p c .us else 0
  { members, filing, agi := agi filing t, carried, losses := lossesOn each (lossesOut y filing t)
    owed := owedOn y filing t (fun c s => sumOf members (tax · c s) + sumOf carried fun x => (x.2 c s).2.absorbed) (sumOf members treaty) }

/-- **What someone carries out of the year**, from its US returns: what they carried in, if they are on none. -/
def carries [DecidableEq Person] (returns : List (Assessed Person)) (p : Person) (carried : Carry) : Carry where
  foreign := ((returns.flatMap (·.carried)).find? (·.1 = p)).elim carried.foreign fun x c s => (x.2 c s).1
  losses := ((returns.flatMap (·.losses)).find? (·.1 = p)).elim carried.losses (·.2)

end

end Merrillfront.Law.US
