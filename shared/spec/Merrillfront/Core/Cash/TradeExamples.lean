module

public import Merrillfront.Core.Cash.Trades
public import Merrillfront.Core.Cash.Examples

/-!
# An invented purchase and sale in Canadian dollars

Ada pays from her purse in a joint account and receives the proceeds herself.
The two countries see different gains. All amounts are in cents.
-/

@[expose] public section

namespace Merrillfront.CashExamples

open Merrillfront Merrillfront.Cast

inductive Fund where
  | domestic
  | overseas
deriving DecidableEq, Repr

def settlement : Fund → Currency
  | .domestic => .cad
  | .overseas => .usd

/-- Ada moves C$5,000 into the empty joint account. It stays hers. -/
def moved := (TradeBooks.opening settlement
  (opening.deposit .adaOwn .cad ⟨10_000_00⟩ first).1).cashStep (.transfer .adaOwn .joint .cad ⟨5_000_00⟩)

/-- The joint account cannot spend any US dollars, even though its Canadian
dollars are worth more than a US cent. -/
example : (moved.bind fun (b, _) =>
    b.buy .joint .overseas (Date.mk 2026 3 2) 1 ⟨1⟩ second).isNone := by decide

/-- Ada pays C$5,000 for 50 shares when the dollars she gives up have risen
from US$3,650 to US$3,700. The cash is gone and the new basis is US$3,700
in one country and C$5,000 in the other. -/
def purchased := moved.bind fun (b, _) =>
  b.buy .joint .domestic (Date.mk 2026 3 2) 50 ⟨5_000_00⟩ second

example : purchased.map (fun (b, gain) =>
    ((b.funds.cash.purse .joint .cad).units, gain .dollars .ada, gain .loonies .ada,
     (b.records .dollars .ada).get (.lot .joint 0), (b.records .loonies .ada).get (.pool .domestic)))
    = some (0, 50_00, 0, some ⟨50, 3_700_00, by decide⟩, some ⟨50, 5_000_00, by decide⟩) := by decide

/-- The slot cannot be sold as a different security, or for more shares
than it holds. -/
example : (purchased.bind fun (b, _) => b.sell .joint .overseas 0 25 ⟨3_000_00⟩ third).isNone ∧
    (purchased.bind fun (b, _) => b.sell .joint .domestic 0 51 ⟨3_000_00⟩ third).isNone := by decide

/-- Selling half for C$3,000 realizes C$500 in one country. In the other,
US$2,142.90 less US$1,850 realizes US$292.90 and the Canadian dollars
received enter Ada's record at US$2,142.90. -/
def disposed := purchased.bind fun (b, _) => b.sell .joint .domestic 0 25 ⟨3_000_00⟩ third

example : disposed.map (fun (b, gain) =>
    (gain .dollars .ada, gain .loonies .ada, (b.funds.cash.purse .joint .cad).unitsOf .ada,
      (b.funds.cash.purse .joint .cad).unitsOf .ben, (b.funds.money .dollars .ada).get (.held .joint .cad)))
    = some (292_90, 500_00, 3_000_00, 0, some ⟨3_000_00, 2_142_90, by decide⟩) := by decide

end Merrillfront.CashExamples
