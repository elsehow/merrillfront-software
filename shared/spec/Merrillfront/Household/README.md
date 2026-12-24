# Household: what a household is, and the parts of its rule

[`Spec.lean`](Spec.lean) is the household the month starts from: its books, its
register of sales and acquisitions, everyone's facts, its heirs, its plan, and
what it has paid, been assessed and carries.

The other files are the parts of the one basket the household trades. The whole
rule is [`HouseholdRule.lean`](../Simulator/Funding/HouseholdRule.lean).

| Files | What they state of the translated Rust |
| --- | --- |
| `OneBasket.lean`, `OneBasketBand.lean`, `OneBasketCompanies.lean`, `OneBasketCash.lean` | Which lots are sold: in order, no more than needed, for the band, the companies and the cash |
| `OneBasketSheltered.lean`, `OneBasketBuys.lean` | What is bought, inside sheltered accounts and with the cash left |
| `OneBasketHoldBack.lean` | A lot that could be sold at a loss the wash-sale rules bar is not sold; the loss check then refuses nothing (`never_refused`) |
| `Broker*.lean` | The orders as booked: commissions, closing cash, limits, and the purchase and loss checks |

**Assumptions.** Prices, charges, limits and the settings of the rule come from
the caller. So do the lots and which funds are near-identical.

**What is not proved.** That a broker fills an order at the price assumed; how
source rows were grouped into lots; and that the settings are good ones.
