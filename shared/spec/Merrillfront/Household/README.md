# Household: the basket the rebalancer trades

A household asks for one basket: what to sell and buy today, given what it
holds, the cash it needs and its settings.
[`HouseholdRule.lean`](HouseholdRule.lean) states the whole rule. The proofs
beside it say that the translated Rust gives a basket only when it is right by
that rule, and that no other is (`one_answer`).

| Files | What they state of the translated Rust |
| --- | --- |
| `OneBasket.lean`, `OneBasketBand.lean`, `OneBasketCompanies.lean`, `OneBasketCash.lean` | Which lots are sold: in order, no more than needed, for the band, the companies and the cash |
| `OneBasketSheltered.lean`, `OneBasketBuys.lean` | What is bought, inside sheltered accounts and with the cash left |
| `OneBasketHoldBack.lean` | A lot that could be sold at a loss the wash-sale rules bar is held back, so no sale of the answer is at one (`second_accepted`) |
| `Broker*.lean` | The orders as booked: commissions, closing cash, limits, and the purchase and loss checks |

**Assumptions.** Prices, charges, limits and the settings of the rule come from
the caller. So do the lots and which funds are near-identical.

**What is not proved.** That a broker fills an order at the price assumed; how
source rows were grouped into lots; and that the settings are good ones.
