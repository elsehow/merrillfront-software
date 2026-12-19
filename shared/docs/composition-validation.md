# Composition and tax integration validation

The regression cases in `broker/tests/planner/test_composition_optimizer.py`
exercise the tax-aware optimizer with native company constraints:

- Equal exposure lots with different bases select the higher-basis lot.
- Equal gains with different holding periods select the long-term lot.
- A loss lot is preferred over a gain lot when its modeled harvest is valuable.
- A recent realized loss blocks buying its symbol; an incompatible company
  mandate returns infeasible instead of overriding that restriction.
- Material commissions and spreads preserve cash and company bounds through
  the whole-share buy fitter and the native emitted-trade review.
- The joint US/Canadian tax model solves with company constraints; emitted
  quantities are reassessed against the shared statutory tax implementation.
  This model reports before-credit country tax effects, not a complete combined
  household tax result.

These are bounded invented cases, not financial model validation. They do not
certify cross-account wash or superficial-loss detection, complete foreign tax
credits, future tax assumptions, or any real account's facts. A hard company
bound can force taxable sales even when they are expensive. Minimum turnover
minimizes dollar turnover, not the number of tickets.

## Exposure comparison

Compare official provider presentations on exact security identifiers,
quantities and declared rounding precision. Two presentations from one provider
corroborate parsing and consistency; they are not independent custody records.
An unchanged dated basket does not show that its weights still match the
current portfolio.

Native drift intervals depend on the retained source dates and on treating
physical stocks as the whole target. Cash, derivative notionals, corporate
actions and market movement are not measured, and must not be read as zero
error.
