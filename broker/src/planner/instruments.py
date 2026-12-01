"""Instrument restrictions verified against issuer terms, not ticker guesses."""

# merrillfront/docs/usage/provisional-opening-basis.md identifies this right.
# Issuer terms: https://www.hologic.com/about/press-release/hologic-be-acquired-blackstone-and-tpg-79-share
# Preserve the broker's dated carrying value; there is no executable quote.
NON_TRADABLE = frozenset({"HOLX.CVR"})
