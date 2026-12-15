"""Bounded proposal schedule, separate from authoritative household selection.

The numerical worker supplies eligibility and marked values. This schedule is
declared before seeing simulated outcomes; it cannot fit proposals to holdout.
"""

def schedule(eligible):
    """No convenience bonus or inferred dollar diversification value."""
    import math
    if len({x['symbol'] for x in eligible}) != len(eligible) or any(
            not x['symbol'] or not math.isfinite(x['value_usd']) or x['value_usd'] < 0
            for x in eligible):
        raise ValueError('Invalid worker eligibility facts')
    largest = [x['symbol'] for x in sorted(eligible, key=lambda x: (-x['value_usd'], x['symbol']))]
    smallest = [x['symbol'] for x in sorted(eligible, key=lambda x: (x['value_usd'], x['symbol']))]
    return [('allocation_only', True, ()), ('largest_name', False, largest[:1]),
            ('largest_three', False, largest[:3]), ('small_positions', False, smallest[:12])]


def lot_neighbors(request, source_id, restricted=(), *, refine=False, limit=4):
    """Same securities/amounts, alternative source lots; no tax-value formula.

    Basis and age orderings only propose baskets. Native household outcomes
    choose between them. Refinement moves one symbol at a time around the
    native screen's incumbent. Neither function receives holdout outcomes.
    """
    import copy
    import math
    lots = request['lots']
    source = next(c for c in request['candidates'] if c['id'] == source_id)
    fractions = {s['lot']: s['fraction'] for s in source['sales']}
    totals = {}
    for i, fraction in fractions.items():
        totals[lots[i]['symbol']] = totals.get(lots[i]['symbol'], 0) + lots[i]['value_usd']*fraction
    def signature(c):
        return tuple(sorted((s['lot'], round(s['fraction'], 10)) for s in c['sales']))
    seen = {signature(c) for c in request['candidates'] if c['buys'] == source['buys']}
    out = []
    symbols = sorted(totals, key=lambda s: (-totals[s], s))
    rules = [('us_basis', lambda i: -lots[i]['basis_usd']/lots[i]['value_usd']),
             ('ca_basis', lambda i: -lots[i]['basis_cad']/lots[i]['value_usd']),
             ('oldest', lambda i: lots[i]['acquired']),
             ('newest', lambda i: tuple(-ord(c) for c in lots[i]['acquired']))]
    groups = [[s] for s in symbols] if refine else [symbols]
    for group in groups:
        for rule, key in rules:
            sales = dict(fractions)
            for symbol in group:
                available = [i for i, lot in enumerate(lots) if lot['symbol']==symbol and i not in restricted]
                remaining = totals[symbol]
                for i, lot in enumerate(lots):
                    if lot['symbol']==symbol:
                        sales.pop(i, None)
                for i in sorted(available, key=lambda i: (key(i), i)):
                    amount = min(remaining, lots[i]['value_usd'])
                    if amount > 1e-8:
                        sales[i] = amount/lots[i]['value_usd']
                        remaining -= amount
                if not math.isclose(remaining, 0, abs_tol=.005):
                    break
            else:
                candidate = copy.deepcopy(source)
                candidate['sales'] = [dict(lot=i, fraction=f) for i,f in sorted(sales.items())]
                # The broker verifier will book fees for the substituted lots.
                candidate.pop('fee_breakdown', None)
                sig = signature(candidate)
                if sig not in seen:
                    seen.add(sig)
                    candidate['id'] = f'lot_{"refine" if refine else "initial"}_{len(out)+1}_{rule}'
                    out.append(candidate)
                    if len(out)>=limit:
                        return out
    return out
