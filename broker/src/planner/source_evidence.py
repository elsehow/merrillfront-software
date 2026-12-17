"""Check position evidence for an already assembled portfolio."""
from dataclasses import replace

from .merrillfront_facts import read_native


def apply_position_evidence(portfolio, positions, evidence_path):
    warnings = read_native('position-evidence', positions, evidence_path, '-', body=dict(
        export_date=portfolio.export_date.isoformat() if portfolio.export_date else None,
        lots=[dict(symbol=lot.symbol, quantity=str(lot.quantity), cost_basis=str(lot.cost_basis))
              for lot in portfolio.lots],
        data_warnings=list(portfolio.data_warnings),
    ))
    return replace(portfolio, data_warnings=tuple(warnings))
