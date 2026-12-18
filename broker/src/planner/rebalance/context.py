"""Everything the goal checks read, loaded once per command through existing loaders.

This module adds no accounting, tax, freshness or exposure arithmetic. It only
gathers the already-validated objects the planner and the shared composition
tools produce, and derives stable fingerprints of them so a proposal can be
bound to the exact inputs it was built from.
"""
from __future__ import annotations

from dataclasses import asdict, replace
from datetime import date
from decimal import Decimal
from functools import cached_property
import hashlib
import json
from pathlib import Path
import subprocess

from ..config import load_config, load_equivalents, load_symbol_mapping
from ..loader import load_portfolio
from .workspace import Workspace, digest, file_digest, plain

LOOK_THROUGH_CLASSES = ('Equity', 'Reit')
TARGET_BASES = ('published_stock_only_v1', 'reported_stock_market_values_v1', 'published_fund')
TAX_AWARE_OBJECTIVE = 'tax_aware'
POLICY_CONFIRM_COMMAND = 'portfolio rebalance policy confirm --confirmed-by NAME --write'
IDENTITY_BASES = ('identifiers_only_v1', 'security_master_v1')
SLEEVES = ('equity', 'bond', 'reit', 'cash')
# Config fields that describe trading policy. Tax facts and file locations are
# fingerprinted by the tax and portfolio goals instead.
_NOT_POLICY = ('facts', 'data_paths', 'tax_rates', 'composition_policy_path', 'loss_carryforward_st',
               'loss_carryforward_lt', 'loss_carryforward_as_of_year', 'canada_net_capital_loss_cad',
               'canada_loss_bank_as_of_year')


def target_allocation(cfg, portfolio, mapping, name=None):
    """The lot optimizer's asset-class target, resolved as `portfolio plan` does."""
    name = name or cfg.default_allocation
    if not name or name not in cfg.allocations:
        raise ValueError(f'Unknown allocation: {name!r}. Available: {sorted(cfg.allocations)}')
    if name == 'merrillfront':
        from ..plan_allocation import target, weights
        return name, weights(target(portfolio, cfg, mapping))
    return name, cfg.allocations[name]


class Context:
    def __init__(self, workspace: Workspace, config_dir: Path, as_of: date):
        self.workspace = workspace
        self.config_dir = Path(config_dir)
        self.as_of = as_of

    # -- broker configuration and the selected report ---------------------
    @cached_property
    def cfg(self):
        return load_config(self.config_dir / 'config.yaml')

    @cached_property
    def mapping(self):
        return load_symbol_mapping(self.config_dir / 'symbol_mapping.yaml')

    @cached_property
    def equivalents(self):
        return load_equivalents(self.config_dir / 'equivalents.yaml')

    @cached_property
    def export_pair(self):
        if not self.cfg.data_paths:
            raise ValueError('config.yaml has no `facts:` block selecting the household plan and account')
        return Path(self.cfg.data_paths['positions']), Path(self.cfg.data_paths['realized'])

    @cached_property
    def portfolio(self):
        positions, realized = self.export_pair
        return load_portfolio(positions, realized, evidence_path=self.config_dir / 'source_evidence.yaml')

    @cached_property
    def held_symbols(self):
        return sorted({lot.symbol for lot in self.portfolio.lots})

    @cached_property
    def buyable_symbols(self):
        """Everything that may be bought: the benchmark fund and the rule's bond
        fund, eligible purchases, and the swap partner of any held fund."""
        swaps = {self.equivalents.get_swap_target(s) for s in self.held_symbols}
        if self.cfg.allowed_swap_funds is not None:
            swaps.intersection_update(self.cfg.allowed_swap_funds)
        funds = {(self.mandate or {}).get('target_fund'), getattr(self.cfg.rule, 'bond_fund', None)}
        return sorted(set(self.cfg.eligible_funds) | (swaps - {None}) | (funds - {None}))

    @cached_property
    def tradable_symbols(self):
        """Everything the optimizer may sell or buy."""
        return sorted(set(self.held_symbols) | set(self.buyable_symbols))

    @cached_property
    def target(self):
        return target_allocation(self.cfg, self.portfolio, self.mapping)

    # -- native executable -------------------------------------------------
    @cached_property
    def binary(self):
        from ..runtime import location
        path = location('MERRILLFRONT_BIN_DIR') / 'finplan'
        if not path.is_file():
            raise ValueError('MERRILLFRONT_BIN_DIR has no finplan executable')
        return path

    @cached_property
    def engine_id(self):
        return hashlib.sha256(self.binary.read_bytes()).hexdigest()

    @cached_property
    def software(self):
        from importlib.metadata import version
        import platform
        from ..merrillfront_facts import importer_path
        from ..merrillfront_tax import engine_revision
        from ..runtime import resources
        from ..optimizer.native import binaries

        broker = Path(__file__).resolve().parents[3]
        shared = resources()

        def source_hash(root):
            return digest({p.relative_to(root).as_posix(): file_digest(p)
                           for p in root.rglob('*.py')
                           if 'tests' not in p.relative_to(root).parts and not p.name.startswith('test_')})

        receipt = dict(finplan=self.engine_id, finplan_tax=engine_revision(),
                       broker_import=file_digest(importer_path()),
                       optimizer={p.name: file_digest(p) for p in binaries()},
                       broker_planner=source_hash(broker / 'src/planner'),
                       shared_tools=source_hash(shared / 'tools'),
                       python=platform.python_version(),
                       packages={p: version(p) for p in ('numpy',)})
        for name, root in (('broker', broker), ('shared', shared)):
            lock = root / 'uv.lock'
            if lock.is_file():
                receipt[name + '_uv_lock'] = file_digest(lock)
        manifest = broker.parent / 'installation.json'
        if broker.parent == shared.parent and manifest.is_file():
            receipt['installation_manifest'] = file_digest(manifest)
        return receipt

    @cached_property
    def security_classes(self):
        """Native asset classes for every tradable symbol; never a local guess."""
        result = subprocess.run([str(self.binary), 'classify-securities', *self.tradable_symbols],
                                capture_output=True, text=True, timeout=30)
        if result.returncode:
            raise ValueError('Native classification failed: ' + result.stderr.strip())
        classes = json.loads(result.stdout)
        if set(classes) != set(self.tradable_symbols):
            raise ValueError('Native classification did not cover every tradable symbol')
        return classes

    # -- composition inputs named by the workspace manifest ----------------
    def _shared(self):
        from ..merrillfront_trades import module
        module('composition')  # puts the installed shared tools on the import path

    def _manifest_file(self, key, what):
        path = self.workspace.location(key)
        if path is None:
            raise ValueError(f'rebalance.json does not name {what} (composition.{key})')
        if not path.exists():
            raise ValueError(f'{what} not found: {path}')
        return path

    @cached_property
    def store(self):
        self._shared()
        from tools.facts.compositions import Store
        catalog = json.loads(self._manifest_file('catalog', 'a fund composition catalog').read_text())
        store = self.workspace.location('store')
        if store is None:
            raise ValueError('rebalance.json does not name a fund composition store (composition.store)')
        return Store(store, catalog)

    @cached_property
    def composition_status(self):
        return self.store.status(self.as_of)

    @cached_property
    def master(self):
        return json.loads(self._manifest_file('security_master', 'a dated security master registry').read_text())

    @property
    def uses_registry(self):
        """True unless the owner chose exact-identifier matching, which needs no registry."""
        return (self.mandate or {}).get('identity_basis') != 'identifiers_only_v1'

    @cached_property
    def direct_rows(self):
        """Identifiers for directly held or purchasable companies, limited to tradable ones."""
        path = self.workspace.location('direct_securities')
        if path is None:
            return []
        rows = json.loads(self._manifest_file('direct_securities', 'the direct securities file').read_text())
        if not isinstance(rows, list) or any(not isinstance(r, dict) or not r.get('ticker') for r in rows):
            raise ValueError('The direct securities file must be a list of rows that each have a ticker')
        return [r for r in rows if r['ticker'] in self.tradable_symbols]

    @cached_property
    def direct_symbols(self):
        return sorted(r['ticker'] for r in self.direct_rows)

    @cached_property
    def required_funds(self):
        """Funds whose dated holdings the projection needs: every held or purchasable
        equity fund, plus the benchmark once the mandate names one. The native
        readiness check remains the authority on what is actually sufficient."""
        funds = {s for s in self.tradable_symbols
                 if s not in self.direct_symbols and self.security_classes.get(s) in LOOK_THROUGH_CLASSES}
        if self.mandate is not None:
            funds.add(self.mandate['target_fund'])
        return sorted(funds - set(self.accepted_unsourced))

    @cached_property
    def accepted_unsourced(self):
        """Held symbols the owner accepted without a source (counted as unidentified stock)."""
        return sorted(set((self.mandate or {}).get('unsourced_as_unidentified') or ()) & set(self.held_symbols))

    # -- workspace records -------------------------------------------------
    @cached_property
    def mandate(self):
        return self.workspace.current('mandate')

    @cached_property
    def policy_record(self):
        return self.workspace.current('policy')

    @property
    def policy_objective_error(self):
        record = self.policy_record
        if record is None or record.get('objective') == TAX_AWARE_OBJECTIVE:
            return None
        if record.get('objective') == 'minimum_turnover':
            return 'The selected policy uses the retired minimum_turnover objective.'
        return 'The selected policy has no supported recorded objective.'

    def require_policy_objective(self):
        message = self.policy_objective_error
        if message:
            raise ValueError(f'{message} Reconfirm the trading policy with `{POLICY_CONFIRM_COMMAND}`.')

    @cached_property
    def tax_record(self):
        return self.workspace.current('tax')

    @cached_property
    def bundle_record(self):
        return self.workspace.current('bundle')

    @cached_property
    def quotes(self):
        return self.workspace.current('quotes')

    @cached_property
    def proposal(self):
        return self.workspace.current('proposal')

    # -- effective configurations and their fingerprints -------------------
    @cached_property
    def effective_policy(self):
        name, weights = self.target
        values = {k: v for k, v in asdict(self.cfg).items() if k not in _NOT_POLICY}
        if self.cfg.allowed_swap_funds is None:
            values.pop("allowed_swap_funds")  # Preserve existing policy receipts.
        if self.cfg.rule is None:
            values.pop("rule")  # Likewise.
        values.update(
            allocation_name=name, target_allocation=weights,
            symbol_exposures={s: self.mapping.get_exposure(s) for s in self.tradable_symbols},
            equivalents={s: self.equivalents.get_swap_target(s) for s in self.tradable_symbols
                         if self.equivalents.get_swap_target(s)},
            security_classes=self.security_classes,
            additional_holdings=list(self.workspace.additional_holdings))
        return plain(values)

    @cached_property
    def effective_tax(self):
        """The authored tax configuration as the planner will read it. Observed
        year-to-date activity is reported separately and is not part of the
        fingerprint: it changes with every report without being a decision."""
        import yaml
        from ..facts import ordinary_income
        from ..tax import load_tax_profile
        from ..tax_engine import load_tax_profile as engine_profile
        facts = self.cfg.facts
        if facts is None:
            raise ValueError('config.yaml has no `facts:` block; tax facts come from the household plan')
        path = self.config_dir / 'tax_profile.yaml'
        if not path.is_file():
            raise ValueError(f'{path} is missing; write it with `portfolio rebalance tax set`')
        profile = load_tax_profile(path, facts)
        engine_profile(path, facts)  # the optimizer's reader requires an explicit filing status
        year = self.as_of.year
        return plain(dict(
            tax_profile_file=yaml.safe_load(path.read_text()) or {},
            filing_status=profile.filing_status, statutory_tables_year=profile.brackets_year,
            us_standard_deduction=profile.standard_deduction,
            niit_threshold=profile.niit_threshold, niit_rate=profile.niit_rate,
            qualified_dividends=profile.qualified_dividends,
            us_877a_exclusion=profile.us_877a_exclusion, us_877a_exclusion_year=profile.us_877a_exclusion_year,
            account=facts.account, account_owner=facts.owner, household_members=list(facts.members),
            household_ordinary_income_usd=profile.expected_salary,
            owner_ordinary_income_usd=profile.canada_salary, owner_ordinary_income_cad=profile.canada_salary_cad,
            income_streams=[dict(asdict(i), active_this_year=i.active_in(year)) for i in facts.incomes],
            us_capital_loss_carryover=dict(short_term=facts.us_carryforward_st, long_term=facts.us_carryforward_lt,
                                           as_of_year=facts.us_carryforward_as_of_year),
            canada_net_capital_loss_cad=facts.ca_net_capital_loss_cad,
            canada_loss_bank_as_of_year=facts.ca_loss_bank_as_of_year,
            optimizer_marginal_rates=dict(short_term=self.cfg.tax_rates.short_term,
                                          long_term=self.cfg.tax_rates.long_term),
            wash_sale_window_days=self.cfg.wash_sale_window_days,
            step_up_at_death=self.cfg.step_up_at_death,
            household_plan=str(facts.plan_path)))

    @cached_property
    def base_inputs(self):
        """(OptimizerInputs, joint tax model, planning warnings) from the production builder."""
        from ..planning_inputs import shared_inputs
        return shared_inputs(self.portfolio, self.cfg, self.mapping, self.equivalents,
                             self.target[1], self.config_dir)

    @cached_property
    def composition_policy(self):
        """The explicit policy the optimizer consumes, assembled from pinned records."""
        from ..optimizer import CompositionPolicy
        mandate, pinned = self.mandate, self.bundle_record
        if mandate is None or pinned is None:
            raise ValueError('A confirmed mandate and a pinned bundle are required to assemble the policy')
        return CompositionPolicy(
            bundle=pinned['bundle'], direct_rows=self.direct_rows, allocation=mandate['allocation'],
            security_classes=dict(self.security_classes), binary=self.binary, today=self.as_of,
            max_company_drift_weight=mandate['max_company_drift_weight'],
            target_fund=mandate['target_fund'], target_basis=mandate['target_basis'],
            identity_basis=mandate['identity_basis'],
            security_master=self.master if self.uses_registry else None,
            additional_holdings=self.workspace.additional_holdings,
            max_unidentified_weight=mandate.get('max_unidentified_weight'),
            max_ignored_fund_weight=mandate.get('max_ignored_fund_weight'),
            unsourced_as_unidentified=tuple(self.accepted_unsourced))

    @cached_property
    def inputs(self):
        """Production inputs plus the pinned composition policy and optional drift band."""
        self.require_policy_objective()
        base, _, _ = self.base_inputs
        record = self.policy_record or {}
        changes = dict(composition_policy=self.composition_policy)
        if record.get('drift_band') is not None:
            changes['drift_band'] = float(record['drift_band'])
        return replace(base, **changes)

    @cached_property
    def portfolio_fingerprint(self):
        return file_digest(*self.export_pair)

    def fingerprints(self):
        """Identities of every input a proposal depends on, at this evaluation date."""
        return dict(
            as_of=self.as_of.isoformat(),
            portfolio=self.portfolio_fingerprint,
            bundle=self.bundle_record['bundle']['content_sha256'],
            security_master=(self.master.get('content_sha256') or digest(self.master)) if self.uses_registry else None,
            direct_securities=digest(self.direct_rows),
            mandate=self.mandate['content_sha256'],
            tax=digest(self.effective_tax),
            policy=digest(self.effective_policy),
            objective=digest(dict(objective=(self.policy_record or {}).get('objective'),
                                  drift_band=(self.policy_record or {}).get('drift_band'))),
            quotes=self.quotes['content_sha256'],
            engine=self.engine_id, software=digest(self.software))


def decimal(value, label):
    try:
        number = Decimal(str(value))
    except ArithmeticError:
        raise ValueError(f'{label} must be a decimal number') from None
    if not number.is_finite():
        raise ValueError(f'{label} must be finite')
    return number
