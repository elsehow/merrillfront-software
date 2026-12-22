# Publishing software

Only reusable software, public documentation and invented test inputs belong in this repository or its Git history. Keep real inputs, private adapters and configuration, research notes, study outputs and supporting documents in a separate private directory. This applies to examples, screenshots, logs, commit messages and branch names too. Private-host access requires separate local authorization.

When integrating from a host that also handles private planning, start from the current public main branch in a clean checkout. Copy explicitly reviewed source paths. Review the full outgoing diff and commit list, including fixtures, templates and untracked additions, before running the locked synthetic checks and landing. Never stage a mixed workspace wholesale. Ignore rules alone cannot establish that an export is safe.

# Development boundary

Work only with reviewed software and invented inputs. Never request or import
household files, reports, credentials, original Git/task history or private study
outputs. The development execution environment must not have private-system
access. Synthetic market data does not support financial recommendations.

Run `python3 tools/check.py` before landing. Use the pinned toolchains and
locks. Keep tests bounded; full-lifetime diagnostics are separate explicit work.
Do not refresh live portfolio quotes, connect a real broker, or run private
validation here. Never reuse reserved study futures for tests or tuning.

Keep one shared Rust implementation of accounting, simulation and scoring.
Broker-specific code and household workflow live outside this repository and
call its programs. Record unsupported assumptions and failed checks honestly. A passing synthetic test is not model validation.

The owner authorized this private software repository and isolated development
VM on 2026-10-15. Publish only reviewed software and invented inputs here.
Development access does not authorize changing a private release selection.
Keep original import receipts unchanged; new reviewed exports get new receipts.

## Authorized SCHF public-reference pilot

On 2026-10-28 the owner authorized a narrow exception to the invented-input
boundary for the SCHF identity pilot in this VM. Use the already-reviewed
SCHF/VT reference artifacts and query public OpenFIGI security identifiers;
retain the public responses and new evidence receipts locally outside Git.
Only public security identifiers may be sent, never portfolio balances or
holdings files. This does not authorize private-system access, live quotes,
broker connections, paid services, credentials, or release-selection changes.
Keep current security matches distinct from issuer and historical evidence.

On 2026-10-28 the owner also authorized autonomous SCHF issuer/corporate-action
research using public issuer, exchange and reference-body sources, plus the
repeatable review workflow and bounded-uncertainty software described in chat.
Retain public source captures and actual-reference decisions outside Git; keep
tests invented. This does not select a real-account uncertainty tolerance or
authorize private validation, live quotes, brokers, credentials, paid services,
outbound messages or release changes. Source conflicts require explicit dated
evidence or a new corrected source; never erase supplied identifiers to force
a match. Unquantified derivatives and missing weights remain unsupported.

The owner authorized the five-step VT-weight rebalancing development goal on
2026-10-28, including autonomous public composition/reference research across
the already-reviewed fund universe, repeatable readiness checks and an end-to-end
invented portfolio exercise using the existing optimizer. Public research may
include official regulatory sources. The private-system boundary above remains
in force; this authorization does not select a real-account tolerance or permit
private validation in this VM.
