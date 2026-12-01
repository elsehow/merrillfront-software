# Isolated remote development

The repository publication rules in `AGENTS.md` apply on every host. A private planning host keeps its additional permissions and household runbook outside the published tree.

The development VM uses a dedicated `mfdev` account. Normal SSH sessions enter
`tools/remote_session.sh`, installed root-owned at
`/usr/local/sbin/merrillfront-dev-session`. The default gateway account has no
root or Docker group membership and may invoke only that launcher through sudo.
Owner administrative recovery uses the provider control plane, outside the
development account; do not put provider credentials on the VM.

The launcher creates a system service as `mfdev`, clears inherited environment,
hides administrator homes, provides a private temporary directory, and makes the
system filesystem read-only. Only the developer home is writable. The shared
`merrillfront-dev.slice` limits all development services together to two CPUs,
6 GB maximum memory (5 GB pressure threshold), and 512 tasks. Individual sessions
expire after four hours. The VM itself has two CPUs, 8 GB RAM and 40 GB disk.
Dependency downloads and the clean repository remain reachable. The repository
SSH key is scoped to this repository only; no provider credential or SSH agent
is forwarded. Preview listeners stay on loopback.

A fresh development assistant must start here with only this repository and its
invented inputs. Do not reuse an old household-bearing conversation, memories,
connected applications, private mounts or private-service tunnels. The operator
who creates the environment can have private access; that is not the development
assistant's execution boundary.

Bootstrap with `python3 tools/bootstrap_linux.py` under the restricted account.
The bootstrap records its exact tool PATH without editing shell startup files.
Run `python3 tools/check.py` for the combined synthetic gates. Build without
licensed datasets; demo mode is not eligible for financial recommendations.
Review/import receipts describe their original source snapshot. Never overwrite
them to claim later source revisions were already reviewed.

The infrastructure has been provisioned and access-denial probes have passed.
Full Linux gates and a fresh offline package build pass. The sealed native demo
published a recommendation and passed explicit Check calculation plus cache
equivalence, preserving all native cache evidence and installation contents. Separate private upgrade/rollback process
replacement passes; production cutover is not part of that rehearsal.

After an offline package build seals a `demo` installation, run its internal
Python with `tools/rehearse_demo.py --installation /absolute/release
--destination /absolute/new-demo --world-base FRESH_INTEGER`. The destination
must be new. The script verifies installation integrity, creates independently
invented inputs, admits a bounded native search, publishes through the ordinary
coordinator, and checks explicit computation followed by an equivalent cache hit.
Run this under an operator-provided OS boundary with network access denied,
credentials hidden, the installation read-only and only the demo destination
writable. The script does not itself establish that OS boundary.

The rehearsal compares modeled results separately from invocation receipts:
per-mode receipt hashes include `computed_lives` and `cache_hit`, so those hashes
change on a cache read. The complete native cache file inventory must remain
unchanged. The initial remote harness needed corrections for that receipt
contract and the phase-by-phase path budget; the retained run was independently
verified without repeating its simulations.
