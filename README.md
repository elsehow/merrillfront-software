# Merrillfront software

Reviewed software for private, non-commercial development with invented data.
The code is in `shared/`. [The interfaces](docs/interfaces.md) are the programs a
caller may use; everything else is internal. Broker adapters and household
workflow live with their callers.

No household inputs, broker reports, licensed market data, study outputs or
credentials belong here.

## Development

### Setup and checks

Install rustup and elan. Each fetches the version pinned here the first time it
runs. Fetch the Mathlib cache once as described in [the spec](shared/spec/README.md).

```sh
python3 tools/check.py
```

It runs every check offline and names each that fails. Work on a feature branch,
commit, then run `tools/land`: it rebases on the latest main, runs the checks and
pushes. The push is refused unless it only adds to main.

All checks use invented households. Their results are not investment forecasts.

Builds and tests must run in a development environment with no private mounts,
forwarded SSH agent, provider credentials or household-connected applications.
A new remote agent session must not inherit the household-bearing conversation.
