# Private release selection

The Rust executable `mf-install` records and verifies an installation's exact contents
and selects it on the private machine. Selection does not start the application,
validate financial facts, authorize trades, or deploy from development.

From a reviewed checkout in `shared/`, run `cargo build --locked -p mf-install`.
Use the resulting `target/debug/mf-install` from outside the destination.
For a demo rehearsal pass its trusted path to `tools/rehearse_demo.py --installer`.
The legacy Python packaging commands have been retired. The build options retain
their existing names. Run `mf-install build --help` for the required paths.

Build at the installation's final absolute path on its destination platform. The
root contains `shared/` and `broker/`, each from a reviewed source export with its
`export-receipt.json`. Include both Python environments and the native executables
`finplan`, `finplan-tax`, and `finplan-tpaw-preview` in `bin/`.
Exports with the native rebalancer also include `finplan-rebalance` and `mf-milp`
in that directory, with any required solver shared libraries.
Package the Python interpreter and standard library within the same root; a venv
symlink to a developer's external Python installation is insufficient. Dependency
installation and compilation run without household inputs or credentials.

`mf-install build` constructs this layout from two exact reviewed
exports and an explicit standalone Python distribution. It checks both source
inventories, rejects undeclared files and external interpreter links, installs
locked runtime dependencies, builds the native executables,
and seals the result. Use a build-only Cargo home without credentials or config,
explicit tool locations, and OS confinement excluding household inputs. Its clean
child environment is not itself a filesystem sandbox. The demo profile refuses
private datasets; the private profile requires all three dataset directories.

Build the destination-platform `mf-milp` from the exact reviewed source and
locked dependencies. Pass the executable with `--solver-bin` and each adjacent
shared library with a separate `--solver-library`. The installer runs a bounded
invented problem with HiGHS and checks its bound before sealing.
Keep SCIP and its supporting libraries on validation hosts. [Solver build instructions](../solvers/README.md)

The build command seals the installation automatically. Use the separate
`seal` command only for an unsealed installation assembled at its final path.
The build is deliberately bound to its final location. Rebuild and reseal for a
different platform or installation path. A private-data build can contain licensed
observations in its executable and must remain private, even when its source came
from the clean development repository.

```sh
mf-install seal \
  --root /absolute/final/installation --profile private
mf-install verify \
  --root /absolute/final/installation --sha256 REVIEWED_MANIFEST_DIGEST
```

Sealing checks the source-export receipts, required runtime components and native
data profile, rejects external dependency links, makes files read-only, and hashes
files, directories, modes and links. Verification rejects added, removed or changed
files and permissions. The manifest digest needs separate private-side review;
the manifest itself cannot establish trust in the software that it describes.

After validation on the private side, retain a private JSON record:

```json
{
  "schema_version": 1,
  "installation_sha256": "REVIEWED_MANIFEST_DIGEST",
  "runtime_sha256": "RUNTIME_CONFIG_DIGEST",
  "inputs": {"/absolute/private/inputs/plan.yaml": "INPUT_DIGEST"},
  "checks": {
    "facts": true,
    "input_closure": true,
    "shared_consumers": true,
    "native_preflight": true
  }
}
```

The example has only one input for brevity. Real validation must enumerate the
complete native input closure, including referenced reports, basis evidence,
policy settings and other selected inputs. These booleans attest to separately
completed checks; setting them does not run or prove the checks. Keep the evidence,
record and its sensitive paths private. A changed input or runtime configuration
requires validation again.

```sh
mf-install select \
  --root /absolute/final/installation --sha256 REVIEWED_MANIFEST_DIGEST \
  --runtime-config /absolute/private/runtime.json \
  --validation /absolute/private/validation.json \
  --registry /absolute/private/selection --expected-current none
```

After the initial selection, pass the current selection digest instead of `none`.
The locked compare-and-swap preserves the previous selection in `history/` and
refuses to overwrite a selection that changed concurrently. It does not change
any input, cache, study or running process.

Rollback selects the previous immutable installation with its compatible external
runtime configuration and state. Revalidate its input closure and preflight, then
use the same selection command with the current digest. Do not overwrite frozen
studies or silently treat an old recommendation as current. Process stop/start and
private validation remain explicit operational steps; a successful selection is
not an end-to-end promotion rehearsal.
