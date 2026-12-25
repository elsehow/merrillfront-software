#!/bin/sh
# Translate this crate for its proof: ../Merrillfront/Program/Extracted/Household.lean,
# and beside it the SHA-256 of each source and of the translation. A test in
# `tax` (`spec_engine_translation.rs`) fails if any of them changes without
# this script being run again. See ../rust/extract.sh for the tools.
#
# What the household takes from the tax crate is translated already, in
# Law/Extracted/Taxes.lean. It is translated here again only so that the rest
# can be, and then dropped for that file's, so the two proofs are of the same
# functions. Run ../rust/extract.sh first if the tax crate has changed.
set -eu
cd "$(dirname "$0")"
tools="${AENEAS_HOME:-$HOME/.local/aeneas}"
"$tools/charon" cargo --preset=aeneas --start-from household::act::live --start-from household::act::empty \
    --start-from household::counted --start-from household::rule::trades \
    --include taxes::to_nat --include taxes::loss --include taxes::signed --include taxes::sub \
    --include taxes::returns::deferring --include taxes::returns::pension \
    --include taxes::Item --include taxes::Payment --include taxes::Flow --include taxes::Deferral \
    --include taxes::Gift --include taxes::Date --include taxes::Wrapper --include taxes::Program \
    --include taxes::returns::Carry --dest-file=target/household.llbc
"$tools/aeneas" -backend lean -abort-on-error target/household.llbc -dest target
lean=../Merrillfront/Program/Extracted/Household.lean
sed 's/[[:blank:]]*$//' target/Household.lean |
    awk 'BEGIN { RS = ""; ORS = "\n\n" } !/Source: .*(\/taxes\/src\/|\/core\/src\/panicking)/' |
    sed 's/^public import Aeneas$/public import Merrillfront.Law.Extracted.Taxes/; $d' > "$lean"
{
  echo "# SHA-256 of the proved Rust and of its translation, written by household/extract.sh."
  for file in src/lib.rs src/act.rs src/figures.rs src/law.rs src/rule.rs "$lean"; do
    echo "\"$file\" = \"$(sha256sum "$file" | cut -d' ' -f1)\""
  done
} > ../Merrillfront/Program/Extracted/Household.sha256.toml
