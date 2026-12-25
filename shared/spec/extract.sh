#!/bin/sh
# Translate the proved crates to Lean for their proofs:
#   taxes      to Merrillfront/Law/Extracted/Taxes.lean
#   household  to Merrillfront/Program/Extracted/Household.lean
# and record beside each the SHA-256 of the crate's sources and of the
# translation. A test in `tax` (`spec_engine_translation.rs`) fails if any of
# them changes without this script being run again.
#
# Needs `charon` and `aeneas` built from the Aeneas commit pinned in
# lake-manifest.json. Prebuilt bundles: https://github.com/AeneasVerif/aeneas/releases
# Point AENEAS_HOME at the unpacked bundle (default: ~/.local/aeneas).
set -eu
cd "$(dirname "$0")"
tools="${AENEAS_HOME:-$HOME/.local/aeneas}"

# translate CRATE OPTIONS: its Lean, as CRATE/target/*.lean
translate() (
  cd "$1"
  crate=$1
  shift
  "$tools/charon" cargo --preset=aeneas "$@" --dest-file="target/$crate.llbc"
  "$tools/aeneas" -backend lean -abort-on-error "target/$crate.llbc" -dest target
)

# record CRATE TRANSLATION: the hashes, beside the translation
record() {
  {
    echo "# SHA-256 of the proved Rust and of its translation, written by extract.sh."
    for file in $(find "$1/src" -name '*.rs' | LC_ALL=C sort) "$2"; do
      echo "\"$file\" = \"$(sha256sum "$file" | cut -d' ' -f1)\""
    done
  } > "${2%.lean}.sha256.toml"
}

translate taxes --start-from taxes::returns::assess --start-from taxes::currency \
    --start-from taxes::holding --start-from taxes::paying \
    --start-from taxes::returns::sales::_::projection \
    --start-from '{core::clone::Clone for taxes::Wrapper}' \
    --start-from '{core::clone::Clone for taxes::Payment}' \
    --start-from '{core::clone::Clone for taxes::returns::Carry}::clone' \
    --start-from taxes::returns::net_due \
    --start-from taxes::returns::carry_none \
    --start-from taxes::US_SHELTERS --start-from taxes::CANADA_SHELTERS
lean=Merrillfront/Law/Extracted/Taxes.lean
sed 's/[[:blank:]]*$//' taxes/target/Taxes.lean > $lean
record taxes $lean

# What the household takes from the tax crate is translated again only so that the
# rest can be, and then dropped for the file above, so both proofs are of the same
# functions.
translate household --start-from household::act::live --start-from household::act::empty \
    --start-from household::counted --start-from household::rule::trades --include taxes
lean=Merrillfront/Program/Extracted/Household.lean
sed 's/[[:blank:]]*$//' household/target/Household.lean |
    awk 'BEGIN { RS = ""; ORS = "\n\n" } !/Source: .*(\/taxes\/src\/|\/core\/src\/panicking)/' |
    sed 's/^public import Aeneas$/public import Merrillfront.Law.Extracted.Taxes/; $d' > $lean
record household $lean
