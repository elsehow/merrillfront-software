#!/bin/sh
# Regenerate the translations the proofs are about:
# ../Merrillfront/Core/Extracted/Books.lean from src (the books, orders and rounding), and
# ../Merrillfront/Law/Extracted/Taxes.lean from ../taxes/src (the tax engine,
# from its assessment and sales projection entry points).
#
# Needs `charon` and `aeneas` built from the Aeneas commit pinned in
# ../lake-manifest.json. Prebuilt bundles: https://github.com/AeneasVerif/aeneas/releases
# Point AENEAS_HOME at the unpacked bundle (default: ~/.local/aeneas).
#
# Then records the SHA-256 of each source and of its translation beside the
# translation, in Books.sha256.toml and Taxes.sha256.toml. Tests in
# `portfolio` (`spec_books_agreement.rs`) and `tax`
# (`spec_engine_translation.rs`) fail if any of them changes without this
# script being run again.
set -eu
cd "$(dirname "$0")"
tools="${AENEAS_HOME:-$HOME/.local/aeneas}"
# Extract all inherent book operations and currency entry points. Derived
# Debug and Clone implementations for branching paths are outside the model.
"$tools/charon" cargo --preset=aeneas --start-from 'books::Books::*' \
    --start-from books::divide --start-from books::amount_of --start-from books::exchange_currency \
    --start-from books::exchange_proceeds --start-from books::foreign_debit \
    --start-from books::broker_cash::plan --start-from books::broker_cash::execute \
    --start-from books::broker_cash::reconciles --start-from books::broker_cash::keeps_reserve \
    --start-from books::broker_cash::assemble_sales \
    --start-from books::broker_cash::limit_price --start-from books::broker_cash::price \
    --start-from books::broker_cash::cost --start-from books::broker_cash::buying_power \
    --start-from books::broker_cash::size --start-from books::broker_cash::remaining \
    --start-from books::rounding::units --start-from books::broker_cash::price_group \
    --start-from books::rounding::nearest --start-from books::rounding::split \
    --start-from books::basket::check_sales --start-from books::basket::check_buys \
    --start-from books::basket::check_losses --start-from books::basket::outside \
    --start-from books::basket::band_shortfall \
    --dest-file=target/books.llbc
"$tools/aeneas" -backend lean -abort-on-error target/books.llbc -dest ../Merrillfront/Core/Extracted
sed -i 's/[[:blank:]]*$//' ../Merrillfront/Core/Extracted/Books.lean
{
  echo "# SHA-256 of the proved Rust and of its translation, written by rust/extract.sh."
  for file in src/lib.rs src/broker_cash.rs src/rounding.rs src/basket.rs ../Merrillfront/Core/Extracted/Books.lean; do
    echo "\"$file\" = \"$(sha256sum "$file" | cut -d' ' -f1)\""
  done
} > ../Merrillfront/Core/Extracted/Books.sha256.toml
(cd ../taxes && "$tools/charon" cargo --preset=aeneas --start-from taxes::returns::assess --start-from taxes::returns::assemble_native --start-from taxes::returns::ca_base --start-from taxes::returns::stock_reduction --start-from taxes::returns::canadian_part --start-from taxes::returns::foreign_stock_loss \
    --start-from taxes::returns::sales::gain_source --start-from taxes::returns::sales::capital_weights \
    --start-from taxes::currency --start-from taxes::canadian_claims --start-from taxes::us_elections \
    --start-from taxes::treaty::canada_credit_at --start-from taxes::treaty::us_credit_at \
    --start-from taxes::returns::sales::project --start-from taxes::returns::sales::native --start-from taxes::payroll --dest-file=target/taxes.llbc)
"$tools/aeneas" -backend lean ../taxes/target/taxes.llbc -dest ../Merrillfront/Law/Extracted
tax_translation=../Merrillfront/Law/Extracted/Taxes.lean
sed 's/[[:blank:]]*$//' "$tax_translation" > "$tax_translation.tmp"
mv "$tax_translation.tmp" "$tax_translation"
{
  echo "# SHA-256 of the proved Rust and of its translation, written by rust/extract.sh."
  for file in ../taxes/src/lib.rs ../taxes/src/schedule.rs ../taxes/src/us.rs ../taxes/src/canada.rs \
      ../taxes/src/treaty.rs ../taxes/src/returns.rs ../taxes/src/returns/sales.rs ../taxes/src/currency.rs ../taxes/src/canadian_claims.rs \
      ../taxes/src/us_elections.rs ../taxes/src/payroll.rs ../Merrillfront/Law/Extracted/Taxes.lean; do
    echo "\"$file\" = \"$(sha256sum "$file" | cut -d' ' -f1)\""
  done
} > ../Merrillfront/Law/Extracted/Taxes.sha256.toml
