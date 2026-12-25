#!/bin/sh
# Regenerate the translations the proofs are about:
# ../Merrillfront/Core/Extracted/Books.lean from src (the books, orders, rounding, the
# ledger's integer postings, the tax year's figures and when its tax is paid, with the
# holding period of ../taxes/src/holding.rs that a sale's terms read, the paydays of
# ../taxes/src/paying.rs and the engine's sale of ../taxes/src/returns/sales.rs that the
# year's sales become), and
# ../Merrillfront/Law/Extracted/Taxes.lean from ../taxes/src (the tax engine,
# from its assessment entry point).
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
    --start-from books::divide --start-from books::amount_of \
    --start-from books::broker_cash::plan --start-from books::broker_cash::execute \
    --start-from books::broker_cash::reconciles \
    --start-from books::broker_cash::assemble_sales \
    --start-from books::broker_cash::limit_price --start-from books::broker_cash::price \
    --start-from books::broker_cash::cost --start-from books::broker_cash::buying_power \
    --start-from books::broker_cash::size \
    --start-from books::rounding::units --start-from books::broker_cash::price_group \
    --start-from books::rounding::nearest --start-from books::rounding::split \
    --start-from books::rounding::part_cents \
    --start-from books::withholding::most_withheld_percent --start-from books::withholding::withheld_toward \
    --start-from books::basket::check_buys \
    --start-from books::basket::check_losses --start-from books::basket::outside \
    --start-from books::basket::band_shortfall \
    --start-from books::choice::Settings --start-from books::choice::Book \
    --start-from books::choice::reached_before --start-from books::choice::distance \
    --start-from books::choice::rank --start-from books::choice::whole_shares \
    --start-from books::choice::walk --start-from books::choice::units_sold \
    --start-from books::choice::sell_down --start-from books::choice::shift \
    --start-from books::choice::asked --start-from books::choice::brings \
    --start-from books::choice::needs \
    --start-from books::choice::could_lose --start-from books::choice::invest \
    --start-from books::choice::exchange --start-from books::choice::split_spare \
    --start-from books::choice::purchases --start-from books::choice::order \
    --start-from books::choice::book --start-from books::choice::set_aside \
    --start-from books::choice::turns --start-from books::choice::raise \
    --start-from books::companies::trim --start-from books::decide::decide \
    --start-from books::answer::answer \
    --start-from books::basket::REPLACEMENT_DAYS --start-from books::basket::SCREENING_DAYS \
    --start-from books::postings::sells_before --start-from books::postings::cost_of_a_share \
    --start-from books::postings::worth --start-from books::postings::units_to_raise \
    --start-from books::postings::units_for --start-from books::postings::convert \
    --start-from books::postings::owe \
    --start-from books::postings::trade \
    --start-from books::postings::payments --start-from books::postings::carry \
    --start-from books::postings::gross_for \
    --start-from books::postings::grow \
    --start-from books::year::clamp --start-from books::year::deflate \
    --start-from books::year::deflate_at --start-from books::year::deflate_u \
    --start-from books::year::gain_of --start-from books::year::record \
    --start-from books::year::add_canadian --start-from books::year::clear \
    --start-from books::year::whole --start-from books::year::tally_payouts \
    --start-from books::year::view_payouts --start-from books::year::add_pay \
    --start-from books::year::credit --start-from books::year::to_usd \
    --start-from books::year::to_cad --start-from books::year::accrue \
    --start-from books::year::due --start-from books::year::post_bill \
    --start-from books::year::carry_us --start-from books::year::real_us \
    --start-from books::year::spread_real --start-from books::year::real_row \
    --start-from books::year::real_sales \
    --start-from books::year::step_up --start-from books::year::deemed \
    --start-from books::year::deemed_gain \
    --start-from books::ledger::year_return --start-from books::ledger::account_year --start-from books::ledger::tax_of \
    --start-from books::ledger::assess --start-from books::ledger::assess_year \
    --start-from books::ledger::grow --start-from books::ledger::record_pay \
    --start-from books::ledger::record_income --start-from books::ledger::execute \
    --start-from books::ledger::carry_out --start-from books::ledger::steps_at --start-from books::ledger::end_month \
    --start-from books::ledger::withdraw --start-from books::ledger::pay_cash \
    --start-from books::ledger::pass --start-from books::ledger::close \
    --start-from books::ledger::fall_due --start-from books::ledger::post_dues \
    --start-from books::ledger::outstanding --start-from books::ledger::settle_up \
    --start-from books::ledger::open --start-from books::ledger::unrealized --start-from books::ledger::opening_owing --start-from books::ledger::estimate_open \
    --start-from books::ledger::state_deaths --start-from books::ledger::begin_month --start-from books::ledger::finish_month --start-from books::month::month --start-from books::ledger::closes_year \
    --start-from books::lots::refresh_pool_entry \
    --start-from books::lots::Ticket::select \
    --start-from books::lots::receive \
    --start-from books::lots::refresh --start-from books::lots::total_units \
    --start-from books::lots::owned \
    --start-from '{books::lots::SaleBook for _}::held' --start-from '{books::lots::SaleBook for _}::sell' \
    --start-from '{books::lots::PoolBook for _}::pool_entry' \
    --start-from '{books::lots::Intake for _}::slots' --start-from '{books::lots::Intake for _}::acquire' \
    --start-from books::lots::pass --start-from books::lots::open \
    --start-from books::lots::sell_listed --start-from books::lots::buy_units \
    --start-from '{books::lots::Inherit for _}::deem' --start-from '{books::lots::Inherit for _}::pass_lot' \
    --start-from '{books::lots::Inherit for _}::lot_entry' --start-from '{books::lots::Inherit for _}::step_lot' \
    --start-from '{books::lots::Inherit for _}::retitle_to' \
    --start-from '{books::lots::Proceeds for _}::cents' \
    --start-from books::lots::Effects::observe \
    --start-from '{books::lots::Terms for _}::long' \
    --include taxes::holding --include taxes::paying --include taxes::min --include taxes::Date \
    --include taxes::returns::sales \
    --include taxes::account::Owner --include taxes::account::Year --include taxes::account::Kept \
    --include taxes::account::Assessment \
    --dest-file=target/books.llbc
"$tools/aeneas" -backend lean -abort-on-error target/books.llbc -dest ../Merrillfront/Core/Extracted
sed -i 's/[[:blank:]]*$//' ../Merrillfront/Core/Extracted/Books.lean
# The holding period's and the sale's sources are outside this crate: name them from here, not by
# their full paths.
sed -i "s|'$(cd .. && pwd)/|'../|" ../Merrillfront/Core/Extracted/Books.lean
{
  echo "# SHA-256 of the proved Rust and of its translation, written by rust/extract.sh."
  for file in src/lib.rs src/broker_cash.rs src/rounding.rs src/basket.rs src/choice.rs src/companies.rs src/decide.rs src/answer.rs src/postings.rs src/year.rs src/ledger.rs src/lots.rs src/withholding.rs src/request.rs src/month.rs ../taxes/src/lib.rs ../taxes/src/holding.rs ../taxes/src/paying.rs ../taxes/src/returns/sales.rs ../taxes/src/account.rs ../Merrillfront/Core/Extracted/Books.lean; do
    echo "\"$file\" = \"$(sha256sum "$file" | cut -d' ' -f1)\""
  done
} > ../Merrillfront/Core/Extracted/Books.sha256.toml
(cd ../taxes && "$tools/charon" cargo --preset=aeneas --start-from taxes::returns::assess --start-from taxes::returns::stock_reduction --start-from taxes::returns::canadian_part --start-from taxes::returns::foreign_stock_loss --start-from taxes::us::at_death \
    --start-from taxes::returns::sales::gain_source --start-from taxes::returns::sales::capital_weights \
    --start-from taxes::returns::member_sales::members_sales \
    --start-from taxes::returns::reading::all_reported --start-from taxes::returns::reading::us_received \
    --start-from taxes::currency --start-from taxes::canadian_claims \
    --start-from taxes::holding --start-from taxes::paying \
    --start-from taxes::returns::sales::_::projection \
    --start-from '{core::clone::Clone for taxes::Wrapper}::clone' \
    --start-from '{core::clone::Clone for taxes::Payment}::clone' \
    --start-from '{core::clone::Clone for taxes::returns::Carry}::clone' \
    --start-from taxes::payroll --start-from taxes::account::assess --dest-file=target/taxes.llbc)
"$tools/aeneas" -backend lean ../taxes/target/taxes.llbc -dest ../Merrillfront/Law/Extracted
tax_translation=../Merrillfront/Law/Extracted/Taxes.lean
sed 's/[[:blank:]]*$//' "$tax_translation" > "$tax_translation.tmp"
mv "$tax_translation.tmp" "$tax_translation"
{
  echo "# SHA-256 of the proved Rust and of its translation, written by rust/extract.sh."
  for file in ../taxes/src/lib.rs ../taxes/src/schedule.rs ../taxes/src/us.rs ../taxes/src/canada.rs \
      ../taxes/src/treaty.rs ../taxes/src/returns.rs ../taxes/src/returns/sales.rs ../taxes/src/returns/member_sales.rs ../taxes/src/returns/reading.rs ../taxes/src/currency.rs ../taxes/src/holding.rs ../taxes/src/paying.rs ../taxes/src/canadian_claims.rs \
      ../taxes/src/payroll.rs ../taxes/src/account.rs ../Merrillfront/Law/Extracted/Taxes.lean; do
    echo "\"$file\" = \"$(sha256sum "$file" | cut -d' ' -f1)\""
  done
} > ../Merrillfront/Law/Extracted/Taxes.sha256.toml
