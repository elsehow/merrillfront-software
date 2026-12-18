//! The opening-trade `pretrade` dry run and what it shares with other commands:
//! plan-source loading, opening-trade requests and native custody evidence.

pub(crate) mod custody_source;
pub(crate) use crate::opening_trades;
mod output;
pub(crate) mod pretrade;
mod source;

pub(crate) use source::load_conditional_source_with_base;
pub(crate) use source::load_conditional_source_with_options;
