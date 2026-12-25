//! What a household does each month. It is told of the household, and of
//! nothing the world will bring.

use crate::input;
use crate::life::{self, Amount, Names, States, Switch, When, once, place, worth};
use crate::owed;
use household::rule::{Rule, trades};
use household::{Decision, Facts, Household, Word, law};

pub struct Policy {
    pub rule: Rule,
    /// The rule's target, by what is true.
    targets: Vec<(When, i128)>,
    pub spending: Vec<Spend>,
    decides: Vec<Switch<Wealth>>,
}

pub struct Spend {
    pub word: Word,
    pub amount: Amount,
    when: When,
}

/// Whether wealth must be below the amount, or at least that.
struct Wealth {
    below: bool,
    amount: Amount,
}

/// The rule counts a share in millionths.
fn millionths(share: u32) -> Result<i128, String> {
    match share % 1000 {
        0 => Ok((share / 1000).into()),
        _ => Err(format!(
            "a share of {share} billionths is not whole millionths"
        )),
    }
}

impl Policy {
    pub fn read(p: &input::Policy, names: &Names, today: &Household) -> Result<Self, String> {
        let r = &p.rule;
        let account = |a: &String| place(&names.accounts, a);
        let asset = |a: &String| place(&names.assets, a);
        let accounts = |list: &[String]| list.iter().map(account).collect::<Result<Vec<_>, _>>();
        let mut is_stock = vec![false; names.assets.len()];
        for s in &r.stocks {
            is_stock[asset(s)?] = true;
        }
        let rule = Rule {
            stock: asset(&r.stock)?,
            bond: asset(&r.bond)?,
            is_stock,
            target: 0,
            drift: millionths(r.drift)?,
            bank: account(&r.bank)?,
            accounts: accounts(&r.accounts)?,
            givers: accounts(&r.givers)?,
        };
        if rule.accounts.len() != names.accounts.len() || !once(rule.accounts.iter()) {
            return Err("the rule's accounts are not every account, once each".into());
        }
        if !once(rule.givers.iter()) || !once(p.spending.iter().map(|s| &s.what)) {
            return Err("an account gives twice, or two lines of spending share a name".into());
        }
        if !rule.is_stock[rule.stock] || rule.is_stock[rule.bond] {
            return Err("a stock fund not in stocks, or a bond fund that is".into());
        }
        let target = |t: &input::Target| Ok((life::when(&t.when, names)?, millionths(t.share)?));
        let targets = (r.target.iter().map(target)).collect::<Result<Vec<_>, String>>()?;
        if targets.last().is_none_or(|(when, _)| !when.is_empty())
            || targets.iter().any(|(_, share)| *share > 1_000_000)
        {
            return Err("a target above one, or none when nothing else holds".into());
        }
        let line = |(i, s): (usize, &input::Spend)| {
            let others = 1 + 2 * names.states.len();
            Ok(Spend {
                word: if s.charity {
                    Word::Gave
                } else {
                    Word::Other((others + i) as u32)
                },
                amount: Amount::read(&s.amount, names, today)?,
                when: life::when(&s.when, names)?,
            })
        };
        let wealth = |w: &input::Wealth| {
            let (below, amount) = match w {
                input::Wealth::Below(a) => (true, a),
                input::Wealth::AtLeast(a) => (false, a),
            };
            Ok(Wealth {
                below,
                amount: Amount::read(amount, names, today)?,
            })
        };
        let decides = life::switches(&p.decides, names, wealth)?;
        if decides.iter().any(|d| d.state < names.people.len()) {
            return Err("nobody decides who lives".into());
        }
        Ok(Self {
            rule,
            targets,
            spending: p
                .spending
                .iter()
                .enumerate()
                .map(line)
                .collect::<Result<_, String>>()?,
            decides,
        })
    }

    /// The month's decision, and which lines of spending are in it. First what
    /// becomes true or false by the wealth there is, and `states` with it. Then
    /// what to spend, and the trades for it. A Roth IRA gives nothing before
    /// what it pays is untaxed.
    pub fn decide(&self, f: &Facts, h: &Household, states: &mut States) -> (Decision, Vec<usize>) {
        let wealth = worth(h);
        let happens = |s: &Switch<Wealth>, states: &States| {
            (wealth < s.on.amount.in_us_cents(states, h)) == s.on.below
        };
        let notes = life::switch(&self.decides, states, h.month, h.died.len(), happens);
        let (mut spends, mut lines) = (Vec::new(), Vec::new());
        for (i, s) in self.spending.iter().enumerate() {
            let cents = s.amount.at(states, h.month, &h.market);
            if states.hold(&s.when) && cents > 0 {
                spends.push((s.word, s.amount.money, cents));
                lines.push(i);
            }
        }
        let mut rule = self.rule.clone();
        let holds = |t: &&(When, i128)| states.hold(&t.0);
        rule.target = self.targets.iter().find(holds).expect("the last holds").1;
        rule.givers.retain(|a| law::may_pay(h, f, *a));
        let trades = trades(&rule, f, h, &owed(h, f), &spends);
        (
            Decision {
                trades,
                payer: self.rule.bank,
                spends,
                notes,
            },
            lines,
        )
    }
}
