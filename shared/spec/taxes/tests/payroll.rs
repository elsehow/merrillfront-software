//! The examples of `Merrillfront/Law/Canada/Deductions.lean`, on the Rust,
//! and a year of invented equal payments.

use taxes::canada::Payroll;
use taxes::payroll::{
    cheque_cpp, cheque_cpp2, cheque_ei, max_cpp, max_cpp2, max_ei, pay, period_exemption,
    weekly_benefit, Sofar,
};

fn payroll2026() -> Payroll {
    Payroll {
        exemption: 350000,
        contributory: 7460000 - 350000,
        additional: 8500000 - 7460000,
        insurable: 6890000,
        base: 49500,
        first: 10000,
        second: 40000,
        ei: 16300,
    }
}

fn payroll2027() -> Payroll {
    Payroll {
        contributory: 7670000 - 350000,
        additional: 8740000 - 7670000,
        insurable: 7080000,
        base: 47500,
        ei: 16400,
        ..payroll2026()
    }
}

const START: Sofar = Sofar {
    paid: 0,
    cpp: 0,
    cpp2: 0,
    ei: 0,
};

#[test]
fn exemptions_of_table_6_1() {
    let p = payroll2026();
    let table = [
        (52, 6730),
        (26, 13461),
        (13, 26923),
        (24, 14583),
        (12, 29166),
        (4, 87500),
        (2, 175000),
        (1, 350000),
        (27, 12962),
        (53, 6603),
        (22, 15909),
    ];
    for (periods, cents) in table {
        assert_eq!(period_exemption(&p, periods), cents, "{periods} periods");
    }
    assert_eq!(period_exemption(&p, 0), 0);
}

#[test]
fn maxima() {
    let p = payroll2027();
    assert_eq!(
        (max_cpp(&p), max_cpp2(&p), max_ei(&p)),
        (420900, 42800, 116112)
    );
    let p = payroll2026();
    assert_eq!(
        (max_cpp(&p), max_cpp2(&p), max_ei(&p)),
        (423045, 41600, 112307)
    );
}

#[test]
fn semi_monthly_payment() {
    let p = payroll2027();
    assert_eq!(cheque_cpp(&p, 24, 400000, 0), 22161);
    assert_eq!(cheque_ei(&p, 400000, 0), 6560);
    assert_eq!(cheque_cpp2(&p, 400000, 0, 0), 0);
    assert_eq!(
        pay(&p, 24, &START, 400000),
        Sofar {
            paid: 400000,
            cpp: 22161,
            cpp2: 0,
            ei: 6560
        }
    );
}

#[test]
fn payment_reaching_a_maximum() {
    let p = payroll2027();
    assert_eq!(cheque_cpp(&p, 24, 400000, 420000), 900);
    assert_eq!(cheque_ei(&p, 400000, 115000), 1112);
}

#[test]
fn payment_crossing_the_ceiling() {
    let p = payroll2027();
    assert_eq!(cheque_cpp2(&p, 400000, 7500000, 0), 9200);
    assert_eq!(cheque_cpp2(&p, 400000, 7000000, 0), 0);
}

#[test]
fn within_the_exemption_and_the_minimum() {
    let p = payroll2027();
    assert_eq!(cheque_cpp(&p, 24, 14583, 0), 0);
    assert_eq!(cheque_cpp(&p, 24, 14584, 0), 1);
    assert_eq!(cheque_ei(&p, 0, 0), 0);
    assert_eq!(cheque_ei(&p, 1, 0), 1);
}

#[test]
fn weekly_benefit_at_55_percent() {
    assert_eq!(weekly_benefit(&payroll2026(), 550000, 6890000), 729);
    assert_eq!(weekly_benefit(&payroll2026(), 550000, 99999999), 729);
    assert_eq!(weekly_benefit(&payroll2027(), 550000, 7080000), 749);
    assert_eq!(weekly_benefit(&payroll2026(), 550000, 52000), 6);
    assert_eq!(weekly_benefit(&payroll2026(), 550000, 51999), 5);
}

#[test]
fn a_year_of_equal_payments_reaches_every_maximum() {
    for p in [payroll2026(), payroll2027()] {
        let mut s = START;
        let mut previous = START;
        for _ in 0..24 {
            s = pay(&p, 24, &s, 800000);
            assert!(s.cpp <= max_cpp(&p) && s.cpp2 <= max_cpp2(&p) && s.ei <= max_ei(&p));
            assert!(s.cpp >= previous.cpp && s.cpp2 >= previous.cpp2 && s.ei >= previous.ei);
            previous = s;
        }
        assert_eq!(s.paid, 24 * 800000);
        assert_eq!(
            (s.cpp, s.cpp2, s.ei),
            (max_cpp(&p), max_cpp2(&p), max_ei(&p))
        );
    }
}
