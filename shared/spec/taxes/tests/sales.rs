use taxes::returns::sales::{capital_weights, gain_source};
use taxes::{currency::Quote, Source};

#[test]
fn report_overrides_estimate_and_conversion_follows_allocation() {
    let q = Some(Quote {
        numerator: 3,
        denominator: 4,
    });
    // 201 / 2 rounds down to 100 cents before translation to 75.
    assert_eq!(gain_source(true, 750, None, 201, 1, 2, q), Source::Canada);
    assert_eq!(
        gain_source(true, 751, None, 201, 1, 2, q),
        Source::Resourced
    );
    assert_eq!(
        gain_source(true, 750, Some(0), 201, 1, 2, q),
        Source::Resourced
    );
    assert_eq!(gain_source(true, 750, Some(75), 0, 0, 0, q), Source::Canada);
}

#[test]
fn residual_loss_and_last_cent_are_accounted_once() {
    assert_eq!(capital_weights(300, 200, 0, 100), (240, 160, 0, 0));
    assert_eq!(capital_weights(1, 1, 0, 1), (0, 1, 0, 0));
    assert_eq!(capital_weights(20, 40, 35, 40), (0, 15, 15, 15));
    assert_eq!(capital_weights(0, 0, 5, 6), (0, 0, 5, 6));
}
