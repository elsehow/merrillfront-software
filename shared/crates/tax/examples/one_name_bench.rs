//! Bounded, invented-input benchmark of the modeled paired tax return.

use domain::time::Date;
use rust_decimal::Decimal;
use sha2::{Digest, Sha256};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;
use std::time::Instant;
use tax::engine::{OneName, OneNameYear, one_name_with_baseline};

#[derive(Clone, Copy, Default)]
struct Allocations {
    requests: usize,
    bytes: usize,
}

thread_local! {
    static ALLOCATIONS: Cell<Option<Allocations>> = const { Cell::new(None) };
}

struct CountingAllocator;

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

fn record(size: usize) {
    ALLOCATIONS.with(|counts| {
        if let Some(mut stats) = counts.get() {
            stats.requests += 1;
            stats.bytes += size;
            counts.set(Some(stats));
        }
    });
}

// Delegate every operation to System with its original arguments.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record(layout.size());
        // SAFETY: the caller provided a valid allocation layout.
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        record(layout.size());
        // SAFETY: the caller provided a valid allocation layout.
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        record(size);
        // SAFETY: System owns the pointer and the caller provided its layout and new size.
        unsafe { System.realloc(ptr, layout, size) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: System owns the pointer and the caller provided its layout.
        unsafe { System.dealloc(ptr, layout) }
    }
}

fn no_gains(x: OneName) -> OneName {
    OneName {
        us_short: Decimal::ZERO,
        us_long: Decimal::ZERO,
        canada_gain: Decimal::ZERO,
        us_losses: (Decimal::ZERO, Decimal::ZERO),
        canada_losses: Decimal::ZERO,
        ..x
    }
}

fn cases() -> [(&'static str, OneName); 6] {
    let born = |year| Date::from_ymd(year, 7, 1).unwrap();
    let whole = |dollars| Decimal::new(dollars, 0);
    let single = OneName {
        year: 2026,
        joint: false,
        born: born(1985),
        spouse_born: None,
        wages: whole(81_300),
        dividends: whole(7_230),
        interest: Decimal::new(1_440_505, 3),
        us_short: whole(3_200),
        us_long: whole(24_300),
        canada_gain: whole(23_870),
        us_losses: (whole(1_100), whole(2_900)),
        canada_losses: whole(1_480),
        usd_per_cad: Decimal::new(73, 2),
    };
    let joint = OneName {
        year: 2028,
        joint: true,
        born: born(1962),
        spouse_born: Some(born(1963)),
        wages: whole(144_600),
        dividends: whole(12_100),
        interest: whole(5_080),
        us_short: whole(-9_400),
        us_long: whole(348_100),
        canada_gain: whole(373_800),
        us_losses: (whole(18_800), whole(11_030)),
        canada_losses: whole(14_800),
        usd_per_cad: Decimal::new(72_550_917, 8),
    };
    [
        ("single-gains", single),
        ("single-zero", no_gains(single)),
        ("joint-gains", joint),
        (
            "joint-sub-cent",
            OneName {
                us_short: Decimal::new(-4, 3),
                us_long: Decimal::new(5, 3),
                canada_gain: Decimal::new(-5, 3),
                us_losses: (Decimal::new(4, 3), Decimal::ZERO),
                ..no_gains(joint)
            },
        ),
        (
            "joint-zero",
            OneName {
                year: 2029,
                usd_per_cad: Decimal::new(84_325, 5),
                ..no_gains(joint)
            },
        ),
        (
            "joint-losses",
            OneName {
                year: 2029,
                wages: Decimal::ZERO,
                dividends: Decimal::ZERO,
                interest: Decimal::ZERO,
                us_short: Decimal::new(-6, 3),
                us_long: whole(-29_520),
                canada_gain: whole(-31_030),
                usd_per_cad: Decimal::new(615, 3),
                ..no_gains(joint)
            },
        ),
    ]
}

fn result_bytes(year: OneNameYear) -> [[u8; 16]; 4] {
    [
        year.tax,
        year.us_losses.0,
        year.us_losses.1,
        year.canada_losses,
    ]
    .map(|d| d.serialize())
}

fn verify(cases: &[(&str, OneName)]) -> String {
    let mut sha = Sha256::new();
    for (name, x) in cases {
        let (year, baseline) = one_name_with_baseline(x).unwrap();
        let fields = result_bytes(year);
        assert_eq!(
            baseline.serialize(),
            one_name_with_baseline(&no_gains(*x))
                .unwrap()
                .0
                .tax
                .serialize(),
            "{name} baseline"
        );
        // Hash each returned Decimal's representation, including its scale.
        for field in fields.into_iter().chain([baseline.serialize()]) {
            sha.update(field);
        }
    }
    format!("{:x}", sha.finalize())
}

fn run(x: &OneName, iterations: usize) {
    for _ in 0..iterations {
        black_box(one_name_with_baseline(black_box(x)).unwrap());
    }
}

// Linux reports the current thread's time on CPU in nanoseconds.
fn cpu_nanos() -> Option<u128> {
    std::fs::read_to_string("/proc/thread-self/schedstat")
        .ok()?
        .split_ascii_whitespace()
        .next()?
        .parse()
        .ok()
}

fn main() {
    const EXPECTED: &str = "cc98f2c93d9b2f95e28fe9c9cc1bb84f95439240453e8245ad08c392a428253c";
    const SAMPLES: usize = 9;
    const COUNTED_CALLS: usize = 64;
    let mut args = std::env::args().skip(1);
    let iterations = args.next().map_or(2_000, |arg| {
        arg.parse::<usize>().expect("iterations per sample")
    });
    assert!(
        (1..=200_000).contains(&iterations),
        "iterations per sample must be between 1 and 200000"
    );
    let selected = args.next();
    assert!(args.next().is_none());
    let cases = cases();
    if let Some(name) = &selected {
        assert!(cases.iter().any(|(case, _)| case == name), "unknown case");
    }
    let fingerprint = verify(&cases);
    assert_eq!(fingerprint, EXPECTED, "output fingerprint changed");
    println!("Output SHA-256 {fingerprint}");
    println!("{SAMPLES} samples of {iterations} calls per case");
    println!("Case                CPU ns/call    wall ns/call    requests/call     bytes/call");
    for (name, x) in &cases {
        if selected.as_deref().is_some_and(|case| case != *name) {
            continue;
        }

        run(x, COUNTED_CALLS);
        let mut elapsed = [0; SAMPLES];
        let mut cpu_elapsed = [None; SAMPLES];
        for (wall, cpu) in elapsed.iter_mut().zip(&mut cpu_elapsed) {
            let cpu_start = cpu_nanos();
            let start = Instant::now();
            run(x, iterations);
            *wall = start.elapsed().as_nanos();
            *cpu = cpu_nanos()
                .zip(cpu_start)
                .and_then(|(end, start)| end.checked_sub(start));
        }
        elapsed.sort_unstable();
        cpu_elapsed.sort_unstable();
        ALLOCATIONS.set(Some(Allocations::default()));
        run(x, COUNTED_CALLS);
        let counts = ALLOCATIONS.take().unwrap();
        let time = elapsed[SAMPLES / 2] as f64 / iterations as f64;
        let cpu = cpu_elapsed[SAMPLES / 2].map_or_else(
            || "n/a".to_owned(),
            |ns| format!("{:.0}", ns as f64 / iterations as f64),
        );
        let requests = counts.requests as f64 / COUNTED_CALLS as f64;
        let bytes = counts.bytes as f64 / COUNTED_CALLS as f64;
        println!("{name:18} {cpu:>12} {time:15.0} {requests:16.2} {bytes:14.2}");
    }
}
