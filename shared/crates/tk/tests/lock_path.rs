//! Advisor #3: the shared lockfile path must be absolute and identical regardless
//! of the cwd the CLI is invoked from (every worktree must resolve the *same*
//! lockfile, or the cross-worktree serialization is silently lost).
//!
//! This is the only test in its binary, so mutating the process cwd here is safe.

use tk::lock::lock_path_for;

#[test]
fn lock_path_is_absolute_and_cwd_independent() {
    let dir = tempfile::tempdir().unwrap();
    let abs = dir.path().to_path_buf();

    let from_here = lock_path_for(&abs);
    assert!(from_here.is_absolute(), "lock path must be absolute");

    let orig = std::env::current_dir().unwrap();
    std::env::set_current_dir(std::env::temp_dir()).unwrap();
    let from_elsewhere = lock_path_for(&abs);
    std::env::set_current_dir(&orig).unwrap();

    assert_eq!(
        from_here, from_elsewhere,
        "lock path must not depend on the invoking cwd"
    );
}
