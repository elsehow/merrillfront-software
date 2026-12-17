use std::io;
use std::os::unix::process::CommandExt;
use std::process::{Child, Command, ExitStatus};
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail};
use rustix::process::{Pid, Signal, kill_process_group};

static CANCELLED: AtomicBool = AtomicBool::new(false);
const CHILD_LIMIT: Duration = Duration::from_secs(7200);
const STOP_GRACE: Duration = Duration::from_secs(2);
const POLL: Duration = Duration::from_millis(20);

extern "C" fn cancel(_: libc::c_int) {
    CANCELLED.store(true, Ordering::Relaxed);
}

pub fn install_signal_handlers() -> Result<()> {
    for signal in [libc::SIGINT, libc::SIGTERM] {
        // SAFETY: Both signals are catchable. This C-ABI handler has static
        // lifetime and performs only a lock-free atomic store.
        let previous = unsafe { libc::signal(signal, cancel as *const () as libc::sighandler_t) };
        if previous == libc::SIG_ERR {
            return Err(io::Error::last_os_error()).context("installing benchmark signal handler");
        }
    }
    Ok(())
}

pub fn check_cancelled() -> Result<()> {
    if CANCELLED.load(Ordering::Relaxed) {
        bail!("Synthetic benchmark cancelled");
    }
    Ok(())
}

fn stop(child: &mut Child) -> Result<()> {
    let group = Pid::from_child(child);
    let send = |signal| match kill_process_group(group, signal) {
        Ok(()) | Err(rustix::io::Errno::SRCH) => Ok(()),
        Err(error) => Err(error),
    };
    send(Signal::TERM).context("terminating benchmark worker group")?;
    let grace = Instant::now();
    while child.try_wait()?.is_none() && grace.elapsed() < STOP_GRACE {
        thread::sleep(POLL);
    }
    // A worker can exit before another process in its group stops.
    send(Signal::KILL).context("stopping remaining benchmark workers")?;
    child.wait().context("reaping benchmark worker")?;
    Ok(())
}

pub fn run(mut command: Command) -> Result<ExitStatus> {
    check_cancelled()?;
    let mut child = command
        .process_group(0)
        .spawn()
        .context("starting native benchmark")?;
    let started = Instant::now();
    let result = loop {
        if let Err(error) = check_cancelled() {
            break Err(error);
        }
        if started.elapsed() >= CHILD_LIMIT {
            break Err(anyhow::anyhow!("Native benchmark exceeded 7200 seconds"));
        }
        match child.try_wait() {
            Ok(Some(status)) => return Ok(status),
            Ok(None) => thread::sleep(POLL),
            Err(error) => break Err(error).context("waiting for native benchmark worker"),
        }
    };
    stop(&mut child)?;
    result
}
