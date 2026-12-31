//! The addresses behind a name. The system only looks one up while the caller waits, so another thread asks it, and this one can give way.

use crate::{Wrong, connect, wait};
use std::net::{Ipv4Addr, SocketAddr, ToSocketAddrs};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::sync::{Arc, Mutex};

type Found = Result<Vec<SocketAddr>, String>;

pub(crate) fn addresses(server: &str, port: u16, until: i64) -> Result<Vec<SocketAddr>, Wrong> {
    if let Ok(address) = server.parse::<Ipv4Addr>() {
        return Ok(vec![(address, port).into()]);
    }
    let failed = |why: std::io::Error| Wrong::None(format!("{server}: cannot ask for this name: {}", connect::words(&why)));
    // Written when the answer is there.
    let bell = unsafe { libc::eventfd(0, libc::EFD_CLOEXEC | libc::EFD_NONBLOCK) };
    if bell < 0 {
        return Err(failed(std::io::Error::last_os_error()));
    }
    let bell = Arc::new(unsafe { OwnedFd::from_raw_fd(bell) });
    let answer: Arc<Mutex<Option<Found>>> = Arc::default();
    let (its_bell, its_answer, name) = (bell.clone(), answer.clone(), server.to_string());
    let work = move || {
        let found = (name.as_str(), port).to_socket_addrs().map(|all| all.collect()).map_err(|why| why.to_string());
        if let Ok(mut place) = its_answer.lock() {
            *place = Some(found);
        }
        let one = 1u64;
        unsafe { libc::write(its_bell.as_raw_fd(), (&raw const one).cast(), 8) };
    };
    // A signal is for the thread in which the program runs. The new one gets what is blocked here.
    let begun = unsafe {
        let (mut all, mut before): (libc::sigset_t, libc::sigset_t) = core::mem::zeroed();
        libc::sigfillset(&mut all);
        libc::pthread_sigmask(libc::SIG_SETMASK, &all, &mut before);
        let begun = std::thread::Builder::new().stack_size(1 << 20).spawn(work);
        libc::pthread_sigmask(libc::SIG_SETMASK, &before, core::ptr::null_mut());
        begun
    };
    begun.map_err(failed)?;
    loop {
        // If the time is over, the other thread goes on until the system answers, and what it finds goes away with it.
        wait(bell.as_raw_fd(), libc::POLLIN, until)?;
        let found = answer.lock().ok().and_then(|mut place| place.take());
        match found {
            Some(Ok(all)) if !all.is_empty() => return Ok(all),
            Some(Ok(_)) => return Err(Wrong::None(format!("{server}: this name has no address"))),
            Some(Err(why)) => return Err(Wrong::None(format!("{server}: no address for this name: {}", why.strip_prefix("failed to lookup address information: ").unwrap_or(&why)))),
            None => {}
        }
    }
}
