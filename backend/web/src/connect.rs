//! The connection to a server, with https or without.

use crate::{Wrong, names, now, wait};
use rustls::pki_types::{CertificateDer, ServerName, pem::PemObject};
use rustls::{CertificateError, ClientConfig, ClientConnection, Error, RootCertStore};
use std::fs::OpenOptions;
use std::io::{ErrorKind, Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::sync::{Arc, OnceLock};

pub(crate) struct Line {
    socket: TcpStream,
    secure: Option<ClientConnection>,
    server: String,
    until: i64,
}

/// Where systems keep the certificates of those whom they trust. The first that is there counts.
const PLACES: [&str; 6] = [
    "/etc/ssl/certs/ca-certificates.crt",
    "/etc/pki/ca-trust/extracted/pem/tls-ca-bundle.pem",
    "/etc/pki/tls/certs/ca-bundle.crt",
    "/etc/ssl/ca-bundle.pem",
    "/etc/pki/tls/cacert.pem",
    "/etc/ssl/cert.pem",
];

/// Those of a system have a quarter of a MiB.
const MOST_CERTIFICATES: u64 = 16 << 20;

/// Read once. One that failed is read again, since only a program that goes on notices.
static TRUSTED: OnceLock<Arc<ClientConfig>> = OnceLock::new();

/// Nothing may wait here, since nobody else goes on meanwhile and no time is over: so no pipe, and nothing without an end.
fn read(place: &Path) -> Result<Vec<u8>, String> {
    let file = OpenOptions::new().read(true).custom_flags(libc::O_NONBLOCK).open(place).map_err(|why| words(&why))?;
    let about = file.metadata().map_err(|why| words(&why))?;
    if !about.is_file() {
        return Err("it is no ordinary file".into());
    }
    let mut text = Vec::new();
    file.take(MOST_CERTIFICATES + 1).read_to_end(&mut text).map_err(|why| words(&why))?;
    if text.len() as u64 > MOST_CERTIFICATES { Err("it has more than 16 MiB".into()) } else { Ok(text) }
}

fn trusted() -> Result<Arc<ClientConfig>, Wrong> {
    if let Some(known) = TRUSTED.get() {
        return Ok(known.clone());
    }
    let named = std::env::var_os("SSL_CERT_FILE").filter(|name| !name.is_empty());
    let place = match &named {
        Some(name) => Path::new(name),
        None => match PLACES.into_iter().map(Path::new).find(|place| place.exists()) {
            Some(place) => place,
            None => return Err(Wrong::Untrusted(format!("this system has no certificates to compare with: there is no {}; SSL_CERT_FILE can name a file", PLACES.join(", no ")))),
        },
    };
    let shown = harmless(&place.to_string_lossy());
    let text = read(place).map_err(|why| Wrong::Untrusted(format!("the certificates in {shown} cannot be read: {why}")))?;
    let mut roots = RootCertStore::empty();
    // One that nobody can read does not stop the others, as everywhere.
    for one in CertificateDer::pem_slice_iter(&text).flatten() {
        let _ = roots.add(one);
    }
    if roots.is_empty() {
        return Err(Wrong::Untrusted(format!("there is no certificate in {shown}")));
    }
    // The other provider, aws-lc, has key exchanges that a quantum computer could not undo, and needs far more to build.
    #[allow(deprecated)]
    let made = ClientConfig::builder_with_provider(Arc::new(rustls::crypto::ring::default_provider()))
        .with_safe_default_protocol_versions()
        .map_err(|why| Wrong::None(why.to_string()))?
        .with_root_certificates(roots)
        .with_no_client_auth();
    Ok(TRUSTED.get_or_init(|| Arc::new(made)).clone())
}

/// What a server says of itself: short, and nothing that a terminal would obey.
fn harmless(text: &str) -> String {
    text.chars().take(100).map(|c| if c.is_ascii_graphic() || c == ' ' { c } else { '?' }).collect()
}

/// Without the number that Rust puts behind it.
pub(crate) fn words(why: &std::io::Error) -> String {
    let all = harmless(&why.to_string());
    all.split(" (os error").next().unwrap_or(&all).to_string()
}

fn why_refused(server: &str, why: Error) -> Wrong {
    use CertificateError::*;
    let Error::InvalidCertificate(why) = why else {
        return match why {
            Error::InvalidMessage(_) => Wrong::None(format!("{server}: what answers there does not speak https")),
            why => Wrong::None(format!("{server}: no secure connection: {}", harmless(&why.to_string()))),
        };
    };
    Wrong::Untrusted(match why {
        Expired | ExpiredContext { .. } => format!("the certificate of {server} has expired"),
        NotValidYet | NotValidYetContext { .. } => format!("the certificate of {server} is not valid yet; is the clock of this system right?"),
        NotValidForName => format!("the certificate is not for {server}"),
        NotValidForNameContext { presented, .. } => {
            // As in DnsName("example.com").
            let names: Vec<String> = presented.iter().take(3).map(|name| harmless(name.split('"').nth(1).unwrap_or(name))).collect();
            format!("the certificate is not for {server}, but for {}", if names.is_empty() { "nobody".into() } else { names.join(", ") })
        }
        UnknownIssuer => format!("nobody whom this system trusts has signed the certificate of {server}; SSL_CERT_FILE can name a file with others"),
        Revoked => format!("the certificate of {server} was taken back"),
        other => format!("the certificate of {server} is wrong: {}", harmless(&format!("{other:?}"))),
    })
}

/// A connection to one of these addresses, tried one after the other. Each gets its share of the time, so that one that never answers leaves some for the next.
fn connected(server: &str, all: &[SocketAddr], until: i64) -> Result<TcpStream, Wrong> {
    let mut wrong = Wrong::Late;
    for (i, address) in all.iter().enumerate() {
        let begun = now();
        if begun >= until {
            break;
        }
        match connected_to(address, begun + ((until - begun) / (all.len() - i) as i64).max(1)) {
            Ok(Some(socket)) => return Ok(socket),
            Ok(None) => wrong = Wrong::Late,
            Err(why) => wrong = Wrong::None(format!("{server}: {}", words(&why))),
        }
    }
    Err(wrong)
}

/// None: nobody has answered in this time.
fn connected_to(address: &SocketAddr, until: i64) -> std::io::Result<Option<TcpStream>> {
    let last = std::io::Error::last_os_error;
    unsafe {
        let family = if address.is_ipv4() { libc::AF_INET } else { libc::AF_INET6 };
        let file = libc::socket(family, libc::SOCK_STREAM | libc::SOCK_CLOEXEC | libc::SOCK_NONBLOCK, 0);
        if file < 0 {
            return Err(last());
        }
        let socket = TcpStream::from_raw_fd(file);
        let mut place: libc::sockaddr_storage = core::mem::zeroed();
        let size = match address {
            SocketAddr::V4(v4) => {
                let to = &mut *(&raw mut place).cast::<libc::sockaddr_in>();
                to.sin_family = libc::AF_INET as u16;
                to.sin_port = v4.port().to_be();
                to.sin_addr.s_addr = u32::from_ne_bytes(v4.ip().octets());
                size_of::<libc::sockaddr_in>()
            }
            SocketAddr::V6(v6) => {
                let to = &mut *(&raw mut place).cast::<libc::sockaddr_in6>();
                to.sin6_family = libc::AF_INET6 as u16;
                to.sin6_port = v6.port().to_be();
                to.sin6_addr.s6_addr = v6.ip().octets();
                to.sin6_scope_id = v6.scope_id();
                size_of::<libc::sockaddr_in6>()
            }
        };
        if libc::connect(file, (&raw const place).cast(), size as u32) != 0 {
            let why = last();
            // Interrupted, it goes on by itself too.
            if !matches!(why.raw_os_error(), Some(libc::EINPROGRESS | libc::EINTR)) {
                return Err(why);
            }
            loop {
                if wait(file, libc::POLLOUT, until).is_err() {
                    return Ok(None);
                }
                if let Some(why) = socket.take_error()? {
                    return Err(why);
                }
                match socket.peer_addr() {
                    Ok(_) => break,
                    Err(why) if why.kind() == ErrorKind::NotConnected => {}
                    Err(why) => return Err(why),
                }
            }
        }
        Ok(Some(socket))
    }
}

impl Line {
    pub(crate) fn to(server: &str, port: u16, is_secure: bool, until: i64) -> Result<Line, Wrong> {
        let secure = if is_secure {
            let name = ServerName::try_from(server.to_string()).map_err(|_| Wrong::None(format!("{server} is no name that a certificate can have")))?;
            Some(ClientConnection::new(trusted()?, name).map_err(|why| why_refused(server, why))?)
        } else {
            None
        };
        let mut secure = secure;
        if let Some(secure) = &mut secure {
            // Else a path of more than 64 KiB does not fit.
            secure.set_buffer_limit(None);
        }
        let addresses = names::addresses(server, port, until)?;
        let socket = connected(server, &addresses, until)?;
        let mut line = Line { socket, secure, server: server.to_string(), until };
        while line.secure.as_ref().is_some_and(|secure| secure.is_handshaking()) {
            line.turn()?;
        }
        Ok(line)
    }

    fn wait(&self, events: i16) -> Result<(), Wrong> {
        wait(self.socket.as_raw_fd(), events, self.until)
    }

    fn broken(&self, why: std::io::Error) -> Wrong {
        Wrong::None(format!("{}: the connection broke off: {}", self.server, words(&why)))
    }

    /// Writes what https has to write, and else reads once. False: the server has closed the connection.
    fn turn(&mut self) -> Result<bool, Wrong> {
        loop {
            let Some(secure) = &mut self.secure else { return Ok(true) };
            if now() >= self.until {
                return Err(Wrong::Late);
            }
            if secure.wants_write() {
                match secure.write_tls(&mut self.socket) {
                    Ok(_) => {}
                    Err(why) if why.kind() == ErrorKind::WouldBlock => self.wait(libc::POLLOUT)?,
                    Err(why) if why.kind() == ErrorKind::Interrupted => {}
                    Err(why) => return Err(self.broken(why)),
                }
                continue;
            }
            match secure.read_tls(&mut self.socket) {
                Ok(count) => {
                    if let Err(why) = secure.process_new_packets() {
                        // So that the server hears why. It does not matter whether it does.
                        let _ = secure.write_tls(&mut self.socket);
                        return Err(why_refused(&self.server, why));
                    }
                    if count == 0 && secure.is_handshaking() {
                        return Err(Wrong::None(format!("{}: the connection was closed before it was secure", self.server)));
                    }
                    return Ok(count > 0);
                }
                Err(why) if why.kind() == ErrorKind::WouldBlock => self.wait(libc::POLLIN)?,
                Err(why) if why.kind() == ErrorKind::Interrupted => {}
                Err(why) => return Err(self.broken(why)),
            }
        }
    }

    pub(crate) fn send(&mut self, mut text: &[u8]) -> Result<(), Wrong> {
        if let Some(secure) = &mut self.secure {
            secure.writer().write_all(text).map_err(|why| Wrong::None(why.to_string()))?;
            while let Some(secure) = &mut self.secure {
                if !secure.wants_write() {
                    break;
                }
                match secure.write_tls(&mut self.socket) {
                    Ok(_) => {}
                    Err(why) if why.kind() == ErrorKind::WouldBlock => self.wait(libc::POLLOUT)?,
                    Err(why) if why.kind() == ErrorKind::Interrupted => {}
                    Err(why) => return Err(self.broken(why)),
                }
            }
            return Ok(());
        }
        while !text.is_empty() {
            let count = unsafe { libc::send(self.socket.as_raw_fd(), text.as_ptr().cast(), text.len(), libc::MSG_NOSIGNAL) };
            if count >= 0 {
                text = &text[count as usize..];
                continue;
            }
            let why = std::io::Error::last_os_error();
            match why.kind() {
                ErrorKind::WouldBlock => self.wait(libc::POLLOUT)?,
                ErrorKind::Interrupted => {}
                _ => return Err(self.broken(why)),
            }
        }
        Ok(())
    }

    /// Some of what the server sends, at least one byte, or 0 if it has ended. With https an end that nobody announced is none: somebody on the way could have cut it off.
    pub(crate) fn receive(&mut self, to: &mut [u8]) -> Result<usize, Wrong> {
        loop {
            if now() >= self.until {
                return Err(Wrong::Late);
            }
            let read = match &mut self.secure {
                Some(secure) => secure.reader().read(to),
                None => self.socket.read(to),
            };
            match read {
                Ok(count) => return Ok(count),
                Err(why) if why.kind() == ErrorKind::Interrupted => {}
                Err(why) if why.kind() == ErrorKind::WouldBlock => {
                    if self.secure.is_none() {
                        self.wait(libc::POLLIN)?
                    } else {
                        // Behind the end of the connection the reader says by itself whether it was announced.
                        self.turn()?;
                    }
                }
                Err(why) if why.kind() == ErrorKind::UnexpectedEof => return Err(Wrong::None(format!("{}: the connection broke off in the middle of the answer", self.server))),
                Err(why) => return Err(self.broken(why)),
            }
        }
    }

    pub(crate) fn server(&self) -> &str {
        &self.server
    }
}
