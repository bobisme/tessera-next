# std.http and std.url, on paper

Proposed on 2026-12-31; nothing of it is built. `programs/money/example` waits for it: its `convert` starts `curl`.

## https

Two small programs in Rust asked a server on the same PC for one page (2026-12-31, on a busy machine; the numbers of instructions do not depend on that).

| | rustls 0.23 with ring | OpenSSL of the system, opened at the first request |
|---|---|---|
| larger than a program without it | 1.27 MB | 30 KB |
| build for the first time | 22 s | 4 s, of a crate without https 3 s |
| build after a change beside it, all in one piece (`lto = "fat"`) | 5 s | not measured |
| a start that asks for nothing | 339,000 instructions, against 315,000 | 323,000 |
| ready with the certificates of the system | 0.5 ms | 8 ms |
| a wrong name, an unknown maker | refused, and it says which name the certificate has | refused, with a number |
| needs | nothing of the system but the certificates | `libssl.so.3` or `.so.4` |

**Proposal: rustls,** in a runtime of its own as the one that counts, `tessera-runtime-web.o`. Only a program that reaches `std.http` is linked with it, so all others stay the same byte for byte. It is built when somebody needs it first.
With OpenSSL a program would run or not depending on the PC, and each function would be called without a check of its types.

**Certificates** are those of the system, read at the first request: `SSL_CERT_FILE`, else the usual places such as `/etc/ssl/certs/ca-certificates.crt`. None are built in, since they would get old in a program. If there are none, the error says where it looked.
Nothing turns the check off. A server with a certificate of its own needs `SSL_CERT_FILE`.

## What others do, and where it hurts

| | without being asked | what happens |
|---|---|---|
| time limit | none in Go's `http.Client`, Python's `requests` and `urllib`; Node waits 300 s for the headers | one silent server holds a program forever. In `requests` the limit is one for each wait, so a server that sends a byte now and then never reaches it |
| redirect | followed, also to other servers | `requests` and Go take `Authorization` out for another host, but not `X-Api-Key` (go-resty 1128). Go sent the key again after a second redirect (CVE-2024-45336), and forgot `Proxy-Authorization` (CVE-2025-4673), as `requests` had (CVE-2014-1830) |
| 404, 500 | an ordinary answer in Go and `requests`; an error in `urllib` and `ureq` | the page with the error is read as data |
| size | no limit in Go and Python | an answer without an end fills the memory |
| text | `requests` guesses the encoding | wrong letters without an error |
| the body in Go | has to be closed by hand | connections leak |

## The proposal

```tessera
site ← std.http.site("https://rates.example.com")?          # reads the address, asks nobody yet
text ← std.http.get(site, "/rates?base=EUR")?               # String
site ← std.http.siteWith(address, ⟨headers: Dict.from([("Authorization", key)]), limit: std.time.seconds(5)⟩)?

type std.http.Error ← NoAnswer(String) | TimedOut | Untrusted(String) | Status(I64, String) | Redirected(String) | LimitExceeded | InvalidText
```

- **Time:** 30 seconds for the whole call: the name, the connection, all redirects, the last byte. `limit` changes it, and there is no way to have none. A Stream may take as long as it wants, but 30 seconds without a byte end it.
- **Size:** at most 8 MiB, as `std.fs.readText`. More comes as `std.http.chunks(site, path, size) → Stream Bytes std.http.Error`, as `std.fs.chunks`.
- **Text:** UTF-8, or `Err(InvalidText)`. Nobody guesses. Other files come through `chunks`.
- **Codes:** 200 to 299 is `Ok`. All others are `Err(Status(code, body))`, with the first 8 KB of the body.
- **Redirects** are followed up to 5 times on the same server: the same scheme, name and port. One to elsewhere is `Err(Redirected(address))`, also from `http` to `https`, and the message says to write that address in the program. So a key never goes
  to somebody else, whatever its header is called. Only `get` follows; a `post` is never sent twice, and nothing is tried again by itself.
- **Permission:** `uses net`. In `tessera.toml` by the name of the server, as `process` does it with programs: `net = ["rates.example.com"]`. The address has to stand in the call or in a constant; a package that is handed a `Site` needs no entry. Since
  redirects do not leave the server, the entry is true. A program of its own needs none, and may read the address from its command line.
- **Keys** are `Secret String`, and `siteWith` takes nothing else for a header. A `Site` shows as `Site(https://rates.example.com)`. An address with a password in it (`https://me:pw@…`) is refused. Messages have the address and the path up to `?`.
  `Secret` is not built either and comes with `siteWith`, not before.
- **Tasks:** a call gives way in `mapConcurrent` wherever it waits, through `wait_for`. The system can only look up a name while everybody waits, so that needs a thread of its own, which wakes the task. The promise in the guide,
  "only for a program of `std.process`", gets a second place.
- **Tests:** a test reaches no network: every request of `std.http.site` gives `Err(NoAnswer("a test has no network"))`. `std.http.pretend(address, request ↦ answer)` makes a `Site` whose answers come from a function, with the same rules about codes, sizes and
  redirects, so `convert` and a package are tested as they are.
- **Our suite** asks only servers that it starts on this PC, with a certificate made for the test: silent ones, slow ones, those that lie about the length, send no UTF-8, break off, or lead elsewhere.
- **Left out:** HTTP/2, cookies, compression, proxies (`HTTPS_PROXY`), certificates for the client. `curl` obeys a proxy and this would not, which the guide has to say.

`std.url.encode(text)` leaves letters, digits and `-._~` as they are and writes all other bytes as `%20`, so also `/`, `&` and `+`. `std.url.decode` gives a `Result`.

## Built on 2026-12-31: the first piece

`site`, `within`, `get`, `pretend` with `answer` and `redirect`, https, the limits and the errors. The guide keeps its "proposed" until Bob has agreed. What is other than above, and why:

- **`backend/web`** is a crate of its own with its own lock file, linked beside the normal runtime and not in place of it. `backend/build web` builds it when the first program needs it, about 25 s, and keeps it in `~/.cache/tessera/web` under a digest of all
  that it is made from; another workspace only copies it. All 55 programs here that have a `main` were the same to the byte before and after. A program with it has 1.7 MB.
- **Two more errors:** `BadAddress(String)` for an address or a path that nobody can ask for, and `BadAnswer(String)` for a server that does not follow the rules of HTTP. `TimedOut` has words too, since the message has to say who was late.
- **An answer with a wrong length, two lengths, a header without a colon or a line without `\r\n` is refused** and not repaired: two readers who repair differently see two answers.
- **An address has one way to be written.** Small letters come by themselves; a dot at the end, `2130706433`, `0x7f.1` and `0177.0.0.1` are refused, so that a permission for one name cannot be got round by another. IPv6 in brackets is not built.
- **`HTTPS_PROXY`** and the like are not obeyed, and the error of a connection that fails says so, with the name of the variable and not its value.
- **`within(site, seconds)`** in place of a field of `siteWith`: 1 to 3600 seconds.
- **Permission:** for now a package needs `uses = ["net"]` as soon as its code calls `get`, also on a `Site` that it was handed. That asks for more than the text above and never for less; it changes with the names of servers.
- **Two ways round the permission, for when it names servers:** a program that hands `std.http.get` itself to a package, or calls `get` with a `Site` that a package has made, answers for it, as for every function that is handed on. So the entry has to count
  where `site` is called, and not where `get` is.
- **A name goes to the system as it stands,** so `search corp.example` in `/etc/resolv.conf` can make `gone.example` into `gone.example.corp.example`, as with `curl`. With a dot at the end it would not, but then `/etc/hosts` is not asked. With https the certificate
  settles it; with http nothing does.
- **Tests:** `test/good/http.tes` without a network, `./check web` with servers of our own, 12 seconds, also in `./check all`.

## The smallest first piece

`std.http.site`, `std.http.get` with all limits above, https, the errors, `pretend`, and `net` as an effect. That is all that `convert` needs: its currency is three letters from A to Z, so not even `std.url`. Then, each by itself: `std.url` and `post`;
`Secret` and `siteWith`; `chunks`; `net` by the name of the server in `tessera.toml`.

## What linkcheck --web lacks

Proposed on 2026-12-31, not built. [The program](../programs/linkcheck/showed.md) runs without it, but cannot say that an address has moved.

- **`std.http.look(site, path) → Result std.http.Seen std.http.Error`,** with `Seen ← ⟨code: I64, leadsTo: Option String⟩`: one request, of which only the head is read. Every code is an `Ok`, also 404, since it is the answer to the question. No redirect is followed;
  `leadsTo` is the whole address that a 301, 302, 303, 307 or 308 leads to, also on the same server. It asks with `GET` and closes the connection behind the head, since some servers answer `HEAD` with an error or another code. `pretend` answers it from the same function.
  With it the program follows redirects by itself, counts all of them, and tells 301 and 308 from the others.
- **`NoServer(String)`,** a case of its own for a name that does not exist. And **`NoCertificates(String)`** for a PC whose own certificates cannot be read, which is `Untrusted` today as if the server were at fault. `NoAnswer` stays for "the system could not find out" and for all that went wrong with a connection.
- **One time for several calls** needs nothing here: `later - earlier` of [the paper on time](time.md) and `std.http.within` do it, if that takes a `Duration`.
- **Nothing for "two at a time for each server":** `mapConcurrent` in `mapConcurrent` is enough. A second program that wants it could change that.
