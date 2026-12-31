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

## The smallest first piece

`std.http.site`, `std.http.get` with all limits above, https, the errors, `pretend`, and `net` as an effect. That is all that `convert` needs: its currency is three letters from A to Z, so not even `std.url`. Then, each by itself: `std.url` and `post`;
`Secret` and `siteWith`; `chunks`; `net` by the name of the server in `tessera.toml`.
