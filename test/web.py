"""std.http against servers of our own on this machine: ./check web, and in ./check all

The certificates are made here, by openssl: one that is right, and others that are wrong in one way each. Nobody outside this machine is asked. What an address may look like, and where
a redirect leads, has its tests in test/good/http.tes, without a network.
"""

import collections
import concurrent.futures
import os
import re
import signal
import socket
import ssl
import subprocess
import sys
import tempfile
import threading
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.environ["TESSERA_BACKEND"] = f"{ROOT}/backend/target/release"
for name in list(os.environ):
    if name.lower().endswith("_proxy") or name == "SSL_CERT_FILE":
        del os.environ[name]

wrong = 0
count = 0


def check(what, got, wanted):
    """wanted: a text, or a pattern that has to match all of it."""
    global wrong, count
    count += 1
    if not (wanted.fullmatch(got) if isinstance(wanted, re.Pattern) else got == wanted):
        wrong += 1
        print(f"{what}\n  got:    {got[:600]!r}\n  wanted: {(wanted.pattern if isinstance(wanted, re.Pattern) else wanted)[:600]!r}")


# ---- what the servers answer

asked = collections.Counter()
requests = []
over = threading.Event()


def plain(body, more="", code="200 OK"):
    return f"HTTP/1.1 {code}\r\nContent-Length: {len(body.encode())}\r\n{more}\r\n{body}".encode()


def chunks(*parts, end=b"0\r\n\r\n"):
    return b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n" + b"".join(b"%x\r\n%s\r\n" % (len(part), part) for part in parts) + end


def leads(where, code="302 Found"):
    return plain("nobody reads this", f"Location: {where}\r\n", code)


HEAD = b"HTTP/1.1 200 OK\r\n"
MIB = 1 << 20
FIXED = {
    "/": plain("home"),
    "/words": plain("≤ and\nmore"),
    "/empty": plain(""),
    "/no-reason": b"HTTP/1.1 200\r\nContent-Length: 2\r\n\r\nok",
    "/old": b"HTTP/1.0 200 OK\r\n\r\nuntil the end",
    "/small-letters": b"HTTP/1.1 200 OK\r\ncontent-length:2\r\nX-Odd:\t \r\n\r\nok",
    "/twice-the-same": HEAD + b"Content-Length: 2\r\nContent-Length: 2\r\n\r\nok",
    "/more-than-said": plain("ok") + b"HTTP/1.1 200 OK\r\n",
    "/chunks": chunks(b"one ", b"two ", b"x" * 20),
    "/chunks-more": HEAD + b"Transfer-Encoding: Chunked\r\n\r\n4;name=\"v\"\r\nfour\r\n0003 \r\nend\r\n0\r\nX-Behind: 1\r\n\r\n",
    "/early": b"HTTP/1.1 103 Early Hints\r\nLink: x\r\n\r\nHTTP/1.1 100 Continue\r\n\r\n" + plain("after two others"),
    "/204": b"HTTP/1.1 204 No Content\r\n\r\n",
    "/8MiB": plain("x" * (8 * MIB)),
    "/8MiB-more": plain("x" * (8 * MIB) + "y"),
    "/8MiB-chunks": chunks(*[b"x" * MIB] * 8, b"y"),
    "/says-1TB": HEAD + b"Content-Length: 1099511627776\r\n\r\nxxx",
    "/latin1": HEAD + b"Content-Length: 4\r\n\r\nb\xfcch",
    "/many-pieces": chunks(*[b"x"] * 30000),
    "/60KB-head": plain("ok", "X: y\r\n" * 10000),
    "/70KB-head": plain("ok", "X: y\r\n" * 11700),
    "/404": plain("\n  nothing here  \nmore", code="404 Not Found"),
    "/500": plain("", code="500 Internal Server Error"),
    "/long-404": plain("x" * 100000, code="404 Not Found"),
    "/broken-404": b"HTTP/1.1 404 Not Found\r\nContent-Length: 100\r\n\r\nthis was a\xfcll",
    "/304": b"HTTP/1.1 304 Not Modified\r\nContent-Length: 100\r\n\r\n",
    "/red-404": plain("\x1b[31mred\x07", code="404 Not Found"),
    "/to-home": leads("/"),
    "/to-relative/a": leads("../words#there"),
    "/round": leads("/round"),
    "/300": plain("choose", "Location: /\r\n", "300 Multiple Choices"),
    "/302-nowhere": plain("no address", code="302 Found"),
    "/302-two": plain("", "Location: /\r\nLocation: /words\r\n", "302 Found"),
    "/302-odd": HEAD.replace(b"200 OK", b"302 Found") + b"Location: /\xfc\r\n\r\n",
    "/302-blank": leads("/a b"),
    # Broken in one way each.
    "/no-http": b"SSH-2.0-OpenSSH_9.0\r\n\r\n",
    "/http2": b"HTTP/2 200\r\n\r\n",
    "/code-99": b"HTTP/1.1 099 Low\r\n\r\n",
    "/code-letters": b"HTTP/1.1 2x0 OK\r\n\r\n",
    "/code-long": b"HTTP/1.1 2000 OK\r\n\r\n",
    "/101": b"HTTP/1.1 101 Switching Protocols\r\nUpgrade: x\r\n\r\n",
    "/closed": b"",
    "/half-line": b"HTTP/1.1 200 O",
    "/half-head": HEAD + b"Content-Length: 2\r\n",
    "/only-newline": b"HTTP/1.1 200 OK\nContent-Length: 2\n\nok",
    "/return-inside": HEAD + b"X: a\rb\r\nContent-Length: 2\r\n\r\nok",
    "/zero-inside": HEAD + b"X: a\0b\r\nContent-Length: 2\r\n\r\nok",
    "/no-colon": HEAD + b"Content-Length 2\r\n\r\nok",
    "/blank-before-colon": HEAD + b"Content-Length : 2\r\n\r\nok",
    "/folded": HEAD + b"X: a\r\n b: c\r\nContent-Length: 2\r\n\r\nok",
    "/no-name": HEAD + b": a\r\nContent-Length: 2\r\n\r\nok",
    "/short": HEAD + b"Content-Length: 10\r\n\r\nshort",
    "/length-sign": HEAD + b"Content-Length: +2\r\n\r\nok",
    "/length-minus": HEAD + b"Content-Length: -2\r\n\r\nok",
    "/length-none": HEAD + b"Content-Length:\r\n\r\nok",
    "/length-list": HEAD + b"Content-Length: 2, 2\r\n\r\nok",
    "/junk-behind-size": HEAD + b"Transfer-Encoding: chunked\r\n\r\n2 9\r\nok\r\n0\r\n\r\n",
    "/junk-behind-end": chunks(b"ok", end=b"0 5\r\n\r\n"),
    "/blank-behind-size": HEAD + b"Transfer-Encoding: chunked\r\n\r\n2 \t; a=b\r\nok\r\n0\r\n\r\n",
    "/no-header-behind": chunks(b"ok", end=b"0\r\ngarbage here\r\n\r\n"),
    "/old-pieces": chunks(b"ok").replace(b"1.1", b"1.0"),
    "/http19": plain("ok").replace(b"1.1", b"1.9"),
    "/204-two-lengths": b"HTTP/1.1 204 No Content\r\nContent-Length: 0\r\nContent-Length: 5\r\n\r\n",
    "/control": HEAD + b"X: \x1b[31m\r\nContent-Length: 2\r\n\r\nok",
    "/long-signs-404": plain("≤" * 3000, code="404 Not Found"),
    "/length-huge": HEAD + b"Content-Length: 18446744073709551618\r\n\r\nok",
    "/two-lengths": HEAD + b"Content-Length: 2\r\nContent-Length: 3\r\n\r\nok!",
    "/two-ways": HEAD + b"Content-Length: 2\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nok\r\n0\r\n\r\n",
    "/packed-pieces": HEAD + b"Transfer-Encoding: gzip, chunked\r\n\r\n2\r\nok\r\n0\r\n\r\n",
    "/packed": HEAD + b"Content-Encoding: gzip\r\nContent-Length: 2\r\n\r\nok",
    "/piece-no-length": chunks(b"one", end=b"xyz\r\n\r\n"),
    "/piece-minus": chunks(b"one", end=b"-1\r\n\r\n"),
    "/piece-huge": chunks(b"one", end=b"fffffffffffffffff\r\nx"),
    "/piece-longer": HEAD + b"Transfer-Encoding: chunked\r\n\r\n2\r\nlong\r\n0\r\n\r\n",
    "/pieces-end": chunks(b"one", end=b""),
    "/pieces-half-end": chunks(b"one", end=b"0\r\n"),
}


def slowly(line, pieces, pause):
    for piece in pieces:
        line.sendall(piece)
        if over.wait(pause):
            return


def endless(line, first, piece):
    line.sendall(first)
    while not over.is_set():
        line.sendall(piece)


MOVING = {
    "/silent": lambda line: over.wait(60),
    "/drops": lambda line: slowly(line, [HEAD + b"Content-Length: 100\r\n\r\n", *[b"x"] * 100], 0.3),
    "/drops-head": lambda line: slowly(line, [bytes([c]) for c in HEAD * 20], 0.3),
    "/slow-pieces": lambda line: slowly(line, [HEAD + b"Transfer-Encoding: chunked\r\n\r\n", *[b"1\r\nx\r\n"] * 100], 0.3),
    "/in-parts": lambda line: slowly(line, [HEAD[:9], HEAD[9:] + b"Content-", b"Length: 6\r", b"\n\r", b"\n\xe2", b"\x89", b"\xa4 ok"], 0.02),
    "/half-second": lambda line: (over.wait(0.5), line.sendall(plain("waited"))),
    "/endless": lambda line: endless(line, HEAD + b"\r\n", b"x" * 65536),
    "/endless-pieces": lambda line: endless(line, HEAD + b"Transfer-Encoding: chunked\r\n\r\n", b"1\r\nx\r\n" * 1000),
    "/endless-line": lambda line: endless(line, HEAD + b"X: ", b"x" * 1000),
    "/endless-lines": lambda line: endless(line, HEAD, b"X: y\r\n" * 100),
    "/endless-early": lambda line: endless(line, b"", b"HTTP/1.1 100 Continue\r\n\r\n" * 100),
    "/endless-piece-line": lambda line: endless(line, HEAD + b"Transfer-Encoding: chunked\r\n\r\n1;", b"x" * 1000),
    "/endless-behind": lambda line: endless(line, chunks(b"one", end=b"0\r\n"), b"X: y\r\n" * 100),
    "/endless-404": lambda line: endless(line, b"HTTP/1.1 404 Not Found\r\n\r\n", b"x" * 65536),
}


# For each name: how many requests wait for /held at the same time, and the most that ever did.
held = collections.Counter()
most_held = collections.Counter()
counting = threading.Lock()


def hold(line, name):
    with counting:
        held[name] += 1
        most_held[name] = max(most_held[name], held[name])
        most_held["all"] = max(most_held["all"], sum(held.values()))
    over.wait(0.1)
    # Before the answer: the next request can be here at once.
    with counting:
        held[name] -= 1
    line.sendall(plain("held"))


def answer(line, port):
    head = b""
    while not head.endswith(b"\r\n\r\n"):
        part = line.recv(4096)
        if not part:
            return
        head += part
    path = head.split(b" ")[1].decode()
    asked[port, path] += 1
    requests.append(head)
    if path.startswith("/count?"):
        left = int(path[7:])
        line.sendall(leads(f"/count?{left - 1}", "307 Temporary Redirect") if left else plain("arrived"))
    elif path.startswith("/to?"):
        line.sendall(leads(path[4:]))
    elif path.startswith("/lasting?"):
        line.sendall(leads(path[9:], "301 Moved Permanently"))
    elif path.startswith("/held"):
        hold(line, re.search(rb"Host: ([^:\r]*)", head)[1].decode())
    elif path in MOVING:
        MOVING[path](line)
    else:
        line.sendall(FIXED.get(path, plain("?", code="404 Not Found")))


class Server:
    """secure: names of files with the certificate and its key. first: what is done with a connection in place of all else."""

    def __init__(self, secure=None, first=None, most=None, cuts=False):
        self.first, self.cuts = first, cuts
        self.context = None
        if secure:
            self.context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            self.context.load_cert_chain(*secure)
            if most:
                self.context.minimum_version = self.context.maximum_version = most
        self.socket = socket.create_server(("127.0.0.1", 0), backlog=128)
        self.port = self.socket.getsockname()[1]
        threading.Thread(target=self.serve, daemon=True).start()

    def serve(self):
        while True:
            line, _ = self.socket.accept()
            # Else the system holds back a small answer behind the end of the handshake for 40 ms.
            line.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            threading.Thread(target=self.one, args=(line,), daemon=True).start()

    def one(self, line):
        try:
            if self.first:
                self.first(line)
            elif self.context:
                line = self.context.wrap_socket(line, server_side=True)
                answer(line, self.port)
                if not self.cuts:
                    line.unwrap()
            else:
                answer(line, self.port)
                line.shutdown(socket.SHUT_WR)
        except (OSError, ssl.SSLError):
            pass
        finally:
            line.close()


# ---- certificates

folder = tempfile.mkdtemp(prefix="tessera-web-")


def openssl(*words):
    subprocess.run(["openssl", *words], cwd=folder, check=True, capture_output=True)


def certificate(name, *more, by="ca", names="DNS:localhost,IP:127.0.0.1", kind="CA:FALSE"):
    issuer = ["-CA", f"{by}.pem", "-CAkey", f"{by}.key"] if by else []
    names = ["-addext", f"subjectAltName={names}"] if names else []
    openssl("req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-keyout", f"{name}.key", "-out", f"{name}.pem", "-subj", f"/CN={name}", "-addext", f"basicConstraints=critical,{kind}", *names, *issuer, *more)
    return f"{folder}/{name}.pem", f"{folder}/{name}.key"


certificate("ca", by=None, names=None, kind="CA:TRUE")
certificate("other", by=None, names=None, kind="CA:TRUE")
good = certificate("good")
expired = certificate("expired", "-not_before", "20200101000000Z", "-not_after", "20200201000000Z")
early = certificate("early", "-not_before", "20900101000000Z", "-not_after", "20910101000000Z")
elsewhere = certificate("elsewhere", names="DNS:else.example,DNS:*.example")
unknown = certificate("unknown", by="other")
alone = certificate("alone", by=None)
nameless = certificate("nameless", names=None)
# good is no authority, so whatever it has signed is worth nothing.
certificate("signed-by-good", by="good")
with open(f"{folder}/chain.pem", "w") as chain:
    for part in ["signed-by-good", "good"]:
        chain.write(open(f"{folder}/{part}.pem").read())
os.environ["SSL_CERT_FILE"] = f"{folder}/ca.pem"

# ---- the program

PROGRAM = f"{folder}/ask"
check("the tests in ask.tes", subprocess.run([f"{ROOT}/_build/default/bin/main.exe", "test", f"{ROOT}/test/web/ask.tes"], capture_output=True, text=True).stdout, re.compile(r"\d tests run, 0 failed.*\n"))
subprocess.run([f"{ROOT}/_build/default/bin/main.exe", "build", f"{ROOT}/test/web/ask.tes", "-o", PROGRAM], check=True)


def ask(address, *paths, seconds=20, limit=1, code=0, env={}, within=None):
    begun = time.monotonic()
    done = subprocess.run([PROGRAM, str(seconds), str(limit), address, *paths], capture_output=True, text=True, timeout=60, env={**os.environ, **env})
    took = time.monotonic() - begun
    if within:
        check(f"{address} {paths[:3]} took {took:.2f} s", str(within[0] <= took <= within[1]), "True")
    check(f"{address} {paths[:3]}: how it ends", f"{done.returncode} {done.stderr}", f"{code} ")
    return done.stdout.split("\n")[1:-1]


web, safe = Server(), Server(good)
WEB, SAFE = f"http://localhost:{web.port}", f"https://localhost:{safe.port}"
# Taken, so that no other server gets this port, but nobody listens there.
taken = socket.socket()
taken.bind(("127.0.0.1", 0))
NOBODY = taken.getsockname()[1]

HTTP = "localhost: "
BAD = "BadAnswer: " + HTTP
WANTED = {
    "/": 'Ok "home"',
    "/words": 'Ok "≤ and\\nmore"',
    "/empty": 'Ok ""',
    "/no-reason": 'Ok "ok"',
    "/old": 'Ok "until the end"',
    "/small-letters": 'Ok "ok"',
    "/twice-the-same": 'Ok "ok"',
    "/more-than-said": 'Ok "ok"',
    "/chunks": 'Ok "one two ' + "x" * 20 + '"',
    "/chunks-more": 'Ok "fourend"',
    "/early": 'Ok "after two others"',
    "/204": 'Ok ""',
    "/in-parts": 'Ok "≤ ok"',
    "/many-pieces": "Ok 30000, and xxxxxxxxxx is the end from behind",
    "/60KB-head": 'Ok "ok"',
    "/70KB-head": BAD + "the lines in front of the answer have more than 64 KiB",
    "/8MiB": "Ok 8388608, and xxxxxxxxxx is the end from behind",
    "/8MiB-more": "LimitExceeded: the answer has more than 8 MiB",
    "/8MiB-chunks": "LimitExceeded: the answer has more than 8 MiB",
    "/says-1TB": "LimitExceeded: the answer has more than 8 MiB",
    "/endless": "LimitExceeded: the answer has more than 8 MiB",
    "/latin1": "InvalidText: the answer is no valid UTF-8",
    "/404": "Status 404 22: the server answered with the code 404: nothing here",
    "/500": "Status 500 0: the server answered with the code 500",
    "/long-404": re.compile("Status 404 8192: the server answered with the code 404: x{20,300}…?.{0,40}"),
    "/broken-404": "Status 404 13: the server answered with the code 404: this was a�ll",
    "/endless-404": re.compile("Status 404 8192: the server answered with the code 404: x{20,300}…?.{0,40}"),
    "/long-signs-404": re.compile("Status 404 2730: the server answered with the code 404: ≤{20,300}…?.{0,40}"),
    "/blank-behind-size": 'Ok "ok"',
    "/old-pieces": BAD + "the answer comes in pieces, which HTTP/1.0 has not",
    "/no-header-behind": BAD + "a line behind the answer is no header",
    "/304": "Status 304 0: the server answered with the code 304",
    "/red-404": "Status 404 9: the server answered with the code 404: ?[31mred?",
    "/to-home": 'Ok "home"',
    "/to-relative/a": 'Ok "≤ and\\nmore"',
    "/300": "Status 300 6: the server answered with the code 300: choose",
    "/302-nowhere": "Status 302 10: the server answered with the code 302: no address",
    "/302-two": BAD + "the answer leads elsewhere, but not to an address",
    "/302-odd": BAD + "the answer leads elsewhere, but not to an address",
    "/302-blank": BAD + "the answer leads elsewhere, but not to an address",
    "/count?5": 'Ok "arrived"',
    "/count?6": BAD + "more than 5 redirects, the last one from /count?…",
    "/round": BAD + "more than 5 redirects, the last one from /round",
    "/closed": "NoAnswer: localhost: the connection was closed without an answer",
    "/half-line": BAD + "the answer breaks off in front of its text",
    "/half-head": BAD + "the answer breaks off in front of its text",
    "/101": BAD + "the server wants to speak something else than HTTP/1.1",
    "/code-99": BAD + "the answer has a code that there is not",
    "/two-ways": BAD + "the answer says its length in two ways",
    **{path: BAD + "what answers there does not speak HTTP/1.1" for path in ["/http19", "/no-http", "/http2", "/code-letters", "/code-long"]},
    **{path: BAD + "a line in front of the answer does not end as it should" for path in ["/only-newline", "/return-inside", "/zero-inside"]},
    **{path: BAD + "a line in front of the answer is no header" for path in ["/control", "/no-colon", "/blank-before-colon", "/folded", "/no-name"]},
    **{path: BAD + "the length of the answer is no number" for path in ["/length-sign", "/length-minus", "/length-none", "/length-list", "/length-huge", "/two-lengths", "/204-two-lengths"]},
    **{path: BAD + "the answer is packed in a way that nobody has asked for" for path in ["/packed", "/packed-pieces"]},
    **{path: BAD + "a piece of the answer has no length" for path in ["/junk-behind-size", "/junk-behind-end", "/piece-no-length", "/piece-minus", "/piece-huge"]},
    **{path: BAD + "the answer is shorter than it says" for path in ["/short"]},
    "/piece-longer": BAD + "a piece of the answer is longer than it says",
    **{path: BAD + "the answer breaks off in front of its text" for path in ["/pieces-end", "/pieces-half-end"]},
    **{path: BAD + "the lines in front of the answer have more than 64 KiB" for path in ["/endless-line", "/endless-lines", "/endless-early", "/endless-piece-line", "/endless-behind"]},
}

linkcheck = f"{folder}/linkcheck"
subprocess.run([f"{ROOT}/_build/default/bin/main.exe", "build", f"{ROOT}/programs/linkcheck/src/main.tes", "-o", linkcheck], check=True)
os.makedirs(f"{folder}/slow")
with open(f"{folder}/slow/a.md", "w") as file:
    file.write(f"{WEB}/silent {WEB}/words")
# Its answer stands at the end. It takes 10 seconds, so it waits beside all others, and those only until it has asked.
slow = subprocess.Popen([linkcheck, "--web", "a.md"], cwd=f"{folder}/slow", stdout=subprocess.PIPE, text=True)

try:
    until = time.monotonic() + 9
    while not (asked[web.port, "/silent"] and asked[web.port, "/words"]) and time.monotonic() < until:
        time.sleep(0.01)
    # The same answers with https and without, one after the other and all at once.
    assert not set(FIXED) - set(WANTED), set(FIXED) - set(WANTED)
    for address, limit in [(WEB, 1), (SAFE, 1), (SAFE, 50)]:
        for path, got in zip(WANTED, ask(address, *WANTED, limit=limit), strict=True):
            check(f"{address.split(':')[0]} {path}, {limit} at once", got, WANTED[path])

    requests.clear()
    check("a question with a query", " ".join(ask(WEB, "/a?b=c&d=%20")), "Status 404 1: the server answered with the code 404: ?")
    check("what a server gets", requests[0].decode(), f"GET /a?b=c&d=%20 HTTP/1.1\r\nHost: localhost:{web.port}\r\nUser-Agent: tessera\r\nAccept-Encoding: identity\r\nConnection: close\r\n\r\n")

    # Another server, or this one without https, is not asked.
    before = asked.copy()
    for there in [f"{WEB}/", f"http://localhost:{safe.port}/", f"https://127.0.0.1:{safe.port}/x?key=1", f"//localhost:{web.port}/", "https://else.example/"]:
        whole = f"https:{there}" if there.startswith("//") else there
        shown = whole.split("?")[0] + ("?…" if "?" in whole else "")
        check(f"a redirect to {there}", ask(SAFE, f"/to?{there}")[0], f"Redirected {whole}: the server sends us to {shown}, and std.http goes to no other server by itself, nor from https to http: if you trust that one, ask there with a std.http.site of its own")
    check("nobody else was asked", str(sorted(set((asked - before)))), str(sorted((safe.port, f"/to?{there}") for there in [f"{WEB}/", f"http://localhost:{safe.port}/", f"https://127.0.0.1:{safe.port}/x?key=1", f"//localhost:{web.port}/", "https://else.example/"])))
    check("the whole address of the same server", ask(SAFE, f"/to?HTTPS://LOCALHOST:{safe.port}/words")[0], 'Ok "≤ and\\nmore"')

    # Certificates.
    refused = {
        "the certificate of localhost has expired": Server(expired),
        "the certificate of localhost is not valid yet; is the clock of this system right?": Server(early),
        "the certificate is not for localhost, but for else.example, *.example": Server(elsewhere),
        "the certificate is not for localhost, but for nobody": Server(nameless),
        "nobody whom this system trusts has signed the certificate of localhost; SSL_CERT_FILE can name a file with others": Server(unknown),
        re.compile("(nobody whom this system trusts has signed the certificate of localhost; SSL_CERT_FILE can name a file with others|the certificate of localhost is wrong: .*)"): Server(alone),
        re.compile("(nobody whom this system trusts has signed the certificate of localhost; SSL_CERT_FILE can name a file with others|the certificate of localhost is wrong: .*EndEntityUsedAsCa.*)"): Server((f"{folder}/chain.pem", f"{folder}/signed-by-good.key")),
    }
    for why, server in refused.items():
        got = ask(f"https://localhost:{server.port}", "/")[0]
        check(f"port {server.port}", got, re.compile("Untrusted: " + why.pattern) if isinstance(why, re.Pattern) else "Untrusted: " + why)
        check("and nothing was sent", str([port for port, _ in asked if port == server.port]), "[]")
    check("by its number", ask(f"https://127.0.0.1:{safe.port}", "/")[0], 'Ok "home"')
    check("TLS 1.2", ask(f"https://localhost:{Server(good, most=ssl.TLSVersion.TLSv1_2).port}", "/")[0], 'Ok "home"')
    cut = f"https://localhost:{Server(good, cuts=True).port}"
    check("https that ends without saying so", " | ".join(ask(cut, "/", "/old")), 'Ok "home" | NoAnswer: localhost: the connection broke off in the middle of the answer')

    # SSL_CERT_FILE.
    nothing = f"{folder}/good.key"
    check("no certificates in the file", ask(SAFE, "/", env={"SSL_CERT_FILE": nothing})[0], f"Untrusted: there is no certificate in {nothing}")
    check("no such file", ask(SAFE, "/", env={"SSL_CERT_FILE": f"{folder}/none"})[0], f"Untrusted: the certificates in {folder}/none cannot be read: No such file or directory")
    os.mkfifo(f"{folder}/pipe")
    check("a pipe", ask(SAFE, "/", env={"SSL_CERT_FILE": f"{folder}/pipe"}, within=(0, 1))[0], f"Untrusted: the certificates in {folder}/pipe cannot be read: it is no ordinary file")
    with open(f"{folder}/huge", "wb") as huge:
        huge.truncate(500 << 20)
    check("a huge file", ask(SAFE, "/", env={"SSL_CERT_FILE": f"{folder}/huge"}, within=(0, 1))[0], f"Untrusted: the certificates in {folder}/huge cannot be read: it has more than 16 MiB")
    check("a name that is no UTF-8", ask(SAFE, "/", env={"SSL_CERT_FILE": f"{folder}/\udcff\x1b[31m"})[0], re.compile("Untrusted: the certificates in .* cannot be read: No such file or directory"))
    for address in [WEB, SAFE]:
        check("a long path", ask(address, "/?" + "x" * 100000)[0], "Status 404 1: the server answered with the code 404: ?")
    check("those of the system", ask(SAFE, "/", env={"SSL_CERT_FILE": ""})[0], re.compile("Untrusted: (nobody whom this system trusts has signed|this system has no certificates).*"))

    # Nobody there.
    refusal = "NoAnswer: localhost: Connection refused"
    check("nobody there", ask(f"https://localhost:{NOBODY}", "/")[0], refusal)
    check("with a proxy", ask(f"https://localhost:{NOBODY}", "/", env={"HTTPS_PROXY": "http://me:secret@proxy"})[0], refusal + "; HTTPS_PROXY is set, and std.http does not use it yet")
    check("with one for http only", ask(f"https://localhost:{NOBODY}", "/", env={"http_proxy": "http://proxy"})[0], refusal)
    check("and http", ask(f"http://localhost:{NOBODY}", "/", env={"http_proxy": "http://proxy"})[0], refusal + "; http_proxy is set, and std.http does not use it yet")
    check("a proxy does not matter if it works", ask(WEB, "/", env={"http_proxy": "http://proxy"})[0], 'Ok "home"')
    check("a name that nobody has", ask("https://no.such.invalid", "/")[0], re.compile("NoAnswer: no.such.invalid: no address for this name: .*"))
    check("https where http is", ask(f"https://localhost:{Server(first=lambda line: line.sendall(FIXED['/404'])).port}", "/")[0], re.compile("NoAnswer: localhost: .*"))
    check("http where https is", ask(f"http://localhost:{safe.port}", "/")[0], re.compile("(NoAnswer|BadAnswer): localhost: .*"))

    # Time.
    quiet = Server(first=lambda line: over.wait(60))
    full = socket.create_server(("127.0.0.1", 0), backlog=0)
    # Its queue is full, so the system answers nobody else.
    waiting = [socket.socket() for _ in range(4)]
    for one in waiting:
        one.setblocking(False)
        one.connect_ex(full.getsockname())
    time.sleep(0.1)
    def late(where):
        address, path = where
        shown = path.split("?")[0] + ("?…" if "?" in path else "")
        check(f"{address}{path}", ask(address, path, seconds=1, within=(0.9, 1.6))[0], f"TimedOut: {address}{shown}: no answer within 1 seconds")

    with concurrent.futures.ThreadPoolExecutor(8) as together:
        list(together.map(late, [(WEB, "/silent"), (SAFE, "/silent"), (WEB, "/drops"), (SAFE, "/drops"), (WEB, "/drops-head"), (WEB, "/slow-pieces"), (f"https://localhost:{quiet.port}", "/?key=1"), (f"http://localhost:{full.getsockname()[1]}", "/")]))
    # One time for the whole call, and not for each part.
    check("redirects take from the same time", ask(WEB, "/to?/half-second", "/to?/to?/silent", seconds=1, limit=2, within=(0.9, 1.6))[1], f"TimedOut: {WEB}/silent: no answer within 1 seconds")

    # At once.
    check("50 at once", " ".join(sorted(set(ask(SAFE, *["/half-second"] * 50, limit=50, within=(0.5, 2.5))))), 'Ok "waited"')
    check("one that waits does not hold up the others", " | ".join(one[:12] for one in ask(WEB, "/silent", *["/half-second"] * 4, seconds=2, limit=2, within=(1.9, 2.6))), 'TimedOut: ht | Ok "waited" | Ok "waited" | Ok "waited" | Ok "waited"')

    # Signals. All wait at the same time, and then each gets its own.
    running = []
    for address, path in [(WEB, "/silent"), (SAFE, "/silent"), (f"https://localhost:{quiet.port}", "/")]:
        for sign in [signal.SIGINT, signal.SIGTERM]:
            for limit in [1, 3]:
                one = subprocess.Popen([PROGRAM, "20", str(limit), address, *[path] * limit], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, preexec_fn=lambda: signal.signal(signal.SIGINT, signal.SIG_DFL))
                running.append((one, sign, f"{sign.name} during {address}{path}, {limit} at once"))
    time.sleep(0.4)
    for one, sign, what in running:
        check(f"{what}: it still waits", str(one.poll()), "None")
        begun = time.monotonic()
        one.send_signal(sign)
        out, err = one.communicate(timeout=30)
        check(what, f"{one.returncode} {out!r} {err!r} {time.monotonic() - begun < 0.5}", f"{-sign} 'released\\n' '' True")

    # linkcheck, the program that asks many servers at the same time.
    notes = f"{folder}/notes"
    os.makedirs(f"{notes}/caf\udce9")

    def links(text, *words):
        """What it says to a file with this text, how it ends, and how long that took."""
        with open(f"{notes}/a.md", "w") as file:
            file.write(text)
        begun = time.monotonic()
        done = subprocess.run([linkcheck, *words], cwd=notes, capture_output=True, timeout=60)
        return done.stdout.decode(errors="replace"), f"{done.returncode} {done.stderr.decode()}", time.monotonic() - begun

    OTHER = f"http://127.0.0.1:{web.port}"
    before = len(requests)
    check("linkcheck without --web", " ".join(links(f"{WEB}/404 [a](b.md)", "a.md")[:2]), "a.md:1: there is no file b.md\n1 problem in 1 file\n 1 ")
    check("it asks nobody", str(len(requests) - before), "0")
    with open(f"{notes}/caf\udce9/latin.md", "wb") as file:
        file.write(b"caf\xe9")
    check("a file that is no UTF-8", links("", ".")[1], re.compile("2 linkcheck: caf.*/latin.md cannot be read: InvalidText\n"))
    check("a file that is not there", links("", "--web", "b.md")[1], "2 linkcheck: there is no file or folder b.md\n")
    before = asked[web.port, "/404"]
    lines = [
        (f"{WEB}/404", " is dead: 404"),
        (f"[a]({WEB}/404#b)", " is dead: 404"),
        (f"<{WEB}/>", None),
        (f"{WEB}/8MiB-more", None),
        (f"{WEB}/endless", None),
        (f"{WEB}/lasting?{OTHER}/words", None),
        (f"{WEB}/to?{OTHER}/404", f" is dead: 404 at {OTHER}/404"),
        (f"https://localhost:{Server(expired).port}/", " is dead: its certificate is wrong or too old"),
        (f"https://localhost:{NOBODY}/", " could not be checked: Connection refused"),
        (f"{SAFE}/words", None),
    ]
    said = "".join(f"a.md:{i + 1}: {re.search('http[^<)]*', text)[0]}{wrong_with}\n" for i, (text, wrong_with) in enumerate(lines) if wrong_with)
    out, end, _ = links("\n".join(text for text, _ in lines) + "\n", "--web", "a.md")
    check("linkcheck --web", out, said + "4 problems in 1 file\n9 addresses: 3 dead, moved unknown, 1 not checked\n")
    check("how it ends", end, "1 ")
    check("an address that stands there twice is asked once", str(asked[web.port, "/404"] - before), "2")  # and once more as that of 127.0.0.1
    most_held.clear()
    # 10 for each name directly, and 10 more that the other name leads to.
    out, end, _ = links(" ".join(f"{one}/held{i} {one}/to?{other}/held?{i}" for one, other in [(WEB, OTHER), (OTHER, WEB)] for i in range(10)), "--web", "a.md")
    check("two at a time for each server, also behind redirects, and both servers at the same time", f"{end}{sorted(most_held.items())}", "0 [('127.0.0.1', 2), ('all', 4), ('localhost', 2)]")
    check("a slow one", slow.communicate(timeout=30)[0], f"a.md:1: {WEB}/silent could not be checked: no answer within 10 seconds\nno problems in 1 file\n2 addresses: 0 dead, moved unknown, 1 not checked\n")
finally:
    over.set()
    slow.kill()
    subprocess.run(["rm", "-r", folder])

print(f"test/web.py: {count - wrong} of {count} right")
sys.exit(1 if wrong else 0)
