# Writing a Tessera package

> [WRITING.md](WRITING.md) comes first: it has the language and how to use a package. This page adds what you need when other people use your
> code. Built are packages in a folder, `path = "../weather"`, and their permissions; versions, `replaced`, `deprecated`, `net` with the names of servers and `group` are not. *(proposed)* marks what is not decided.

A package has a `tessera.toml`, and a `lib.tes` in its folder `src`. What stands there as `pub` is all that others can use, always as `weather.today`; every parameter and result of it
needs a type. `pub type` offers a type with its fields and cases, and `pub opaque type` hides them. A line `pub self.forecast.today` or `pub Weather` offers what stands
in another file of the package, and needs its `pub` there too. Without such a line, `pub` in another file is for the package itself.

```tessera
# src/lib.tes
pub Weather
pub self.forecast.today
```

- A type that shows in what you offer has to be offered, too, or nobody could name it: `this package offers today, but not the type Weather in it`.
- If a type of another package shows there, whoever uses yours can only name it with an entry of their own for that package.
- `self` is always the package in which it stands. Your tests run for you alone, not for those who use the package.

## Permissions

A program that uses your package has to allow what it does outside of the program:

- The names are those of `uses`, except that `process` names the programs: `process = ["git"]`. Such a program can do anything, so
  `sh` or `env` allow everything. The name has to stand in the call, as in `std.process.run("git", …)`; another one cannot be allowed.
  **Who may start `git` may do all that `git` can be told to do,** by its words and by variables such as `GIT_SSH_COMMAND` or `LD_PRELOAD`, and that includes starting other programs. The entry only says which file starts.
- A package can run a command that it was handed, without an entry: whoever wrote `std.process.command("git", …)` answers for it. But it can change only commands that the same
  function has made, or a constant of the same file that was made there. In your own program every function may change what it gets, as in `inFolder(command, folder)`.
- `check`, `run`, `test` and `build` refuse a package that needs more, so your package never finds out while it runs and has no error to
  handle. A file that the system does not let it read gives the error `IOError.Denied`, as for every program.
- Only the functions that somebody reaches count, and a function that they pass in counts as theirs. Only the file of the program counts, also
  for a package that your package uses: one of your own is there for your own tests. The standard library needs no entry.
- An effect belongs to the package in whose code the name of the operation stands, such as `std.io.print`, whoever calls the function and
  wherever it was stored. Tasks need no permission, and neither does a file or a connection that somebody hands over.
- A new version that needs more stops everybody who updates, and the message says so. Ask for as little as you can.

*(The web is still proposed. Today a package that calls `std.http.get` needs `uses = ["net"]`, also for a site that it is handed.)* With `net`, a package needs the permission to pick an address, not to use one that it is handed. So write a package that talks to a
server in this way, and it needs no entry:

```tessera
pub today(site: std.http.Site, city: String) → Result Weather (std.http.Error | JsonError)
  uses net
  ← Weather.fromJson(std.http.get(site, f"/today?city={std.url.encode(city)}")?)
```

The program picks: `site ← std.http.site(address)?` and then `weather.today(site, "Oslo")`. A `Site` leads to this one server.

Until that is built, take a function that asks, `get: String → Result String String`. The program writes it, so what it needs counts as the program's.

## Changing a package without breaking anybody

**A new function, a new type:** just add it. Whoever uses it writes your name in front, so theirs stay theirs.
But a new `pub` function **below** a type that takes a value of it first breaks everybody who has a function of the same name for this type, `toText(amount: money.Amount)`, or for all
types, and then also below a type that is new:
`toText(x)` could mean both, and that is refused. Write it as a plain function, `money.toText(amount)`.

**A new field in a record** breaks everybody who gives all fields. If it has a default, it breaks nobody who wrote the dots,
`⟨top: 2, ..⟩`; so tell your users to write them for settings.

**A better name or better parameters:** `replaced` keeps the old function working and says how to do without it. `check` gives a note at
each call, and `check --fix` puts the body in its place, here `size(⟨width: 3, height: 4⟩)` for `area(3, 4)`. Where that would change
what the program does, it leaves the call alone and says so. The body may only use what is public:

```tessera
## Takes a record now, so nobody mixes up width and height.
pub replaced area(width: I64, height: I64) → I64 ← size(⟨width, height⟩)
```

**No call can be rewritten without making something up:** write `deprecated`. `check` shows the comment, and `check --fix` leaves the
call alone:

```tessera
## Use isHeavy and pass the whole parcel.
pub deprecated heavy(weight: I64) → Bool ← weight > 20000
```

**Another result:** a function that does something else needs a name of its own. Do not change what an old name does.

**A type with a rule in a new function:** name its `make` in the comment and in what you write to your users, `Rate.make(⟨from, to, factor⟩)?`.
A plain record is refused there, unless its values are written out.

**Another look in text:** `f"{amount}"` works for every type from the start. If you change it later, other programs print something else, and
nothing warns them. So give a type its look in its first version, or wait for the next major version.

Remove old functions with the next major version, not before.

## Names for requirements

Several requirements of a type can get a name. A property below it is tested for each type that is used as a `Shape`, with random values
for the names that nothing explains, here `x`:

```tessera
group Shape s ←
  area(s) → F64
  name(s) → String
  property area(x) ≥ 0

report(shapes: Array s) → String
  where Shape s
  ← join(map(shapes, x ↦ f"{name(x)} {area(x)}"), "\n")
```
