# money 2.4.0

**What you have to do: nothing.** All calls of 2.3.0 go on working and give the same results. Update when it suits you.
The package needs no permission, as before: leave your `tessera.permissions.toml` as it is.

**What happens by itself:** `tessera check` shows a note at each old call. `tessera check --fix` changes two of them for you:
`read(text)` becomes `Amount.parse(text)`, and `show(amount)` becomes `toText(amount)`.

**What you have to decide**, call by call. `--fix` leaves these alone, and they work at least until 3.0.0:
- `convert`: from which currency does your rate lead to which? Write `exchange(amount, rate)` with a rate such as
  `⟨from: "EUR", to: "USD", factor: 1.08⟩`. A wrong currency is now an `Err`. `inverse(rate)` is the way back.
- `isBig`: it says yes to 1,000 yen. What is your limit, in each currency? Write `isAtLeast(amount, limit)`; it is an `Err` if the currencies differ.

**New, if you want it:** `todaysRates(site, "EUR")` asks a server that you pick with `http.site(address)`. Your `main` then needs `uses net`.
