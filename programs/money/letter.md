# money 2.4.0

**What you have to do: nothing.** All calls of 2.3.0 go on working and give the same results. Update when it suits you.
The package needs no permission, as before: leave your `tessera.permissions.toml` as it is.

**Two new names**, whenever you touch such a line: `money.read(text)` is `money.Amount.parse(text)` now, and `money.show(amount)` is `money.toText(amount)`.
`tessera check` does not point at the old names yet. They work at least until 3.0.0, like the two below.

**What you have to decide**, call by call:
- `convert`: from which currency does your rate lead to which? Make it with `money.Rate.between("EUR", "USD", 1.08)?` and write `money.exchange(amount, rate)?`.
  A wrong currency is an `Err` now. `money.inverse(rate)` is the way back.
- `isBig`: it says yes to 1,000 yen. What is your limit, in each currency? Write `money.isAtLeast(amount, limit)?`; it is an `Err` if the currencies differ.

**New, if you want it:** `money.todaysRates(get, "EUR")?`. You write `get`, which asks a server of your choice for a path; `example/` shows it with `std.http`.
