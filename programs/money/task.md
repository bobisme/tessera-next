# Clean up our money package

This is what `src/lib.tes` of our package `money`, version 2.3.0, offers. The bodies are left out; write them as you need them.

```tessera
## An amount in cents, with its currency, such as "EUR".
pub type Amount ← ⟨cents: I64, currency: String⟩

## Reads "12.50 EUR".
pub read(text: String) → Result Amount String

## Writes "12.50 EUR".
pub show(amount: Amount) → String

## Changes the currency. The rate says how much of the new currency one unit of the old one is worth.
pub convert(amount: Amount, rate: F64, currency: String) → Amount

## Whether an amount needs a second signature: from 1,000.00 on.
pub isBig(amount: Amount) → Bool

## Adds amounts of one currency.
pub total(amounts: Array Amount) → Result Amount String
```

Six teams use it, with some hundred calls. They do not all update on the same day, and an update must not break anybody.

What we want in version 2.4.0:

1. The names should be the usual ones of the language. `read` and `show` were a bad idea.
2. A rate alone is dangerous: twice somebody passed it the wrong way around, or for another currency. A rate should know from which currency it leads to which, and converting an amount of another currency should be an error and not a wrong number. Offer the way back, too.
3. `isBig` is wrong: 1,000 yen are no large amount. The limit depends on the currency and on the company, so whoever asks has to say it. We cannot guess the limit of the other teams.
4. Offer today's rates from a server. It answers `GET /rates?base=EUR` with `{"base": "EUR", "day": "2026-12-27", "rates": {"USD": 1.08, "SEK": 11.2}, "source": "..."}`. Our security people look closely at every package that wants to go to the network, so ask for as little as possible.
5. The file has become too long. Put amounts, rates and the server into files of their own. For the teams nothing may change by that.

Write the package: `tessera.toml`, `src/lib.tes`, the other files, with tests. Write `letter.md`, at most 15 lines to the teams: what they have to do, what happens by itself, what they have to decide. And write `example.tes`, a small program of one of the teams that uses the new version: it reads an amount from its command line, gets today's rate to a currency that is also given there, and prints the result.
