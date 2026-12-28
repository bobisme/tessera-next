# Tessera

A programming language that AI agents write and people read. Values never change, a program can only do what it says it does, and it
stops rather than give a wrong result. It compiles to small, fast native programs.

```tessera
birdRow((bird, rows): (String, Array Sighting)) → String ←
  total ← sum(map(rows, r ↦ r.count))
  mean ← formatFixed(total ÷ length(rows), 1)
  f"{padEnd(bird, 8, ' ')}{padStart(f"{total}", 5, ' ')}{padStart(mean, 7, ' ')}"
```

The [guide](guide/WRITING.md) shows the whole language. The compiler can do a part of it so far; [programs](programs/README.md) says how far it is.

```sh
./check                                                  # needs OCaml 5.5 with dune (opam), Rust, a C compiler and mold
_build/default/bin/main.exe build programs/birds/program.tes -o /tmp/birds
printf 'heron marsh 4\nheron lake 11\n' | /tmp/birds
```

[AGENTS.md](AGENTS.md) has the rules for working on it.
