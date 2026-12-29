(* Writes library_snapshot.ml: the library as the checker leaves it, for the compiler to start with (Check.use_snapshot). *)
let () = Printf.printf "let text = %S\n" (Tessera.Check.snapshot ())
