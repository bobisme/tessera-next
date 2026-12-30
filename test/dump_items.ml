let () = Random.init (int_of_string Sys.argv.(1)); print_string (Random_items.program ())
