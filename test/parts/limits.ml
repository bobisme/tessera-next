(* What the suite and the compiler spend: costs/, a busy machine, the collector. *)

open Tessera
open Harness

(* 400 MB in large pieces, which nobody touches. *)
let ramp () =
  apart (fun check ->
      let collections limit =
        let count () = (Gc.quick_stat ()).major_collections in
        let before = count () in
        Ramp.up ~limit (fun () ->
            (* One collection is enough of an answer: each goes through the whole library. *)
            let rec go rounds =
              if rounds > 0 && count () = before then (
                ignore (Sys.opaque_identity (Bytes.create 40_000_000));
                Gc.minor ();
                go (rounds - 1))
            in
            go 10;
            count () - before)
      in
      Gc.set { (Gc.get ()) with space_overhead = 20 };
      check "a small heap is not collected" ~got:(string_of_int (collections max_int)) ~wanted:"0";
      check "a large heap is collected" ~got:(string_of_bool (collections 1 > 0)) ~wanted:"true")

let costs () =
  let shown lines = String.concat " " (List.map (fun (name, n) -> Printf.sprintf "%s %.0f" name n) lines) in
  let read text = match Cost.read_costs text with Some lines -> shown lines | None -> "none" in
  check "a number in costs/, also after a merge" ~got:(String.concat " " (List.map read [ "12 a\n3 a, native\n"; "<<<<<<< a\n12 a\n=======\n13 a\n>>>>>>> b\n"; "" ])) ~wanted:"a 12 a, native 3 none none";
  let real = !Cost.names in
  Cost.names := [ "a"; "b" ];
  let sums = Cost.by_part [ ("a", 1.0); ("a, evaluator", 2.0); ("b, native", 4.0); ("collect", 8.0); ("end", 16.0); ("b, native", 1.0) ] in
  let gone = Cost.left_behind [ "a.txt"; "c.txt"; "suite.txt" ] in
  Cost.names := real;
  check "what belongs to a part" ~got:(String.concat " " (shown sums :: gone)) ~wanted:"a 1 a, evaluator 2 b, native 5 suite 24 c.txt";
  let judge parts = Option.value ~default:"fine" (Cost.above ~written:[ ("a", 1000.0); ("b", 200.0) ] parts) in
  let got =
    String.concat "\n"
      (List.map judge
         [
           [ ("a", 1290.0); ("b", 490.0) ];
           [ ("a", 1310.0); ("b", 600.0) ];
           [ ("b", 0.0); ("new", 310.0) ];
           (* That b had less to do is no room for the others. *)
           [ ("a", 1290.0); ("b", 0.0); ("c", 280.0); ("d", 280.0); ("e", 100.0) ];
         ])
  in
  check "which part costs more than costs/ says" ~got
    ~wanted:"fine\nb: 600 M instructions, not 200\nnew: 310 M instructions, not 0\nall together: 950 M instructions more, most of them in a"

let busy () =
  let busy after = if Build.is_busy ~before:(Some (100.0, 900.0)) ~after ~ours:10.0 then "busy" else "quiet" in
  check "when a machine is busy" ~wanted:"quiet quiet busy quiet"
    ~got:(String.concat " " (List.map busy [ Some (110.0, 990.0); Some (140.0, 960.0); Some (150.0, 950.0); None ]));
  check "the time of the cores is known" ~got:(string_of_bool (Build.cores () <> None)) ~wanted:"true"

let () = part __FILE__ ~side:"small ones" (fun () -> ramp (); busy (); costs ())
