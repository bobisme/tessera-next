(* SHA-256 for the evaluator, with the same state between two pieces as backend/runtime/src/digest.rs: the eight numbers, how many bytes there were, and those
   behind the last full block. "" is the state in front of the first piece. Simple on purpose, like all of the evaluator: the tests compare the two. *)

let start = [| 0x6a09e667; 0xbb67ae85; 0x3c6ef372; 0xa54ff53a; 0x510e527f; 0x9b05688c; 0x1f83d9ab; 0x5be0cd19 |]

let k =
  [|
     0x428a2f98; 0x71374491; 0xb5c0fbcf; 0xe9b5dba5; 0x3956c25b; 0x59f111f1; 0x923f82a4; 0xab1c5ed5;
     0xd807aa98; 0x12835b01; 0x243185be; 0x550c7dc3; 0x72be5d74; 0x80deb1fe; 0x9bdc06a7; 0xc19bf174;
     0xe49b69c1; 0xefbe4786; 0x0fc19dc6; 0x240ca1cc; 0x2de92c6f; 0x4a7484aa; 0x5cb0a9dc; 0x76f988da;
     0x983e5152; 0xa831c66d; 0xb00327c8; 0xbf597fc7; 0xc6e00bf3; 0xd5a79147; 0x06ca6351; 0x14292967;
     0x27b70a85; 0x2e1b2138; 0x4d2c6dfc; 0x53380d13; 0x650a7354; 0x766a0abb; 0x81c2c92e; 0x92722c85;
     0xa2bfe8a1; 0xa81a664b; 0xc24b8b70; 0xc76c51a3; 0xd192e819; 0xd6990624; 0xf40e3585; 0x106aa070;
     0x19a4c116; 0x1e376c08; 0x2748774c; 0x34b0bcb5; 0x391c0cb3; 0x4ed8aa4a; 0x5b9cca4f; 0x682e6ff3;
     0x748f82ee; 0x78a5636f; 0x84c87814; 0x8cc70208; 0x90befffa; 0xa4506ceb; 0xbef9a3f7; 0xc67178f2;
  |]

let compress state block from =
  let right x n = ((x lsr n) lor (x lsl (32 - n))) land 0xFFFFFFFF in
  let w = Array.make 64 0 in
  for i = 0 to 63 do
    w.(i) <-
      (if i < 16 then Int32.to_int (String.get_int32_be block (from + (4 * i))) land 0xFFFFFFFF
       else
         let a = w.(i - 15) and b = w.(i - 2) in
         (w.(i - 16) + (right a 7 lxor right a 18 lxor (a lsr 3)) + w.(i - 7) + (right b 17 lxor right b 19 lxor (b lsr 10))) land 0xFFFFFFFF)
  done;
  let v = Array.copy state in
  for i = 0 to 63 do
    let a = v.(0) and e = v.(4) in
    let one = v.(7) + (right e 6 lxor right e 11 lxor right e 25) + ((e land v.(5)) lxor (lnot e land v.(6))) + k.(i) + w.(i) in
    let two = (right a 2 lxor right a 13 lxor right a 22) + ((a land v.(1)) lxor (a land v.(2)) lxor (v.(1) land v.(2))) in
    Array.blit v 0 v 1 7;
    v.(4) <- (v.(4) + one) land 0xFFFFFFFF;
    v.(0) <- (one + two) land 0xFFFFFFFF
  done;
  Array.map2 (fun old now -> (old + now) land 0xFFFFFFFF) state v

let add kept part =
  let state, count, rest =
    if kept = "" then (start, 0, "")
    else (Array.init 8 (fun i -> Int32.to_int (String.get_int32_be kept (4 * i)) land 0xFFFFFFFF), Int64.to_int (String.get_int64_be kept 32), String.sub kept 40 (String.length kept - 40))
  in
  let all = rest ^ part in
  let blocks = String.length all / 64 in
  let state = List.fold_left (fun state i -> compress state all (64 * i)) state (List.init blocks Fun.id) in
  let out = Bytes.create 40 in
  Array.iteri (fun i word -> Bytes.set_int32_be out (4 * i) (Int32.of_int word)) state;
  Bytes.set_int64_be out 32 (Int64.of_int (count + String.length part));
  Bytes.to_string out ^ String.sub all (64 * blocks) (String.length all - (64 * blocks))

let finish kept =
  let kept = add kept "" in
  let count = Int64.to_int (String.get_int64_be kept 32) in
  let bits = Bytes.create 8 in
  Bytes.set_int64_be bits 0 (Int64.of_int (8 * count));
  let zeros = (119 - (count mod 64)) mod 64 in
  let ended = add kept ("\x80" ^ String.make zeros '\000' ^ Bytes.to_string bits) in
  String.concat "" (List.init 32 (fun i -> Printf.sprintf "%02x" (Char.code ended.[i])))
