(* Nothing old is collected while `work` runs, as long as the heap is small: most programs are over before it would pay. A large program needs its memory for other
   things, so from 256 MB on it is as without this. *)

external until : int -> unit = "tessera_ramp_until" [@@noalloc]

let limit = 256 * 1024 * 1024

let up ?(limit = limit) work =
  until limit;
  fst (Gc.ramp_up work)
