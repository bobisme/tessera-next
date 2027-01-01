(* Which functions call each other. *)

(* A number for each function; those that call each other, also through others, have the same (Tarjan's algorithm). *)
let groups functions =
  let calls = Hashtbl.create 64 and index = Hashtbl.create 64 and group = Hashtbl.create 64 in
  List.iter (fun (id, called) -> Hashtbl.replace calls id called) functions;
  let waiting = ref [] in
  (* The first function of all that it reaches and that are still waiting. *)
  let rec visit id =
    match Hashtbl.find_opt index id with
    | Some n -> if Hashtbl.mem group id then max_int else n
    | None ->
        let n = Hashtbl.length index in
        Hashtbl.replace index id n;
        waiting := id :: !waiting;
        let low = List.fold_left (fun low other -> if Hashtbl.mem calls other then min low (visit other) else low) n (Hashtbl.find calls id) in
        let rec take = function other :: rest -> Hashtbl.replace group other n; if other = id then waiting := rest else take rest | [] -> () in
        if low = n then (take !waiting; max_int) else low
  in
  List.iter (fun (id, _) -> ignore (visit id)) functions;
  group
