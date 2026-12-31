(* State.parse for a type whose cases have words: Open as "open". The words themselves stand in the table of types, and what a text
   shows of them is in lower.ml. *)

open Types
open Syntax
open Scope
module T = Typed

let error_type = Con ("WordError", [])

(* `key`: the type as it stands in the table. The function gets its body from `define`. *)
let signature (table : Types.table) key =
  let d = Hashtbl.find table key in
  let result = result (Con (key, List.map (fun param -> Var param) d.params)) error_type in
  { id = key ^ ".parse"; tparams = d.params; ptypes = [ string ]; result; where = []; sizes = None; asks = None }

(* State.parse, as somebody wrote it. None: it could still be a function of the library. *)
let find env pos typ name =
  if env.in_library then None
  else
    match Option.map look (Type_names.type_named env.world pos typ) with
    | Some (Con (key, parts)) when name = "parse" -> (
        match (words env.world.table key, shape env.world.table key parts) with
        | _ :: _, Cases cases -> (
            match List.find_opt (fun (_, parts) -> parts <> []) cases with
            | Some (case, _) -> error pos "there is no %s.parse, because the case %s holds values; write a function for it" typ case
            | None -> Some (signature env.world.table key))
        | [], Cases _ when not (Hashtbl.mem env.world.library.types key) ->
            error pos "there is no %s.parse, because its cases have no words; give them some, as in Open as \"open\"" typ
        | _ -> None)
    | _ -> None

(* Both answers of the compiler get this body: a match on the text. *)
let define (table : Types.table) functions key pos =
  match shape table key (List.map (fun param -> Var param) (Hashtbl.find table key).params) with
  | Cases cases when words table key <> [] && List.for_all (fun (_, parts) -> parts = []) cases ->
      let s = signature table key in
      let make ty e = { T.e; ty; pos } in
      let own = rename "text" in
      let text = make string (T.Local own) in
      let good = match s.result with Con (_, good :: _) -> good | _ -> assert false in
      let all = List.mapi (fun tag (case, _) -> word_of table key tag case) cases in
      let arm tag word =
        { T.pattern = { T.p = T.PText word; pty = string }; guard = None; body = make s.result (T.Case (0, [ make good (T.Case (tag, [])) ])); at = pos }
      in
      let list = make (array string) (T.Array (List.map (fun word -> T.One (make string (T.Text word))) all)) in
      let failed = make s.result (T.Case (1, [ make error_type (T.Product [ text; list ]) ])) in
      let otherwise = { T.pattern = { T.p = T.PAny; pty = string }; guard = None; body = failed; at = pos } in
      let body = make s.result (T.Match (text, List.mapi arm all @ [ otherwise ])) in
      let params = [ ({ T.p = T.PName own; pty = string }, string) ] in
      Hashtbl.replace functions s.id { T.id = s.id; types = s.tparams; params; result = s.result; uses = []; requires = []; validates = []; ensures = []; body = Some (Here body); at = pos }
  | _ -> ()
