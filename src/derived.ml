(* Functions of the library whose body follows from a type, such as Json.read. In the library their body is a lone ?. Here each
   type gets one of its own, as checked code like that of any other function. So the native code and the evaluator need to know nothing
   about JSON, and whatever else is made of the fields and cases of a type can come into the list below. *)

open Types
open Typed

(* A library type that is a text to the world outside has both of these functions: date.Date.parse and date.Date.shown. *)
let is_text functions name = Hashtbl.mem functions (name ^ ".parse") && Hashtbl.mem functions (name ^ ".shown")

(* The function toJson or fromJson of the program that stands beside this type. A file has at most one of each, and Declarations sees to it
   that they are for a type of the same file. *)
let beside program name ty =
  match look ty with
  | Con (key, _) -> (
      let id = match split_file key with "", _ -> name | file, _ -> file ^ "/" ^ name in
      let about f =
        match (name, f.params, look f.result) with
        | "toJson", [ (_, ty) ], _ | "fromJson", _, Con (_, [ ty; _ ]) -> ( match look ty with Con (other, _) -> other = key | _ -> false)
        | _ -> false
      in
      match Hashtbl.find_opt program.functions id with Some f when about f -> Some f | _ -> None)
  | _ -> None

(* ---- to write checked code ---- *)

let nowhere = { Syntax.file = "library"; line = 1; col = 1 }
let make ty e = { e; ty; pos = nowhere }
let int n = make i64 (Int (Int64.of_int n))
let text t = make string (Text t)
let truth b = make bool (Bool b)
let local name ty = make ty (Local name)
let list item all = make (array item) (Array (List.map (fun one -> One one) all))
let call id types arguments result =
  make result (Call (make (Fun (List.map (fun a -> a.ty) arguments, result)) (Global (id, types)), arguments))

let any ty = { p = PAny; pty = ty }
let name name ty = { p = PName name; pty = ty }
let case tag parts ty = { p = PCase (tag, parts); pty = ty }
let number n = { p = PInt (Int64.of_int n); pty = i64 }

(* match value: pattern → body, … *)
let choose value arms ty = make ty (Match (value, List.map (fun (pattern, body) -> { pattern; guard = None; body; at = nowhere }) arms))
let bind own value body = make body.ty (Let (name own value.ty, value, body))

let define program id ?(types = []) params result body =
  let params = List.map (fun (own, ty) -> (name own ty, ty)) params in
  Hashtbl.replace program.functions id
    { id; types; params; result; uses = []; requires = []; validates = []; ensures = []; body = Some body; at = nowhere }

(* A value that is made only once. *)
let constant program id value =
  Hashtbl.replace program.constants id value;
  make value.ty (Constant id)

(* ---- which function is meant ---- *)

(* What is still open can be anything, so it becomes the same as in Lower.concrete. *)
let rec closed ty =
  match look ty with
  | Con (name, parts) -> Con (name, List.map closed parts)
  | Tuple parts -> Tuple (List.map closed parts)
  | Fun (params, result) -> Fun (List.map closed params, closed result)
  | Unknown _ -> unit
  | Var name -> failwith ("a type is left open: " ^ name)

let makers : (string, program -> ty -> string -> func -> unit) Hashtbl.t = Hashtbl.create 4

(* The function with this name, for these types. If its body follows from a type, that is made when somebody asks for the first time. *)
let find program id types =
  let f = Hashtbl.find program.functions id in
  if f.body <> None then f
  else
    match (Hashtbl.find_opt makers id, types) with
    | Some make, [ ty ] ->
        let ty = closed ty in
        let own = Printf.sprintf "%s<%s>" id (Types.show ~exact:true ty) in
        if not (Hashtbl.mem program.functions own) then make program ty own f;
        Hashtbl.find program.functions own
    | _ -> f
