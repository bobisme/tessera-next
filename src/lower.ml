(* A checked program to Core: one copy of a function for each set of types it is used with, functions inside of functions
   become functions of their own that take their values along, and `match` becomes tests. *)

open Types
open Typed
module C = Core

module Names = Map.Make (String)

type state = {
  program : program;
  made : (string, unit) Hashtbl.t; (* functions that exist or are waiting *)
  waiting : (unit -> C.func) Queue.t;
  mutable next : int;
}

type env = { s : state; vars : (string * ty) list; locals : C.exp Names.t; name : string }

let fresh s =
  s.next <- s.next + 1;
  s.next

(* Asks for a function by its name. It is made later, so functions may call each other. *)
let ask s name make =
  if not (Hashtbl.mem s.made name) then (
    Hashtbl.replace s.made name ();
    Queue.add make s.waiting);
  name

(* Binds a value to a variable, unless it is one already. *)
let bind s value body =
  match value with
  | C.Var _ | C.Int _ | C.Str _ -> body value
  | _ ->
      let v = fresh s in
      let rest = body (C.Var v) in
      C.Let (v, value, rest)

let rec bind_all s values body =
  match values with [] -> body [] | value :: rest -> bind s value (fun v -> bind_all s rest (fun vs -> body (v :: vs)))

let place (pos : Syntax.pos) =
  if pos.file = "library" then Printf.sprintf "in the library, line %d: " pos.line else Printf.sprintf "line %d: " pos.line

let truth b = C.Int (if b then 1L else 0L)
let negate c = C.If (c, truth false, truth true)
let both a b = C.If (a, b, truth false)
let equal_int a b = C.Op (C.IEqual, [ a; b ])
let join pieces = match pieces with [ one ] -> one | _ -> C.Runtime ("Array_join", [ C.Array pieces; C.Str "" ])
let ignore_then s value body = C.Let (fresh s, value, body)

(* What does not know its type any more can stand for anything. *)
let concrete vars ty =
  let rec go ty =
    match look ty with
    | Con (name, parts) -> Con (name, List.map go parts)
    | Tuple parts -> Tuple (List.map go parts)
    | Fun (params, result) -> Fun (List.map go params, go result)
    | Var name -> failwith ("a type is left open: " ^ name)
    | Unknown _ -> unit
  in
  go (substitute vars ty)

let named name types = if types = [] then name else Printf.sprintf "%s<%s>" name (String.concat ", " (List.map Types.show types))

let parts_of s ty =
  match ty with
  | Tuple parts -> `Product (List.map (fun ty -> ("", ty)) parts)
  | Con (name, arguments) -> (
      match shape s.program.types name arguments with
      | Record fields -> `Product fields
      | Cases cases -> `Cases (name, cases)
      | Basic -> ( match arguments with [ item ] when name = "Array" -> `Array item | _ -> `Basic name))
  | _ -> `Basic "Unit"

(* ---- the locals that a function takes along ---- *)

let rec free bound found e =
  let all = List.fold_left (free bound) in
  match e.e with
  | Local name -> if List.mem name bound || List.mem name found then found else name :: found
  | Int _ | Float _ | Text _ | Rune _ | Bool _ | Unit | Global _ | Constant _ -> found
  | Join es | Case (_, es) | Product es -> all found es
  | Show a | Part (a, _) | Negative a | ToFloat a | Try a -> free bound found a
  | Array items -> all found (List.map (function One a | Spread a -> a) items)
  | Index (a, b) | Arithmetic (_, a, b) | Compare (_, a, b) -> all found [ a; b ]
  | Call (f, es) -> all found (f :: es)
  | If (a, b, c) -> all found [ a; b; c ]
  | Lambda (params, body) -> free (List.concat_map (fun (p, _) -> names p) params @ bound) found body
  | Let (p, a, b) -> free (names p @ bound) (free bound found a) b
  | Match (a, arms) ->
      List.fold_left
        (fun found (arm : arm) -> List.fold_left (free (names arm.pattern @ bound)) found (Option.to_list arm.guard @ [ arm.body ]))
        (free bound found a) arms

and names pattern =
  match pattern.p with
  | PName name -> [ name ]
  | PCase (_, parts) | PProduct parts -> List.concat_map names parts
  | PArray (a, rest, b) -> List.concat_map names (a @ Option.to_list rest @ b)
  | PAny | PInt _ | PText _ | PRange _ | POr _ -> []

(* ---- what a type brings along: its text, =, <, a hash, random values ---- *)

let is_enum cases = List.for_all (fun (_, parts) -> parts = []) cases

(* One branch for each case. *)
let by_case s value cases branch =
  bind s (C.Word (value, 0)) (fun tag ->
      let rec go i = function
        | [] -> C.Stop "a value has no case"
        | [ last ] -> branch i last
        | case :: rest -> C.If (equal_int tag (C.Int (Int64.of_int i)), branch i case, go (i + 1) rest)
      in
      go 0 cases)

let rec library s id types arguments = C.Call (func s id types, arguments)

(* A function that takes nothing along, as a value. *)
and as_value s name count =
  let wrapper =
    ask s (name ^ " as a value") (fun () ->
        let params = List.init count (fun _ -> fresh s) in
        { C.name = name ^ " as a value"; params = fresh s :: params; body = C.Call (name, List.map (fun v -> C.Var v) params) })
  in
  C.Closure (wrapper, [])

(* A function of one or two values that is made for a type. *)
and derived s what ty count body =
  let name = named what [ ty ] in
  ask s name (fun () ->
      let params = List.init count (fun _ -> fresh s) in
      { C.name; params; body = body (List.map (fun v -> C.Var v) params) })

and show s ty value =
  match parts_of s ty with
  | `Basic "I64" -> C.Runtime ("I64_text", [ value ])
  | `Basic "F64" -> C.Runtime ("F64_text", [ value ])
  | `Basic "String" -> library s "String.quoted" [] [ value ]
  | `Basic "Bool" -> C.If (value, C.Str "true", C.Str "false")
  | `Basic "Rune" -> C.Call (derived s "show" ty 1 show_rune, [ value ])
  | `Basic _ -> ignore_then s value (C.Str "()")
  | _ -> C.Call (show_function s ty, [ value ])

and show_rune values =
  let rune = List.hd values in
  let special = [ (10, "'\\n'"); (9, "'\\t'"); (13, "'\\r'"); (39, "'\\''"); (92, "'\\\\'") ] in
  List.fold_right
    (fun (code, text) rest -> C.If (equal_int rune (C.Int (Int64.of_int code)), C.Str text, rest))
    special
    (join [ C.Str "'"; C.Runtime ("Rune_text", [ rune ]); C.Str "'" ])

and show_function s ty =
  let list first last pieces =
    let rec go = function a :: (_ :: _ as rest) -> a @ (C.Str ", " :: go rest) | [ a ] -> a | [] -> [] in
    join ((C.Str first :: go pieces) @ [ C.Str last ])
  in
  derived s "show" ty 1 (fun values ->
      let value = List.hd values in
      match parts_of s ty with
      | `Array item -> library s "Array.showWith" [ item ] [ value; as_value s (shower s item) 1 ]
      | `Product fields ->
          let named = List.exists (fun (name, _) -> name <> "") fields in
          let one i (name, ty) = (if named then [ C.Str (name ^ ": ") ] else []) @ [ show s ty (C.Word (value, i)) ] in
          list (if named then "⟨" else "(") (if named then "⟩" else ")") (List.mapi one fields)
      | `Cases (_, cases) ->
          by_case s value cases (fun _ (name, parts) ->
              if parts = [] then C.Str name
              else list (name ^ "(") ")" (List.mapi (fun i ty -> [ show s ty (C.Word (value, i + 1)) ]) parts))
      | `Basic _ -> C.Str "")

(* The same as a function, for the items of an array. *)
and shower s ty =
  match parts_of s ty with
  | `Basic _ -> derived s "show each" ty 1 (fun values -> show s ty (List.hd values))
  | _ -> show_function s ty

and equal s ty a b =
  match parts_of s ty with
  | `Basic "F64" -> C.Op (C.FEqual, [ a; b ])
  | `Basic "String" -> C.Runtime ("String_equal", [ a; b ])
  | `Basic _ -> equal_int a b
  | `Cases (_, cases) when is_enum cases -> equal_int (C.Word (a, 0)) (C.Word (b, 0))
  | _ -> C.Call (equal_function s ty, [ a; b ])

and equal_function s ty =
  derived s "equal" ty 2 (fun values ->
      let a, b = match values with [ a; b ] -> (a, b) | _ -> assert false in
      let all from types =
        match List.mapi (fun i ty -> equal s ty (C.Word (a, i + from)) (C.Word (b, i + from))) types with
        | [] -> truth true
        | first :: rest -> List.fold_left both first rest
      in
      match parts_of s ty with
      | `Array item -> library s "Array.equalWith" [ item ] [ a; b; as_value s (equaler s item) 2 ]
      | `Product fields -> all 0 (List.map snd fields)
      | `Cases (_, cases) ->
          C.If (equal_int (C.Word (a, 0)) (C.Word (b, 0)), by_case s a cases (fun _ (_, parts) -> all 1 parts), truth false)
      | `Basic _ -> equal s ty a b)

and equaler s ty =
  match parts_of s ty with
  | `Basic _ | `Cases _ ->
      derived s "equal each" ty 2 (function [ a; b ] -> equal s ty a b | _ -> assert false)
  | _ -> equal_function s ty

(* Below 0, 0 or above 0: here always -1, 0 or 1. *)
and compare s ty a b =
  let words less = bind_all s [ a; b ] (function [ a; b ] -> C.If (less a b, C.Int (-1L), less b a) | _ -> assert false) in
  match parts_of s ty with
  | `Basic "F64" -> words (fun a b -> C.Op (C.FLess, [ a; b ]))
  | `Basic "String" -> C.Runtime ("String_compare", [ a; b ])
  | `Basic _ -> words (fun a b -> C.Op (C.ILess, [ a; b ]))
  | `Cases ("Descending", [ (_, [ item ]) ]) -> compare s item (C.Word (b, 1)) (C.Word (a, 1))
  | _ -> C.Call (compare_function s ty, [ a; b ])

and compare_function s ty =
  derived s "compare" ty 2 (fun values ->
      let a, b = match values with [ a; b ] -> (a, b) | _ -> assert false in
      match parts_of s ty with
      | `Product fields ->
          let rec go i = function
            | [] -> C.Int 0L
            | [ (_, ty) ] -> compare s ty (C.Word (a, i)) (C.Word (b, i))
            | (_, ty) :: rest ->
                bind s (compare s ty (C.Word (a, i)) (C.Word (b, i))) (fun found ->
                    C.If (equal_int found (C.Int 0L), go (i + 1) rest, found))
          in
          go 0 fields
      | _ -> failwith "this type has no order")

(* Goes on with a hash that is there already. *)
and hash s ty start value =
  match parts_of s ty with
  | `Basic "String" -> C.Runtime ("mix", [ start; C.Runtime ("String_hash", [ value ]) ])
  | `Basic _ -> C.Runtime ("mix", [ start; value ])
  | _ -> C.Call (hash_function s ty, [ start; value ])

and hash_function s ty =
  derived s "hash" ty 2 (fun values ->
      let start, value = match values with [ a; b ] -> (a, b) | _ -> assert false in
      let all start from types =
        snd (List.fold_left (fun (i, start) ty -> (i + 1, hash s ty start (C.Word (value, i)))) (from, start) types)
      in
      match parts_of s ty with
      | `Array item ->
          let each = derived s "hash each" item 2 (function [ a; b ] -> hash s item a b | _ -> assert false) in
          let length = C.Runtime ("mix", [ start; C.Word (value, 0) ]) in
          library s "Array.hashWith" [ item ] [ value; length; as_value s each 2 ]
      | `Product fields -> all start 0 (List.map snd fields)
      | `Cases (_, cases) ->
          by_case s value cases (fun i (_, parts) -> all (C.Runtime ("mix", [ start; C.Int (Int64.of_int i) ])) 1 parts)
      | `Basic _ -> hash s ty start value)

and random s ty =
  let below n = C.Runtime ("randomBelow", [ C.Int (Int64.of_int n) ]) in
  match parts_of s ty with
  | `Basic "I64" -> library s "I64.random" [] []
  | `Basic "String" -> library s "String.random" [] []
  | `Basic "Bool" -> below 2
  | `Basic "Rune" -> C.Op (C.IAdd, [ C.Int 32L; below 95 ])
  | `Basic "F64" ->
      C.Op (C.FDiv, [ C.Op (C.FromInt, [ library s "I64.random" [] [] ]); C.Int (Int64.bits_of_float 8.0) ])
  | `Basic _ -> C.Int 0L
  | `Array item -> library s "Array.randomWith" [ item ] [ as_value s (random_function s item) 0 ]
  | _ -> C.Call (random_function s ty, [])

and random_function s ty =
  derived s "random" ty 0 (fun _ ->
      match parts_of s ty with
      | `Product fields -> bind_all s (List.map (fun (_, ty) -> random s ty) fields) (fun parts -> C.Object parts)
      | `Cases (_, cases) ->
          bind s (C.Runtime ("randomBelow", [ C.Int (Int64.of_int (List.length cases)) ])) (fun tag ->
              let rec go i = function
                | [] -> C.Stop "a value has no case"
                | (_, parts) :: rest ->
                    let own = bind_all s (List.map (random s) parts) (fun parts -> tagged i parts) in
                    if rest = [] then own else C.If (equal_int tag (C.Int (Int64.of_int i)), own, go (i + 1) rest)
              in
              go 0 cases)
      | _ -> random s ty)

and tagged tag parts = if parts = [] then C.Plain tag else C.Object (C.Int (Int64.of_int tag) :: parts)

(* ---- patterns ---- *)

(* Goes on with `body` if the value fits, and to `other` if not. `value` is a variable. *)
and fits env pattern value other body =
  let s = env.s in
  let test condition = C.If (condition, body env, other) in
  match pattern.p with
  | PAny -> body env
  | PName name -> body { env with locals = Names.add name value env.locals }
  | POr parts ->
      let any = List.fold_right (fun part rest -> C.If (fits env part value (truth false) (fun _ -> truth true), truth true, rest)) parts (truth false) in
      test any
  | PInt n -> test (equal_int value (C.Int n))
  | PRange (low, high) ->
      test (both (C.Op (C.ILessEqual, [ C.Int low; value ])) (C.Op (C.ILessEqual, [ value; C.Int high ])))
  | PText t -> test (C.Runtime ("String_equal", [ value; C.Str t ]))
  | PCase (tag, _) when look pattern.pty = bool -> test (equal_int value (C.Int (Int64.of_int tag)))
  | PCase (tag, parts) ->
      let inside = words env 1 parts value other body in
      let single = match parts_of s (concrete env.vars pattern.pty) with `Cases (_, [ _ ]) -> true | _ -> false in
      if single then inside else C.If (equal_int (C.Word (value, 0)) (C.Int (Int64.of_int tag)), inside, other)
  | PProduct parts -> words env 0 parts value other body
  | PArray (before, rest, after) ->
      let b = List.length before and a = List.length after in
      let size = C.Int (Int64.of_int (a + b)) in
      bind s (C.Word (value, 0)) (fun length ->
          let from_end i = C.Op (C.ISub, [ length; C.Int (Int64.of_int (a - i)) ]) in
          let items =
            List.mapi (fun i p -> (p, C.Item (value, C.Int (Int64.of_int i)))) before
            @ List.map
                (fun p -> (p, C.Runtime ("Array_slice", [ value; C.Int (Int64.of_int b); C.Op (C.ISub, [ length; C.Int (Int64.of_int a) ]) ])))
                (Option.to_list rest)
            @ List.mapi (fun i p -> (p, C.Item (value, from_end i))) after
          in
          let enough = if rest = None then equal_int length size else C.Op (C.ILessEqual, [ size; length ]) in
          C.If (enough, parts_fit env items other body, other))

and words env from parts value other body = parts_fit env (List.mapi (fun i p -> (p, C.Word (value, i + from))) parts) other body

and parts_fit env parts other body =
  match parts with
  | [] -> body env
  | ({ p = PAny; _ }, _) :: rest -> parts_fit env rest other body
  | (pattern, value) :: rest ->
      bind env.s value (fun value -> fits env pattern value other (fun env -> parts_fit env rest other body))

(* Of a parameter or a binding, which always fit. *)
and take env pattern value body = fits env pattern value (C.Stop "a pattern does not fit") body

(* ---- expressions ---- *)

and lower env e : C.exp =
  let s = env.s in
  let type_of (e : expr) = concrete env.vars e.ty in
  match e.e with
  | Int n -> C.Int n
  | Float x -> C.Int (Int64.bits_of_float x)
  | Text t -> C.Str t
  | Rune r -> C.Int (Int64.of_int r)
  | Bool b -> truth b
  | Unit -> C.Int 0L
  | Join pieces -> ( match pieces with [] -> C.Str "" | _ -> join (List.map (lower env) pieces))
  | Show value -> (
      match type_of value with
      | Con ("String", _) -> lower env value
      | Con ("Rune", _) -> C.Runtime ("Rune_text", [ lower env value ])
      | ty -> bind s (lower env value) (show s ty))
  | Local name -> Names.find name env.locals
  | Global (id, types) ->
      let count = match type_of e with Fun (params, _) -> List.length params | _ -> 0 in
      as_value s (func s id (List.map (concrete env.vars) types)) count
  | Constant name -> (
      match Hashtbl.find s.program.constants name with
      | { e = Int _ | Float _ | Text _ | Rune _ | Bool _; _ } as literal -> lower env literal
      | value ->
          let own = "constant " ^ name in
          let make () = { C.name = own; params = []; body = C.Once (name, lower { env with vars = []; locals = Names.empty; name = own } value) } in
          C.Call (ask s own make, []))
  | Case (tag, parts) -> tagged tag (List.map (lower env) parts)
  | Product parts -> C.Object (List.map (lower env) parts)
  | Part (value, i) -> C.Word (lower env value, i)
  | Array items -> array env items
  | Index (xs, i) ->
      bind_all s [ lower env xs; lower env i ] (function
        | [ xs; i ] ->
            bind s (C.Word (xs, 0)) (fun length ->
                let inside = both (C.Op (C.ILessEqual, [ C.Int 0L; i ])) (C.Op (C.ILess, [ i; length ])) in
                C.If (inside, C.Item (xs, i), C.StopNumbers (place e.pos ^ "index ", i, " is out of bounds, the length is ", length, "")))
        | _ -> assert false)
  | Call ({ e = Global (id, types); _ }, arguments) -> call env e.pos id (List.map (concrete env.vars) types) (List.map (lower env) arguments)
  | Call (f, arguments) -> C.Apply (lower env f, List.map (lower env) arguments)
  | Lambda (params, body) -> lambda env params body e.pos
  | If (test, yes, no) -> C.If (lower env test, lower env yes, lower env no)
  | Let (pattern, value, body) -> bind s (lower env value) (fun value -> take env pattern value (fun env -> lower env body))
  | Match (value, arms) ->
      bind s (lower env value) (fun value ->
          let rec go = function
            | [] -> C.Stop "no case fits"
            | (arm : arm) :: rest ->
                let always = arm.guard = None && (match arm.pattern.p with PAny | PName _ -> true | _ -> false) in
                if always then take env arm.pattern value (fun env -> lower env arm.body)
                else
                  let next = fresh s in
                  let first =
                    fits env arm.pattern value (C.Jump next) (fun env ->
                        match arm.guard with
                        | None -> lower env arm.body
                        | Some guard -> C.If (lower env guard, lower env arm.body, C.Jump next))
                  in
                  C.Block (next, first, go rest)
          in
          go arms)
  | Arithmetic (FloorDiv, a, b) -> library s "I64.floorDiv" [] [ lower env a; lower env b ]
  | Arithmetic (op, a, b) -> (
      let float = type_of a = f64 in
      let a = lower env a and b = lower env b in
      let at = place e.pos in
      let checked op = if float then None else Some (C.Checked (op, a, b, at)) in
      let finite op = C.Finite (C.Op (op, [ a; b ]), at) in
      match op with
      | Add -> Option.value (checked C.CAdd) ~default:(finite C.FAdd)
      | Sub -> Option.value (checked C.CSub) ~default:(finite C.FSub)
      | Mul -> Option.value (checked C.CMul) ~default:(finite C.FMul)
      | Div | FloorDiv ->
          bind_all s [ a; b ] (function
            | [ a; b ] ->
                C.If (C.Op (C.FEqual, [ b; C.Int 0L ]), C.Stop (at ^ "division by zero"), C.Finite (C.Op (C.FDiv, [ a; b ]), at))
            | _ -> assert false))
  | Compare (op, a, b) -> (
      let ty = type_of a in
      let ordered integer floating a b =
        match ty with
        | Con (("I64" | "Rune"), _) -> C.Op (integer, [ a; b ])
        | Con ("F64", _) -> C.Op (floating, [ a; b ])
        | _ -> C.Op (integer, [ compare s ty a b; C.Int 0L ])
      in
      let compared a b =
        match op with
        | Eq -> equal s ty a b
        | Ne -> negate (equal s ty a b)
        | Lt -> ordered C.ILess C.FLess a b
        | Le -> ordered C.ILessEqual C.FLessEqual a b
        | Gt -> ordered C.ILess C.FLess b a
        | Ge -> ordered C.ILessEqual C.FLessEqual b a
      in
      (* Both have a name first, so that turning a > b into b < a does not change which one is worked out first. *)
      bind_all s [ lower env a; lower env b ] (function [ a; b ] -> compared a b | _ -> assert false))
  | Negative value ->
      if type_of value = f64 then C.Op (C.FNegative, [ lower env value ])
      else C.Checked (C.CSub, C.Int 0L, lower env value, place e.pos)
  | ToFloat value -> C.Op (C.FromInt, [ lower env value ])
  | Try value ->
      (* Err is case 1, and it looks the same whatever the good value would be. *)
      bind s (lower env value) (fun value -> C.If (equal_int (C.Word (value, 0)) (C.Int 0L), C.Word (value, 1), C.Return value))

and array env items =
  let rec go start = function
    | [] -> start
    | One x :: rest -> go (C.Runtime ("Array_push", [ start; lower env x ])) rest
    | Spread xs :: rest -> go (C.Runtime ("Array_append", [ start; lower env xs ])) rest
  in
  let rec leading found = function One x :: rest -> leading (lower env x :: found) rest | rest -> (List.rev found, rest) in
  match items with
  | Spread xs :: rest -> go (lower env xs) rest
  | _ ->
      let first, rest = leading [] items in
      go (C.Array first) rest

(* The first word is the code, the others are what it takes along. *)
and lambda env params body pos =
  let s = env.s in
  let bound = List.concat_map (fun (p, _) -> names p) params in
  let taken = List.rev (free bound [] body) in
  let name = Printf.sprintf "%s, function in line %d #%d" env.name pos.line (fresh s) in
  let make () =
    let self = fresh s in
    let own = List.map (fun _ -> fresh s) params in
    let rec load i = function
      | [] -> fun env body -> body env
      | name :: rest -> fun env body -> bind s (C.Word (C.Var self, i)) (fun v -> load (i + 1) rest { env with locals = Names.add name v env.locals } body)
    in
    let rec open_params env params own body =
      match (params, own) with
      | (pattern, _) :: params, v :: own -> take env pattern (C.Var v) (fun env -> open_params env params own body)
      | _ -> body env
    in
    let inner = { env with locals = Names.empty; name } in
    let body = load 1 taken inner (fun env -> open_params env params own (fun env -> lower env body)) in
    { C.name; params = self :: own; body }
  in
  C.Closure (ask s name make, List.map (fun name -> Names.find name env.locals) taken)

(* ---- functions ---- *)

and call env pos id types arguments =
  match (id, arguments) with
  | "Array.length", [ xs ] -> C.Word (xs, 0)
  | "String.byteLength", [ text ] -> C.Word (text, 0)
  | "Rune.codePoint", [ rune ] -> rune
  | "F64.from", [ n ] -> C.Op (C.FromInt, [ n ])
  | ("I64.quotient" | "I64.remainder"), [ a; b ] when pos.Syntax.file <> "library" ->
      (* So that a stop names the line of the caller. *)
      division env.s pos id a b
  | _ -> C.Call (func env.s id types, arguments)

and division s pos id a b =
  bind_all s [ a; b ] (function
    | [ a; b ] ->
        let quotient = id = "I64.quotient" in
        let usual = C.Op ((if quotient then C.IQuotient else C.IRemainder), [ a; b ]) in
        (* The processor cannot divide the smallest number by -1. *)
        let minus = if quotient then C.Checked (C.CSub, C.Int 0L, a, place pos) else C.Int 0L in
        let usual = match b with C.Int n when n <> -1L -> usual | _ -> C.If (equal_int b (C.Int (-1L)), minus, usual) in
        let zero = C.Stop (place pos ^ "division by zero") in
        (match b with C.Int n when n <> 0L -> usual | _ -> C.If (equal_int b (C.Int 0L), zero, usual))
    | _ -> assert false)

(* The name of a function for these types. *)
and func s id types =
  let f = Hashtbl.find s.program.functions id in
  let name = named id types in
  ask s name (fun () ->
      let params = List.map (fun _ -> fresh s) f.params in
      let values = List.map (fun v -> C.Var v) params in
      let env = { s; vars = List.combine f.types types; locals = Names.empty; name } in
      let body =
        match f.body with
        | None -> primitive s f.at id types values
        | Some body ->
            let rec go env = function
              | (pattern, _) :: rest, value :: values -> take env pattern value (fun env -> go env (rest, values))
              | _ -> lower env body
            in
            go env (f.params, values)
      in
      { C.name; params; body })

and primitive s pos id types arguments =
  match (id, arguments, types) with
  | ".compare", [ a; b ], [ ty ] -> compare s ty a b
  | ".hash", [ value ], [ ty ] -> C.Op (C.IShiftRight, [ hash s ty (C.Int 1L) value; C.Int 1L ])
  | ".randomBelow", _, _ -> C.Runtime ("randomBelow", arguments)
  | "Array.sum", [ xs ], [ Con ("I64", _) ] -> C.Runtime ("I64_sumOf", [ xs ])
  | "Array.sum", [ xs ], _ -> library s "F64.sumOf" [] [ xs ]
  | ("I64.quotient" | "I64.remainder"), [ a; b ], _ -> division s pos id a b
  | ("Array.length" | "String.byteLength"), [ x ], _ -> C.Word (x, 0)
  | "Rune.codePoint", [ rune ], _ -> rune
  | "F64.from", [ n ], _ -> C.Op (C.FromInt, [ n ])
  | "String.byteAt", [ text; i ], _ ->
      let inside = both (C.Op (C.ILessEqual, [ C.Int 0L; i ])) (C.Op (C.ILess, [ i; C.Word (text, 0) ])) in
      C.If (inside, C.Byte (text, i), C.Stop "a text ends before this place")
  | _ -> C.Runtime (String.map (fun c -> if c = '.' then '_' else c) id, arguments)

(* ---- whole programs ---- *)

let entry = "tessera_entry"

let finish s body =
  Hashtbl.replace s.made entry ();
  let first = { C.name = entry; params = []; body } in
  let rec go found = match Queue.take_opt s.waiting with None -> List.rev found | Some make -> go (make () :: found) in
  go [ first ]

let start program = { program; made = Hashtbl.create 64; waiting = Queue.create (); next = 0 }

let run program =
  let s = start program in
  let main = func s "main" [] in
  finish s (ignore_then s (C.Runtime ("print", [ C.Call (main, [ C.Runtime ("readInput", []) ]) ])) (C.Int 0L))

(* The same words as in the evaluator. *)
let tests program =
  let s = start program in
  let env name = { s; vars = []; locals = Names.empty; name } in
  let fail pieces = C.Runtime ("testFail", [ join pieces ]) in
  let nothing = C.Int 0L in
  let rec statements env = function
    | [] -> nothing
    | Bind (pattern, value) :: rest -> bind s (lower env value) (fun v -> take env pattern v (fun env -> statements env rest))
    | Assert (test, pos) :: rest -> (
        let failed = Printf.sprintf "line %d: this does not hold" pos.line in
        match test.e with
        | Compare (Eq, a, b) ->
            let ty_a = concrete [] a.ty and ty_b = concrete [] b.ty in
            bind_all s [ lower env a; lower env b ] (function
              | [ x; y ] ->
                  let report = fail [ C.Str (failed ^ ": "); show s ty_a x; C.Str " = "; show s ty_b y ] in
                  C.If (equal s ty_a x y, statements env rest, report)
              | _ -> assert false)
        | _ -> C.If (lower env test, statements env rest, fail [ C.Str failed ]))
  in
  let one i test =
    let own = Printf.sprintf "test %d" i in
    let make name params body = ask s name (fun () -> { C.name; params; body = body () }) in
    let start name rest = ignore_then s (C.Runtime ("testStart", [ C.Str name ])) rest in
    match test with
    | Row { name; actual; expected } ->
        let ty = concrete [] actual.ty in
        let body () =
          bind_all s [ lower (env own) actual; lower (env own) expected ] (function
            | [ got; wanted ] ->
                C.If (equal s ty got wanted, nothing, fail [ C.Str "got "; show s ty got; C.Str ", expected "; show s ty wanted ])
            | _ -> assert false)
        in
        start name (C.Call (make own [] body, []))
    | Block { name; body } -> start name (C.Call (make own [] (fun () -> statements (env own) body), []))
    | Property { name; draws; body } ->
        let params = List.map (fun _ -> fresh s) draws in
        let locals = List.fold_left2 (fun locals (_, local, _) v -> Names.add local (C.Var v) locals) Names.empty draws params in
        let holds = make (own ^ " for") params (fun () -> statements { (env own) with locals } body) in
        let round = fresh s in
        let loop () =
          let draw =
            bind_all s (List.map (fun (_, _, ty) -> random s (concrete [] ty)) draws) (fun values ->
                let with_ (name, _, ty) value rest = ignore_then s (fail [ C.Str ("with " ^ name ^ " = "); show s (concrete [] ty) value ]) rest in
                ignore_then s
                  (C.Call (holds, values))
                  (C.If
                     ( C.Runtime ("testFailed", []),
                       List.fold_right2 with_ draws values nothing,
                       C.Call (own, [ C.Op (C.IAdd, [ C.Var round; C.Int 1L ]) ]) )))
          in
          C.If (equal_int (C.Var round) (C.Int 100L), nothing, draw)
        in
        let call = C.Call (make own [ round ] loop, [ C.Int 0L ]) in
        start name (ignore_then s (C.Runtime ("startRandom", [ C.Int 1L ])) call)
  in
  let total = List.length program.tests in
  let rec go i failed = function
    | [] ->
        let last = join [ C.Str (Printf.sprintf "%d tests, " total); C.Runtime ("I64_text", [ failed ]); C.Str " failed\n" ] in
        ignore_then s (C.Runtime ("print", [ last ])) (C.If (equal_int failed (C.Int 0L), C.Int 0L, C.Int 1L))
    | test :: rest ->
        ignore_then s (one i test)
          (bind s (C.Op (C.IAdd, [ failed; C.Runtime ("testFailed", []) ])) (fun failed -> go (i + 1) failed rest))
  in
  let body = go 1 (C.Int 0L) program.tests in
  finish s body
