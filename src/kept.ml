(* What the checker found out about the files of a program, kept in ~/.cache/tessera/checked for the next time. Check decides what it
   needs, this file only says under which key something is kept, and reads and writes it. notes/quick-check.md has the reasons.

   A key is a digest of everything that the result depends on, the compiler too. So nothing here is ever out of date: after a change it
   has another key, and the old one is deleted when nobody has asked for it for some days. *)

open Syntax
module T = Typed

(* ---- keys ---- *)

(* Count this up if the same compiler could give another result for the same text. The digest of the compiler does the rest. *)
let version = "2"

let digest parts = Digest.to_hex (Digest.string (Marshal.to_string (parts : string list) [ Marshal.No_sharing ]))
let compiler = ref (lazy (digest [ version; Build.compiler () ]))

(* ---- what is kept ---- *)

(* Of one file, by its path and its text alone. *)
type header = {
  uses : (string * pos) list; (* files of its package, and markdown@lib for a package that it names *)
  types : (string * pos) list; (* the types that stand alone, see Syntax.Type_named: which files they are in only all files together say *)
  offers : string; (* digest of all that the check of another file can see of it, without the numbers of lines *)
  signatures : string; (* digest of that and of all signatures without pub, with requires and ensures: what Proven sees of it *)
  outline : string; (* a definition list for Declarations.declare: no bodies, no tests *)
  index : index;
}

(* What is asked of a file that is the same as before, without its outline. *)
and index = {
  named : (string * bool * bool) list; (* its types: has it pub, and is it only another name of a type *)
  below : (string * string * bool * bool option) list; (* its functions below types: the type, the name, whether other files may call it, and whether they take a value of this type first; None: only the signature says that *)
}

(* The files that an answer has looked into, each with a digest: of its whole text, or of its signatures if the bodies do not matter. *)
type others = { bodies : (string * string) list; signatures : (string * string) list }

(* The files that the tests of one file get to. All_below: too many to list, so that what is kept does not grow with the square of the files. *)
type reaches = Files of string list | All_below

(* Of one file without mistakes, by its text and by what the files that it uses offer. *)
type facts = {
  effectful : Effects.one list; (* its functions that say an effect: all that Effects.unused needs *)
  signed : others option; (* Some: no effect is missing in a signature, as long as these other files have this digest *)
  ruled : string list; (* as in Effects.summary *)
  types : (string * Types.declared) list; (* also those for several kinds of errors that it mentions *)
  constants : (string * T.expr) list; (* and defaults *)
  limited : string list; (* its functions that have a length or limit in a type *)
  promises : others option; (* Some: no call breaks a promise, as long as these other files have this digest. Promises looks into the bodies of functions. *)
  proven : others option; (* the same for the lengths and limits in types. Proven looks at signatures alone, and costs much more *)
  calls : (others * Proven.call list) option; (* the same for what Proven found *)
  shrinks : others option; (* the same: no function with `shrinks` comes back to itself through another one *)
  dropped : Dropped.t list option; (* None: nobody has asked yet *)
  typed : string; (* digest of its functions, tests, types and constants: all that Lower can see of this file *)
  tests : int; (* how many it has *)
  reaches : reaches option; (* of these tests: reach.ml. None: nobody has asked yet, or one of these files is another one now *)
  promising : bool; (* it has a function for Tried *)
  silent : bool; (* it has an opaque type without a text of its own *)
}

(* Beside these a file keeps its Effects.summary, for whoever looks into it anew. This is the bulk, which only `test`, `build` and Promises need. *)
type rest = { functions : T.func list; tests : T.test list }

(* ---- the header ---- *)

let uses parts =
  let packages = List.filter_map (function Package { name; pos }, _ -> Some (Types.in_package name "lib", pos) | _ -> None) parts in
  packages @ List.filter_map (function File { file; pos }, _ -> Some (file, pos) | _ -> None) parts

let types parts = List.filter_map (function Type_named { name; pos }, _ -> Some (name, pos) | _ -> None) parts

(* A constant without a type gets that of its value, and so any function of its file can matter to others. The functions toJson
   and fromJson and the look in a text do without pub (Scope.counts_everywhere). Of all others without pub, a file that uses this one sees nothing unless it has a
   mistake, and such files are not kept. *)
let header parts =
  (* Another name of a type can stand for the owner, also one of another file: pub type Same a ← a. *)
  let is_other name =
    (not (is_upper_name name)) || List.mem_assoc name Type_names.basic || List.exists (function (RecordType { name = own; _ } | CaseType { name = own; _ }), _ -> own = name | _ -> false) parts
  in
  let rec takes owner typ = match typ.t with TSized (typ, _, _) -> takes owner typ | TName (name, _) -> if name = owner then Some true else if is_other name then Some false else None | _ -> Some false in
  let takes_it owner = function { ptype = Some typ; _ } :: _ -> takes owner typ | { ptype = None; _ } :: _ -> None | [] -> Some false in
  let is_open = List.exists (function Constant { annotation = None; _ }, _ -> true | _ -> false) parts in
  let is_hidden = function
    | Function { pub; name; _ }, _ -> not (pub || is_open || Scope.counts_everywhere (snd (split_name name)))
    | _ -> false
  in
  let seen (definition, tokens) = match definition with RowTest _ | BlockTest _ | Property _ | Type_named _ | Package _ -> None | _ -> Some (Lexer.without_lines tokens) in
  let digest_of parts = Digest.to_hex (Digest.string (Marshal.to_string (List.filter_map seen parts) [ Marshal.No_sharing ])) in
  let hidden, offered = List.partition is_hidden parts in
  let outlined (definition, _) =
    match definition with
    | Function f ->
        let promises = { requires = []; validates = []; ensures = []; shrinks = None; results = [] } in
        Some (Function { f with body = { e = Primitive; pos = f.pos }; promises })
    | RowTest _ | BlockTest _ | Property _ | Type_named _ -> None
    | other -> Some other
  in
  let index =
    {
      named = List.filter_map (function (RecordType { name; pub; _ } | CaseType { name; pub; _ }), _ -> Some (name, pub, false) | Alias { name; pub; _ }, _ -> Some (name, pub, true) | _ -> None) parts;
      below = List.filter_map (function Function { name; params; pub; _ }, _ -> ( match split_name name with "", _ -> None | owner, own -> Some (owner, own, pub || Scope.counts_everywhere own, takes_it owner params)) | _ -> None) parts;
    }
  in
  let offers = digest_of offered in
  {
    uses = uses parts;
    types = types parts;
    offers;
    signatures = digest [ offers; digest_of hidden ];
    outline = Marshal.to_string (List.filter_map outlined parts) [];
    index;
  }

let outline header : definition list = Marshal.from_string header.outline 0

(* ---- files ---- *)

let folder () = Build.cache_folder "checked"
let day = 86400.0
let most_days = 7.0

(* "500MB" or "10 GB": a whole number above 0 and its unit. *)
let bytes_of text =
  let text = String.uppercase_ascii (String.trim text) in
  let units = [ ("KB", 1_000); ("MB", 1_000_000); ("GB", 1_000_000_000); ("TB", 1_000_000_000_000) ] in
  match List.find_opt (fun (unit, _) -> String.ends_with ~suffix:unit text) units with
  | None -> None
  | Some (_, size) -> (
      let number = String.trim (String.sub text 0 (String.length text - 2)) in
      if number = "" || not (String.for_all (fun c -> '0' <= c && c <= '9') number) then None
      else match int_of_string_opt number with Some n when 0 < n && n <= max_int / size -> Some (n * size) | _ -> None)

(* A million lines need about 600 MB, and cleaning up leaves only half of the limit. The folder serves all projects, so no project sets this. *)
let limit () =
  match Sys.getenv_opt "TESSERA_CACHE_LIMIT" with
  | None -> Ok 4_000_000_000
  | Some text -> (
      match bytes_of text with
      | Some n -> Ok n
      | None -> Error (Printf.sprintf "TESSERA_CACHE_LIMIT is %S; it has to be a whole number above 0 with KB, MB, GB or TB, such as 500MB or 10GB" text))

(* Bytes that this process has written since it last cleaned up. *)
let written = ref 0

(* Has `save` made this name? 32 digits, what is in it, and a number behind that as long as it is not finished. Nothing else is deleted here. *)
let is_ours name =
  let is_hex c = ('0' <= c && c <= '9') || ('a' <= c && c <= 'f') in
  match String.split_on_char '.' name with
  | key :: ("header" | "facts" | "effects" | "rest") :: behind ->
      String.length key = 32 && String.for_all is_hex key
      && (match behind with [] -> true | [ pid ] -> pid <> "" && String.for_all (fun c -> '0' <= c && c <= '9') pid | _ -> false)
  | _ -> false

(* Deletes what nobody has asked for lately, and the oldest half if all together is too much: once an hour, or after a lot was written. *)
let clean ?most_bytes folder =
  (* main.ml has said it if the limit cannot be read. *)
  let most_bytes = match (most_bytes, limit ()) with Some n, _ | None, Ok n -> n | None, Error _ -> max_int in
  let now = Unix.gettimeofday () and mark = Filename.concat folder "cleaned" in
  let is_due = !written > 10_000_000 || match Unix.stat mark with s -> Float.abs (now -. s.st_mtime) > 3600.0 | exception Unix.Unix_error _ -> true in
  if is_due then (
    written := 0;
    Build.write_file mark "";
    let one name =
      let path = Filename.concat folder name in
      match Unix.lstat path with s when is_ours name && s.st_kind = Unix.S_REG -> Some (now -. s.st_mtime, s.st_size, path) | _ | (exception Unix.Unix_error _) -> None
    in
    let all = List.sort compare (List.filter_map one (Array.to_list (Sys.readdir folder))) in
    let total = List.fold_left (fun sum (_, size, _) -> sum + size) 0 all in
    let most = if total > most_bytes then most_bytes / 2 else most_bytes in
    let remove path = try Sys.remove path with Sys_error _ -> () (* another process was quicker *) in
    ignore
      (List.fold_left
         (fun sum (age, size, path) ->
           if sum + size > most || age > most_days *. day then remove path;
           sum + size)
         0 all))

(* In front of the content stands its digest, together with its name: Marshal must not see anything that is damaged or belongs elsewhere. *)
let sum name body = Digest.string (name ^ Digest.string body)

(* `body`: what Marshal has made. *)
let save_packed kind key body =
  try
    let folder = folder () in
    Build.make_folder folder;
    let path = Filename.concat folder (key ^ kind) in
    (* Under another name first, so that nobody ever reads half of it. *)
    let unfinished = Printf.sprintf "%s.%d" path (Unix.getpid ()) in
    Build.write_file unfinished (sum (key ^ kind) body ^ body);
    Sys.rename unfinished path;
    written := !written + String.length body
  with Sys_error _ | Unix.Unix_error _ -> ()

let save kind key value = save_packed kind key (Marshal.to_string value [])

let path_of kind key = Filename.concat (folder ()) (key ^ kind)
let is_old path = match Unix.stat path with s -> Unix.gettimeofday () -. s.st_mtime > day | exception Unix.Unix_error _ -> false
let renew path = try Unix.utimes path 0.0 0.0 with Unix.Unix_error _ -> ()

let read kind key =
  let path = path_of kind key in
  match Build.read_file path with
  | exception (Sys_error _ | End_of_file) -> None
  | text when String.length text < 16 || sum (key ^ kind) (String.sub text 16 (String.length text - 16)) <> String.sub text 0 16 -> None
  | text ->
      if is_old path then renew path;
      Some (Marshal.from_string text 16)

let save_header key (header : header) = save ".header" key header
let read_header key : header option = read ".header" key
let save_facts key (facts : facts) = save ".facts" key facts

(* The rest of a file can stay unread for weeks, while each run reads its facts. So the age of the rest decides, or `clean` would delete the one without the other:
   facts are also written anew without it. *)
let read_facts key : facts option =
  let is_renewed = is_old (path_of ".rest" key) in
  if is_renewed then List.iter (fun kind -> renew (path_of kind key)) [ ".effects"; ".rest" ];
  read ".facts" key

let pack (rest : rest) = Marshal.to_string rest []
let save_rest key packed = save_packed ".rest" key packed

let save_effects key (effects : Effects.summary) = save ".effects" key effects

(* The facts are there, but not the rest. Then the whole program is checked anew. *)
exception Lost

let read_effects key : Effects.summary = match read ".effects" key with Some effects -> effects | None -> raise Lost
let read_rest key : rest = match read ".rest" key with Some rest -> rest | None -> raise Lost
let finish () = if !written > 0 then try clean (folder ()) with Sys_error _ | Unix.Unix_error _ -> ()
