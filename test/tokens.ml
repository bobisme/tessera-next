(* What the lexer finds in a file, in the form of programs/compiler/task.md. The lexer in Tessera has to print the same.

   tokens FILE *)

open Tessera
open Lexer

let rec named = function
  | INT _ as token -> "int " ^ describe token
  | FLOAT x -> "float " ^ Eval.float_text x (* all of its digits; `describe` rounds *)
  | TEXT _ as token -> "text " ^ describe token
  | RUNE _ as token -> "rune " ^ describe token
  | LOWER word -> "lower " ^ word
  | UPPER word -> "upper " ^ word
  | WORD word -> "word " ^ word
  | SIGN sign -> "sign " ^ sign
  | FORMAT _ -> "format"
  | END -> "end"

and print out indent lexeme =
  let mark on word = if on then word else "" in
  Printf.bprintf out "%s%d:%d %s%s%s\n" indent lexeme.at.line lexeme.at.col (mark lexeme.first "first ") (mark lexeme.glued "glued ") (named lexeme.token);
  let further = indent ^ "  " in
  let part = function
    | PLetters letters -> Printf.bprintf out "%sletters %s\n" further (Syntax.quoted letters)
    | PCode code ->
        Printf.bprintf out "%scode\n" further;
        Array.iter (print out (further ^ "  ")) code
  in
  match lexeme.token with FORMAT parts -> List.iter part parts | _ -> ()

(* As a program that ended: what it printed, or its message. *)
let of_text text =
  match read "" text with
  | found ->
      let out = Buffer.create 4096 in
      Array.iter (print out "") found;
      { Eval.out = Buffer.contents out; err = ""; code = 0 }
  | exception Syntax.Mistake (at, message) -> { Eval.out = ""; err = Printf.sprintf "%d:%d: %s\n" at.line at.col message; code = 1 }
