(* What a name looks like. Apart from the lexer, since the evaluator and the machine code need it too: whoever changes how a text is read does not have to
   run all programs again. *)

let reserved =
  [ "if"; "then"; "else"; "match"; "for"; "in"; "is"; "with"; "and"; "or"; "not"; "true"; "false"; "assert" ]

let is_digit c = c >= '0' && c <= '9'
let is_lower c = (c >= 'a' && c <= 'z') || c = '_'
let is_upper c = c >= 'A' && c <= 'Z'
let is_name c = is_digit c || is_lower c || is_upper c
