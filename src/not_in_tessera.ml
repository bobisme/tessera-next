(* A new form needs to be built only here at first. The checker in Tessera (programs/compiler) is compared with this one before each merge, and there a
   difference is a mistake, unless this one has said that the form is new:

     Not_in_tessera.form "arithmetic with whole arrays";

   at the place where the new code begins, before it decides anything, so that its messages count too. In the parser it covers the whole file, in what a file declares and in
   constants too, elsewhere the definition. Then a difference is only counted as not built yet.

   If this one accepts the program, the one in Tessera may not refuse it with a message of its own, not even its parser: a line there has to say
   notBuilt(at, "arithmetic with whole arrays"). Whoever builds the form in Tessera takes the line out. *)

(* The first one since somebody set this back. Only the comparisons in test/ look at it. *)
let seen : string option ref = ref None
let form name = if !seen = None then seen := Some name
