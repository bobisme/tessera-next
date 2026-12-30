(* Not needed for new forms at the moment: the checker in Tessera learns nothing new until the language has settled, and no merge compares the two
   (Bob, 2026-12-30). What stands below is how it was, and will be again: a new form was built only here at first, and a difference between the two was a
   mistake, unless this one had said that the form is new:

     Not_in_tessera.form "lengths and limits in types";

   at the place where the new code begins, before it decides anything, so that its messages count too. In the parser it covers the whole file, in what a file declares and in
   constants too, elsewhere the definition. Then a difference is only counted as not built yet.

   If this one accepts the program, the one in Tessera may not refuse it with a message of its own, not even its parser: a line there has to say
   notBuilt(at, "lengths and limits in types"). Whoever builds the form in Tessera takes the line out. *)

(* The first one since somebody set this back. Only the comparisons in test/ look at it. *)
let seen : string option ref = ref None
let form name = if !seen = None then seen := Some name
