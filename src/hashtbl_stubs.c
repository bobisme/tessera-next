/* For hashtbl.ml: are two keys the same text? 1 or 0; 2 if one of them is no text. The usual `compare` first finds out what they are, with a stack for what is inside of
   them, and nearly all keys are texts. */

#include <caml/mlvalues.h>

value tessera_same_text(value a, value b) {
  if (Is_long(a) && Is_long(b)) return Val_bool(a == b);
  if (Is_long(a) || Is_long(b) || Tag_val(a) != String_tag || Tag_val(b) != String_tag) return Val_long(2);
  mlsize_t words = Wosize_val(a);
  if (words != Wosize_val(b)) return Val_long(0);
  /* The last byte of the last word says how much of it belongs to the text, and what lies between is zero. */
  for (mlsize_t i = 0; i < words; i++)
    if (Field(a, i) != Field(b, i)) return Val_long(0);
  return Val_long(1);
}
