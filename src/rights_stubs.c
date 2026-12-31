/* See outside.ml: the access list of a file, for which OCaml has no functions. */

#include <caml/mlvalues.h>
#include <caml/unixsupport.h>
#include <errno.h>
#include <sys/types.h>
#include <sys/xattr.h>

/* Gives the open file the access list of the one with this name, or none if that has none. Raises Unix_error.
   The same as same_list in backend/runtime/src/changes.rs. */
value tessera_same_list(value name, value file) {
  static const char list[] = "system.posix_acl_access";
  char found[8192];
  ssize_t length = getxattr(String_val(name), list, found, sizeof found);
  if (length >= 0) {
    if (fsetxattr(Int_val(file), list, found, length, 0) != 0) uerror("fsetxattr", Nothing);
  } else {
    if (errno != ENODATA && errno != ENOTSUP) uerror("getxattr", Nothing);
    if (fremovexattr(Int_val(file), list) != 0 && errno != ENODATA && errno != ENOTSUP) uerror("fremovexattr", Nothing);
  }
  return Val_unit;
}
