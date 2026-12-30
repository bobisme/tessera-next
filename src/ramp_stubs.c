/* For ramp.ml. Gc.ramp_up lasts until its function ends; this ends it earlier, once the heap is large. */

#define CAML_INTERNALS
#include <caml/mlvalues.h>
#include <caml/misc.h>
#include <caml/domain_state.h>
#include <caml/shared_heap.h>
#include <caml/gc_ctrl.h>

static uintnat limit = 0;

static void look(void) {
  caml_domain_state *own = Caml_state;
  if ((own->gc_policy & CAML_GC_RAMP_UP) && caml_heap_size(own->shared_heap) > limit) {
    own->gc_policy &= ~(uintnat)CAML_GC_RAMP_UP;
    atomic_store(&caml_minor_gc_end_hook, NULL);
  }
}

value tessera_ramp_until(value bytes) {
  limit = Long_val(bytes);
  atomic_store(&caml_minor_gc_end_hook, look);
  return Val_unit;
}
