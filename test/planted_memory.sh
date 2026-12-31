#!/bin/sh
# planted_memory.sh PROGRAM | --python: planted in a small repository with the real systemd, by hand after a change of how it starts the tests or ends them.
# planted_trial.sh has no real one, so it sees nothing of this. A test that fails because its group had too little memory has found nothing;
# one that fails late and forty that fail at once are found, though then the group ends quickly. Takes a minute and up to 11 GB.
set -e
top=$(cd "$(dirname "$0")/.." && pwd)
case $1 in --python) program= ;; /*) program=$1 ;; *) program=$PWD/$1 ;; esac
at=$(mktemp -d)
trap 'rm -rf "$at"' EXIT
export HOME="$at/home" TMPDIR="$at/tmp" PATH="$at/tools:$PATH" GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
unset XDG_CACHE_HOME
export TESSERA_PLANTED_SLICE=tesseratrial.slice TESSERA_PLANTED_SIZE="6 2"
mkdir -p "$HOME" "$TMPDIR" "$at/tools" "$at/repo/src" "$at/repo/test/planted" "$at/repo/backend/target/release" "$at/repo/bin"
echo '#!/bin/sh' > "$at/tools/rustc"
cat > "$at/tools/dune" <<'E'
#!/bin/sh
mkdir -p _build/default/test _build/default/bin _build/default/backend/target/release
cp --remove-destination test/*.exe _build/default/test/
cp --remove-destination bin/main.exe _build/default/bin/
cp --remove-destination backend/target/release/tessera-* _build/default/backend/target/release/
E
cd "$at/repo"
echo > test/room.py
# Each program stays below its own limit of 2 GB. Together they need more than their group has: 2 GB for a part, 8 for all.
cat > test/suite.exe <<'E'
#!/bin/sh
case $(cat ../../../src/a.ml) in
  *wrong*) echo "PART one"; echo "FAILED one test" ;;
  *late*) sleep 24; echo "PART one"; echo "FAILED late" ;;
  *hungry*)
    n=2; [ "$TESSERA_PLANTED" = all ] && n=8
    i=0; while [ $i -lt $n ]; do python3 -c "import time; x = b'a' * 1400000000; time.sleep(2)" & i=$((i+1)); done
    bad=; for p in $(jobs -p); do wait $p || bad=1; done
    if [ -n "$bad" ]; then echo "PART one"; echo "FAILED a program was killed"; else echo "suite: 1 checks"; fi ;;
  *) echo "suite: 1 checks" ;;
esac
E
printf '#!/bin/sh\necho "random programs: 1"\n' > test/random_programs.exe
printf '#!/bin/sh\necho "kept: 1"\n' > test/kept_same.exe
printf '#!/bin/sh\n' > bin/main.exe
printf '#!/bin/sh\n' > backend/build
chmod +x test/*.exe bin/main.exe backend/build "$at"/tools/*
touch backend/target/release/tessera-object backend/target/release/tessera-libc.so backend/target/release/tessera-runtime.o
echo 'let a = good' > src/a.ml
[ -n "$program" ] || cp "$top/test/planted.py" "$top/test/own_folder.py" test/
git init -q -b main .
entry() { printf '== %s\nsrc/a.ml\n-- good\n++ %s\n\n' "$1" "$2"; }
{ entry "too little memory" hungry; entry "comes late" late; k=0; while [ $k -lt 40 ]; do entry "quick $k" "wrong$k"; k=$((k+1)); done; } > test/planted/a.txt

failed=0
try() { # WANTED WORDS
  wanted=$1; shift
  if [ -n "$program" ]; then "$program" "$@" > "$at/said" 2>&1 || true; else python3 test/planted.py "$@" > "$at/said" 2>&1 || true; fi
  got=$(sed -n 's/^\([0-9]* of [0-9]*\) found.*/\1/p; s/^\(ENDED\)  *\(.*\) | .*/\1 \2/p' "$at/said" | LC_ALL=C sort | tr '\n' ',')
  [ "$got" = "$wanted" ] || { failed=1; echo "FAILED $*: got $got wanted $wanted"; tail -5 "$at/said"; }
}
try "41 of 42,ENDED too little memory," ""
try "1 of 1," --again "comes late"
try "0 of 1,ENDED too little memory," --again "too little"
[ $failed = 0 ] && echo "planted_memory: all as wanted"
exit $failed
