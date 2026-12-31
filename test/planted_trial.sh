#!/bin/sh
# planted_trial.sh PROGRAM TOOLS: programs/planted in a small repository, with a dune, a systemd-run, a systemctl and a df that only do what it needs. For parts/planted.ml.
# The commands in copies.tes run for real. What the real systemd does is tried by hand: planted_memory.sh.
set -e
program=$1 tools=$2
at=$(mktemp -d)
trap 'rm -rf "$at"' EXIT
# It starts 3,000 processes, so PATH begins with the folder that has nearly all of them.
export HOME="$at/home" TMPDIR="$at/tmp dir" PATH="$at/tools:/usr/bin:/bin:$PATH" LC_ALL=C GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
unset XDG_CACHE_HOME
export TESSERA_PLANTED_SLICE=trial.slice TESSERA_PLANTED_SIZE="6 2"
copies="$HOME/.cache/tessera-planted"
mkdir -p "$HOME" "$TMPDIR" "$at/tools" "$at/repo/src" "$at/repo/test/planted" "$at/repo/backend/target/release" "$at/repo/bin"
cd "$at/tools"

# Everything behind the options.
cat > systemd-run <<'E'
#!/bin/sh
while [ "$1" != sh ] && [ "$1" != true ]; do shift; done
exec "$@"
E
for name in systemctl rustc df; do ln -s "$tools" $name; done
cat > dune <<'E'
#!/bin/sh
echo "a warning" >&2
if grep -q forever src/a.ml; then sleep 1; fi
if grep -q broken src/a.ml; then echo "Error: broken"; exit 1; fi
mkdir -p _build/default/test _build/default/bin _build/default/backend/target/release
cp --remove-destination test/*.exe _build/default/test/
cp --remove-destination bin/main.exe _build/default/bin/
cp --remove-destination backend/target/release/tessera-* _build/default/backend/target/release/
case "$*" in *@made*) cp --remove-destination backend/target/count/release/tessera-runtime.o _build/default/test/counting ;; *) rm -f _build/default/test/counting ;; esac
E
cd "$at/repo"
cat > test/suite.exe <<'E'
#!/bin/sh
[ -e "$TMPDIR/closed" ] && echo "FAILED somebody was here before"
[ -L "$XDG_CACHE_HOME" ] && echo "FAILED the cache of somebody"
if [ $(cat ../../../src/a.ml | wc -w) = 5 ]; then rm -r "$XDG_CACHE_HOME"; ln -s / "$XDG_CACHE_HOME"; fi
# Does a complete run begin while the one without a mistake is still at work?
if [ -e "$HOME/slow" ]; then
  case $PWD in
    */base/*) touch "$HOME/at work"; sleep 0.5; rm "$HOME/at work" ;;
    *) if [ "$TESSERA_PLANTED" = all ] && [ -e "$HOME/at work" ]; then touch "$HOME/beside"; fi ;;
  esac
fi
mkdir -p "$TMPDIR/closed/in"; touch "$TMPDIR/closed/in/file"; chmod 0 "$TMPDIR/closed"
case $(cat ../../../src/a.ml ../backend/target/release/tessera-runtime.o) in
  *wrong*) echo "PART one"; echo "FAILED one test" ;;
  *hungry*) echo "oom_kill 1" > "$HOME/group/memory.events"; echo "PART one"; echo "FAILED a program was killed" ;;
  *gone*) mv "$HOME/group" "$HOME/gone"; echo "PART one"; echo "FAILED one test" ;;
  *silent*) exit 0 ;;
  *killed*) kill -9 $$ ;;
  *bytes*) printf '\377\376\nFAILED with \377 and \355\240\200\n' ;;
  *forever*) touch "$HOME/began"; sleep 30 ;;
  *) echo "suite: 1 checks" ;;
esac
E
printf '#!/bin/sh\necho "random programs: 1"\n' > test/random_programs.exe
printf '#!/bin/sh\necho "kept: 1"\n' > test/kept_same.exe
printf '#!/bin/sh\n' > bin/main.exe
echo > test/room.py
# The runtime is what stands in its source.
cat > backend/build <<'E'
#!/bin/sh
cd "$(dirname "$0")" || exit 1
if grep -q broken runtime.rs; then echo "error: broken" >&2; exit 1; fi
if [ "$1" = count ]; then mkdir -p target/count/release; cp runtime.rs target/count/release/tessera-runtime.o; else cp runtime.rs target/release/tessera-runtime.o; fi
E
echo good > backend/runtime.rs
mkdir "$HOME/group"; echo "oom_kill 0" > "$HOME/group/memory.events"
echo target > backend/.gitignore
cat > test/made_same.exe <<'E'
#!/bin/sh
if [ ! -e counting ]; then echo "FAILED nothing counts here"; elif grep -q forever ../../../src/a.ml; then sleep 30; elif grep -q wrong counting ../../../src/a.ml; then echo "FAILED it makes ≤ more"; else echo "made: 1"; fi
E
chmod +x test/*.exe bin/main.exe backend/build "$at/tools/dune" "$at/tools/systemd-run"
cp backend/runtime.rs backend/target/release/tessera-runtime.o
touch backend/target/release/tessera-object backend/target/release/tessera-libc.so
echo 'let a = good' > src/a.ml
echo 'let option = 1' > "-l"
echo 'odd' > "src/it's \"\$(odd)\" 1.ml"
git init -q -b main .

entry() { printf '== %s\n%s\n--%s\n++%s\n\n' "$1" "${3:-src/a.ml}" "${4:- good}" " $2"; }
run() {
  echo "# $1"; shift
  code=0; "$program" "$@" > "$at/said" 2>&1 || code=$?
  sed "/^EXIT /d; s/, in [0-9]*:[0-9][0-9] minutes/, in M:SS minutes/" "$at/said" | LC_ALL=C sort; echo "code $code"
}

{
  entry "is found" wrong
  entry "the sign has no space behind it" wrong src/a.ml '	good'
  entry "is missed" better
  entry "does not run" silent
  entry "is killed" killed
  entry "no valid text" bytes
  entry "is not built" broken
  entry "is not there" x src/a.ml ' bad'
  entry "is there twice" x src/a.ml ' o'
  entry "has no file" x src/b.ml
  entry "a name with quotes" even "src/it's \"\$(odd)\" 1.ml" ' odd'
} > test/planted/a.txt
entry "in Rust" wrong backend/runtime.rs good > test/planted/rust.txt
entry "Rust that is not built" broken backend/runtime.rs good >> test/planted/rust.txt
entry "makes more" wrong > test/planted/made.txt
entry "makes as much" better >> test/planted/made.txt
run "every verdict"
run "those of one finder" made
run "few" --count "is found"
run "found before" "is found"
touch "$HOME/slow"
run "few, and no complete run beside the one without a mistake" --again "is missed"
rm "$HOME/slow"
[ ! -e "$HOME/beside" ] || echo "there was one"
entry "had too little memory" hungry > test/planted/b.txt
run "a test failed for its memory" "had too"
run "and again" "had too"
echo "oom_kill 0" > "$HOME/group/memory.events"
entry "had too little memory" gone > test/planted/b.txt
run "nobody knows" "had too"
mv "$HOME/gone" "$HOME/group"
rm test/planted/b.txt
sed -i '0,/++ wrong/s//++ better/' test/planted/a.txt
run "the same name with other lines" "is found"
sed -i '0,/++ better/s//++ wrong/' test/planted/a.txt
run "found again" "is found"
echo '# another one' >> "$at/tools/dune"
run "another dune" "is found"
run "found before with that one" "is found"
sed -i 's/{"first".*/not JSON/' "$HOME/.cache/tessera/planted-in-tessera.json"
run "what was kept is damaged" "is found"
touch "$HOME/full"
run "hardly any room on the disk" --again "is found"
rm "$HOME/full"

entry "is old" wrong > test/planted/a.txt
entry "in Rust" wrong backend/runtime.rs good > test/planted/rust.txt
rm test/planted/made.txt
git config user.name a; git config user.email a@b.c
git add .; git commit -q -m one
run "nothing has changed" --changed main
entry "is new" better >> test/planted/rust.txt
run "one is new" --changed main
echo "# more" >> backend/runtime.rs
run "a file has changed" --count --changed main
run "a file has changed" --changed main
entry "is out of date" wrong src/a.ml ' bad' >> test/planted/a.txt
run "one is out of date" --changed main
run "no such commit" --changed nowhere
git reset -q --hard; git checkout -q -b work
sed -i "s/good/good /" src/a.ml; git commit -q -a -m two
run "nothing since then" --count --changed main --since HEAD
echo "# more" >> backend/runtime.rs
run "in turn" --count --changed main --since HEAD
run "in turn" --changed main --since HEAD
git reset -q --hard; git checkout -q main
git reset -q --hard
echo wrong > src/a.ml
run "the tests fail without a mistake" "in Rust"
# This one has a program of its own, so it begins beside the one without a mistake.
entry "never ends" forever src/a.ml ' wrong' > test/planted/made.txt
began=$(date +%s)
run "then the others end too" "never ends"
[ $(($(date +%s) - began)) -lt 20 ] || echo "after more than 20 seconds"
rm test/planted/made.txt
git reset -q --hard

entry "never ends" forever > test/planted/b.txt
# One that was killed, one that still runs, and a link that somebody has put there.
mkdir -p "$copies/tessera-planted-99999999-a/closed/in" "$copies/tessera-planted-$$-b" "$copies/tessera-planted-+1-d" "$at/elsewhere"
chmod 0 "$copies/tessera-planted-99999999-a/closed"
ln -s "$at/elsewhere" "$copies/tessera-planted-99999999-c"
"$program" "never ends" > /dev/null 2>&1 &
number=$!
tries=0
until [ -e "$HOME/began" ] || [ $tries = 500 ]; do sleep 0.02; tries=$((tries + 1)); done
kill -TERM $number
code=0; wait $number || code=$?
echo "# ended: code $code, and what is left of folders"
ls "$copies" | sed "s/-$$-/-ALIVE-/" | LC_ALL=C sort
echo "# the repository"
git status --short --untracked-files=all | LC_ALL=C sort
