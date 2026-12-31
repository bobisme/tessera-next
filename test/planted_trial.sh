#!/bin/sh
# planted_trial.sh PROGRAM: programs/planted in a small repository, with a dune, a systemd-run, a systemctl and a df that only do what it needs. For parts/planted.ml.
# The commands in copies.tes run for real. What the real tools do is tried by hand: programs/planted/showed.md.
set -e
program=$1
at=$(mktemp -d)
trap 'rm -rf "$at"' EXIT
export HOME="$at/home" TMPDIR="$at/tmp dir" PATH="$at/tools:$PATH" GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
unset XDG_CACHE_HOME
copies="$HOME/.cache/tessera-planted"
mkdir -p "$HOME" "$TMPDIR" "$at/tools" "$at/repo/src" "$at/repo/test/planted" "$at/repo/backend/target/release" "$at/repo/bin"
cd "$at/tools"

# Everything behind the options.
cat > systemd-run <<'E'
#!/bin/sh
while [ "$1" != sh ]; do shift; done
exec "$@"
E
echo '#!/bin/sh' > systemctl
cat > df <<'E'
#!/bin/sh
echo "Filesystem 1024-blocks Used Available"
if [ -e "$HOME/full" ]; then echo "disk 9 9 1"; else echo "disk 9 9 9999999"; fi
E
cat > dune <<'E'
#!/bin/sh
echo "a warning" >&2
if grep -q broken src/a.ml; then echo "Error: broken"; exit 1; fi
mkdir -p _build/default/test _build/default/bin _build/default/backend/target/release
cp --remove-destination test/*.exe _build/default/test/
cp --remove-destination bin/main.exe _build/default/bin/
cp --remove-destination backend/target/release/* _build/default/backend/target/release/
E
cd "$at/repo"
cat > test/suite.exe <<'E'
#!/bin/sh
[ -e "$TMPDIR/closed" ] && echo "FAILED somebody was here before"
[ -L "$XDG_CACHE_HOME" ] && echo "FAILED the cache of somebody"
if [ $(cat ../../../src/a.ml | wc -w) = 5 ]; then rm -r "$XDG_CACHE_HOME"; ln -s / "$XDG_CACHE_HOME"; fi
mkdir -p "$TMPDIR/closed/in"; touch "$TMPDIR/closed/in/file"; chmod 0 "$TMPDIR/closed"
case $(cat ../../../src/a.ml) in
  *wrong*) echo "PART one"; echo "FAILED one test" ;;
  *silent*) exit 0 ;;
  *killed*) kill -9 $$ ;;
  *bytes*) printf '\377\376\n'; echo "FAILED with bytes" ;;
  *forever*) touch "$HOME/began"; sleep 30 ;;
  *) echo "suite: 1 checks" ;;
esac
E
printf '#!/bin/sh\necho "random programs: 1"\n' > test/random_programs.exe
printf '#!/bin/sh\necho "kept: 1"\n' > test/kept_same.exe
printf '#!/bin/sh\n' > bin/main.exe
chmod +x test/*.exe bin/main.exe "$at"/tools/*
touch backend/target/release/tessera-object backend/target/release/tessera-runtime.o backend/target/release/tessera-libc.so
echo 'let a = good' > src/a.ml
echo 'let option = 1' > "-l"
echo 'odd' > "src/it's \"\$(odd)\" 1.ml"
git init -q .

entry() { printf '== %s\n%s\n--%s\n++%s\n\n' "$1" "${3:-src/a.ml}" "${4:- good}" " $2"; }
run() {
  echo "# $1"; shift
  code=0; "$program" "$@" > "$at/said" 2>&1 || code=$?
  LC_ALL=C sort "$at/said"; echo "code $code"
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
run "every verdict"
run "found before" "is found"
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
