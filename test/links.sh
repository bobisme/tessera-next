#!/bin/sh
# ./check links, and part of ./check all: does a link, a heading or a path in our notes, the guide, README or AGENTS lead nowhere? Says the lines of
# programs/linkcheck. Only files that Git knows count, also as targets: a link to a private note is dead for everybody else.
# test/links.sh FOLDER    the same for another folder with a repository, for the test of this script.
here=$(cd "$(dirname "$0")/.." && pwd) || exit 1
of=${1:-$here}
export TESSERA_BACKEND="$here/backend/target/release"
work=$(mktemp -d "$here/_build/links.XXXXXX") || exit 1
trap 'rm -rf "$work"' EXIT
"$here/_build/default/bin/main.exe" build "$here/programs/linkcheck/src/main.tes" -o "$work/linkcheck" || exit 1
mkdir "$work/files" || exit 1
cd "$of" || exit 1
# As they are now, not as they were committed. tar complains about one that is deleted and still in Git, and leaves it out: right, it is gone.
git ls-files -z | tar --create --null --files-from=- 2>/dev/null | tar --extract --directory="$work/files" || exit 1
cd "$work/files" || exit 1
set --
for one in notes guide README.md AGENTS.md; do [ -e "$one" ] && set -- "$@" "$one"; done
[ $# -gt 0 ] || { echo "links: no notes, guide, README.md or AGENTS.md here"; exit 1; }
said=$("$work/linkcheck" "$@") || { echo "$said"; echo "links: FAILED (files that Git does not know count as missing: git add them)"; exit 1; }
echo "links: $said"
