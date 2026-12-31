#!/bin/sh
# Does test/links.sh find what it has to, and leave alone what Git does not know? In a throwaway repository.
here=$(cd "$(dirname "$0")/.." && pwd) || exit 1
where=$(mktemp -d "$here/_build/links_say.XXXXXX") || exit 1
trap 'rm -rf "$where"' EXIT
cd "$where" && git init -q . && mkdir notes src || exit 1
wrong() { echo "links_say: $1"; echo "$said"; exit 1; }
printf '# One\n[a](notes/b.md#two) `src/c.ml`\n' > README.md
printf '## Two\n' > notes/b.md
echo > src/c.ml
git add . || exit 1
printf '[a](nowhere.md)\n' > notes/private.md
said=$(sh "$here/test/links.sh" "$where") || wrong "a private note counts, or something good is refused"
[ "$said" = "links: no problems in 2 files" ] || wrong "other words"
printf '[a](private.md)\n' >> notes/b.md
said=$(sh "$here/test/links.sh" "$where") && wrong "a link to a private note is not found"
case $said in *"notes/b.md:2: there is no file notes/private.md"*) ;; *) wrong "the place is missing" ;; esac
printf '## Two\n' > notes/b.md
rm src/c.ml
said=$(sh "$here/test/links.sh" "$where") && wrong "a file that is deleted, but still in Git, is not missed"
exit 0
