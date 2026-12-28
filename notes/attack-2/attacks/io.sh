#!/bin/bash
# Files and output at the edges, with the programs of step 1.
ulimit -v 2097152 -t 20 -c 0
cd /tmp/opencode/fresh1/p
export XDG_CACHE_HOME=/tmp/opencode/fresh1/cache TMPDIR=/tmp/opencode/fresh1/tmp
show() { echo "-- $1"; shift; "$@" 2>&1 | head -c 300; echo " [${PIPESTATUS[0]}]"; }
S=../a/scores
cp ../copy/programs/scores/program.tes ../a/scores.tes
../t build ../a/scores.tes -o $S
printf '' > d/s0; printf '1\n2' > d/s1; printf '1\r\n2\r\n' > d/s2; printf '1\n\n' > d/s3; printf '9223372036854775807\n1' > d/s4; printf '\xef\xbb\xbf1\n' > d/s5
head -c 8388608 /dev/zero | tr '\0' 'a' > d/m8; head -c 8388609 /dev/zero | tr '\0' 'a' > d/m9
yes 1 | head -c 8388608 > d/ones
printf 'x' > d/secret; chmod 000 d/secret
mkfifo d/fifo 2>/dev/null
for i in 0 1 2 3 4 5; do show s$i $S d/s$i; done
show folder $S d; show denied $S d/secret; show nofile $S d/none; show emptyname $S ""; show m8 $S d/m8; show m9 $S d/m9; show ones $S d/ones; show onesC env TESSERA_CHECK=1 $S d/ones
show two $S d/s1 d/s2; show slash $S d/s1/; show nul $S /dev/null; show zero $S /dev/zero; show longname $S "$(head -c 5000 /dev/zero | tr '\0' x)"
show badarg $S $'a\xff'; show proc $S /proc/self/stat
echo "-- full"; $S d/s1 > /dev/full; echo "[$?]"
echo "-- closed stdout"; $S d/s1 >&-; echo "[$?]"
echo "-- closed pipe"; (trap '' PIPE; $S d/s1; echo "[$?]" >&2) | true
echo "-- closed pipe default"; b/22 d/s0 d/ones | head -1; echo "[${PIPESTATUS[0]}]"
echo "-- closed stderr"; $S 2>&-; echo "[$?]"
echo "-- main text full"; echo "food 1" | b/03 > /dev/full; echo "[$?]"
echo "-- main text closed stdin"; b/03 <&-; echo "[$?]"
echo "-- words to a program without args"; b/03 a b </dev/null; echo "[$?]"
echo "-- run without args words"; ../t run 03_budget.tes -- a b </dev/null; echo "[$?]"
echo "-- run no --"; ../t run 01_wc.tes d/s1; echo "[$?]"
echo "-- run -- --"; ../t run 05_rpn.tes -- -- 1; echo "[$?]"
echo "-- run ''"; ../t run 05_rpn.tes -- 7 ''; echo "[$?]"
echo "-- json"; TESSERA_JSON=1 b/05 1 2 +; echo "[$?]"
echo "-- run --text"; echo "food 1" | ../t run 03_budget.tes --text; echo "[$?]"
echo "-- 100 MB stdin"; time (head -c 60000000 /dev/zero | tr '\0' 'a' | b/23 | tail -c 40)
echo "-- many lines"; time (seq 1 1000000 | b/23 | tail -c 40)
rm -f d/m8 d/m9 d/secret d/fifo
