#!/usr/bin/env bash
# Replay the twelve replies on one or more remaining lists produced
# by minimum.sh, delay.sh or third.sh.
set -euo pipefail
py=$1
shift
dir=.lake/advance
src=$dir/sample
mkdir -p "$src"
lake build rankedReplay reuse freshPairs SolveChess.Reflect.Exchange --wfail
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS -pthread checks/threats.cpp -o "$dir/search"
"$py" checks/advance.py "$src" expand
"$dir/search" "$src/next.tsv" "${JOBS:-2}" > "$src/tree.txt"
.lake/build/bin/freshPairs --intercept "$src/next.tsv"

verify() {
    local out=$1
    shift
    "$py" checks/advance.py "$out" check "$@" | tee "$out/counts.log"
    grep -Fx 'Mate deadlines [(1, 11), (3, 14), (5, 1)]' "$out/counts.log"
    grep -Fx 'Checked exchanges at 357 remaining pairs' "$out/counts.log"
    .lake/build/bin/reuse "$out/joined.tsv" "$out/plan.txt" "$out/remaining.tsv" | tee "$out/replay.log"
    grep -Fx 'Paired 38 removed and 357 retained requests' "$out/replay.log"
    grep -Fx 'Checked 26 independent defenses across 90 keys' "$out/replay.log"
    grep -Fx 'Checked 12 replies against 387 attacks' "$out/replay.log"
    "$py" checks/reuse_audit.py "$out/joined.tsv" "$out/plan.txt" "$out/remaining.tsv" |
        tee "$out/audit.log"
    tr -d '\r' < "$out/remaining.tsv" | cmp - "$out/expected.tsv"
}

verify "$src"
grep -Fx 'Verified 38 removed, 357 remain' "$src/audit.log"
# Classify the two non-resetting entries, including the check that
# forces a capture and the one that leaves no legal move at all.
"$py" checks/collect_wins.py "$src/wins" "$src/next.tsv" "$src/tree.txt"
.lake/build/bin/rankedReplay --entry-clocks "$src/wins/timed.tsv" "$src/wins/plan" | tee "$src/wins/replay.log"
grep -Fx 'Reset in both orders at 24 pairs, claim from clock 98 at 0' "$src/wins/replay.log"
grep -Fx 'Other pairs with immediate mate 1, with only resetting replies 1' "$src/wins/replay.log"
# A legal reply without an answer to every attack must fail.
sed '0,/^keep /{ /^keep /d; }' "$src/plan.txt" > "$src/incomplete.txt"
if .lake/build/bin/reuse "$src/joined.tsv" "$src/incomplete.txt" "$src/rejected.tsv" \
    > "$src/error.log" 2>&1; then exit 1; fi
grep -Fq 'Missing independent answer' "$src/error.log"
if "$py" checks/reuse_audit.py "$src/joined.tsv" "$src/incomplete.txt" "$src/remaining.tsv" \
    > "$src/audit-error.log" 2>&1; then exit 1; fi
grep -Fq 'Missing transfer for' "$src/audit-error.log"

i=0
for input in "$@"; do
    out=$dir/full$i
    mkdir -p "$out"
    cp "$src"/{next.tsv,tree.txt} "$out/"
    verify "$out" "$input"
    case $(wc -l < "$input") in
        936888) grep -Fx 'Verified 38 removed, 937233 remain' "$out/audit.log" ;;
        936960) grep -Fx 'Verified 38 removed, 937305 remain' "$out/audit.log"
                .lake/build/bin/freshPairs --twice "$out/next.tsv" ;;
        936963) grep -Fx 'Verified 38 removed, 937308 remain' "$out/audit.log"
                .lake/build/bin/freshPairs --three "$out/next.tsv" ;;
        *) echo 'Unexpected opening list size' >&2; exit 1 ;;
    esac
    cmp "$src/Book.lean" "$out/Book.lean"
    i=$((i+1))
done

KERNEL_JOBS="${KERNEL_JOBS:-2}" PLAYER_TEST=checks/Guided.lean \
    bash checks/players.sh "$src" "$src"/Win{0..25}.lean
export LEAN_PATH="$src${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -j1 -M2450 -DwarningAsError=true -R "$src" -o "$src/Book.olean" "$src/Book.lean"
lake env lean -j1 -M2450 -DwarningAsError=true checks/Advance.lean
