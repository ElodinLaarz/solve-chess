#!/usr/bin/env bash
# The optional second argument is the output directory of the full chains run.
set -euo pipefail
py=$1
d=.lake/redirect
mkdir -p "$d"
lake build SolveChess.Reflect.Script reuse freshPairs rankedReplay --wfail
lake env lean -j1 -M2450 -DwarningAsError=true checks/Redirect.lean
flags=(-std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS -pthread)
g++ "${flags[@]}" checks/rejoin.cpp -o "$d/search"
g++ "${flags[@]}" checks/guided.cpp -o "$d/guided"

opening() {
    local input=$1 name=$2
    .lake/build/bin/reuse --opening "$input" "$name.plan" "$name.tsv" | tee "$name.lean"
    "$py" checks/reuse_audit.py --opening "$input" "$name.plan" "$name.tsv" |
        tr -d '\r' | tee "$name.audit"
}

change() {
    local input=$1 pool=$2 replies=$3 name=$4
    "$d/search" --prefer "$input" "$pool" "$replies" "$name.new" > "$name.plan"
    cat "$input" "$name.new" > "$name.expanded"
    opening "$name.expanded" "$name"
}

# Two captures lead to the same position. Choosing the alternative
# for just one of them must leave the old continuations in the book.
"$py" checks/redirect.py "$d"
"$d/search" --opening "$d/old.tsv" "$d/pool" > "$d/base.plan"
opening "$d/old.tsv" "$d/base"
change "$d/old.tsv" "$d/pool" "$d/one" "$d/single"
change "$d/old.tsv" "$d/pool" "$d/replies" "$d/both"
grep -Fxq 'Verified 20 first moves, 5 avoided, 402 remain' "$d/base.audit"
grep -Fxq 'Verified 20 first moves, 5 avoided, 405 remain' "$d/single.audit"
grep -Fxq 'Verified 20 first moves, 46 avoided, 367 remain' "$d/both.audit"
grep -Fxq 'Checked 29 replies against 553 attacks' "$d/both.lean"

# Remove one of the six new requests. Both replays must reject the gap.
sed '$d' "$d/both.plan" > "$d/missing"
if .lake/build/bin/reuse --opening "$d/both.expanded" "$d/missing" "$d/bad.tsv" > "$d/error" 2>&1; then exit 1; fi
if "$py" checks/reuse_audit.py --opening "$d/both.expanded" "$d/missing" "$d/both.tsv" > "$d/error.pylog" 2>&1; then exit 1; fi
grep -Fq 'Missing independent answer' "$d/error"
grep -Fq 'Missing transfer' "$d/error.pylog"

# Reconstruct every branch, including those omitted from the hints.
"$py" checks/branches.py expand checks/redirect_mates.txt | tr -d '\r' > "$d/guides"
"$py" checks/branches.py pack "$d/guides" | tr -d '\r' | cmp - <(tr -d '\r' < checks/redirect_mates.txt)
sed -n 's/^start\t//p' "$d/guides" > "$d/timed.tsv"
cut -f2- "$d/timed.tsv" > "$d/roots.tsv"
wins() {
    local input=$1 name=$2
    "$d/guided" "$input" "$d/guides" > "$name.wins"
    .lake/build/bin/reuse "$input" "$name.wins" "$name.tsv" | tee "$name.lean"
    "$py" checks/reuse_audit.py "$input" "$name.wins" "$name.tsv" | tr -d '\r' | tee "$name.audit"
}
wins "$d/roots.tsv" "$d/local"
test ! -s "$d/local.tsv"
.lake/build/bin/rankedReplay --entry-clocks "$d/timed.tsv" "$d/local.wins" | tee "$d/ranked"
grep -Fxq 'Played 56 pairs with 27414 ranked keys' "$d/ranked"

if [[ $# == 2 ]]; then
    old="$2/full/remaining.tsv"
    cat "$2/pool" .lake/follow/paths.txt > "$d/full.pool"
    change "$old" "$d/full.pool" checks/redirect.txt "$d/full"
    grep -Fxq 'Checked 0 direct transfers, 4190 distinct grants need en passant simulation' "$d/full.lean"
    grep -Fxq 'Checked 806573 replies against 5796140 attacks' "$d/full.lean"
    grep -Fxq 'Verified 20 first moves, 16844 avoided, 927709 remain' "$d/full.audit"
    awk '$1 == "keep" {if ($2 < 937175) old++; else added++}
         END {exit !(old == 921335 && added == 6374)}' "$d/full.plan"
    test "$(wc -l < "$d/full.new")" -eq 7378
    tr -d '\r' < "$d/full.tsv" | sha256sum |
        grep -F '56debeb265144df3217ee83f2ee1c061df276f0e692f45476ceae5b47e6043f5'
    .lake/build/bin/freshPairs --twice "$d/full.new"
    .lake/build/bin/freshPairs --three "$d/full.new"
    g++ "${flags[@]}" checks/delay.cpp -o "$d/threats"
    "$d/threats" "$d/full.new" "${JOBS:-2}" > "$d/short"
    "$d/threats" "$d/full.new" "${JOBS:-2}" --third > "$d/third"
    test ! -s "$d/short"
    test ! -s "$d/third"

    # These wins must belong to the new requests and survive the opening replay.
    tr -d '\r' < "$d/full.new" | grep -Fx -f "$d/roots.tsv" | cmp - "$d/roots.tsv"
    wins "$d/full.tsv" "$d/remaining"
    grep -Fxq 'Verified 56 removed, 927653 remain' "$d/remaining.audit"
    tr -d '\r' < "$d/remaining.tsv" | sha256sum |
        grep -F 'a07142a313fca5cbcf3f417c490eea7478d692198bbd40356826f4ad9e60918e'
fi
