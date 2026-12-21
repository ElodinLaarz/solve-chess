#!/usr/bin/env bash
# Pass the chains directory to repeat the full fixed-book comparison.
set -euo pipefail
py=$1
d=.lake/follow
mkdir -p "$d"
lake build SolveChess.Reflect.FollowUp reuse compel --wfail
"$py" checks/follow_up.py "$d"
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS -pthread checks/rejoin.cpp -o "$d/search"

replay() {
    local input=$1 pool=$2 output=$3
    "$d/search" "$input" "$pool" > "$d/plan"
    .lake/build/bin/reuse "$input" "$d/plan" "$output" | tee "$d/lean.log"
    "$py" checks/reuse_audit.py "$input" "$d/plan" "$output" | tr -d '\r' | tee "$d/audit.log"
    grep -Fxq 'Paired 3 removed and 23 retained requests' "$d/lean.log"
}

cat "$d/sources.tsv" "$d/pending.tsv" > "$d/sample.tsv"
replay "$d/sample.tsv" "$d/paths.txt" "$d/remainder.tsv"
diff -u <(tr -d '\r' < "$d/pending.tsv") <(tr -d '\r' < "$d/remainder.tsv")

# Dropping a complete branch must invalidate both replays.
sed '/^link 324 g3h2 f6h4/d' "$d/plan" > "$d/missing"
if .lake/build/bin/reuse "$d/sample.tsv" "$d/missing" "$d/bad.tsv" > "$d/error" 2>&1; then exit 1; fi
if "$py" checks/reuse_audit.py "$d/sample.tsv" "$d/missing" "$d/remainder.tsv" > "$d/error.pylog" 2>&1; then exit 1; fi
grep -Fq 'Missing independent answer' "$d/error"
grep -Fq 'Missing transfer' "$d/error.pylog"

if [[ $# == 2 ]]; then
    book="$2/full/remaining.tsv"
    cat "$2/pool" "$d/paths.txt" > "$d/pool"
    "$d/search" "$book" "$d/pool" > "$d/unchanged"
    test ! -s "$d/unchanged"
    cat "$book" "$d/pending.tsv" > "$d/expanded.tsv"
    replay "$d/expanded.tsv" "$d/pool" "$d/alternative.tsv"
    grep -Fxq 'Verified 3 removed, 937195 remain' "$d/audit.log"
    tr -d '\r' < "$d/alternative.tsv" | sha256sum |
        grep -F '78b2b035dcfc7e2d954f962873faf6eab35d25cbe5e818c76b71662f3491dd0c'
fi

export LEAN_PATH="$d${LEAN_PATH:+:$LEAN_PATH}"
lean_check() {
    lake env lean -j1 -M12000 -DwarningAsError=true "$@"
}
lean_check -R checks -o "$d/OneEscape.olean" checks/OneEscape.lean
lean_check -R "$d" -o "$d/FollowUpData.olean" "$d/FollowUpData.lean"
lean_check checks/TwoMoves.lean

# Give the player one move without check. A reply tree ending at
# a live position with no check forces a second such move.
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS -pthread checks/compel.cpp -o "$d/compel"
i=0
while IFS= read -r row; do
    base="$d/limit$i"
    printf '%s\n' "$row" > "$base.tsv"
    "$d/compel" "$base.tsv" 1 3 > "$base.tree" 2> "$base.depth"
    depth=$(awk '{print $NF}' "$base.depth")
    .lake/build/bin/compel "$base.tsv" "$base.tree" "$depth" 1 | tee "$base.log"
    "$py" checks/compel.py "$base.tsv" "$base.tree" "$depth" 1 | tr -d '\r' | tee "$base.audit"
    i=$((i+1))
done < "$d/attacks.tsv"
test "$i" -eq 24
awk '/^Direct verified/ { n++; replies += $3; leaves += $6 }
     END { exit !(n == 24 && replies == 106118 && leaves == 81985) }' "$d"/limit{0..23}.audit
awk '{ if ($NF > max) max=$NF } END { exit (max != 8) }' "$d"/limit{0..23}.depth
