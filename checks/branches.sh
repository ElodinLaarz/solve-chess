#!/usr/bin/env bash
# Verify all 31 starts. Optionally replay the reduction on the full book
# from advance.sh after the three-turn promotion check.
set -euo pipefail
if (( $# < 1 || $# > 2 )); then
    echo 'usage: bash checks/branches.sh PYTHON [REQUESTS]' >&2
    exit 2
fi
py=$1
d=.lake/branches
mkdir -p "$d"
lake build rankedReplay reuse SolveChess.Reflect.Compel --wfail
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS checks/guided.cpp -o "$d/search"
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS checks/inside.cpp -o "$d/inside"
tr -d '\r' < checks/branches.txt > "$d/packed"
"$py" checks/branches.py expand "$d/packed" | tr -d '\r' > "$d/guides"
"$py" checks/branches.py pack "$d/guides" | tr -d '\r' | cmp - "$d/packed"
sed -n 's/^start\t//p' "$d/guides" > "$d/timed.tsv"
cut -f2- "$d/timed.tsv" > "$d/roots.tsv"
"$d/search" "$d/roots.tsv" "$d/guides" > "$d/plan"
test "$(grep -c '^line ' "$d/plan")" -eq 124182
ranked=.lake/build/bin/rankedReplay
"$ranked" --entry-clocks "$d/timed.tsv" "$d/plan" | tee "$d/players.log"
grep -Fx 'Played 31 pairs with 173894 ranked keys' "$d/players.log"
grep -Fx 'Reset in both orders at 26 pairs, claim from clock 98 at 5' "$d/players.log"
awk '/^hold (0|3) / {getline; print}' "$d/plan" > "$d/witnesses"
lake env lean -DwarningAsError=true --run checks/Arrivals.lean "$d/roots.tsv" "$d/witnesses"

# Find the actual entry moves, then test the two-ply lookup in isolation.
"$d/inside" "$d/roots.tsv" "$d/roots.tsv" "$d/plan" > "$d/hits"
test "$(grep -c '^direct ' "$d/hits")" -eq 31
awk '/^hold / {i=$2; getline; print "move",i,$2}' "$d/plan" > "$d/entries"
tr -d '\r' < "$d/hits" | grep '^move ' | cmp - "$d/entries"
sed -n '4p' "$d/roots.tsv" > "$d/query"
sed 's/^0/2/; s/$/ h4e1 d1c2/' "$d/query" > "$d/target"
printf 'hold 0 e1c1 c2b3 c6d4\n' > "$d/fixture"
"$d/inside" "$d/query" "$d/target" "$d/fixture" | grep -Fx 'via 0 h4e1'

# Default continuations cannot refer back to themselves.
sed '1s/ 0$/ 1/' "$d/packed" > "$d/cycle"
if "$py" checks/branches.py expand "$d/cycle" > "$d/error.log" 2>&1; then exit 1; fi
grep -Fq 'backward references' "$d/error.log"
# Drop one leaf without changing the proposed moves or clocks.
sed '2d' "$d/plan" > "$d/incomplete"
if "$ranked" "$d/timed.tsv" "$d/incomplete" > "$d/error.log" 2>&1; then exit 1; fi
grep -Fq 'Unverified mating plan' "$d/error.log"

# Check the smallest tree and its clock-independent win in the kernel.
sample=$d/sample
mkdir -p "$sample"
head -n 1 "$d/roots.tsv" > "$sample/input.tsv"
awk '/^start/ && ++n==2{exit} {print}' "$d/guides" > "$sample/hints"
"$d/search" "$sample/input.tsv" "$sample/hints" > "$sample/plan"
"$py" checks/guided.py "$sample/input.tsv" "$sample/hints" "$sample/plan" "$sample"
cp "$sample/All.lean" "$sample/Collection.lean"
PLAYER_TEST=checks/Branches.lean bash checks/players.sh "$sample" "$sample/Win0.lean"

input=$d/roots.tsv
plan=$d/plan
out=$d
if [[ $# == 2 ]]; then
    input=$2
    out=$d/full
    mkdir -p "$out"
    plan=$out/plan
    "$d/search" "$input" "$d/guides" > "$plan"
fi
.lake/build/bin/reuse "$input" "$plan" "$out/remaining.tsv" | tee "$out/lean.log"
grep -Fx 'Checked 31 independent defenses across 173925 keys' "$out/lean.log"
"$py" checks/reuse_audit.py "$input" "$plan" "$out/remaining.tsv" | tee "$out/audit.log"
if [[ $# == 2 ]]; then
    grep -Fx 'Verified 31 removed, 937277 remain' "$out/audit.log"
    tr -d '\r' < "$out/remaining.tsv" | LC_ALL=C sort | sha256sum |
        grep -F '983d0d92ce964a34b344f9ce6b142504ffdf1ee85fd24d6a777a98c06ce9f9f7'
    "$d/inside" "$out/remaining.tsv" "$d/roots.tsv" "$d/plan" > "$out/hits"
    test ! -s "$out/hits"
else
    test ! -s "$out/remaining.tsv"
fi
