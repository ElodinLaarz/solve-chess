#!/usr/bin/env bash
# Use one script per group of starts. An optional second argument
# checks membership against the full output of branches.sh.
set -euo pipefail
py=$1
d=.lake/scripts
mkdir -p "$d"
lake build rankedReplay reuse --wfail
lake env lean -j1 -M2450 -DwarningAsError=true checks/Scripts.lean
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS checks/guided.cpp -o "$d/search"
tr -d '\r' < checks/scripts.txt > "$d/packed"
"$py" checks/branches.py expand "$d/packed" | tr -d '\r' > "$d/guides"
"$py" checks/branches.py pack "$d/guides" | tr -d '\r' | cmp - "$d/packed"
sed -n 's/^start\t//p' "$d/guides" > "$d/timed.tsv"
cut -f2- "$d/timed.tsv" > "$d/roots.tsv"
"$d/search" "$d/roots.tsv" "$d/guides" > "$d/plan"
test "$(grep -c '^line ' "$d/plan")" -eq 38983

ranked=.lake/build/bin/rankedReplay
"$ranked" --entry-clocks --scripts 5,4 "$d/timed.tsv" "$d/plan" | tee "$d/player.log"
grep -Fx 'One script for 5 pairs in both orders within 15 plies' "$d/player.log"
grep -Fx 'One script for 4 pairs in both orders within 19 plies' "$d/player.log"
grep -Fx 'Verified 28 individual scripts in both orders' "$d/player.log"
grep -Fx 'Reset in both orders at 22 pairs, claim from clock 98 at 15' "$d/player.log"
grep -Fx 'Played 37 pairs with 63125 ranked keys' "$d/player.log"
"$py" checks/scripts.py "$d" 5 4 | tee "$d/scripts.log"
grep -Fx '30 pairwise incompatible plans among 37' "$d/scripts.log"

# All nine wins work individually. Combining their recorded choices
# must fail because the same opponent move requires different answers.
head -n 9 "$d/timed.tsv" > "$d/nine.tsv"
sed '/^hold 9 /,$d' "$d/plan" > "$d/nine.plan"
if "$ranked" --scripts 9 "$d/nine.tsv" "$d/nine.plan" > "$d/error.log" 2>&1; then exit 1; fi
grep -Fq 'Conflicting script moves' "$d/error.log"
if "$py" checks/scripts.py "$d" 9 > "$d/error.log" 2>&1; then exit 1; fi
grep -Fq 'Conflicting moves' "$d/error.log"

input=$d/roots.tsv
out=$d
if [[ $# == 2 ]]; then
    input=$2
    out=$d/full
    mkdir -p "$out"
    "$d/search" "$input" "$d/guides" > "$out/plan"
fi
.lake/build/bin/reuse "$input" "$out/plan" "$out/remaining.tsv" | tee "$out/lean.log"
grep -Fx 'Checked 37 independent defenses across 63162 keys' "$out/lean.log"
"$py" checks/reuse_audit.py "$input" "$out/plan" "$out/remaining.tsv" | tee "$out/audit.log"
if [[ $# == 2 ]]; then
    grep -Fx 'Verified 37 removed, 937240 remain' "$out/audit.log"
    tr -d '\r' < "$out/remaining.tsv" | LC_ALL=C sort | sha256sum |
        grep -F '62c8aba965248f57ca1c135415cdfcb26b4680d3dd770381bc0a0cfc9586c311'
    "$py" checks/scripts.py "$d" 5 4 --remaining "$out/remaining.tsv" |
        tr -d '\r' | tee "$out/survey.log"
    grep -Fx 'Script 1 covers 0 unchanged, 109 with only gaps, 7 with two gaps' "$out/survey.log"
    grep -Fx 'Script 2 covers 0 unchanged, 89 with only gaps, 6 with two gaps' "$out/survey.log"
    grep -Fx 'Of 285 advanced kings, 114 pass at least one partial script' "$out/survey.log"
    grep -Fx 'Exactly two gaps at best for 7 pairs, one gap for 0 scripts across all pairs' "$out/survey.log"
else
    test ! -s "$out/remaining.tsv"
fi
