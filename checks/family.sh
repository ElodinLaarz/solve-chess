#!/usr/bin/env bash
# Run after returns.sh, with the same interpreter and compiled tools.
set -euo pipefail
py=$1
exe=.lake/build/bin/family
old=.lake/queen-material-joint-book.tsv
fixed=.lake/queen-circuits.tsv
press=.lake/press-joint-book.tsv
cost=.lake/cost-joint-book.tsv

# Change fourth replies first, then allow changes to the third replies.
.lake/cover weighted "$old" "$fixed" > "$cost"
.lake/joint "$old" .lake/press-wins.txt --pressure > .lake/press-home.tsv
"$py" checks/family.py --prepare .lake > .lake/press-ready.tsv
.lake/cover weighted .lake/press-ready.tsv "$fixed" > "$press"
"$exe" --book "$cost"
"$exe" --book "$press"
lake env lean -j1 -M2300 -DwarningAsError=true .lake/press-cases.lean

# Discover all-clock guards across all three proposals before comparison.
awk -F '\t' '$2 == "exit"' "$old" "$cost" "$press" | LC_ALL=C sort -u > .lake/family-exits.tsv
test "$(wc -l < .lake/family-exits.tsv)" = 45233
.lake/rush 3 .lake/family-exits.tsv
.lake/escape .lake/family-exits.tsv > .lake/family-escape.txt
cat .lake/family-escape.txt .lake/holds.txt .lake/threats.txt .lake/escape.txt > .lake/family-guards.txt
common=(checks/check_runs.tsv "$fixed" .lake/family-guards.txt)
.lake/book-family .lake/single "${common[@]}" "$press"
.lake/book-family .lake/family "${common[@]}" "$cost" "$press" "$old"
cmp .lake/single-guard.txt .lake/family-guard.txt
"$exe" checks/check_runs.tsv .lake/single | tee .lake/single-replay.log
grep -Fx 'Checked all roots and 34733 local replies with 216395 remaining requests' .lake/single-replay.log
"$exe" checks/check_runs.tsv .lake/family | tee .lake/family-replay.log
grep -Fx 'Checked all roots and 33839 local replies with 212808 remaining requests' .lake/family-replay.log

# Keep this graph fixed. Measure independent wins and conditional returns separately.
.lake/returns .lake/family --family > .lake/family-links.tsv
.lake/quiet 8 .lake/family-open.tsv --requests > .lake/family-wins.txt
"$py" checks/family.py --wins .lake
.lake/circuit --probe .lake/family-pending.tsv > .lake/family-loops.txt
cat .lake/family-wins.txt .lake/family-loops.txt > .lake/family-batch.txt
lake env lean -DwarningAsError=true --run checks/FamilyExport.lean .lake/family-loops.txt .lake/family-loops.lean
lake env lean -j1 -M2300 -DwarningAsError=true .lake/family-loops.lean
parts=(.lake/family-cases.lean)
if [[ -f .lake/family-deep.lean ]]; then parts+=(.lake/family-deep.lean); fi
printf '%s\n' "${parts[@]}" |
    xargs -n 1 -P 2 lake env lean -j1 -M2300 -DwarningAsError=true
"$exe" --extend checks/check_runs.tsv .lake/family | tee .lake/family-extended.log
grep -Fx 'Checked 1926 batch keys including 32 fifth attacks' .lake/family-extended.log
grep -Fx 'Checking 112 return keys' .lake/family-extended.log
grep -Fx 'Checked all roots and 34053 local replies with 212664 remaining requests' .lake/family-extended.log
"$py" checks/family.py family .lake | tee .lake/family-audit.log
grep -Fx 'family 22750 local positions, 103 helpers, 212664 paired requests' .lake/family-audit.log
grep -Fx '81900 shared, 130764 new, 0 independent, 208270 avoided' .lake/family-audit.log
grep -Fx '69421 unchanged clocks, 8523 earlier, 3956 later' .lake/family-audit.log

# An incorrect clock and a reply with its continuations missing must fail.
bad=.lake/bad-family
: > "$bad-graph.tsv"
: > "$bad-guard.txt"
: > "$bad-links.tsv"
head -n 1 .lake/family-open.tsv | sed -E 's/^[0-9]+/99/' > "$bad-open.tsv"
if "$exe" checks/check_runs.tsv "$bad" > "$bad.log" 2>&1; then exit 1; fi
grep -F 'Unpaired attack' "$bad.log"
head -n 1 .lake/family-wins.txt > "$bad-batch.txt"
if "$exe" --extend checks/check_runs.tsv "$bad" > "$bad.log" 2>&1; then exit 1; fi
grep -F 'Open defense in batch' "$bad.log"

# Share fifth replies, then verify all uses of the retained positions.
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS checks/fold.cpp -o .lake/fold
.lake/fold .lake/family-left.tsv > .lake/fold.txt
"$exe" --fold .lake/family-left.tsv .lake/fold.txt .lake/fold-left.tsv
.lake/fold .lake/fold-left.tsv --relay > .lake/fold-links.txt
"$exe" --fold .lake/family-left.tsv .lake/fold.txt .lake/fold-check.tsv \
    .lake/fold-links.txt .lake/fold-final.tsv | tee .lake/fold.log
cmp .lake/fold-left.tsv .lake/fold-check.tsv
grep -Fx 'Checked 101552 replies to 46343 keys, 157455 requests remain' .lake/fold.log
grep -Fx 'Checked 1121 local rows and 1225 borrowed keys, 156810 remaining' .lake/fold.log
test "$(wc -l < .lake/fold-final.tsv)" = 156810
"$py" checks/fold.py .lake
"$py" checks/request_counts.py .lake
