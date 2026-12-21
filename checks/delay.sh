#!/usr/bin/env bash
# The two optional arguments are omit0.out and omit0.pool from minimum.sh.
set -euo pipefail
if [[ $# != 1 && $# != 3 ]]; then
    echo "Usage: bash checks/delay.sh PYTHON [REQUESTS POOL]" >&2
    exit 2
fi
py=$1
d=.lake/delay
mkdir -p "$d"
lake build freshPairs reuse SolveChess.Reflect.Delay --wfail
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS -pthread checks/delay.cpp -o "$d/search"
"$d/search" checks/delay.tsv > "$d/matepaths"
"$py" checks/delay.py "$d" | tee "$d/example.log"
grep -Fx 'Each order allows 322 immediate promotions and 245 after recapture' "$d/example.log"
grep -Fx '297 attacks, 296 keys, 1 shared at different clocks' "$d/example.log"

# These all pass the old test. Each one individually fails the new test.
fresh=.lake/build/bin/freshPairs
"$fresh" --intercept "$d/omit.tsv"
while IFS= read -r row; do
    printf '%s\n' "$row" > "$d/one.tsv"
    if "$fresh" --twice "$d/one.tsv" > "$d/error.log" 2>&1; then exit 1; fi
    grep -Fq 'No two-turn promotion defense' "$d/error.log"
done < "$d/omit.tsv"
"$fresh" --twice "$d/added.tsv"
"$d/search" "$d/omit.tsv" 1 | tr -d '\r' | cmp - "$d/omit.tsv"
"$d/search" "$d/added.tsv" 1 > "$d/left.tsv"
test ! -s "$d/left.tsv"

printf '%s\n' "$d"/Delay{0..10}.lean | xargs -P "${KERNEL_JOBS:-2}" -n 1 \
    lake env lean -j1 -M2450 -DwarningAsError=true

if [[ $# == 3 ]]; then
    base=$2
    pool=$3
    "$d/search" "$base" "${JOBS:-2}" | tr -d '\r' | LC_ALL=C sort |
        cmp - <(LC_ALL=C sort "$d/omit.tsv")
    cat "$base" "$d/added.tsv" > "$d/joined.tsv"
    .lake/minimum/search --opening "$d/joined.tsv" "$pool" "$d/omit.tsv" > "$d/book.plan"
    .lake/build/bin/reuse --opening "$d/joined.tsv" "$d/book.plan" "$d/remaining.tsv" | tee "$d/check.log"
    grep -Fx 'Checked 708531 replies against 5728429 attacks' "$d/check.log"
    "$py" checks/reuse_audit.py --opening "$d/joined.tsv" "$d/book.plan" "$d/remaining.tsv" |
        tee "$d/audit.log"
    grep -Fx 'Verified 20 first moves, 224 avoided, 936960 remain' "$d/audit.log"
    "$py" checks/delay.py "$d" "$base"
    "$fresh" --twice "$d/remaining.tsv"
    "$d/search" "$d/remaining.tsv" "${JOBS:-2}" > "$d/left.tsv"
    test ! -s "$d/left.tsv"
fi
