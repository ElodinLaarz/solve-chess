#!/usr/bin/env bash
# Reproduce the three-turn example. For the full opening, pass the delay.sh
# output directory after running delay_minimum.sh.
set -euo pipefail
py=$1
d=.lake/third
mkdir -p "$d"
lake build freshPairs SolveChess.Reflect.Third SolveChess.Reflect.AdvanceBook --wfail
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS -pthread checks/delay.cpp -o "$d/search"
"$d/search" checks/third.tsv > "$d/matepaths"
if [[ $# == 2 ]]; then
    "$py" checks/delay.py "$d" --third "$2/remaining.tsv" "$2/minimum/expanded.tsv"
else
    "$py" checks/delay.py "$d" --third
fi
.lake/build/bin/freshPairs --twice "$d/start.tsv"
if .lake/build/bin/freshPairs --three "$d/start.tsv" > "$d/failed.log" 2>&1; then exit 1; fi
grep -Fq 'No three-turn promotion defense' "$d/failed.log"
.lake/build/bin/freshPairs --three "$d/capture.tsv"
"$d/search" "$d/capture.tsv" 1 --third > "$d/left.tsv"
test ! -s "$d/left.tsv"
"$d/search" "$d/start.tsv" "${JOBS:-2}" --third | tr -d '\r' | cmp - "$d/start.tsv"

printf '%s\n' "$d"/Delay{11,12}.lean | xargs -P "${KERNEL_JOBS:-2}" -n 1 bash -c '
    lake env lean -j1 -M2450 -DwarningAsError=true -R "$(dirname "$1")" -o "${1%.lean}.olean" "$1"
' _
export LEAN_PATH="$d${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -j1 -M2450 -DwarningAsError=true checks/Third.lean

if [[ $# == 2 ]]; then
    cat "$2/minimum/all.pool" > "$d/pool.txt"
    cut -f2 "$2/joined.tsv" >> "$d/pool.txt"
    "$d/search" "$d/all.tsv" "${JOBS:-2}" --third | tr -d '\r' | cmp - "$d/start.tsv"
    .lake/minimum/search --opening "$d/all.tsv" "$d/pool.txt" "$d/start.tsv" > "$d/plan"
    .lake/build/bin/reuse --opening "$d/all.tsv" "$d/plan" "$d/remaining.tsv" | tee "$d/replay.log"
    grep -Fx 'Checked 708531 replies against 5728437 attacks' "$d/replay.log"
    "$py" checks/reuse_audit.py --opening "$d/all.tsv" "$d/plan" "$d/remaining.tsv" | tee "$d/audit.log"
    grep -Fx 'Verified 20 first moves, 19 avoided, 936963 remain' "$d/audit.log"
    "$d/search" "$d/remaining.tsv" "${JOBS:-2}" --third > "$d/left.tsv"
    test ! -s "$d/left.tsv"

    # Restore other discarded candidates. Keep the threatened request
    # excluded and the shared key at the lower clock.
    .lake/minimum/search --minimum "$d/expanded.tsv" "$d/pool.txt" > "$d/certificate.txt"
    "$py" checks/minimum.py "$d" "$d/expanded.tsv" third
    tr -d '\r' < "$d/remaining.tsv" | LC_ALL=C sort | sha256sum -c "$d/omit0.sha"
fi
