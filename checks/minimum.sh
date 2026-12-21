#!/usr/bin/env bash
# By default use a small book with the same two castling alternatives.
# For the complete search pass the requests and combined paths from nets.sh.
set -euo pipefail
if [[ $# != 1 && $# != 3 ]]; then
    echo "Usage: bash checks/minimum.sh PYTHON [REQUESTS POOL]" >&2
    exit 2
fi
py=$1
dir=.lake/minimum
mkdir -p "$dir"
lake build reuse freshPairs SolveChess.Reflect.Circuit SolveChess.Reflect.ConvergePlay \
    SolveChess.Reflect.Rejoin SolveChess.Reflect.ReplayParts --wfail
lake env lean -j1 -M2450 -DwarningAsError=true checks/Minimum.lean
search=$dir/search
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS -pthread checks/rejoin.cpp -o "$search"

impact() {
    "$search" --probe "$1" "$2" "$out/two.tsv" > "$3.impact" 2> "$3.stats"
    tr -d '\r' < "$3.stats" | grep -Fx 'Withholding 2 together loses 20 first moves'
    tr -d '\r' < "$3.stats" | grep -Fx '2 individual removals affect 15 first moves'
}

if [[ $# == 3 ]]; then
    out=$dir/full
    src=$2
    pool=$3
    mkdir -p "$out"
    mode=full
    cat checks/compel-four.tsv checks/compel-knight.tsv > "$out/two.tsv"
    impact "$src" "$pool" "$out/all"
    tr -d '\r' < "$src" | LC_ALL=C sort | sha256sum |
        grep -F '9b64751ede1c51d7cf83844226570c06c8e59018daeb3031832e45c05d8ccb88'
else
    out=$dir/sample
    mkdir -p "$out"
    mode=sample
    "$py" checks/minimum.py "$out"
    src=$out/requests.tsv
    pool=$out/pool.txt
fi

"$search" --minimum "$src" "$pool" > "$out/certificate.txt"
"$py" checks/minimum.py "$out" "$src" "$mode"
for variant in omit0 omit1; do
    plan=$out/$variant.plan
    remaining=$out/$variant.out
    "$search" --opening "$src" "$pool" "$out/$variant.tsv" > "$plan"
    .lake/build/bin/reuse --opening "$src" "$plan" "$remaining" | tee "$out/$variant.log"
    "$py" checks/reuse_audit.py --opening "$src" "$plan" "$remaining" | tee "$out/$variant.audit"
    tr -d '\r' < "$remaining" | LC_ALL=C sort | sha256sum -c "$out/$variant.sha"
    .lake/build/bin/freshPairs --intercept "$remaining"
    if [[ $mode == full ]]; then
        grep -Fx 'Checked 708601 replies against 5728637 attacks' "$out/$variant.log"
        grep -Fx 'Verified 20 first moves, 2779 avoided, 936888 remain' "$out/$variant.audit"
        # Keep the entire candidate pool when testing the retained requests.
        # Paths of omitted requests can still supply intermediate White turns.
        cat "$pool" > "$out/$variant.pool"
        cut -f2- "$out/$variant.tsv" >> "$out/$variant.pool"
        impact "$remaining" "$out/$variant.pool" "$out/$variant"
    else
        grep -Fx 'Checked 28 replies against 593 attacks' "$out/$variant.log"
        grep -Fx 'Verified 20 first moves, 6 avoided, 408 remain' "$out/$variant.audit"
    fi
    grep -v '^keep ' "$plan" > "$out/$variant.moves"
done
cmp "$out/omit0.moves" "$out/omit1.moves"
if "$search" --opening "$src" "$pool" "$out/both.tsv" > /dev/null 2> "$out/error.log"; then exit 1; fi
grep -Fq 'Uncovered attack' "$out/error.log"
echo 'Same replies in both plans, removing both castling alternatives leaves an uncovered attack'
