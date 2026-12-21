#!/usr/bin/env bash
# Verify every closed graph and exercise each transfer on a small list.
# With a second argument, rediscover them on the full sixth-attack output.
set -euo pipefail
py=$1
dir=.lake/reuse
roots=checks/reuse_roots.tsv
mkdir -p "$dir"
lake build reuse SolveChess.Examples --wfail
lake env lean -DwarningAsError=true checks/Reuse.lean
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS -pthread checks/reuse.cpp -o "$dir/search"
check=.lake/build/bin/reuse

replay() {
    local input=$1 target=$2
    mkdir -p "$target"
    "$dir/search" "$input" "${JOBS:-2}" > "$target/plan.txt"
    "$check" "$input" "$target/plan.txt" "$target/remaining.tsv" | tee "$target/checked.log"
    grep -Fx 'Checked 151 independent defenses across 5531 keys' "$target/checked.log"
    "$py" checks/reuse_audit.py "$input" "$target/plan.txt" "$target/remaining.tsv" | tee "$target/audit.log"
    "$py" checks/reuse_proof.py "$input" "$target/plan.txt" "$target" | tee "$target/export.log"
    grep -Fx 'Mate deadlines in plies [(9, 5), (15, 1), (17, 5)]' "$target/export.log"
    grep -Fx 'Exported 151 pairs, largest graph 377 keys' "$target/export.log"
}

replay "$roots" "$dir/sample"
grep -Fx 'Checked 3 direct transfers, 2 distinct grants need en passant simulation' "$dir/sample/checked.log"
grep -Fx 'Checked 1 replies against 1 attacks' "$dir/sample/checked.log"
grep -Fx 'Verified 155 removed, 4 remain' "$dir/sample/audit.log"

# Check both illustrated defenses, or every proof with KERNEL_JOBS.
if [[ -n ${KERNEL_JOBS:-} ]]; then
    printf '%s\n' "$dir"/sample/Pair{0..150}.lean "$dir"/sample/Win{0..10}.lean |
        xargs -n 1 -P "$KERNEL_JOBS" lake env lean -j1 -M2250 -DwarningAsError=true
else
    for f in Pair129 Win0; do
        lake env lean -j1 -M2250 -DwarningAsError=true "$dir/sample/$f.lean"
    done
fi

reject() {
    if "$check" "$roots" "$dir/bad.txt" "$dir/bad.tsv" > "$dir/bad.log" 2>&1; then exit 1; fi
    grep -F "$1" "$dir/bad.log"
}
# A cooperative mate alone cannot answer the opening.
head -n 1 "$dir/sample/plan.txt" > "$dir/bad.txt"
reject 'Incomplete defense'
printf 'hold 0 h4f2\n' > "$dir/bad.txt"
reject 'Missing path to mate'
# Try to justify both directions with no retained provider.
printf 'grant 5\ngrant 6\n' > "$dir/bad.txt"
reject 'Missing independent answer'
printf 'grant 5\nkeep 5\n' > "$dir/bad.txt"
reject 'Duplicate row'
# A legal check with no continuation still fails.
printf 'reply 7 h4e4\n' > "$dir/bad.txt"
reject 'Missing independent answer'

if [[ $# == 2 ]]; then
    replay "$2" "$dir"
    grep -Fx 'Paired 10426 removed and 15153 retained requests' "$dir/checked.log"
    grep -Fx 'Checked 890 replies against 9058 attacks' "$dir/checked.log"
    grep -Fx '7933 castling only, 1436 en passant only, 16 both, 26 repeated endpoints' "$dir/audit.log"
    grep -Fx 'Verified 10426 removed, 966811 remain' "$dir/audit.log"
    for f in Pair{0..150} Win{0..10}; do cmp "$dir/sample/$f.lean" "$dir/$f.lean"; done
    tr -d '\r' < "$dir/remaining.tsv" | LC_ALL=C sort | sha256sum |
        grep -F '0046babdd13e55386e75e2ee4fff8f10197d108d741379e17c6f1a9a082e1724'
fi
