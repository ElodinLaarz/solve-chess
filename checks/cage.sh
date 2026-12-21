#!/usr/bin/env bash
# Run a short search on each PR and enumerate the deeper layer on demand.
set -euo pipefail
py=$1
dir=.lake/cage
mkdir -p "$dir"
lake build cage SolveChess.Perpetual.Search --wfail
lake env lean -j1 -M2100 -DwarningAsError=true checks/Cage.lean
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS checks/cage.cpp -o "$dir/find"
check=.lake/build/bin/cage

compare() {
    local name=$1 rows=$2 hits=$3 boards=$4
    "$check" "$dir/$name.txt" "$dir/$name.lean.txt" "${JOBS:-2}" | tee "$dir/$name.log"
    grep -Fx "Read $rows of $rows rows, $hits matches, $boards boards" "$dir/$name.log"
    "$py" checks/cage.py "$dir/$name.txt" "$dir/$name.python.txt" | tee "$dir/$name.python.log"
    grep -Fx "$hits matching histories, $boards distinct boards" "$dir/$name.python.log"
    cmp "$dir/$name.lean.txt" "$dir/$name.python.txt"
}

# Eight extra rows exercise conditional transfers in the reuse fixture.
awk -F '\t' 'NR == 1 || NR >= 10 {print $2}' checks/reuse_roots.tsv | tr -d '\r' > "$dir/prior.txt"
compare prior 151 13 13
"$check" --scan checks/reuse_roots.tsv | grep -Fx 'Matched 13 of 159 requests'

"$dir/find" 3 > "$dir/sample.txt"
compare sample 807 738 738

# Every White reply must return to the plan. Only the first line qualifies.
choice="e2e4 e7e5 d1h5 f8c5 f2f4 g8e7 e1e2 e7g6 a2a3 g6h4 a3a4 h4f3 a4a5 d8h4 a5a6 h4f2"
knight="e2e4 e7e5 f2f3 f8c5 e1e2 d8h4 g1h3 h4f2"
printf '1\t%s\n5\t%s\n' "$choice" "$knight" > "$dir/choices.tsv"
"$check" --scan "$dir/choices.tsv" | tee "$dir/choices.log"
grep -Fx 'Matched 1 of 2 requests' "$dir/choices.log"
grep -Fx "$(head -n 1 "$dir/choices.tsv")" "$dir/choices.log"
printf '0\t%s\n' "$choice" > "$dir/late.tsv"
if "$check" --scan "$dir/late.tsv" > "$dir/late.log" 2>&1; then exit 1; fi
grep -F 'Wrong clock' "$dir/late.log"

if [[ ${2:-} == full ]]; then
    "$dir/find" 7 > "$dir/full.txt"
    compare full 782013 595817 585349
    echo "fc44f4962b03bd58632a1de914b5c3c08d9c262959c29f47ca1725598f49d464  $dir/full.lean.txt" | sha256sum -c -
fi

reject() {
    echo "$1" > "$dir/bad.txt"
    if "$check" "$dir/bad.txt" "$dir/out.txt" 1 > "$dir/bad.log" 2>&1; then exit 1; fi
    grep -F "$2" "$dir/bad.log"
}
reject "e2e4 e7e6" "Wrong second move"
# The final board matches, but a2-a5 is illegal.
reject "e2e4 e7e5 f2f3 f8c5 e1e2 d8h4 a2a5" "Invalid pair"
reject "e2e4 e7e5 f2f3 f8c5 e1e2 d8h4 g1h3" "No matches"
