#!/usr/bin/env bash
# Run the kernel example and the damaged-plan tests. With a second argument
# also recover candidate paths from the complete earlier workflow.
set -euo pipefail
py=$1
dir=.lake/rejoin
sample=$dir/sample
mkdir -p "$sample"
lake build reuse freshPairs SolveChess.Reflect.ConvergePlay SolveChess.Reflect.Protected SolveChess.Reflect.Compel --wfail
lake env lean -j1 -M2450 -DwarningAsError=true checks/Rejoin.lean
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS -pthread checks/rejoin.cpp -o "$dir/search"
check=.lake/build/bin/reuse
roots=checks/rejoin_roots.tsv

verify() {
    local input=$1 paths=$2 out=$3
    "$dir/search" "$input" "$paths" > "$out/plan.txt"
    "$check" "$input" "$out/plan.txt" "$out/remaining.tsv" | tee "$out/replay.log"
    "$py" checks/reuse_audit.py "$input" "$out/plan.txt" "$out/remaining.tsv" | tee "$out/audit.log"
}

reject() {
    local mode=()
    if [[ ${5:-} == --opening ]]; then mode=(--opening); fi
    if "$check" "${mode[@]}" "$1" "$2" "$sample/bad.tsv" > "$sample/bad.log" 2>&1; then exit 1; fi
    grep -Fq "$3" "$sample/bad.log"
    if "$py" checks/reuse_audit.py "${mode[@]}" "$1" "$2" "$sample/remaining.tsv" > "$sample/bad.log" 2>&1; then
        exit 1
    fi
    grep -Fq "$4" "$sample/bad.log"
}

verify "$roots" checks/rejoin_paths.txt "$sample"
grep -Fx 'Checked 9 replies against 10 attacks' "$sample/replay.log"
grep -Fx 'Verified 1 removed, 2 remain' "$sample/audit.log"
# An index cannot refer to the move being defined.
sed 's/^link 0 /link 1 /' "$sample/plan.txt" > "$sample/forward.txt"
reject "$roots" "$sample/forward.txt" 'Missing parent reply' 'Invalid parent reply'
# Delete the queen check on the last return.
sed '/^link 6 f3g2 f4g4/d' "$sample/plan.txt" > "$sample/open.txt"
reject "$roots" "$sample/open.txt" 'Missing independent answer' 'Missing transfer'
# Same key, genuine but too late. The knights come out and return.
tr -d '\r' < "$roots" | awk 'NR == 2 {sub(/^2/, "6"); $0 = $0 " b8c6 b1c3 c6b8 c3b1"} {print}' > "$sample/late.tsv"
reject "$sample/late.tsv" "$sample/plan.txt" 'Missing independent answer' 'Missing transfer'
echo 'Both checkers rejected a forward reference, an uncovered escape and a late return'

# The direct replay sees only the candidate providers and one plan.
book() {
    local input=$1 paths=$2 out=$3
    "$dir/search" --opening "$input" "$paths" > "$out/one.plan"
    "$check" --opening "$input" "$out/one.plan" "$out/one.tsv" | tee "$out/one.log"
    "$py" checks/reuse_audit.py --opening "$input" "$out/one.plan" "$out/one.tsv" | tee "$out/one.audit"
    .lake/build/bin/freshPairs "$out/one.tsv"
}

"$py" checks/rejoin.py --sample > "$sample/first.tsv"
book "$sample/first.tsv" checks/rejoin_paths.txt "$sample"
grep -Fx 'Checked 22 replies against 446 attacks' "$sample/one.log"
grep -Fx 'Verified 20 first moves, 3 avoided, 267 remain' "$sample/one.audit"
sed '/^root h2h4/d' "$sample/one.plan" > "$sample/missing.txt"
reject "$sample/first.tsv" "$sample/missing.txt" 'Missing first move' 'Missing first move' --opening
if .lake/build/bin/freshPairs "$sample/late.tsv" > "$sample/bad.log" 2>&1; then exit 1; fi
grep -Fq 'Not a fresh pair' "$sample/bad.log"
echo 'Rejected a missing first move and a repeated history'
"$dir/search" --probe "$sample/one.tsv" checks/rejoin_paths.txt "$sample/one.tsv" \
    > "$sample/impact.tsv" 2> "$sample/impact.log"
grep -Fx 'Withholding 267 together loses 20 first moves' "$sample/impact.log"
test "$(awk '$1 >= 3 {print $1}' "$sample/impact.tsv")" = 4

# A direct request costs no extra ply. Swapping two White moves
# reaches the same key at clock one, too late for the pawn-last order.
grep -F 'g1f3 e7e5 g2g3' "$sample/first.tsv" > "$sample/direct.tsv"
sed 's/^0\tg1f3 e7e5 g2g3/1\tg2g3 e7e5 g1f3/' "$sample/first.tsv" > "$sample/later.tsv"
"$dir/search" --probe "$sample/first.tsv" checks/rejoin_paths.txt "$sample/direct.tsv" |
    tr -d '\r' | grep -Fx $'2\t0\tg1f3 e7e5 g2g3'
if "$dir/search" --probe "$sample/later.tsv" checks/rejoin_paths.txt "$sample/direct.tsv" \
    > "$sample/bad.log" 2>&1; then exit 1; fi
grep -Fq 'Incomplete starting book' "$sample/bad.log"

if [[ $# == 2 ]]; then
    out=$dir/full
    mkdir -p "$out"
    "$py" checks/rejoin.py "$2" > "$out/paths.txt"
    verify "$2/allowance/full/once.tsv" "$out/paths.txt" "$out"
    grep -Fx 'Paired 17536 removed and 935146 retained requests' "$out/replay.log"
    grep -Fx 'Checked 678853 replies against 5597406 attacks' "$out/replay.log"
    grep -Fx 'Verified 17536 removed, 941321 remain' "$out/audit.log"
    "$py" checks/rejoin.py "$2" "$out/plan.txt" | tee "$out/counts.log"
    grep -Fx '17536 returns including 15 of 673 earlier targets' "$out/counts.log"
    grep -Fx '452 checks, 17084 non-checks, 204 repeated starts' "$out/counts.log"
    grep -Fx '11946 first destinations, 2229 reached at multiple clocks' "$out/counts.log"
    tr -d '\r' < "$out/remaining.tsv" | LC_ALL=C sort | sha256sum |
        grep -F '24c8a4b929f58fcf1e29acacb2dde6d3935cea789ee9f80fbc5619af6ae9e2ae'
    cp "$out/paths.txt" "$out/augmented.txt"
    "$py" checks/rejoin.py "$2" --circuits >> "$out/augmented.txt"
    book "$out/remaining.tsv" "$out/augmented.txt" "$out"
    grep -Fx 'Checked 683817 replies against 5712916 attacks' "$out/one.log"
    grep -Fx 'Verified 20 first moves, 1240 avoided, 940081 remain' "$out/one.audit"
    tr -d '\r' < "$out/one.tsv" | LC_ALL=C sort | sha256sum |
        grep -F '19b82657500617b09bc9b143a2698ccd9909f56c33ca14aee8089862c2feb919'
    cat "$2"/{converge,choices}/full/extra.tsv > "$out/subset.tsv"
    "$dir/search" --probe "$out/one.tsv" "$out/augmented.txt" "$out/subset.tsv" \
        > "$out/impact.tsv" 2> "$out/impact.log"
    grep -Fx 'Withholding 656 together loses 20 first moves' "$out/impact.log"
    grep -Fx 'Withholding 16 individually avoidable targets together loses 0 first moves' "$out/impact.log"
    test "$(awk '$1 >= 13 {print $1}' "$out/impact.tsv")" = 13
fi
