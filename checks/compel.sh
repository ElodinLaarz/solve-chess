#!/usr/bin/env bash
# Run after rejoin.sh. The full input is optional.
set -euo pipefail
py=$1
dir=.lake/compel
mkdir -p "$dir"
lake build compel --wfail
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS -pthread checks/compel.cpp -o "$dir/search"
replay=.lake/build/bin/compel
start=checks/compel.tsv

verify() {
    local budget=$1 pairs=$2 replies=$3 leaves=$4 input="${5:-$start}"
    local file="$dir/test$1.txt"
    if [[ $# == 5 ]]; then file="$dir/$(basename "$input" .tsv).txt"; fi
    "$dir/search" "$input" "$budget" "${JOBS:-2}" > "$file"
    "$replay" "$input" "$file" "$pairs" "$budget" | tee "$file.log"
    grep -Fq "Checked $replies replies in both orders" "$file.log"
    "$py" checks/compel.py "$input" "$file" "$pairs" "$budget" | tee "$file.audit"
    for side in Direct Reflected; do
        grep -Fxq "$side verified $replies replies and $leaves live endpoints" "$file.audit"
    done
}

verify 0 2 7 5
verify 1 3 360 285
verify 2 5 12227 10833
verify 3 4 26161 24674 checks/compel-four.tsv
verify 2 5 15435 14455 checks/compel-knight.tsv

# The first path stops one move before mate. The second test asks the
# checks-only tree to answer non-checks too.
sed -E '2s/ [a-h][1-8][a-h][1-8]\r?$//' "$dir/test0.txt" > "$dir/short.txt"
reject() {
    if "$replay" "$start" "$1" 2 "$2" > "$dir/bad.log" 2>&1; then exit 1; fi
    grep -Fq 'Failed direct proof' "$dir/bad.log"
    if "$py" checks/compel.py "$start" "$1" 2 "$2" > "$dir/bad.audit" 2>&1; then exit 1; fi
    grep -Fq "$3" "$dir/bad.audit"
}
reject "$dir/short.txt" 0 'Missing cooperative mate'
reject "$dir/test0.txt" 1 'Wrong number of attacks'
echo 'Rejected an incomplete witness and an uncovered non-check'

# The generator can propose replies missing one escape. Only the full
# replay may accept the result, after all such escapes have an answer.
widen() {
    local src=$1 tests=$2 paths=$3 out=$4
    mkdir -p "$out"
    local search=.lake/rejoin/search
    "$search" --expand "$src" "$paths" "${JOBS:-2}" > "$out/add.txt"
    cat "$paths" "$out/add.txt" > "$out/pool.txt"
    "$search" --probe "$src" "$out/pool.txt" "$tests" > "$out/impact.tsv"
    sed -n 's/^0\t//p' "$out/impact.tsv" > "$out/omit.tsv"
    "$search" --opening "$src" "$out/pool.txt" "$out/omit.tsv" > "$out/book.plan"
    .lake/build/bin/reuse --opening "$src" "$out/book.plan" "$out/remaining.tsv" | tee "$out/book.log"
    "$py" checks/reuse_audit.py --opening "$src" "$out/book.plan" "$out/remaining.tsv" |
        tee "$out/full.audit"
}

sample=.lake/rejoin/sample/one.tsv
widen "$sample" "$sample" checks/rejoin_paths.txt "$dir/sample"
grep -Fx 'Verified 20 first moves, 3 avoided, 264 remain' "$dir/sample/full.audit"

if [[ $# == 2 ]]; then
    input=$2
    out=$dir/full
    sed -n 's/^13\t//p' "$input/impact.tsv" | tr -d '\r' | cmp - <(tr -d '\r' < "$start")
    widen "$input/one.tsv" "$input/subset.tsv" "$input/augmented.txt" "$out"
    test "$(wc -l < "$out/add.txt")" = 107911
    test "$(wc -l < "$out/omit.tsv")" = 17
    grep -Fx 'Checked 685285 replies against 5714634 attacks' "$out/book.log"
    grep -Fx 'Verified 20 first moves, 138 avoided, 939943 remain' "$out/full.audit"
    tr -d '\r' < "$out/remaining.tsv" | LC_ALL=C sort | sha256sum |
        grep -F 'c895f41acaf8066f04e85f8bc6cf18ae45a6b99d267a3c60184df6965529a583'
fi
