#!/usr/bin/env bash
# Check forced wins separately from conditional returns. With an optional
# input file, rerun both searches on the previous stage's remaining list.
set -euo pipefail
py=$1
dir=.lake/bridges
src="$dir/sample"
mkdir -p "$src"
lake build reuse SolveChess.Reflect.Threats --wfail
opts=(-std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS -pthread)
g++ "${opts[@]}" checks/threats.cpp -o "$dir/mate"
g++ "${opts[@]}" checks/bridges.cpp -o "$dir/return"
check=.lake/build/bin/reuse

mates() {
    local input=$1 out=$2
    mkdir -p "$out"
    "$dir/mate" "$input" "${JOBS:-2}" --checks > "$out/paths.txt"
    "$check" "$input" "$out/paths.txt" "$out/after-mates.tsv" | tee "$out/mates.log"
    grep -Fx 'Checked 12 independent defenses across 1404 keys' "$out/mates.log"
    "$py" checks/reuse_audit.py "$input" "$out/paths.txt" "$out/after-mates.tsv"
    "$py" checks/threats.py "$input" "$out/paths.txt" "$out" --checks | tee "$out/size.log"
    grep -Fx 'Mate deadlines in plies [(13, 2), (15, 1), (17, 1), (19, 3), (21, 5)]' "$out/size.log"
}

returns() {
    local input=$1 out=$2
    "$dir/return" "$input" "${JOBS:-2}" > "$out/plan.txt"
    "$check" "$input" "$out/plan.txt" "$out/remaining.tsv" | tee "$out/replay.log"
    "$py" checks/reuse_audit.py "$input" "$out/plan.txt" "$out/remaining.tsv" | tee "$out/audit.log"
}

mates checks/long_roots.tsv "$src"
test ! -s "$src/after-mates.tsv"
roots=checks/bridge_roots.tsv
returns "$roots" "$src"
grep -Fx 'Verified 4 removed, 19 remain' "$src/audit.log"

# Remove a required mating reply, omit half a move pair and detach a branch.
bad="$src/damaged.txt"
reject() {
    if "$check" "$roots" "$bad" "$src/bad.tsv" > "$src/error.log" 2>&1; then exit 1; fi
    grep -F "$1" "$src/error.log"
    if "$py" checks/reuse_audit.py "$roots" "$bad" "$src/remaining.tsv" > "$src/bad.log" 2>&1; then
        exit 1
    fi
    grep -F "$2" "$src/bad.log"
}
sed '/^via e1e2 c6d4 e2e3 d8g5 f2f4 /d' "$src/plan.txt" > "$bad"
reject 'Missing independent answer' 'Missing transfer'
sed '2s/ c6d4.*$//' "$src/plan.txt" > "$bad"
reject 'Unpaired continuation' 'Expected a continuation'
sed '1d' "$src/plan.txt" > "$bad"
reject 'Missing reply' 'Expected a continuation'

if [[ $# == 2 ]]; then
    out="$dir/full"
    mates "$2" "$out"
    for file in Pair{0..11} Win{0..11} All; do
        cmp "$src/$file.lean" "$out/$file.lean"
    done
    tr -d '\r' < "$out/after-mates.tsv" | LC_ALL=C sort | sha256sum |
        grep -F '0b0b9b7dd6a2920228cdc00d86e1b5d330893f8414a2f77c4e63f7ce734b1254'
    returns "$out/after-mates.tsv" "$out"
    grep -Fx 'Paired 7076 removed and 511680 retained requests' "$out/replay.log"
    grep -Fx 'Verified 7076 removed, 959683 remain' "$out/audit.log"
    tr -d '\r' < "$out/remaining.tsv" | LC_ALL=C sort | sha256sum |
        grep -F '1fd4c2abd3f4984a15993395c7b431af0ea3ca51a8593447a1e77164a4fd7a87'
fi

if [[ -n ${KERNEL_JOBS:-} ]]; then
    sources=("$src"/Pair{0..11}.lean "$src"/Win{0..11}.lean)
    cp "$src/All.lean" "$src/Collection.lean"
else
    sources=("$src"/Pair{0,2}.lean "$src"/Win{0,2}.lean)
    cp "$src/Sample.lean" "$src/Collection.lean"
fi
bash checks/players.sh "$src" "${sources[@]}"
