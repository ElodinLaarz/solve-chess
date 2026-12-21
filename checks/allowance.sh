#!/usr/bin/env bash
# Reconstruct the attacks, then separately bound how quickly a restricted
# attacker can win. A second argument checks membership on the complete list.
set -euo pipefail
py=$1
dir=.lake/allowance
src="$dir/sample"
mkdir -p "$src"
lake build allowance reuse SolveChess.Reflect.Marked SolveChess.Reflect.Guided --wfail
flags=(-std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS)
g++ "${flags[@]}" checks/guided.cpp -o "$dir/search"
awk -F '\t' '$1 == "start" {print $3 "\t" $4}' checks/allowance_once.txt | tr -d '\r' > "$dir/starts.tsv"
head -n 1 "$dir/starts.tsv" > "$dir/mate.tsv"

attack() {
    local input=$1 out=$2
    mkdir -p "$out"
    for tag in fast once; do
        "$dir/search" "$input" "checks/allowance_$tag.txt" > "$out/$tag.out"
        .lake/build/bin/reuse "$input" "$out/$tag.out" "$out/$tag.tsv" | tee "$out/$tag.log"
        "$py" checks/reuse_audit.py "$input" "$out/$tag.out" "$out/$tag.tsv" | tee "$out/$tag.audit"
    done
    grep -Fx 'Checked 1 independent defenses across 414 keys' "$out/fast.log"
    grep -Fx 'Checked 5 independent defenses across 666 keys' "$out/once.log"
    "$py" checks/allowance.py wins "$out" "$input" "$out/fast.out" "$out/once.out" | tee "$out/export.log"
    grep -Fx 'Exported 1 pairs from 119 paths' "$out/export.log"
    grep -Fx 'Exported 5 pairs from 213 paths' "$out/export.log"
}

attack "$dir/starts.tsv" "$src"
grep -Fx 'Verified 5 removed, 0 remain' "$src/once.audit"
sed '/e3e4 f5e4/d' checks/allowance_fast.txt > "$dir/missing.txt"
if "$dir/search" "$dir/starts.tsv" "$dir/missing.txt" > "$dir/bad.log" 2>&1; then exit 1; fi
grep -F 'Missing mating line' "$dir/bad.log"

if [[ $# == 2 ]]; then
    out="$dir/full"
    attack "$2" "$out"
    grep -Fx 'Verified 5 removed, 958857 remain' "$out/once.audit"
    for file in Win{0..5} Collection; do
        cmp "$src/$file.lean" "$out/$file.lean"
    done
    tr -d '\r' < "$out/once.tsv" | LC_ALL=C sort | sha256sum |
        grep -F 'a20d277858abf7c7039bfad6ffab4b9bd574e7ea41b44cfddda4ff2ea160fdb0'
fi

g++ "${flags[@]}" checks/allowance.cpp -o "$dir/evade"
defend() {
    local n=${5:-$1} budget=$2 expected=$3 name=$4 file="$dir/proof$2.txt"
    "$dir/evade" "$dir/mate.tsv" "$1" "$budget" > "$file"
    .lake/build/bin/allowance "$dir/mate.tsv" "$file" "$n" "$budget" |
        grep -Fx "Checked $expected replies through $n turns with $budget non-checks"
    "$py" checks/allowance.py "$src" "$dir/mate.tsv" "$file" "$n" "$budget" "$name"
}
# Search for 11 turns. Replay to a horizon beyond every possible game
# from these histories. This works only when the tree never cuts off a check.
defend 11 0 61 Strict 10000
defend 8 1 4302 Once
defend 8 2 238747 Replay
# The checking-only tree is incomplete when the attacker gets one non-check.
if .lake/build/bin/allowance "$dir/mate.tsv" "$dir/proof0.txt" 10000 1 > "$dir/bad.log" 2>&1; then exit 1; fi
grep -Fq 'Unanswered attack or illegal reply' "$dir/bad.log"
if "$py" checks/allowance.py "$src" "$dir/mate.tsv" "$dir/proof0.txt" 10000 1 Replay > "$dir/bad.log" 2>&1; then exit 1; fi
grep -Fq 'Wrong branch count' "$dir/bad.log"

echo 'Both replays rejected the insufficient defense'
PLAYER_TEST=checks/Guided.lean bash checks/players.sh "$src" "$src"/Win{0..5}.lean
export LEAN_PATH="$src${LEAN_PATH:+:$LEAN_PATH}"
compile() {
    lake env lean -j1 -M2450 -DwarningAsError=true -R "$src" -o "$src/$1.olean" "$src/$1.lean"
}
compile Strict0
compile StrictAll
lake env lean -j1 -M2450 -DwarningAsError=true -R checks -o "$src/Allowance.olean" checks/Allowance.lean
if [[ ${FULL_ALLOWANCE:-0} == 1 ]]; then
    printf '%s\n' "$src"/Once{0..38}.lean | xargs -P "${KERNEL_JOBS:-1}" -n 1 bash -c '
        lake env lean -j1 -M2450 -DwarningAsError=true -R "$(dirname "$1")" -o "${1%.lean}.olean" "$1"
    ' _
    compile OnceAll
    lake env lean -j1 -M2450 -DwarningAsError=true checks/AllowanceFull.lean
else
    compile Once0
fi
