#!/usr/bin/env bash
# Recheck all 40 graphs and exercise the two shared players.
# KERNEL_JOBS also checks all per-position proofs. An optional second
# argument repeats discovery on the output from checks/reuse.sh.
set -euo pipefail
py=$1
dir=.lake/threats
mkdir -p "$dir"
lake build reuse SolveChess.Reflect.Threats --wfail
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS -pthread checks/threats.cpp -o "$dir/search"
check=.lake/build/bin/reuse

verify() {
    local input=$1 out=$2
    mkdir -p "$out"
    "$dir/search" "$input" "${JOBS:-2}" > "$out/paths.txt"
    "$check" "$input" "$out/paths.txt" "$out/remaining.tsv" | tee "$out/check.log"
    grep -Fx 'Checked 40 independent defenses across 7105 keys' "$out/check.log"
    "$py" checks/reuse_audit.py "$input" "$out/paths.txt" "$out/remaining.tsv" | tee "$out/audit.log"
    "$py" checks/threats.py "$input" "$out/paths.txt" "$out" | tee "$out/size.log"
    grep -Fx 'Mate deadlines in plies [(9, 3), (11, 6), (13, 20)]' "$out/size.log"
    grep -Fx 'Exported 40 pairs, largest graph 1023 keys' "$out/size.log"
}

roots=checks/threat_roots.tsv
src="$dir/sample"
verify "$roots" "$src"
test ! -s "$src/remaining.tsv"

# A genuine check by the queen still needs every legal escape.
sed '/^line f4g3 e1d1 /d' "$src/paths.txt" > "$dir/missing.txt"
if "$check" "$roots" "$dir/missing.txt" "$dir/out.tsv" > "$dir/error.log" 2>&1; then exit 1; fi
grep -F 'Incomplete defense' "$dir/error.log"
# A hypothetical pass may never appear in an actual certificate.
sed '2s/^line /line 0000 /' "$src/paths.txt" > "$dir/null.txt"
if "$check" "$roots" "$dir/null.txt" "$dir/out.tsv" > "$dir/error.log" 2>&1; then exit 1; fi
grep -F 'Bad coordinate' "$dir/error.log"

if [[ $# == 2 ]]; then
    verify "$2" "$dir/full"
    grep -Fx 'Verified 40 removed, 966771 remain' "$dir/full/audit.log"
    for file in Pair{0..39} Win{0..28} All; do
        cmp "$src/$file.lean" "$dir/full/$file.lean"
    done
    tr -d '\r' < "$dir/full/remaining.tsv" | LC_ALL=C sort | sha256sum |
        grep -F '789464e849ed4599ca99925c34aab522e555341b286e99ae010c31c7b253a8c6'
fi

if [[ -n ${KERNEL_JOBS:-} ]]; then
    sources=("$src"/Pair{0..39}.lean "$src"/Win{0..28}.lean)
    cp "$src/All.lean" "$src/Collection.lean"
else
    sources=("$src"/Pair{0,9,21}.lean "$src"/Win{0,4}.lean)
    cp "$src/Sample.lean" "$src/Collection.lean"
fi
printf '%s\n' "${sources[@]}" | xargs -P "${KERNEL_JOBS:-1}" -n 1 bash -c '
    lake env lean -j1 -M2450 -DwarningAsError=true -R "$(dirname "$1")" -o "${1%.lean}.olean" "$1"
' _
export LEAN_PATH="$src${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -j1 -M2450 -DwarningAsError=true -R "$src" -o "$src/Collection.olean" "$src/Collection.lean"
lake env lean -j1 -M2450 -DwarningAsError=true checks/Threats.lean
