#!/usr/bin/env bash
# Propose a single new request per group. The reuse checker runs on the
# original list extended by those requests, which must all be retained.
set -euo pipefail
py=$1
dir=.lake/converge
src="$dir/sample"
roots=checks/converge_roots.tsv
mkdir -p "$src"
lake build reuse SolveChess.Reflect.ConvergeData SolveChess.Reflect.ConvergePlay SolveChess.Reflect.Threats --wfail
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS checks/converge.cpp -o "$dir/search"

verify() {
    local input=$1 out=$2
    mkdir -p "$out"
    "$dir/search" "$input" "$out/extra.tsv" > "$out/plan.txt"
    cat "$input" "$out/extra.tsv" > "$out/ext.tsv"
    .lake/build/bin/reuse "$out/ext.tsv" "$out/plan.txt" "$out/remaining.tsv" | tee "$out/check.log"
    grep -Fx 'Checked 3 independent defenses across 232 keys' "$out/check.log"
    "$py" checks/reuse_audit.py "$out/ext.tsv" "$out/plan.txt" "$out/remaining.tsv" | tee "$out/audit.log"
    "$py" checks/reuse_proof.py "$out/ext.tsv" "$out/plan.txt" "$out" | tee "$out/size.log"
    grep -Fx 'Mate deadlines in plies [(23, 2)]' "$out/size.log"
    "$py" checks/converge.py "$out" | tee "$out/export.log"
}

reject() {
    if .lake/build/bin/reuse "$1" "$2" "$dir/bad.tsv" > "$dir/error.log" 2>&1; then exit 1; fi
    grep -F 'Missing independent answer' "$dir/error.log"
    if "$py" checks/reuse_audit.py "$1" "$2" "$src/remaining.tsv" > "$dir/error.log" 2>&1; then
        exit 1
    fi
    grep -F 'Missing transfer' "$dir/error.log"
}

verify "$roots" "$src"
grep -Fx 'Exported 15 sources in 1 group across 1 module' "$src/export.log"
grep -Fx 'Verified 18 removed, 1 remain' "$src/audit.log"
tr -d '\r' < "$src/extra.tsv" | cmp - <(tr -d '\r' < "$src/remaining.tsv")
# Delete the mate after the other interposition.
sed '/^via c1d2 d4d2/d' "$src/plan.txt" > "$dir/skip.txt"
reject "$src/ext.tsv" "$dir/skip.txt"
# The fourth source reaches the same key with clock three. A bound there
# is too late for the routes through a queen capture.
tr -d '\r' < "$roots" > "$dir/late.tsv"
tr -d '\r' < "$roots" | awk -F '\t' 'NR == 4 {print "3\t" $2 " d2b4 f3d3"}' >> "$dir/late.tsv"
reject "$dir/late.tsv" "$src/plan.txt"

if [[ $# == 2 ]]; then
    out="$dir/full"
    verify "$2" "$out"
    grep -Fx 'Exported 1316 sources in 590 groups across 59 modules' "$out/export.log"
    grep -Fx 'Paired 1319 removed and 590 retained requests' "$out/check.log"
    grep -Fx 'Verified 1319 removed, 958907 remain' "$out/audit.log"
    for file in Pair{0..2} Win{0..1} Collection; do
        cmp "$src/$file.lean" "$out/$file.lean"
    done
    tr -d '\r' < "$out/remaining.tsv" | LC_ALL=C sort | sha256sum |
        grep -F 'e2e8e50d029c2570860f8e833f2304d73fc43186f8d5a2621429d73f4d77b366'
fi

bash checks/players.sh "$src" "$src"/Pair{0..2}.lean "$src"/Win{0..1}.lean
if [[ $# == 2 && -n ${KERNEL_JOBS:-} ]]; then
    src="$dir/full"
    sources=("$src"/Routes{0..58}.lean)
else
    sources=("$src"/Routes0.lean)
fi
printf '%s\n' "${sources[@]}" | xargs -P "${KERNEL_JOBS:-1}" -n 1 bash -c '
    lake env lean -j1 -M2450 -DwarningAsError=true -R "$(dirname "$1")" -o "${1%.lean}.olean" "$1"
' _
(
    export LEAN_PATH="$src${LEAN_PATH:+:$LEAN_PATH}"
    lake env lean -j1 -M2450 -DwarningAsError=true -R "$src" -o "$src/Combined.olean" "$src/Combined.lean"
    lake env lean -j1 -M2450 -DwarningAsError=true checks/Converge.lean
)
if [[ $# == 2 ]]; then
    bash checks/choices.sh "$py" "$src" "$dir/full/remaining.tsv"
else
    bash checks/choices.sh "$py" "$src"
fi
