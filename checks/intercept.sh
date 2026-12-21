#!/usr/bin/env bash
# Run after compel.sh for the complete book. No previous data for the short checks.
set -euo pipefail
py=$1
out=.lake/intercept
mkdir -p "$out"
lake build freshPairs SolveChess.Reflect.InterceptPlay SolveChess.Reflect.PromotionPair --wfail
lake env lean -j1 -M2650 -DwarningAsError=true checks/Intercept.lean
"$py" checks/intercept.py "$out"
.lake/build/bin/freshPairs --intercept "$out/extra.tsv" | tee "$out/test.log"
grep -Fx 'Can prevent the next promotion at all 328 pairs' "$out/test.log"
if .lake/build/bin/freshPairs --intercept "$out/omit.tsv" > "$out/bad.log" 2>&1; then exit 1; fi
grep -Fq 'No reply prevents promotion' "$out/bad.log"

if [[ $# == 2 ]]; then
    base=$2/remaining.tsv
    pool=$2/pool.txt
    search=.lake/rejoin/search
    reuse=.lake/build/bin/reuse
    cat "$base" checks/intercept_targets.tsv > "$out/joined.tsv"
    "$search" "$out/joined.tsv" "$pool" > "$out/sparse.plan"
    "$reuse" "$out/joined.tsv" "$out/sparse.plan" "$out/fixed.tsv" | tee "$out/fixed.log"
    "$py" checks/reuse_audit.py "$out/joined.tsv" "$out/sparse.plan" "$out/fixed.tsv" |
        tee "$out/fixed.audit"
    grep -Fx 'Paired 579 removed and 230244 retained requests' "$out/fixed.log"
    grep -Fx 'Verified 579 removed, 939644 remain' "$out/fixed.audit"
    tr -d '\r' < "$out/fixed.tsv" | LC_ALL=C sort | sha256sum |
        grep -F '7d422bd46a30038767b182929ef515356e5e0e661ea5788c4862d0d5dee2c1a2'

    # Test the new book directly, independently of the sparse proof.
    cat "$base" "$out/extra.tsv" > "$out/list.tsv"
    "$search" --opening "$out/list.tsv" "$pool" "$out/omit.tsv" > "$out/book.plan"
    "$reuse" --opening "$out/list.tsv" "$out/book.plan" "$out/final.tsv" | tee "$out/full.log"
    "$py" checks/reuse_audit.py --opening "$out/list.tsv" "$out/book.plan" "$out/final.tsv" |
        tee "$out/full.audit"
    grep -Fx 'Checked 687590 replies against 5716762 attacks' "$out/full.log"
    grep -Fx 'Verified 20 first moves, 588 avoided, 939683 remain' "$out/full.audit"
    tr -d '\r' < "$out/final.tsv" | LC_ALL=C sort | sha256sum |
        grep -F '638ab635d35f52c276c6baeb1717dbfd5e980aca1c5995dfb5fc04a6b7ba798a'
    .lake/build/bin/freshPairs --intercept "$out/final.tsv"
    "$py" checks/intercept.py "$out" "$base"

    # Measure dependence on the earlier shared targets and on the new
    # providers. The probe is diagnostic and never changes the book.
    cut -f2- "$2/impact.tsv" > "$out/old.tsv"
    cat "$out/old.tsv" "$out/extra.tsv" > "$out/probes.tsv"
    "$search" --probe "$out/final.tsv" "$pool" "$out/probes.tsv" > "$out/impact.tsv"
    test "$(wc -l < "$out/impact.tsv")" = 958
    test "$(awk '$1 == 0 {print $1}' "$out/impact.tsv" | wc -l)" = 4
    sed -n 's/^13\t//p' "$out/impact.tsv" | tr -d '\r' | cmp - <(tr -d '\r' < checks/compel.tsv)
fi
