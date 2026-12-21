#!/usr/bin/env bash
# Called by converge.sh with the folder containing the checked Combined.olean.
set -euo pipefail
py=$1
compiled=$2
dir=.lake/choices
sample="$dir/sample"

verify() {
    local src=$1
    shift
    "$py" checks/choices.py "$src" "$@"
    .lake/build/bin/reuse "$src/ext.tsv" "$src/plan.txt" "$src/remaining.tsv" | tee "$src/check.log"
    "$py" checks/reuse_audit.py "$src/ext.tsv" "$src/plan.txt" "$src/remaining.tsv" | tee "$src/audit.log"
    grep -Fx 'Paired 128 removed and 83 retained requests' "$src/check.log"
    grep -Fx 'Checked 132 replies against 251 attacks' "$src/check.log"
}

verify "$sample"
grep -Fx 'Verified 128 removed, 83 remain' "$sample/audit.log"
tr -d '\r' < "$sample/remaining.tsv" | cmp - <(tr -d '\r' < "$sample/extra.tsv")
# One group still has two of its three destinations. Neither can cover the missing one.
sed '/^keep 128$/d' "$sample/plan.txt" > "$dir/missing.txt"
if .lake/build/bin/reuse "$sample/ext.tsv" "$dir/missing.txt" "$dir/bad.tsv" > "$dir/error.log" 2>&1; then
    exit 1
fi
grep -Fq 'Missing independent answer' "$dir/error.log"
if "$py" checks/reuse_audit.py "$sample/ext.tsv" "$dir/missing.txt" "$sample/remaining.tsv" > "$dir/error.log" 2>&1; then
    exit 1
fi
grep -Fq 'Missing transfer' "$dir/error.log"
echo 'Both checks rejected the missing target'

if [[ $# == 3 ]]; then
    verify "$dir/full" "$3"
    grep -Fx 'Verified 128 removed, 958862 remain' "$dir/full/audit.log"
    for name in Choices{0..3} Multiple; do
        cmp "$sample/$name.lean" "$dir/full/$name.lean"
    done
    tr -d '\r' < "$dir/full/remaining.tsv" | LC_ALL=C sort | sha256sum |
        grep -F '9ab2fa104cb5e97455e84693a16f05782983332e6a8c74254dfc24c2e5462ab3'
fi

# Keep all compiled imports in one folder on both Windows and Linux.
export LEAN_PATH="$compiled${LEAN_PATH:+:$LEAN_PATH}"
export sample compiled
printf '%s\n' Choices{0..3} | xargs -P "${KERNEL_JOBS:-1}" -n 1 bash -c '
    lake env lean -j1 -M2450 -DwarningAsError=true -R "$sample" -o "$compiled/$1.olean" "$sample/$1.lean"
' _
lake env lean -j1 -M2450 -DwarningAsError=true -R "$sample" -o "$compiled/Multiple.olean" "$sample/Multiple.lean"
lake env lean -j1 -M2450 -DwarningAsError=true checks/Choices.lean
