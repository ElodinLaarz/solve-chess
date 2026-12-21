#!/usr/bin/env bash
# After delay.sh, reconsider all older candidates including those that
# the first minimum omitted. Keep their paths in the search pool.
set -euo pipefail
py=$1
prior=$2
pool=$3
d=.lake/delay
out=$d/minimum
mkdir -p "$out"
search=.lake/minimum/search

cat "$prior" "$d/added.tsv" | tr -d '\r' | grep -Fvx -f "$d/omit.tsv" > "$out/expanded.tsv"
cat "$pool" > "$out/all.pool"
cut -f2 "$d/omit.tsv" >> "$out/all.pool"
"$search" --minimum "$out/expanded.tsv" "$out/all.pool" > "$out/certificate.txt"
"$py" checks/minimum.py "$out" "$out/expanded.tsv" delay
tr -d '\r' < "$d/remaining.tsv" | LC_ALL=C sort | sha256sum -c "$out/omit0.sha"

# Verify that the other minimum uses precisely the same moves.
"$search" --opening "$out/expanded.tsv" "$out/all.pool" "$out/omit1.tsv" > "$out/alternate.plan"
grep -v '^keep ' "$d/book.plan" | tr -d '\r' > "$out/original.moves"
grep -v '^keep ' "$out/alternate.plan" | tr -d '\r' | cmp - "$out/original.moves"
if "$search" --opening "$out/expanded.tsv" "$out/all.pool" "$out/both.tsv" > /dev/null 2> "$out/error.log"; then exit 1; fi
grep -Fq 'Uncovered attack' "$out/error.log"
echo 'The two minima differ only at the castling request'
