#!/usr/bin/env bash
# The short run proves the sample and checks every proposed tree.
# Pass the intercepted book to measure the reduction, then optionally
# the earlier pool of paths from compel.sh to look for further returns.
set -euo pipefail
py=$1
dir=.lake/nets
src=$dir/sample
guides=checks/nets.txt
mkdir -p "$src"
lake build rankedReplay allowance reuse --wfail
flags=(-std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS)
g++ "${flags[@]}" checks/guided.cpp -o "$dir/search"
tr -d '\r' < "$guides" | sed -n 's/^start\t//p' > "$src/starts.tsv"
cut -f2- "$src/starts.tsv" > "$src/roots.tsv"

verify() {
    local input=$1 out=$2
    mkdir -p "$out"
    "$dir/search" "$input" "$guides" > "$out/paths.txt"
    .lake/build/bin/reuse "$input" "$out/paths.txt" "$out/remaining.tsv" | tee "$out/lean.log"
    grep -Fx 'Checked 16 independent defenses across 55771 keys' "$out/lean.log"
    "$py" checks/reuse_audit.py "$input" "$out/paths.txt" "$out/remaining.tsv" | tee "$out/audit.log"
    "$py" checks/guided.py "$input" "$guides" "$out/paths.txt" "$out" | tee "$out/export.log"
    grep -Fx 'Exported 16 pairs from 26038 paths' "$out/export.log"
    grep -Fx 'Mate deadlines in plies [(15, 1), (17, 1), (19, 1), (21, 4), (23, 1), (25, 5), (27, 1), (29, 1), (31, 1)]' "$out/export.log"
}

verify "$src/roots.tsv" "$src"
test ! -s "$src/remaining.tsv"
ranked=.lake/build/bin/rankedReplay
"$ranked" "$src/starts.tsv" "$src/paths.txt" | grep -Fx 'Played 16 pairs with 55755 ranked keys'

if [[ $# -ge 2 ]]; then
    verify "$2" "$dir/full"
    grep -Fx 'Verified 16 removed, 939667 remain' "$dir/full/audit.log"
    tr -d '\r' < "$dir/full/remaining.tsv" | LC_ALL=C sort | sha256sum |
        grep -F '9b64751ede1c51d7cf83844226570c06c8e59018daeb3031832e45c05d8ccb88'
    for file in Win{0..15} All; do
        cmp "$src/$file.lean" "$dir/full/$file.lean"
    done
    # Optional diagnostic. Add the entire verified trees to the earlier
    # pool, then try to reuse them from the remaining requests.
    if [[ $# == 3 ]]; then
        tr -d '\r' < "$3" > "$dir/combined.txt"
        awk 'NR == FNR {sub(/^[0-9]+\t/, ""); root[NR-1] = $0; next}
             $1 == "hold" {path = root[$2]; next}
             $1 == "line" {sub(/^line /, ""); print path, $0}' \
            "$src/roots.tsv" "$src/paths.txt" >> "$dir/combined.txt"
        for pool in "$3" "$dir/combined.txt"; do
            .lake/rejoin/search "$dir/full/remaining.tsv" "$pool" > "$dir/probe.plan"
            test ! -s "$dir/probe.plan"
        done
    fi
    exit 0
fi

# A legal sequence cannot substitute for the requested clock or a shorter deadline.
sed '1s/^8\t0/8\t1/' "$src/starts.tsv" > "$dir/late.tsv"
if "$ranked" "$dir/late.tsv" "$src/paths.txt" > "$dir/error.log" 2>&1; then exit 1; fi
grep -Fq 'Unpaired request' "$dir/error.log"
sed '1s/^8\t0/7\t0/' "$src/starts.tsv" > "$dir/short.tsv"
if "$ranked" "$dir/short.tsv" "$src/paths.txt" > "$dir/error.log" 2>&1; then exit 1; fi
grep -Fq 'Exceeded mating deadline' "$dir/error.log"

# Remove an entire escape from the mate tree. A single legal mating
# line, or even a defense against all the remaining escapes, cannot pass.
sed '/^line h4e1 d1c2 e1c1 c2b3 /d' "$src/paths.txt" > "$dir/missing.txt"
if "$ranked" "$src/starts.tsv" "$dir/missing.txt" > "$dir/error.log" 2>&1; then exit 1; fi
grep -Fq 'Unverified mating plan' "$dir/error.log"

cp "$src/Sample.lean" "$src/Collection.lean"
PLAYER_TEST=checks/Guided.lean bash checks/players.sh "$src" "$src"/Win{0,1}.lean

g++ "${flags[@]}" checks/allowance.cpp -o "$dir/evade"
evade=.lake/build/bin/allowance
# At a root there is no earlier position to return to. Cutting the
# tree off after zero turns is also invalid in the unbounded check.
head -n 1 "$src/roots.tsv" > "$dir/one.tsv"
for invalid in back 0; do
    echo "$invalid" > "$dir/invalid.txt"
    if "$evade" --loop "$dir/one.tsv" "$dir/invalid.txt" 1 0 > "$dir/error.log" 2>&1; then exit 1; fi
    grep -Fq 'Invalid return or incomplete defense' "$dir/error.log"
done
echo "Rejected the wrong clock, shorter deadline, missing escape, false return and premature cutoff"
"$py" checks/nets.py "$src" "$dir/evade" "$evade" | tee "$src/limits.log"
grep -Fx 'Lower bound 1, pairs 5, 2627 replies, 29 returns' "$src/limits.log"
grep -Fx 'Lower bound 2, pairs 1, 903 replies, 3 returns' "$src/limits.log"
grep -Fx 'Lower bound 3, pairs 9, 172284 replies, 958 returns' "$src/limits.log"
grep -Fx 'Lower bound 4, pairs 1, 356430 replies, 1356 returns' "$src/limits.log"

export LEAN_PATH="$src${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -j1 -M2450 -DwarningAsError=true -R "$src" -o "$src/Avoid.olean" "$src/Avoid.lean"
lake env lean -j1 -M2450 -DwarningAsError=true checks/Nets.lean
