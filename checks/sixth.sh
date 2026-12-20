#!/usr/bin/env bash
# With no extra argument, replay two opening pairs and reject damaged copies.
# Pass the mixed request list for a full sixth-attack run.
set -euo pipefail
py=$1
dir=.lake/sixth
mkdir -p "$dir"
lake build sixth SolveChess.Reflect.QuietSixth --wfail
lake env lean -DwarningAsError=true checks/Sixth.lean
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS -pthread checks/sixth.cpp -o "$dir/find"
check=.lake/build/bin/sixth
starts=checks/sixth_roots.tsv
"$dir/find" "$starts" 1 > "$dir/sample.txt"
"$check" "$starts" "$dir/sample.txt" "$dir/two.tsv" | tee "$dir/demo.log"
grep -Fx 'Checked 5 wins in both histories at 68 ranked keys' "$dir/demo.log"
grep -Fx 'Checked 0 returns, 2 Black turns remain' "$dir/demo.log"
"$py" checks/sixth_audit.py "$starts" "$dir/sample.txt" "$dir/sample.lean" "$dir/two.tsv"
diff -u --strip-trailing-cr SolveChess/Reflect/SixthData.lean "$dir/sample.lean"

# Remove one escape from a quiet mating threat. Other lines still give mate.
sed '/^win 0 e4d5 3 b7b5 d1e1 /d' "$dir/sample.txt" > "$dir/missing.txt"
if "$check" "$starts" "$dir/missing.txt" "$dir/rejected.tsv" > "$dir/missing.log" 2>&1; then exit 1; fi
grep -F 'Invalid rank table' "$dir/missing.log"
echo 'back 0 e4d5 b7b5' > "$dir/false.txt"
if "$check" "$starts" "$dir/false.txt" "$dir/rejected.tsv" > "$dir/false.log" 2>&1; then exit 1; fi
grep -F 'Unknown return target' "$dir/false.log"
sed '1s/^[0-9]*/0/' "$starts" > "$dir/late.tsv"
if "$check" "$dir/late.tsv" "$dir/sample.txt" "$dir/rejected.tsv" > "$dir/late.log" 2>&1; then exit 1; fi
grep -F 'Unpaired request' "$dir/late.log"

if [[ $# == 2 ]]; then
    "$dir/find" "$2" "${JOBS:-2}" > "$dir/proof.txt"
    "$check" "$2" "$dir/proof.txt" "$dir/remaining.tsv" | tee "$dir/full.log"
    grep -Fx 'Paired 156806 opening requests' "$dir/full.log"
    grep -Fx 'Checked 4961 wins in both histories at 15655 ranked keys' "$dir/full.log"
    grep -Fx 'Expanded 46340 White turns to 1301268 attacks' "$dir/full.log"
    grep -Fx 'Checked 3029 returns, 977237 Black turns remain' "$dir/full.log"
    "$py" checks/sixth_audit.py "$2" "$dir/proof.txt" "$dir/full.lean" "$dir/remaining.tsv"
    cmp "$dir/sample.lean" "$dir/full.lean"
    tr -d '\r' < "$dir/remaining.tsv" | LC_ALL=C sort | sha256sum |
        grep -F 'e353b94c3a533c65b76ae9450e2c7c24bb39c416b1f33019218f03422ca6f1dd'
fi
