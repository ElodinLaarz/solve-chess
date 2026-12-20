#!/usr/bin/env bash
# Replay the four witnesses. Optionally rediscover them over the whole fixed book.
set -euo pipefail
py=$1
dir=.lake/loops
roots=checks/loop_roots.tsv
mkdir -p "$dir"

lake build SolveChess.Reflect.ReplayParts SolveChess.Reflect.OpeningIO SolveChess.Reflect.Responses --wfail
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS checks/loop_search.cpp -o "$dir/search"
"$dir/search" black 10 40000 "$roots" > "$dir/candidates.txt"
"$py" checks/loop_batch.py "$dir/candidates.txt" "$dir"
diff -u --strip-trailing-cr checks/LoopData.lean "$dir/LoopData.lean"

# The independent search should reproduce one of the proofs and fail closed on a tiny budget.
read -ra moves <<< "$(tail -n 1 "$roots" | cut -f2 | tr -d '\r')"
find_loop=("$py" checks/loop_export.py --namespace SolveChess.Loop.Case3 --turns 7 --quiet 0)
"${find_loop[@]}" "${moves[@]}" > "$dir/again.lean"
cmp "$dir/again.lean" "$dir/Loop3.lean"
if "${find_loop[@]}" --nodes 1 "${moves[@]}" > "$dir/empty.lean"; then exit 1; fi
test ! -s "$dir/empty.lean"

lean=(lake env lean -j1 -M2570 -DwarningAsError=true)
for n in 0 1 2 3; do
    "${lean[@]}" -R "$dir" -o "$dir/Loop$n.olean" "$dir/Loop$n.lean"
done
export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
for name in LoopData Loop; do
    "${lean[@]}" -R checks -o "$dir/$name.olean" "checks/$name.lean"
done
run=("${lean[@]}" --run checks/LoopFilter.lean)
"${run[@]}" "$roots" "$dir/demo.tsv"
test ! -s "$dir/demo.tsv"
sed '1s/^[0-9]*/99/' "$roots" > "$dir/damaged.tsv"
if "${run[@]}" "$dir/damaged.tsv" "$dir/rejected.tsv" > "$dir/bad.log" 2>&1; then exit 1; fi
grep -F 'Missing request or wrong clock' "$dir/bad.log"

if [[ $# == 2 ]]; then
    "$dir/search" black 10 40000 "$2" > "$dir/all.txt" 2> "$dir/search.log"
    grep -Fx '110470 requests, 4 candidates, 423 capped' "$dir/search.log"
    # A different input order can permute the four groups of paths.
    diff -u <(LC_ALL=C sort "$dir/candidates.txt") <(LC_ALL=C sort "$dir/all.txt")
    "${run[@]}" "$2" "$dir/remaining.tsv" | tee "$dir/filter.log"
    grep -Fx 'Discharged 4 of 156810 requests, 156806 remain' "$dir/filter.log"
    tr -d '\r' < "$roots" > "$dir/removed.tsv"
    tr -d '\r' < "$2" | grep -Fxv -f "$dir/removed.tsv" | diff -u --strip-trailing-cr - "$dir/remaining.tsv"
    tr -d '\r' < "$dir/remaining.tsv" | LC_ALL=C sort | sha256sum |
        grep -F 'b3daab492d43e2d9f0efcdae7295451f771118118173453276e2d23ed2182ff5'
fi
