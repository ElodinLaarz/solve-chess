#!/usr/bin/env bash
# Replay sparse mating hints without an engine. The full mode additionally
# checks membership against the complete output from checks/bridges.sh.
set -euo pipefail
py=$1
dir=.lake/guided
guides=checks/guided.txt
src="$dir/sample"
mkdir -p "$src"
lake build reuse SolveChess.Reflect.Guided --wfail
g++ -std=c++20 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS checks/guided.cpp -o "$dir/search"
check=.lake/build/bin/reuse
awk -F '\t' '$1 == "start" {print $3 "\t" $4} $1 == "also" {print $2 "\t" $3}' "$guides" > "$dir/roots.tsv"

verify() {
    local input=$1 out=$2
    mkdir -p "$out"
    "$dir/search" "$input" "$guides" > "$out/paths.txt"
    "$check" "$input" "$out/paths.txt" "$out/remaining.tsv" | tee "$out/check.log"
    grep -Fx 'Checked 47 independent defenses across 26135 keys' "$out/check.log"
    "$py" checks/reuse_audit.py "$input" "$out/paths.txt" "$out/remaining.tsv" | tee "$out/audit.log"
    "$py" checks/guided.py "$input" "$guides" "$out/paths.txt" "$out" | tee "$out/size.log"
    grep -Fx 'Exported 47 pairs from 9368 paths' "$out/size.log"
    grep -Fx 'Mate deadlines in plies [(7, 1), (11, 6), (13, 11), (15, 6), (17, 8), (19, 5), (21, 4), (23, 2), (25, 4)]' "$out/size.log"
}

verify "$dir/roots.tsv" "$src"
test ! -s "$src/remaining.tsv"

# A reused prefix must still handle the new opponent's actual moves.
# Delete a whole escape, then change a required checking continuation.
sed '/^line d7d5 f1b5 c7c6 b5c6 /d' "$src/paths.txt" > "$dir/missing.txt"
if "$py" checks/guided.py "$dir/roots.tsv" "$guides" "$dir/missing.txt" "$dir/bad" > "$dir/error.log" 2>&1; then
    exit 1
fi
grep -F 'Invalid escape list or premature draw' "$dir/error.log"
sed '2s/play [a-h][1-8][a-h][1-8]/play a1a1/' "$guides" > "$dir/illegal.txt"
if "$dir/search" "$dir/roots.tsv" "$dir/illegal.txt" > "$dir/invalid.txt" 2> "$dir/error.log"; then
    exit 1
fi
grep -F 'Illegal or missing reply' "$dir/error.log"
sed '1s/^start[[:space:]][0-9]*/start\t1/' "$guides" > "$dir/short.txt"
if "$dir/search" "$dir/roots.tsv" "$dir/short.txt" > "$dir/invalid.txt" 2> "$dir/error.log"; then
    exit 1
fi
grep -E 'Missing mating line|Exceeded mating deadline' "$dir/error.log"

if [[ $# == 2 ]]; then
    verify "$2" "$dir/full"
    grep -Fx 'Verified 47 removed, 959636 remain' "$dir/full/audit.log"
    # PromotionPair proves a constraint on this still-unanswered request.
    tr -d '\r' < "$dir/full/remaining.tsv" |
        grep -Fx $'0\tb1c3 e7e5 h2h4 f8b4 h4h5 d8g5 h5h6 g5d8 h6g7'
    for file in Win{0..46} All; do
        cmp "$src/$file.lean" "$dir/full/$file.lean"
    done
    tr -d '\r' < "$dir/full/remaining.tsv" | LC_ALL=C sort | sha256sum |
        grep -F 'f47df40551bf517d5fa4ea6f149650b74151bc1133624285b39ca7b9cdaa055b'
fi

if [[ -n ${KERNEL_JOBS:-} ]]; then
    sources=("$src"/Win{0..46}.lean)
    cp "$src/All.lean" "$src/Collection.lean"
else
    sources=("$src"/Win{0,45}.lean)
    cp "$src/Sample.lean" "$src/Collection.lean"
fi
PLAYER_TEST=checks/Guided.lean bash checks/players.sh "$src" "${sources[@]}"
