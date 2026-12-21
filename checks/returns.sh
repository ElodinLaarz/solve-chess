#!/usr/bin/env bash
# Run after check_run.sh. The smaller regression tests run in normal CI.
set -euo pipefail
py=$1
exe=.lake/build/bin/responses
.lake/circuit --hold checks/return_seeds.txt > .lake/holds.txt
for stem in queen queen-material; do
    .lake/returns ".lake/$stem" > ".lake/$stem-links.tsv"
done
"$exe" .lake/escape.txt --returns checks/check_runs.tsv .lake/threats.txt .lake/holds.txt \
    .lake/queen .lake/queen-material > .lake/returns.log
grep -Fx '10 unconditional defenses from 698 all-clock rows' .lake/returns.log
grep -Fx '.lake/queen returns 4229 requests, 10 independent, 1 overlap, 290170 left' .lake/returns.log
grep -Fx '.lake/queen-material returns 4176 requests, 10 independent, 1 overlap, 293938 left' .lake/returns.log
"$py" checks/returns.py .lake | tee .lake/returns-audit.log
grep -Fx 'queen 176 exits with one remaining attack' .lake/returns-audit.log
grep -Fx 'queen-material 208 exits with one remaining attack' .lake/returns-audit.log
grep -Fx '284250 shared, 299858 distinct remaining requests' .lake/returns-audit.log

# Search the ten entries separately for wins, without accepting loops.
awk -F '\t' 'NR == FNR { seeds[$0] = 1; next } $2 in seeds' \
    checks/return_seeds.txt .lake/stops.tsv > .lake/deep-requests.tsv
test "$(wc -l < .lake/deep-requests.tsv)" = 10
.lake/quiet 7 .lake/deep-requests.tsv --escapes > .lake/deep.txt
"$py" checks/check_run.py --deep .lake/deep-proof | tee .lake/deep.log
grep -Fx '8 additional forced mates' .lake/deep.log
set -- .lake/deep-proof/Deep*.lean
test "$#" = 4
printf '%s\n' "$@" | xargs -n 1 -P 2 lake env lean -j1 -M2300 -DwarningAsError=true
