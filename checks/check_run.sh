#!/usr/bin/env bash
# Run after the two sets of response requests have been generated.
set -euo pipefail
py=$1
exe=.lake/build/bin/responses
.lake/check_run checks/check_runs.tsv .lake/queen-responses.tsv .lake/queen-material-responses.tsv > .lake/stops.tsv
.lake/quiet 5 .lake/stops.tsv --escapes > .lake/threats.txt
"$py" checks/check_run.py checks/check_runs.tsv .lake/check-proof
"$exe" .lake/escape.txt --classify checks/check_runs.tsv .lake/stops.tsv .lake/queen .lake/queen-material > .lake/classification.log
grep -Fx '103 checking plans, 43 already covered' .lake/classification.log
grep -Fx '304104 escape trees checked, longest deadline 17' .lake/classification.log
"$exe" .lake/escape.txt --threats checks/check_runs.tsv .lake/threats.txt .lake/queen .lake/queen-material > .lake/threats.log
grep -Fx '24 additional mating replies' .lake/threats.log
test "$(wc -l < .lake/queen-after-threats.tsv)" = 294408
test "$(wc -l < .lake/queen-material-after-threats.tsv)" = 298123
"$py" checks/check_escapes.py checks/check_runs.tsv .lake
"$py" checks/lines.py "$exe" --library --responses .lake/threats.txt > .lake/quiet-games.tsv
test "$(wc -l < .lake/quiet-games.tsv)" = 782
set -- .lake/check-proof/*.lean
test "$#" = 26
printf '%s\n' "$@" | xargs -n 1 -P 2 lake env lean -j1 -M2300 -DwarningAsError=true
