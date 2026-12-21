#!/usr/bin/env bash
# Compile the selected modules, assemble the collection and test both players.
set -euo pipefail
src=$1
shift
printf '%s\n' "$@" | xargs -P "${KERNEL_JOBS:-1}" -n 1 bash -c '
    lake env lean -j1 -M2450 -DwarningAsError=true -R "$(dirname "$1")" -o "${1%.lean}.olean" "$1"
' _
export LEAN_PATH="$src${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -j1 -M2450 -DwarningAsError=true -R "$src" -o "$src/Collection.olean" "$src/Collection.lean"
lake env lean -j1 -M2450 -DwarningAsError=true "${PLAYER_TEST:-checks/Threats.lean}"
