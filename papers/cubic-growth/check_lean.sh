#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
: "${ML_ROOT:?Set ML_ROOT to the root of a built mathlib v4.19.0 checkout}"
LEAN=${LEAN:-lean}
export LEAN_PATH="$ML_ROOT/.lake/build/lib/lean"
for path in "$ML_ROOT"/.lake/packages/*/.lake/build/lib/lean; do
  export LEAN_PATH="$LEAN_PATH:$path"
done
"$LEAN" --version
"$LEAN" -DwarningAsError=true Transfer.lean
