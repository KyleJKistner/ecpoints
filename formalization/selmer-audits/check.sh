#!/usr/bin/env bash
# Build the audit against the sibling point model, preserving all shipped sources.
# --built uses the caller's prepared Lean 4.19.0 environment and LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
case "${1:-}" in
  "")
    cd "$here/../selmer/lean"
    lake build Selmer
    exec lake env bash "$here/check.sh" --built
    ;;
  --built) ;;
  *) echo "usage: bash check.sh [--built]" >&2; exit 2 ;;
esac
lean --version
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for unit in GramAudit SelmerAudit FiniteCupAudit PrimePowerSwitch SwitchDifference MarkedSwitch NormalizedSwitch PrimitiveTower PrimitiveFrame PrimitiveCoefficient PrimitiveInput PowerNorm LocalPower PrimitiveQuotient; do
  echo "Checking $unit"
  lean -DwarningAsError=true --root="$here" -o "$out/$unit.olean" "$here/$unit.lean"
done
lean -DwarningAsError=true --root="$here" "$here/AxiomCheck.lean"
