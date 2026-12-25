#!/usr/bin/env bash
set -euo pipefail
# Portable single-command Lean 4.34 compiler + leanchecker -v verifier.
# Usage: bash scripts/build_lean.sh C4W7.Module1 [C4W7.Module2 ...]
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
W="$ROOT/lean"
OUT="$W/out"
mkdir -p "$OUT/C4W7"

if ! command -v lean >/dev/null 2>&1 && [ -d /opt/lean434/lean-4.34.0-rc2-linux/bin ]; then
  export PATH="/opt/lean434/lean-4.34.0-rc2-linux/bin:$PATH"
fi

LIBDIR="$(lean --print-libdir)"
JOBS="${LEAN_NUM_THREADS:-$(nproc)}"
export LEAN_PATH="$OUT:$LIBDIR"

cd "$W"
MODS=("$@")
if [ ${#MODS[@]} -eq 0 ]; then
  MODS=(C4W7.Game C4W7.ShiftRule C4W7.PackTree)
fi

for mod in "${MODS[@]}"; do
  rel="${mod//./\/}.lean"
  out="${OUT}/${mod//./\/}.olean"
  mkdir -p "$(dirname "$out")"
  echo "=== Compiling ${mod} (-j ${JOBS}) ==="
  lean -j "${JOBS}" -o "$out" "$rel"
done

for mod in "${MODS[@]}"; do
  echo "=== leanchecker -v ${mod} ==="
  leanchecker -v "$mod"
done
echo "=== ALL_BUILD_AND_REPLAY_OK ==="
