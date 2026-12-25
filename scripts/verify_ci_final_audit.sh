#!/usr/bin/env bash
set -euo pipefail
# Cold-compile BaseHeights, Stage123Certs, and Main against the verified replay cache,
# replay all three with leanchecker -v, check #print axioms, and run Inspect.lean.
JOBS="${1:-$(nproc)}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/lean/out"
export LEAN_PATH="$OUT:$(lean --print-libdir)"

cd "$ROOT/lean"
rm -f "$OUT/C4W7/BaseHeights.olean" "$OUT/C4W7/Stage123Certs.olean" "$OUT/C4W7/Main.olean"

echo "=== Cold-compiling C4W7.BaseHeights, C4W7.Stage123Certs, C4W7.Main ==="
lean -j "$JOBS" -o "$OUT/C4W7/BaseHeights.olean"   C4W7/BaseHeights.lean
lean -j "$JOBS" -o "$OUT/C4W7/Stage123Certs.olean" C4W7/Stage123Certs.lean
MAIN_OUT=$(lean -j "$JOBS" -o "$OUT/C4W7/Main.olean" C4W7/Main.lean 2>&1)
echo "$MAIN_OUT"

echo "=== Running leanchecker -v on BaseHeights, Stage123Certs, Main ==="
leanchecker -v C4W7.BaseHeights
leanchecker -v C4W7.Stage123Certs
leanchecker -v C4W7.Main

echo "=== Verifying #print axioms C4W7.Main.connect4_seven_even_win ==="
AX=$(lean --stdin <<'EOF'
import C4W7.Main
#print axioms C4W7.Main.connect4_seven_even_win
EOF
)
echo "$AX"
echo "$AX" | grep -Fq "'C4W7.Main.connect4_seven_even_win' depends on axioms: [propext, Classical.choice, Quot.sound]"

echo "=== Running raw kernel dependency graph audit (scripts/Inspect.lean) ==="
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
lean --run "$ROOT/scripts/Inspect.lean" C4W7.Main "$T/c4w7_main" C4W7.Main.connect4_seven_even_win
echo "=== FINAL_MAIN_AUDIT_100PCT_PASS ==="
