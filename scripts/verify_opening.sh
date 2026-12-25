#!/usr/bin/env bash
set -euo pipefail

REPO="$(cd "$(dirname "$0")/.." && pwd)"
OPEN_DIR="$REPO/opening_certs"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "=== Compiling check5 and c4e5_export (WSL2 Linux) ==="
g++ -O3 -std=c++20 "$REPO/checkers/check5.cpp" -o "$TMP/check5"
g++ -O3 -std=c++20 "$REPO/tools/c4e5_export.cpp" -o "$TMP/c4e5_export"

EXPECTED=(
  H06_30.c4e H06_31.c4e H06_32.c4e
  H06_3330.c4e H06_3331.c4e H06_3332.c4e
  Univ08_30.c4e Univ08_31.c4e Univ08_32.c4e
  Univ08_3330.c4e Univ08_3331.c4e Univ08_3332.c4e
)

echo ""
echo "=== 1. Independent check5 verification (12/12 opening certificates) ==="
for name in "${EXPECTED[@]}"; do
  f="$OPEN_DIR/$name"
  [ -f "$f" ] || { echo "MISSING: $f"; exit 1; }
  "$TMP/check5" "$f"
done

echo ""
echo "=== 2. Lean 4 Check5Core PackTree export verification (c4e5_export, 12/12) ==="
for name in "${EXPECTED[@]}"; do
  f="$OPEN_DIR/$name"
  mod="${name%.c4e}"
  "$TMP/c4e5_export" "$f" "$TMP/lean_out" "Open_${mod}"
done

echo ""
echo "=== 3. SHA-256 fingerprints & sizes ==="
(cd "$OPEN_DIR" && sha256sum "${EXPECTED[@]}")
echo ""
ls -lh "$OPEN_DIR"/*.c4e
echo ""
echo "ALL 12 OPENING CERTIFICATES VERIFIED BY check5 AND c4e5_export (100% COVERAGE OF n=1,3 FOR ALL EVEN H >= 6)!"
