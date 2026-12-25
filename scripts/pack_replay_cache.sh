#!/usr/bin/env bash
set -euo pipefail
# Pack ONLY the exact 1,486 Lean 4.34.0-rc2 .olean modules (61 math/assembly + 61 certs = 1,425 cert modules)
# into release_staging/c4w7-olean-replay-cache.tar.zst (zero stray test files, zero stamps).
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/lean/out"
STAGE="$ROOT/release_staging"
mkdir -p "$STAGE"

python3 - "$ROOT" "$STAGE/olean_list.txt" <<'PYEOF'
import csv, pathlib, sys
root = pathlib.Path(sys.argv[1])
out = root / "lean" / "out"
lst = pathlib.Path(sys.argv[2])
math_ol = sorted(p.relative_to(out).as_posix() for p in (out / "C4W7").rglob("*.olean") if "Certs" not in p.parts)
rows = list(csv.DictReader((root / "scripts" / "certs.tsv").open(encoding="utf-8"), delimiter="\t"))
cert_ol = sorted(
    p.relative_to(out).as_posix()
    for r in rows
    for p in (out / "C4W7" / "Certs" / r["module"]).glob("*.olean")
)
all_ol = math_ol + cert_ol
assert len(math_ol) == 61, f"expected 61 math olean, got {len(math_ol)}"
assert len(cert_ol) == 1425, f"expected 1425 cert olean, got {len(cert_ol)}"
assert len(all_ol) == 1486, f"expected 1486 total olean, got {len(all_ol)}"
lst.write_text("\n".join(all_ol) + "\n", encoding="utf-8")
print(f"Manifest generated: {len(all_ol)} exact .olean modules (61 math + 1425 cert)")
PYEOF

echo "=== Compressing 1,486 .olean modules with zstd (-T0 -9) ==="
t0=$(date +%s)
tar -C "$OUT" -T "$STAGE/olean_list.txt" -cf - | zstd -T0 -9 -f -o "$STAGE/c4w7-olean-replay-cache.tar.zst"
t1=$(date +%s)
sha256sum "$STAGE/c4w7-olean-replay-cache.tar.zst" > "$STAGE/c4w7-olean-replay-cache.tar.zst.sha256"
ls -lh "$STAGE/c4w7-olean-replay-cache.tar.zst"
cat "$STAGE/c4w7-olean-replay-cache.tar.zst.sha256"
echo "=== Packed in $((t1 - t0))s ==="
