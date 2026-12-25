#!/usr/bin/env bash
# Portable wrapper: independently verifies all 61 certificates (12 opening + 49 main)
# with C++20 check5/7/8/12/13 and checks coverage for even H = 6..1000.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
python3 "$ROOT/scripts/verify_certs.py" "$@"
python3 "$ROOT/checkers/verify_coverage_all57.py" "$ROOT/certs"
