#!/usr/bin/env bash
set -euo pipefail
# Replay shard K of N across all certificate .olean modules under lean/out/C4W7/Certs/.
SHARD="${1:?Usage: verify_ci_replay_shard.sh <shard_idx> <num_shards> [jobs]}"
TOTAL="${2:?}"
JOBS="${3:-$(nproc)}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/lean/out"
export LEAN_PATH="$OUT:$(lean --print-libdir)"

cd "$ROOT/lean"
mapfile -t ALL_MODS < <(
  find out/C4W7/Certs -name '*.olean' -type f | sort | while read -r f; do
    m="${f#out/}"
    m="${m%.olean}"
    echo "${m//\//.}"
  done
)

MY_MODS=()
for i in "${!ALL_MODS[@]}"; do
  if (( i % TOTAL == SHARD )); then
    MY_MODS+=("${ALL_MODS[$i]}")
  fi
done

echo "=== Shard ${SHARD}/${TOTAL}: replaying ${#MY_MODS[@]} of ${#ALL_MODS[@]} certificate modules (JOBS=${JOBS}) ==="
t0=$(date +%s)
printf '%s\n' "${MY_MODS[@]}" | xargs -P "$JOBS" -I {} bash -c '
  set -euo pipefail
  leanchecker -v "{}" >/dev/null
'
t1=$(date +%s)
echo "=== Shard ${SHARD}/${TOTAL} PASS (${#MY_MODS[@]} modules replayed in $((t1 - t0))s) ==="
