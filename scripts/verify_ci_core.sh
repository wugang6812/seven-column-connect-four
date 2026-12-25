#!/usr/bin/env bash
set -euo pipefail
# Cold-compile all 58 pure mathematical & soundness Lean 4.34 modules (zero certificate
# downloads required) in parallel DAG order and verify every single one with leanchecker -v.
JOBS="${1:-$(nproc)}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
export LEAN_LIBDIR="$(lean --print-libdir)"

python3 - "$ROOT" "$JOBS" <<'PYEOF'
import concurrent.futures, os, pathlib, re, subprocess, sys, time

root = pathlib.Path(sys.argv[1]) / "lean"
jobs = int(sys.argv[2])
out = root / "out"
out.mkdir(parents=True, exist_ok=True)

env = os.environ.copy()
libdir = env["LEAN_LIBDIR"]
env["LEAN_PATH"] = f"{out}:{libdir}"

MODULES = [
    "C4W7.Game", "C4W7.ShiftRule", "C4W7.PackTree",
    "C4W7.Check5Core", "C4W7.Check5Sound", "C4W7.Check5Bridge",
    "C4W7.Check78Core", "C4W7.Check1213Core",
    "C4W7.Block.Matches78", "C4W7.Block.Col", "C4W7.Block.MixCol", "C4W7.Block.BlockFolding",
    "C4W7.Block.Lines", "C4W7.Block.Safe", "C4W7.Block.Trans", "C4W7.Block.Trans2",
    "C4W7.Block.Trans3", "C4W7.Block.Step", "C4W7.Block.Node", "C4W7.Block.Leaf",
    "C4W7.Block.PlanA", "C4W7.Block.PlanB", "C4W7.Block.PlanC", "C4W7.Block.PlanD",
    "C4W7.Block.Plan", "C4W7.Block.Bits", "C4W7.Block.Dec",
    "C4W7.Block.Br78a", "C4W7.Block.Br78b", "C4W7.Block.Br78c", "C4W7.Block.Br78d",
    "C4W7.Block.Br78e", "C4W7.Block.Br78f", "C4W7.Block.Br78g", "C4W7.Block.Br78h",
    "C4W7.Block.Br78i", "C4W7.Block.Tower", "C4W7.Block.Pair", "C4W7.Block.PairS",
    "C4W7.Block.Br12a", "C4W7.Block.Br12b", "C4W7.Block.Br12c", "C4W7.Block.Br12d",
    "C4W7.Block.Br12e", "C4W7.Block.Br12f", "C4W7.Block.Br12g", "C4W7.Block.Br12h",
    "C4W7.Block.Br12i", "C4W7.Block.Br13a", "C4W7.Block.Br13b", "C4W7.Block.Pair13",
    "C4W7.Block.Br13c", "C4W7.Block.Br13d", "C4W7.Block.Br13e", "C4W7.Block.Br13f",
    "C4W7.Check78Sound", "C4W7.Check1213Sound", "C4W7.Stage123Top",
]

mod_set = set(MODULES)
deps = {}
for m in MODULES:
    rel = pathlib.Path(*m.split(".")).with_suffix(".lean")
    txt = (root / rel).read_text(encoding="utf-8")
    ds = set()
    for line in txt.splitlines():
        mm = re.match(r"^\s*import\s+([A-Za-z0-9_.]+)", line)
        if mm and mm.group(1) in mod_set:
            ds.add(mm.group(1))
    deps[m] = ds

def compile_one(m):
    rel = pathlib.Path(*m.split(".")).with_suffix(".lean")
    dest = out / pathlib.Path(*m.split(".")).with_suffix(".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    p = subprocess.run(["lean", "-j", "1", "-o", str(dest), str(rel)],
                       cwd=str(root), env=env, capture_output=True, text=True)
    return (m, p.returncode, time.time() - t0, p.stdout, p.stderr)

print(f"=== Cold-compiling {len(MODULES)} core math/soundness modules (JOBS={jobs}) ===", flush=True)
t_all = time.time()
done, in_flight = set(), {}
with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
    while len(done) < len(MODULES):
        for m in MODULES:
            if m not in done and m not in in_flight and deps[m] <= done:
                in_flight[m] = ex.submit(compile_one, m)
        assert in_flight, "Dependency cycle in core modules!"
        finished, _ = concurrent.futures.wait(list(in_flight.values()), return_when=concurrent.futures.FIRST_COMPLETED)
        for fut in finished:
            m, rc, dt, out_s, err_s = fut.result()
            del in_flight[m]
            if rc != 0:
                print(f"FAIL {m} ({dt:.1f}s):\n{out_s}\n{err_s}", file=sys.stderr, flush=True)
                sys.exit(1)
            msg = (out_s + err_s).strip()
            if msg:
                print(f"WARN {m} ({dt:.1f}s): {msg}", file=sys.stderr, flush=True)
                sys.exit(1)
            print(f"OK   {m} ({dt:.1f}s)", flush=True)
            done.add(m)

print(f"=== Compiled all {len(MODULES)} core modules with 0 warnings in {time.time() - t_all:.1f}s ===", flush=True)

def replay_one(m):
    t0 = time.time()
    p = subprocess.run(["leanchecker", "-v", m], cwd=str(root), env=env, capture_output=True, text=True)
    return (m, p.returncode, time.time() - t0, p.stdout, p.stderr)

t_r0 = time.time()
with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
    for m, rc, dt, out_s, err_s in ex.map(replay_one, MODULES):
        if rc != 0:
            print(f"REPLAY FAIL {m} ({dt:.1f}s):\n{out_s}\n{err_s}", file=sys.stderr, flush=True)
            sys.exit(1)
print(f"=== ALL {len(MODULES)} CORE MODULES PASSED leanchecker -v in {time.time() - t_r0:.1f}s ===", flush=True)
PYEOF
