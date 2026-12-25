#!/usr/bin/env python3
"""Rebuild the whole proof from the certificates.

    python3 scripts/reproduce.py                    everything, up to C4W7.Main
    python3 scripts/reproduce.py --jobs 8           number of Lean processes (each may need 2 to 4 GB)
    python3 scripts/reproduce.py --target C4W7.BaseHeights
    python3 scripts/reproduce.py --replay           also replay every module with leanchecker
    python3 scripts/reproduce.py --export-only      only write the Lean files of the certificates

Steps: compare the SHA-256 digests of the certificates, export them to Lean, compile
every module the target imports in dependency order, print the axioms of the main theorem.
A module is compiled again only if its source or one of its imports is newer, so an
interrupted run can simply be started again. Needs python3, a C++20 compiler, and `lean`
4.34.0-rc2 on the PATH. No other package.
"""
import argparse, csv, hashlib, os, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path

ROOT = Path(__file__).absolute().parent.parent
LEAN, BUILD = ROOT / "lean", ROOT / "build"
CERT_DIRS = [ROOT / "certs", ROOT / "opening_certs"]     # where the .c4e files are
OUT = BUILD / "olean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = {"C4W7.Main": ["C4W7.Main.connect4_seven_even_win"],
            "C4W7.Stage123Certs": ["C4W7.Stage123Certs.won_side_ge11", "C4W7.Stage123Certs.won_full_ge14"],
            "C4W7.BaseHeights": ["C4W7.BaseHeights.connect4_7x6_black_win", "C4W7.BaseHeights.connect4_7x8_black_win"]}


def die(msg):
    sys.exit(f"error: {msg}")


def cert(row):
    for d in CERT_DIRS:
        if (d / row["file"]).exists():
            return d / row["file"]
    die(f"certificate {row['file']} is missing, looked in " + ", ".join(str(d) for d in CERT_DIRS))


def run(cmd, **kw):
    return subprocess.run([str(c) for c in cmd], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, **kw)


def table():
    with open(ROOT / "scripts" / "certs.tsv", encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def source(mod):
    return LEAN.joinpath(*mod.split(".")).with_suffix(".lean")


def olean(mod):
    return OUT.joinpath(*mod.split(".")).with_suffix(".olean")


def imports(mod):
    deps = []
    for line in source(mod).read_text(encoding="utf-8").splitlines():
        m = re.match(r"\s*import\s+(C4W7[\w.]*)", line)
        if m:
            deps.append(m.group(1))
        elif re.match(r"\s*(namespace|theorem|def|open|set_option)\b", line):
            break
    return deps


def needed(target, rows):
    """Certificate rows whose modules the target imports, with the tables they refer to."""
    seen, todo, certs = set(), [target], set()
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        c = re.match(r"C4W7\.Certs\.(\w+)", m)
        if c:
            certs.add(c.group(1))
        elif source(m).exists():
            todo += imports(m)
        else:
            die(f"{source(m)} is missing")
    if any(r["group"] in ("stage2", "stage3") for r in rows if r["module"] in certs):
        certs |= {r["module"] for r in rows if r["group"] in ("stage1", "stage2")}
    return [r for r in rows if r["module"] in certs]


def check_digests(rows):
    for r in rows:
        if hashlib.sha256(cert(r).read_bytes()).hexdigest() != r["sha256"]:
            die(f"SHA-256 of {r['file']} differs from scripts/certs.tsv")
    print(f"digests: {len(rows)} certificates match", flush=True)


def export(rows):
    cxx = os.environ.get("CXX") or shutil.which("g++") or shutil.which("clang++") or die("no C++ compiler")
    tools = {"check5": "c4e5_multi_export", "stage1": "c4e78_export", "stage2": "c4e1213_export", "stage3": "c4e1213_export"}
    (BUILD / "bin").mkdir(parents=True, exist_ok=True)
    (BUILD / "index").mkdir(exist_ok=True)
    kind = lambda r: tools.get(r["group"], tools["check5"])
    for t in {kind(r) for r in rows}:
        exe, src = BUILD / "bin" / t, ROOT / "tools" / f"{t}.cpp"
        if not exe.exists() or exe.stat().st_mtime < src.stat().st_mtime:
            p = run([cxx, "-O3", "-std=c++20", src, "-o", exe])
            if p.returncode:
                die(f"{t}: {p.stdout}")
    dst, args, redo = LEAN / "C4W7" / "Certs", {"stage1": [], "stage2": []}, False
    for r in rows:
        mod, g = r["module"], r["group"]
        idx, stamp = BUILD / "index" / f"{mod}.idx196", dst / mod / ".sha256"
        staged = g.startswith("stage")
        fresh = (dst / mod / "Cert.lean").exists() and stamp.exists() and stamp.read_text() == r["sha256"] \
            and (g not in args or idx.exists()) and not (staged and redo)
        if not fresh:
            redo |= staged                    # later tables refer to this one by index
            shutil.rmtree(dst / mod, ignore_errors=True)
            exe = BUILD / "bin" / kind(r)
            if not staged:
                cmd = [exe, r["file"], dst, mod, 4, r["shard_depth"], r["workers"]]
            else:
                cmd = [exe, r["file"], dst, mod, "--chunk-log", 4, "--shard-d", r["shard_depth"], "--workers", r["workers"]]
                if g in args:
                    cmd += ["--save-index", idx]
                cmd += (args["stage2"] if g == "stage3" else []) + (args["stage1"] if g != "stage1" else [])
            dst.mkdir(parents=True, exist_ok=True)
            p = run(cmd, cwd=cert(r).parent)            # relative name: it is quoted in Cert.lean
            if p.returncode or not (dst / mod / "Cert.lean").exists():
                die(f"export of {mod} failed:\n{p.stdout[-2000:]}")
            stamp.write_text(r["sha256"])
            print(f"exported {mod}", flush=True)
        if g in args:
            args[g].append(("B=" if g == "stage1" else "A=") + str(idx))


def compile_all(target, jobs, replay):
    env = dict(os.environ)
    prefix = run(["lean", "--print-prefix"]).stdout.strip()
    env["LEAN_PATH"] = f"{OUT}{os.pathsep}{prefix}/lib/lean"
    deps, todo = {}, [target]
    while todo:
        m = todo.pop()
        if m not in deps:
            if not source(m).exists():
                die(f"{source(m)} is missing")
            deps[m] = imports(m)
            todo += deps[m]
    done, running, left, t0, built = set(), {}, set(deps), time.time(), 0

    def build(m):
        o, new = olean(m), False
        newest = max([source(m).stat().st_mtime] + [olean(d).stat().st_mtime for d in deps[m]])
        if not o.exists() or o.stat().st_mtime < newest:
            o.parent.mkdir(parents=True, exist_ok=True)
            tmp, new = o.with_suffix(".tmp"), True
            p = run(["lean", "-j1", "-o", tmp, source(m).relative_to(LEAN)], cwd=LEAN, env=env)
            if p.returncode or "error" in p.stdout or "sorry" in p.stdout:
                return m, p.stdout or "lean failed", new
            tmp.replace(o)
        if replay:
            ok = o.with_suffix(".replayed")
            if not ok.exists() or ok.stat().st_mtime < o.stat().st_mtime:
                p = run(["leanchecker", m], cwd=LEAN, env=env)
                if p.returncode:
                    return m, "leanchecker: " + p.stdout, new
                ok.touch()
                new = True
        return m, None, new

    print(f"compiling {len(deps)} modules for {target} with {jobs} processes", flush=True)
    with ThreadPoolExecutor(jobs) as pool:
        while left or running:
            for m in sorted(m for m in left if all(d in done for d in deps[m])):
                left.discard(m)
                running[pool.submit(build, m)] = m
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for f in finished:
                running.pop(f)
                m, err, new = f.result()
                if err:
                    pool.shutdown(cancel_futures=True)
                    die(f"{m}\n{err[-3000:]}")
                done.add(m)
                built += new
                if new and (built % 25 == 0 or not re.search(r"\.W\d+$", m)):
                    print(f"[{len(done)}/{len(deps)}] {time.time() - t0:7.0f}s  {m}", flush=True)
    return env


def axioms(target, env):
    names = THEOREMS.get(target, [])
    if not names:
        return
    f = BUILD / "PrintAxioms.lean"
    f.write_text(f"import {target}\n" + "".join(f"#print axioms {n}\n" for n in names))
    p = run(["lean", f], cwd=LEAN, env=env)
    print(p.stdout.strip())
    used = set(re.findall(r"[\w.]+", " ".join(re.findall(r"\[(.*?)\]", p.stdout, re.S))))
    if p.returncode or p.stdout.count("depends on axioms") != len(names) or not used <= STANDARD:
        die("unexpected axioms")


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    a.add_argument("--target", default="C4W7.Main")
    a.add_argument("--replay", action="store_true")
    a.add_argument("--export-only", action="store_true")
    a = a.parse_args()
    want = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not a.export_only and want not in run(["lean", "--version"]).stdout:
        die(f"Lean {want} is required")
    rows = needed(a.target, table())
    check_digests(rows)
    export(rows)
    if a.export_only:
        return
    env = compile_all(a.target, a.jobs, a.replay)
    axioms(a.target, env)
    print(f"done: {a.target}")


if __name__ == "__main__":
    main()
