#!/usr/bin/env python3
"""Check all 61 certificates without Lean.

    python3 scripts/verify_certs.py [--jobs N]

Compiles checkers/check5, check7, check8, check12, check13 and runs them on the certificates in
dependency order: stage 1 writes the table of won positions with one free centre cell,
stage 2 uses it and writes the table with 13 centre stones, stage 3 uses both. At the end
every position needed on boards of even height 6 to 200 is matched with a certificate.
Needs python3 and a C++20 compiler, 8 GB of memory.
"""
import argparse, csv, hashlib, os, re, resource, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).absolute().parent.parent
CERT_DIRS = [ROOT / "certs", ROOT / "opening_certs"]     # where the .c4e files are
CHECKER = {b"C4E2": 5, b"C4E3": 5, b"C4E6": 7, b"C4EC": 7, b"C4E7": 8, b"C4EB": 12, b"C4ED": 12, b"C4EF": 13}


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    jobs = a.parse_args().jobs
    with open(ROOT / "scripts" / "certs.tsv", encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))      # the checkers recurse deeply
    cxx = os.environ.get("CXX") or shutil.which("g++") or shutil.which("clang++") or sys.exit("no C++ compiler")
    tmp = Path(tempfile.mkdtemp(prefix="c4w7_"))
    try:
        with ThreadPoolExecutor(jobs) as pool:
            list(pool.map(lambda k: subprocess.run([cxx, "-O2", "-std=c++20", ROOT / "checkers" / f"check{k}.cpp",
                                                    "-o", tmp / f"check{k}"], check=True), (5, 7, 8, 12, 13)))
            bad, ones, thirteens = [], [], []

            def check(r):
                path = next((d / r["file"] for d in CERT_DIRS if (d / r["file"]).exists()), None)
                if not path:
                    return r, "file is missing"
                data = path.read_bytes()
                if hashlib.sha256(data).hexdigest() != r["sha256"]:
                    return r, "SHA-256 differs from scripts/certs.tsv"
                k, env, args, table = CHECKER[data[:4]], dict(os.environ), [], tmp / f"{r['module']}.table"
                if k in (7, 8):
                    args = [table]
                elif k == 12:
                    args, env["OUT"] = list(ones), str(table)
                elif k == 13:
                    args = [f"A={t}" for t in thirteens] + [f"B={t}" for t in ones]
                p = subprocess.run([str(x) for x in [tmp / f"check{k}", path, *args]], env=env, text=True,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                last = (p.stdout.strip().splitlines() or ["no output"])[-1]
                m = re.search(r"states (\d+)", last)
                if not last.startswith("VERIFIED"):
                    return r, last
                return r, None if m and m.group(1) == r["positions"] else f"unexpected number of positions: {last}"

            for groups in (("opening", "check5", "stage1"), ("stage2",), ("stage3",)):
                part = [r for r in rows if r["group"] in groups]
                for r, err in pool.map(check, part):
                    print("FAILED  " if err else "verified", f"{int(r['positions']):>9,}", r["module"], err or "", flush=True)
                    if err:
                        bad.append(r["module"])
                if "stage1" in groups:
                    ones += [tmp / f"{r['module']}.table" for r in part if r["group"] == "stage1"]
                if "stage2" in groups:
                    thirteens += [tmp / f"{r['module']}.table" for r in part]
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    have = {r["module"] for r in rows} - set(bad)

    def owner(H, n, w):
        if n <= 3:
            return f"Open_{'H06' if H == 6 else 'Univ08'}_{'3' if n == 1 else '333'}{w}"
        if H <= 12 and (n, H) not in ((5, 10), (5, 12), (7, 12), (9, 12)):
            return f"H{H:02d}_C{n}_W{w}"
        if n <= 9:
            return f"Univ{10 if n == 5 else 12}_C{n}_W{w}"
        return f"Stage1_OneLeft_W{w}" if n == H - 1 else f"Stage3_Mid11_W{w}" if n == 11 else f"Stage2_Mid13_W{w}"

    missing = [(H, n, w) for H in range(6, 201, 2) for n in range(1, H, 2) for w in range(3) if owner(H, n, w) not in have]
    missing += [(H, "full") for H in range(6, 201, 2) if (f"H{H:02d}_Full" if H <= 12 else "Stage1_MidFull") not in have]
    print(f"{len(have)} of {len(rows)} certificates verified, {sum(int(r['positions']) for r in rows if r['module'] in have):,} positions")
    print("every position needed for even H from 6 to 200 is covered" if not missing else f"not covered: {missing[:5]}")
    sys.exit(bool(bad or missing))


if __name__ == "__main__":
    main()
