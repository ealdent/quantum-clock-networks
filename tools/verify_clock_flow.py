"""Check study 26 in scratch space using Paper I's pinned Lean dependencies."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tempfile

from verify import AUDIT, LAKE, ROOT, compile_ordered, inventory, run

OUT = ROOT / "studies/clock-flow"
TOOLS = ROOT / "tools"


def environment(tmp, packages):
    # Resolve the compiler inside the pinned Lake directory for elan users.
    lean = Path(run(["lean", "--print-prefix"], LAKE).strip()) / "bin/lean"
    version = run([str(lean), "--version"], LAKE).strip()
    if "version 4.24.0," not in version:
        raise SystemExit(version)
    print(version, flush=True)
    search = [str(tmp)]
    for dep in json.loads((LAKE / "lake-manifest.json").read_text())["packages"]:
        path = packages.resolve() / dep["name"]
        if not path.is_dir() or run(["git", "rev-parse", "HEAD"], path).strip() != dep["rev"]:
            raise SystemExit(f"Missing or unexpected dependency revision: {dep['name']}")
        search.append(str(path / ".lake/build/lib/lean"))
    command = [str(lean), "--trust=0", "-DwarningAsError=true"]
    return command, dict(os.environ, LEAN_PATH=os.pathsep.join(search))


def proofs(tmp, packages, jobs, files):
    command, env = environment(tmp, packages)
    modules = {"ClockFlow." + p.stem: p for p in files}
    if not files or len(modules) != len(files):
        raise SystemExit("Empty proof set or duplicate module")
    (tmp / "ClockFlow").mkdir()

    def build(name):
        source = modules[name]
        target = tmp / "ClockFlow" / source.name
        target.write_bytes(source.read_bytes())
        if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", target.read_text()):
            raise SystemExit(f"Review proof token: {name}")
        run([*command, "-o", str(target.with_suffix(".olean")), str(target)], tmp, env)
        print("Checked", name, flush=True)

    compile_ordered(modules, build, jobs)
    imports = "".join(f"import {m}\n" for m in modules)
    audit = (TOOLS / "ProofAudit.lean").read_text()
    (tmp / "Audit.lean").write_text(audit.replace("-- INSERT PROJECT IMPORTS", imports))
    rows = run([*command, "Audit.lean"], tmp, env)
    lines, fresh = inventory(rows, modules)
    for index in (AUDIT, ROOT / "studies/frontiers/lean.tsv"):
        previous = {row.split("\t")[3] for row in index.read_text().splitlines()[1:]}
        if fresh.keys() & previous:
            raise SystemExit(f"Duplicate proof names: {fresh.keys() & previous}")
    print(f"PASS: {len(modules)} joint imports, {len(fresh)} named proofs", flush=True)

    (tmp / "ClockFlow.lean").write_text(imports)
    run([*command, "-o", "ClockFlow.olean", "ClockFlow.lean"], tmp, env)
    replay = (TOOLS / "FrontierReplay.lean").read_text().replace("Frontiers", "ClockFlow")
    (tmp / "Replay.lean").write_text(replay)
    counts, generated = {}, []
    for row in run([*command, "Replay.lean"], tmp, env).splitlines():
        if row.startswith("G\t"):
            generated.append(row[2:])
            continue
        tag, name, n = row.split("\t")
        if tag != "R" or name in counts:
            raise SystemExit("Unexpected replay output")
        counts[name] = int(n)
    if set(counts) != set(modules) | {"ClockFlow"} or any(counts[m] == 0 for m in modules):
        raise SystemExit("Incomplete replay")
    print(f"PASS: kernel replay of {sum(counts.values())} local constants")
    return {"lean.tsv": "\n".join(lines) + "\n",
            "replay.json": as_json({"logical": counts, "generated": sorted(generated)})}


def checks(jobs, scripts):
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
               MKL_NUM_THREADS="1", VECLIB_MAXIMUM_THREADS="1")

    def execute(p):
        return run([sys.executable, "-E", "-s", "-B", "-Werror", p.name], p.parent, env).strip()

    with ThreadPoolExecutor(jobs) as pool:
        results = dict(zip([p.name for p in scripts], pool.map(execute, scripts), strict=True))
    if not results or not all(results.values()):
        raise SystemExit("Missing experiment output")
    print(f"PASS: {len(results)} experiments", flush=True)
    return {"checks.json": as_json(results)}


def as_json(obj):
    return json.dumps(obj, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--only", choices=("lean", "checks"))
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--packages", type=Path, default=LAKE / ".lake/packages",
                    help="alternate path to the pinned .lake/packages build")
    ap.add_argument("--write", action="store_true", help="refresh records after review")
    args = ap.parse_args()
    if args.jobs < 1 or not __debug__ or args.write and args.only:
        ap.error("Use positive jobs, keep assertions enabled and refresh only on a full run")
    files = sorted((OUT / "formal").glob("*.lean"))
    scripts = sorted((OUT / "checks").glob("*.py"))
    sources = sorted(files + scripts + [Path(__file__).resolve()])
    records = {"sources.tsv": "".join(
        f"{hashlib.sha256(p.read_bytes()).hexdigest()}\t{p.relative_to(ROOT)}\n" for p in sources)}
    if args.only != "lean":
        records.update(checks(args.jobs, scripts))
    if args.only != "checks":
        with tempfile.TemporaryDirectory() as directory:
            records.update(proofs(Path(directory).resolve(), args.packages, args.jobs, files))
    for name, text in records.items():
        path = OUT / name
        if args.write:
            path.write_text(text)
        elif not path.exists() or path.read_text() != text:
            raise SystemExit(f"Review differences in {name}")
    print("PASS: study 26 records", "updated" if args.write else "matched")


if __name__ == "__main__":
    main()
