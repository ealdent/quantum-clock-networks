"""Audit the archived clock, observer, gravity and signal studies and their Lean extensions."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

from verify import ROOT, LAKE, AUDIT, IMPORT, run, inventory, reported_axioms, compile_ordered

OUT = ROOT / "studies/frontiers"
SOURCES = ROOT / "processed"
GROUPS = ("clock-emergence", "internal-observer", "observer-arrow", "black-hole-time",
          "jt-clock-review", "jt-observer", "jt-autonomy", "jt-memory",
          "jt-classical", "jt-capacity", "curve-information", "clock-record-time", "path-capacity",
          "time-gauge", "programmable-measurements", "signal-information")
LOOSE_IMPORTS = frozenset({"time-gauge", "programmable-measurements", "signal-information"})
PRINT_ONLY = {"signal-information/Main.lean": "SignalInfo", "programmable-measurements/Main.lean": "ProgMeas"}

# Keep original collections byte-for-byte intact. Within each study, files
# under extensions/ are new proofs kept separately in studies/frontiers.
def location(key):
    parts = Path(key).parts
    if parts[1] == "extensions":
        return OUT / parts[0] / Path(*parts[2:])
    return SOURCES / key


def files(root=SOURCES):
    paths = {}
    for group in GROUPS:
        for p in sorted((root / group).rglob("*")):
            if p.is_symlink():
                raise SystemExit(f"Unexpected link in study sources: {p}")
            if p.is_file() and p.name != ".DS_Store" and "__pycache__" not in p.parts:
                paths[p.relative_to(root).as_posix()] = p
        if root != SOURCES:
            continue
        for p in sorted((OUT / group).glob("*.lean")):
            key = f"{group}/extensions/{p.name}"
            if p.is_symlink() or key in paths or p != location(key):
                raise SystemExit(f"Invalid study extension {p}")
            paths[key] = p
    return paths


def module(name):
    return "Frontiers." + ".".join(part.replace("-", "_") for part in name[:-5].split("/"))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def environment(tmp, sources):
    prefix = Path(run(["lake", "env", "lean", "--print-prefix"], LAKE).strip())
    lean = str(prefix / "bin/lean")
    version = run([lean, "--version"], LAKE).strip()
    if "version 4.24.0," not in version:
        raise SystemExit(version)
    print(version, flush=True)
    packages = LAKE / ".lake/packages"
    for dep in json.loads((LAKE / "lake-manifest.json").read_text())["packages"]:
        if run(["git", "rev-parse", "HEAD"], packages / dep["name"]).strip() != dep["rev"]:
            raise SystemExit(f"Unexpected dependency revision: {dep['name']}")
    search = run(["lake", "env", "printenv", "LEAN_PATH"], LAKE).strip()
    mathlib = packages / "mathlib"
    cache = mathlib / ".lake/build/lib/lean"
    # Paper I's partial cache may omit the Birkhoff theorem. Complete its
    # transitive imports in scratch space without changing the pinned project.
    overlay = tmp / "imports"
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(tmp), str(overlay), search)))
    def ensure(key):
        if not key.startswith("Mathlib."):
            return
        stem = Path(*key.split("."))
        dest = (overlay / stem).with_suffix(".olean")
        if dest.exists() or (cache / stem).with_suffix(".olean").exists():
            return
        if not overlay.exists():
            shutil.copytree(cache / "Mathlib", overlay / "Mathlib", copy_function=os.symlink,
                            ignore=shutil.ignore_patterns("*.hash", "*.trace", "*.ilean"))
        source = stem.with_suffix(".lean")
        for dep in IMPORT.findall((mathlib / source).read_text()):
            ensure(dep)
        dest.parent.mkdir(exist_ok=True, parents=True)
        print("Filling partial cache:", key, flush=True)
        run([lean, "-o", str(dest), str(source)], mathlib, env)
    for p in sources.values():
        for key in IMPORT.findall(p.read_text()):
            ensure(key)
    return lean, env


def prepare_modules(tmp, sources):
    """Resolve bare study-local imports only in scratch copies, preserving line numbers."""
    aliases, modules = {}, {}
    for key, path in sources.items():
        group = key.split("/")[0]
        if group in LOOSE_IMPORTS and "/extensions/" not in key:
            alias = group, path.stem
            if alias in aliases:
                raise SystemExit(f"Ambiguous local import: {alias}")
            aliases[alias] = module(key)
    for key, path in sources.items():
        name = module(key)
        if name in modules:
            raise SystemExit(f"Module name collision: {key}")
        target = tmp.joinpath(*name.split(".")).with_suffix(".lean")
        target.parent.mkdir(exist_ok=True, parents=True)
        text = path.read_text()
        group = key.split("/")[0]
        def qualify(match):
            ref = match.group(1)
            if ref.startswith("Mathlib."):
                return match.group()
            if (group, ref) not in aliases:
                raise SystemExit(f"Unresolved import {ref} in {key}")
            return "import " + aliases[group, ref]
        if group in LOOSE_IMPORTS and "/extensions/" not in key:
            text = IMPORT.sub(qualify, text)
        # One archival module describes its own "#print axioms" commands.
        scan = text.replace("Re-exports and axiom-audits", "Re-exports and audits")
        if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", scan):
            raise SystemExit(f"Review proof token: {key}")
        if not target.is_file() or target.read_text() != text:
            target.write_text(text)
        modules[name] = target
    return modules


def compile_modules(tmp, sources, jobs):
    modules = prepare_modules(tmp, sources)
    lean, env = environment(tmp, sources)
    command = [lean, "--trust=0", "-DwarningAsError=true"]
    def build(name):
        target = modules[name]
        output = run([*command, "-o", str(target.with_suffix(".olean")), str(target)], tmp, env)
        print("Checked", name, flush=True)
        return output
    outputs = compile_ordered(modules, build, jobs)
    return command, env, outputs


def programs(paths):
    return {key: p for key, p in paths.items() if key.endswith(".py") and
            (p.name != "verify.py" or key == "clock-emergence/recording/verify.py")}


def experiments(paths, jobs):
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
               MKL_NUM_THREADS="1", VECLIB_MAXIMUM_THREADS="1")
    scripts = programs(paths)
    def execute(p):
        cmd = [sys.executable, "-I", "-B", "-Werror", p.name]
        if p == SOURCES / "path-capacity/search.py":
            probe = run([*cmd, "1.44036603428", "--max-n", "5", "--starts", "6"], p.parent, env)
            if probe.strip() != paths["path-capacity/probe.txt"].read_text().strip():
                raise SystemExit("Multistart probe differs from the archived encoding")
        return run(cmd, p.parent, env).strip()
    with ThreadPoolExecutor(jobs) as pool:
        results = dict(zip(scripts, pool.map(execute, scripts.values())))
    print(f"PASS: {len(results)} experiments", flush=True)
    return results


def archive_key(paths, key):
    directory = Path(key).parent
    while directory != Path("."):
        name = (directory / "verification.txt").as_posix()
        if name in paths:
            return name
        directory = directory.parent
    raise SystemExit(f"Missing reference log for {key}")


def check_runs(paths, results):
    if set(results) != set(programs(paths)):
        raise SystemExit("Experiment list changed")
    for key, text in results.items():
        log = "path-capacity/candidates.txt" if key == "path-capacity/search.py" else archive_key(paths, key)
        reference = paths[log].read_text()
        if not text or f"\n{text}\n" not in f"\n{reference}\n":
            raise SystemExit(f"Check output differs in {key}:\n{text}")


def check_reports(paths, sources, outputs):
    """Match printed results to their original logs, including axiom-free proofs."""
    expected, actual, direct = Counter(), Counter(), []
    for key, log in paths.items():
        if key.endswith("/verification.txt"):
            expected.update((key, r) for r in reported_axioms(log.read_text()))
    for key, output in zip(sources, outputs, strict=True):
        reports = list(reported_axioms(output))
        if len(reports) != sources[key].read_text().count("#print axioms "):
            raise SystemExit(f"Missing axiom report: {key}")
        if "/extensions/" in key:
            if reports:
                raise SystemExit(f"Unexpected archived report in new proof {key}")
            continue  # New proofs are inspected by ProofAudit and kernel replay.
        if key in PRINT_ONLY:
            # These packages supply #print commands without a transcript.
            names = re.findall(r"^#print axioms ([\w.]+)$", sources[key].read_text(), re.M)
            qualified = [n if "." in n else PRINT_ONLY[key] + "." + n for n in names]
            if not qualified or qualified != [n for n, _ in reports]:
                raise SystemExit(f"Unexpected proof report: {key}")
            direct.extend(reports)
            continue
        if key.split("/")[0] in {"programmable-measurements", "signal-information"}:
            if reports:
                raise SystemExit(f"Unregistered axiom reports: {key}")
            continue
        archive = archive_key(paths, key)
        actual.update((archive, r) for r in reports)
    if actual != expected or not expected:
        raise SystemExit(f"Axiom mismatch: missing {expected-actual}, extra {actual-expected}")
    return [report for _, report in actual.elements()] + direct


def confirm_reports(tmp, imports, command, env, reports, proofs):
    # The updated time-gauge logs include four definitions. Check them
    # again in the joint environment without counting them as proofs.
    definitions = {"Near.classes", "Reading.Literal", "Reading.trade", "Reading.exchange"}
    missing = {name for name, _ in reports} - proofs.keys()
    if missing - definitions:
        raise SystemExit(f"Unindexed axiom reports: {sorted(missing - definitions)}")
    extra = {}
    if missing:
        queries = "\n".join(f"#print axioms {name}" for name in sorted(missing))
        (tmp / "Definitions.lean").write_text(f"{imports}\n{queries}\n")
        extra = dict(reported_axioms(run([*command, "Definitions.lean"], tmp, env)))
        if extra.keys() != missing:
            raise SystemExit("Incomplete definition audit")
    checked = proofs | extra
    if any(checked.get(name) != deps for name, deps in reports):
        raise SystemExit("Printed and imported axiom dependencies differ")


def check_imports(tmp, paths, sources, command, env, outputs):
    modules = {module(k): p for k, p in sources.items()}
    if len(modules) != len(sources):
        raise SystemExit("Module name collision")
    reports = check_reports(paths, sources, outputs)
    imports = "\n".join("import " + m.replace(".local.", ".«local».") for m in modules)
    audit = Path(__file__).with_name("ProofAudit.lean").read_text()
    (tmp / "Audit.lean").write_text(audit.replace("-- INSERT PROJECT IMPORTS", imports))
    rows = run([*command, "Audit.lean"], tmp, env)
    lines, fresh = inventory(rows, modules)
    previous = {x.split("\t")[3] for x in AUDIT.read_text().splitlines()[1:]}
    if fresh.keys() & previous:
        raise SystemExit(f"Duplicate proof names: {fresh.keys() & previous}")
    confirm_reports(tmp, imports, command, env, reports, fresh)
    print(f"PASS: {len(modules)} joint imports, {len(fresh)} named proofs, "
          f"{len(reports)} checked axiom reports", flush=True)
    return "\n".join(lines) + "\n", replay(tmp, modules, imports, command, env)


def replay(tmp, modules, imports, command, env):
    (tmp / "Frontiers.lean").write_text(imports + "\n")
    run([*command, "-o", "Frontiers.olean", "Frontiers.lean"], tmp, env)
    shutil.copyfile(Path(__file__).with_name("FrontierReplay.lean"), tmp / "Replay.lean")
    records = run([*command, "Replay.lean"], tmp, env)
    counts, generated, renamed = {}, [], []
    for row in records.splitlines():
        if row.startswith("G\t"):
            generated.append(row[2:])
            continue
        tag, m, n = row.split("\t")
        if tag in {"E", "P", "C"} and m in modules:
            renamed.append([tag, m, n])
            continue
        if tag != "R" or m in counts:
            raise SystemExit("Unexpected replay output")
        counts[m] = int(n)
    empty = {m for m in modules if counts.get(m) == 0}
    # An audit-only file contains imports and #print commands, no definitions.
    if set(counts) != set(modules) | {"Frontiers"} or empty != modules.keys() & {module("signal-information/Main.lean")}:
        raise SystemExit("Incomplete replay")
    print(f"PASS: kernel replay of {sum(counts.values())} local constants")
    return {"logical": counts, "generated": generated, "replayNames": sorted(renamed)}


def record(name, text, write):
    dest = OUT / name
    if write:
        dest.write_text(text)
    elif dest.read_text() != text:
        raise SystemExit(f"Review differences in {name}")


def save(paths, results=None, proofs=None, write=False):
    def as_json(obj):
        return json.dumps(obj, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if results is not None:
        check_runs(paths, results)
        record("checks.json", as_json(results), write)
    if proofs is not None:
        text, counts = proofs
        record("lean.tsv", text, write)
        record("replay.json", as_json(counts), write)
    record("sources.tsv", "".join(f"{digest(p)}\t{key}\n" for key, p in sorted(paths.items())), write)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--only", choices=("lean", "checks"))
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--write", action="store_true", help="refresh records after review")
    args = ap.parse_args()
    if not __debug__ or args.write and args.only:
        ap.error("Keep assertions enabled and only update records after a complete run")
    paths = files()
    for group in GROUPS:
        if f"{group}/README.md" not in paths:
            raise SystemExit(f"Incomplete study: {group}")
    results = proofs = None
    if args.only != "lean":
        results = experiments(paths, args.jobs)
        check_runs(paths, results)
    if args.only != "checks":
        sources = {k: p for k, p in paths.items() if k.endswith(".lean")}
        with tempfile.TemporaryDirectory() as directory:
            tmp = Path(directory).resolve()
            proofs = check_imports(tmp, paths, sources, *compile_modules(tmp, sources, args.jobs))
    save(paths, results, proofs, args.write)


if __name__ == "__main__":
    main()
