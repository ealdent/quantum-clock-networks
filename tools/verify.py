"""Check the complete local corpus. Run from any directory with Python 3.10+."""
from __future__ import annotations

import argparse
from collections import defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import difflib
from graphlib import TopologicalSorter
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LAKE = ROOT / "papers/cycle-obstruction/formal"
AUDIT = ROOT / "studies/lean-audit.tsv"
INTERVENTIONS = ROOT / "studies/internal-interventions"
DIRECTION = ROOT / "papers/direction-window"
PROGRAMMABLE = ROOT / "papers/programmable-measurements"
SIGNAL = ROOT / "papers/signal-information"
STANDALONE = (DIRECTION, PROGRAMMABLE, SIGNAL)
# This inventory is for cross-checking source locations. The axiom check in
# ProofAudit.lean is independent of the spelling or visibility of declarations.
DECL = re.compile(r"^\s*(?:@\[[^]]+\]\s*)*(?:private\s+)?(?:lemma|theorem)\s+(\S+)")
IMPORT = re.compile(r"^(?:public\s+)?import\s+([\w.]+)\b", re.M)


def run(cmd, cwd, env=None):
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    if p.returncode:
        raise SystemExit(f"{cwd}: {' '.join(cmd)}\n{p.stdout}{p.stderr}")
    return p.stdout


def integrity():
    for paper in STANDALONE:
        run([sys.executable, "check_release.py"], paper / "verification")
    for path in [
        *sorted((ROOT / "papers").glob("*/SHA256SUMS")),
        *sorted((ROOT / "studies").glob("*/SHA256SUMS")),
    ]:
        for line in path.read_text().splitlines():
            digest, name = line.split(maxsplit=1)
            f = path.parent / name
            if hashlib.sha256(f.read_bytes()).hexdigest() != digest:
                raise SystemExit(f"Checksum mismatch: {f.relative_to(ROOT)}")


def proofs():
    # Papers III–V have their own standalone Lake projects and kernel-replay audits.
    papers = (
        p for p in ROOT.glob("papers/*/formal/*.lean")
        if not any(paper in p.parents for paper in STANDALONE)
    )
    return sorted([*papers, *ROOT.glob("studies/*/*.lean")])


def module_name(path):
    # Keep the exact bare imports in the supplied sources. The other Locality
    # and Calibration modules are under StationaryObservers.
    if path.parent == INTERVENTIONS and path.stem in {"Locality", "Calibration"}:
        return path.stem
    if path.stem in {"Cover", "ClockMatching"}:
        return path.stem
    group = path.relative_to(ROOT).parts[1]
    return "".join(part.title() for part in group.split("-")) + "." + path.stem


def compile_ordered(modules, compile_one, jobs):
    """Compile local dependencies first. Mathlib is provided by the pinned Lake build."""
    graph = TopologicalSorter({
        name: set(IMPORT.findall(path.read_text())) & modules.keys()
        for name, path in modules.items()
    })
    graph.prepare()
    completed = {}
    with ThreadPoolExecutor(jobs) as pool:
        pending = {}
        while graph.is_active():
            for name in graph.get_ready():
                pending[pool.submit(compile_one, name)] = name
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for job in done:
                name = pending.pop(job)
                completed[name] = job.result()
                graph.done(name)
    return [completed[name] for name in modules]


def reported_axioms(output):
    # The original logs used bare file names for private constants.
    line = r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
    for name, deps in re.findall(line, output, re.M):
        name = re.sub(r"^_private\.\w+\.\d+\.", "", name)
        yield name, ",".join(sorted(deps.split(", ")))


def compare_reports(fresh, compiled, sources):
    # Studies with their own verifier (such as time-gauge) have separate logs.
    study_dirs = {p.parent for p in sources if p.parent.parent == ROOT / "studies"}
    logs = list(ROOT.glob("papers/*/formal/*.txt"))
    logs.extend(d / name for d in sorted(study_dirs)
                for name in ("lean.txt", "verification.txt", "audit.log") if (d / name).is_file())
    # The dimension archive also reports the definition finiteMass.
    # Check it from the fresh #print output without counting it as a theorem.
    definitions = dict(reported_axioms("\n".join(compiled)))
    count = 0
    for log in logs:
        for name, expected in reported_axioms(log.read_text()):
            if fresh.get(name, definitions.get(name)) != expected:
                raise SystemExit(f"Axiom report changed: {log.relative_to(ROOT)} · {name}")
            count += 1
    archive = json.loads((INTERVENTIONS / "checks.json").read_text())["lean"]
    listed = set()
    for filename, record in archive["files"].items():
        path = INTERVENTIONS / filename
        if (hashlib.sha256(path.read_bytes()).hexdigest() != record["sha256"]
                or len(record["axioms"]) != record["declarations"]):
            raise SystemExit(f"Inconsistent archived proof record: {filename}")
        for name, deps in record["axioms"].items():
            if name in listed or fresh.get(name) != ",".join(sorted(deps)):
                raise SystemExit(f"Axiom report changed: {filename} · {name}")
            listed.add(name)
    if (len(listed) != archive["count"]
            or set(archive["files"]) != {p.name for p in INTERVENTIONS.glob("*.lean")}):
        raise SystemExit("Incomplete archived proof record for internal interventions")
    count += len(listed)
    print(f"PASS: {count} archived axiom reports agree with fresh Lean output.")


def local_references(start, names, graph):
    """Follow auxiliary proof terms to the first named project theorems."""
    todo = [start]
    visited = {start}
    found = set()
    while todo:
        for dep in graph.get(todo.pop(), ()):
            if dep not in visited:
                visited.add(dep)
                if dep in names:
                    found.add(names[dep])
                else:
                    todo.append(dep)
    return sorted(found)


def audit(tmp, jobs, lean_file=None):
    prefix = run(["lake", "env", "lean", "--print-prefix"], LAKE).strip()
    lean = str(Path(prefix) / "bin/lean")
    version = run([lean, "--version"], LAKE).strip()
    if "version 4.24.0," not in version:
        raise SystemExit(f"Expected Lean 4.24.0, got {version}")
    print(version, flush=True)
    search = run(["lake", "env", "printenv", "LEAN_PATH"], LAKE).strip()
    sources = proofs()
    modules = {module_name(p): p for p in sources}
    if len(modules) != len(sources):
        raise SystemExit("Two source files use the same module name")
    cmd = [lean, "-DwarningAsError=true"]

    def compile_one(mod):
        src = modules[mod]
        dest = tmp.joinpath(*mod.split(".")).with_suffix(".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dest)
        uses_mathlib = src.parent in (LAKE, ROOT / "studies/formal")
        path = os.pathsep.join([str(tmp), search]) if uses_mathlib else str(tmp)
        return run([*cmd, "-o", str(dest.with_suffix(".olean")), str(dest)], tmp,
                   dict(os.environ, LEAN_PATH=path))

    compiled = compile_ordered(modules, compile_one, jobs)
    print(f"Compiled {len(modules)} modules. Checking joint imports and axioms…", flush=True)
    imports = "\n".join(f"import {mod}" for mod in modules)
    source = Path(__file__).with_name("ProofAudit.lean").read_text()
    (tmp / "Audit.lean").write_text(source.replace("-- INSERT PROJECT IMPORTS", imports))
    rows = run([*cmd, "--trust=0", "Audit.lean"], tmp,
               dict(os.environ, LEAN_PATH=str(tmp) + os.pathsep + search))
    result, fresh = inventory(rows, modules)
    compare_reports(fresh, compiled, sources)
    if lean_file is not None:
        # The audited objects are normally removed when this function returns.
        # Run the caller's separate examples while those exact imports still exist.
        (tmp / "Examples.lean").write_text(lean_file)
        output = run([*cmd, "Examples.lean"], tmp,
                     dict(os.environ, LEAN_PATH=str(tmp) + os.pathsep + search))
        if output:
            print(output.rstrip())
        print("PASS: supplied Lean examples elaborated against the compiled modules.")
    print(f"PASS: {len(result) - 1} named theorems and lemmas. No unexpected axioms.")
    return "\n".join(result) + "\n"


def inventory(rows, modules):
    """Match kernel audit records to named source declarations and dependency edges."""
    # Compiler-generated projections and instances may be theorems too.
    # Keep just named source theorems and lemmas for the reader's count.
    found = defaultdict(dict)
    graph = {}
    for line in rows.splitlines():
        kind, *fields = line.split("\t")
        if kind == "R":
            graph[fields[0]] = fields[1:]
            continue
        if kind != "T":
            raise SystemExit(f"Unrecognized output from ProofAudit: {line[:120]}")
        mod, name, start, end, deps, signature, raw = fields
        axioms = ",".join(sorted(filter(None, deps.split(","))))
        found[mod][int(start), name] = (end, axioms, signature, raw)
    result = ["source\tstart\tend\tdeclaration\taxioms\tsignature\tuses"]
    records, names, fresh = [], {}, {}
    for mod, path in modules.items():
        for start, line in enumerate(path.read_text().splitlines(), 1):
            if match := DECL.match(line):
                short = match.group(1).removeprefix("_root_.")
                hits = [(name, *entry) for (n, name), entry in found[mod].items()
                        if n == start and (name == short or name.endswith("." + short))]
                if len(hits) != 1:
                    raise SystemExit(f"Missing or ambiguous declaration: {path}:{start} {short}")
                name, end, deps, signature, raw = hits[0]
                if name in fresh:
                    raise SystemExit(f"Ambiguous declaration link: {name}")
                fresh[name] = deps
                names[raw] = name
                records.append((raw, f"{path.relative_to(ROOT)}\t{start}\t{end}\t{name}\t{deps or '-'}\t{signature}"))
    links = {name: local_references(raw, names, graph) for raw, name in names.items()}
    TopologicalSorter(links).prepare()  # Reject cycles before publishing the reader index.
    for raw, record in records:
        result.append(record + "\t" + (",".join(links[names[raw]]) or "-"))
    print(f"PASS: {sum(map(len, links.values()))} links between named project results.")
    return result, fresh


def checks():
    files = [
        p for p in ROOT.glob("papers/*/verification/*.py")
        # Paper V checks its floating-point residuals in its own verifier.
        if SIGNAL not in p.parents and p not in (
            DIRECTION / "verification/check_release.py",
            PROGRAMMABLE / "verification/check_release.py",
        )
    ]
    for path in ROOT.glob("studies/*/*"):
        if path == INTERVENTIONS / "check.py":
            continue  # Orchestrates the seven programs, with no additional experiment.
        if path.suffix == ".py" and path.stem not in {"chart", "figures", "model", "verify", "qa"}:
            files.append(path)
        if path.name == "explorer_test.js":
            files.append(path)
    return sorted(files)


def reference(path):
    d = path.parent
    if d == INTERVENTIONS:
        return json.dumps(json.loads((d / "checks.json").read_text())["python"][path.stem], indent=2)
    log = path.with_suffix(".txt")
    if path.stem == "check_clocks":
        log = d / "results.txt"
    for p in (log, d / "logs" / log.name):
        if p.is_file():
            return p.read_text().strip()
    for p in (d / "verification.txt", d / "audit.log"):
        if p.is_file():
            sections = re.split(r"^(?:Running )?(\w+\.py)\n", p.read_text(), flags=re.M)
            return dict(zip(sections[1::2], sections[2::2]))[path.name].strip()
    raise SystemExit(f"Missing reference output for {path}")


def experiment(path):
    cmd = ["node"] if path.suffix == ".js" else [sys.executable, "-Werror"]
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", OPENBLAS_NUM_THREADS="1",
               OMP_NUM_THREADS="1", VECLIB_MAXIMUM_THREADS="1", MKL_NUM_THREADS="1")
    output = run([*cmd, path.name], path.parent, env).strip()
    expected = reference(path)
    if output != expected:
        # Numerical scripts enforce their own tolerances. Some printed values
        # differ in the final digits across BLAS builds. Surface every drift.
        print(f"Output differs: {path.relative_to(ROOT)}")
        print("\n".join(difflib.unified_diff(expected.splitlines(), output.splitlines(),
                                            "reference", "local", n=0, lineterm="")))
        # Counts, symbols and prose must still match. Permit only tiny
        # differences in printed decimal values, in addition to the assertions.
        # The controller compares two independently diagonalized projectors.
        # Its asserted bound is 1e-11, including across BLAS implementations.
        if path == INTERVENTIONS / "autonomous.py":
            x, y = json.loads(expected), json.loads(output)
            if not all(0 <= z["max_projector_error"] < 1e-11 for z in (x, y)):
                raise SystemExit("Controller projector residual exceeds the archived bound")
            y["max_projector_error"] = x["max_projector_error"]
            output = json.dumps(y, indent=2)
        number = r"([+-]?(?:\d+\.\d+(?:[eE][+-]?\d+)?|\d+[eE][+-]?\d+))"
        a, b = re.split(number, expected), re.split(number, output)
        if a[::2] != b[::2] or not all(
            math.isclose(float(x), float(y), rel_tol=1e-10, abs_tol=1e-12)
            for x, y in zip(a[1::2], b[1::2])
        ):
            raise SystemExit(f"Unexpected output difference: {path.relative_to(ROOT)}")
        return False
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-audit", action="store_true", help="Save the fresh Lean inventory")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--lean-file", metavar="FILE",
                        help="Also elaborate a local Lean file against the verified imports. Use - for stdin.")
    parser.add_argument("--only", choices=("lean", "checks"))
    parser.add_argument("--strict-output", action="store_true", help="Fail even for final-digit drift")
    args = parser.parse_args()
    lean_file = None
    if args.lean_file is not None:
        if args.only == "checks":
            parser.error("--lean-file requires the Lean verification step")
        lean_file = sys.stdin.read() if args.lean_file == "-" else Path(args.lean_file).read_text()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Run without -O or PYTHONOPTIMIZE. These checks rely on assertions.")
    integrity()
    if args.only != "lean":
        with ThreadPoolExecutor(args.jobs) as pool:
            results = list(pool.map(experiment, checks()))
        print(f"PASS: {len(results)} programs. {sum(results)} exact reference outputs.", flush=True)
        if args.strict_output and not all(results):
            raise SystemExit("Output differences under --strict-output")
    if args.only != "checks":
        with tempfile.TemporaryDirectory() as tmp:
            report = audit(Path(tmp).resolve(), args.jobs, lean_file)
        if args.write_audit:
            AUDIT.write_text(report)
        elif AUDIT.read_text() != report:
            raise SystemExit("Inventory changed. Review the proof changes before using --write-audit.")


if __name__ == "__main__":
    main()
