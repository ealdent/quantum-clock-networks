"""Clean milestone check for the internal intervention research, using the pinned Lake project."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import tempfile

import verify as v
from verify_frontiers import environment


def closure():
    available = {v.module_name(p): p for p in v.proofs()}
    roots = {k for k in available if k.startswith("Formal.ClockIntervene")}
    used, todo = set(), list(roots)
    while todo:
        name = todo.pop()
        if name in used:
            continue
        used.add(name)
        for dep in v.IMPORT.findall(available[name].read_text()):
            if dep in available:
                todo.append(dep)
            elif dep.startswith("Formal."):
                raise SystemExit(f"Missing project dependency {dep}")
    if not roots or any(not k.startswith("Formal.") for k in used):
        raise SystemExit("Check the intervention module list and replay namespace")
    return roots, {k: available[k] for k in sorted(used)}


def audit(tmp, jobs):
    roots, modules = closure()
    print(f"{len(roots)} intervention modules and {len(modules)-len(roots)} dependencies", flush=True)
    lean, env = environment(tmp, modules)
    # Permit the dependency cache but no previously compiled project modules.
    omit = v.LAKE / ".lake/build/lib/lean"
    paths = [p for p in env["LEAN_PATH"].split(os.pathsep) if p and Path(p).resolve() != omit.resolve()]
    if any((Path(p)/"Formal").exists() for p in paths):
        raise SystemExit("Use a clean Lean search path without a Formal namespace")
    env["LEAN_PATH"] = os.pathsep.join(paths)
    compiler = [lean, "--trust=0", "-DwarningAsError=true"]

    def build(key):
        target = tmp.joinpath(*key.split(".")).with_suffix(".lean")
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_bytes(modules[key].read_bytes())
        v.run([*compiler, "-o", str(target.with_suffix(".olean")), str(target)], tmp, env)
        print("Checked", key, flush=True)

    v.compile_ordered(modules, build, jobs)
    imports = "\n".join("import " + key for key in modules) + "\n"
    tools = v.ROOT / "tools"
    joint = (tools / "ProofAudit.lean").read_text().replace("-- INSERT PROJECT IMPORTS", imports)
    (tmp / "Audit.lean").write_text(joint)
    report = v.run([*compiler, "Audit.lean"], tmp, env)
    lines, names = v.inventory(report, modules)
    paths = {str(p.relative_to(v.ROOT)) for p in modules.values()}
    original = [line for line in v.AUDIT.read_text().splitlines()[1:] if line.split("\t")[0] in paths]
    if lines[1:] != original:
        raise SystemExit("Stale intervention inventory or project links")
    direct = sum(line.startswith("studies/formal/ClockIntervene") for line in original)
    print(f"PASS: {direct} intervention theorems and lemmas, {len(names)} including dependencies", flush=True)
    (tmp / "Formal.lean").write_text(imports)
    v.run([*compiler, "-o", "Formal.olean", "Formal.lean"], tmp, env)
    source = (tools / "FrontierReplay.lean").read_text().replace("`Frontiers", "`Formal")
    (tmp / "Replay.lean").write_text(source)
    rows = v.run([*compiler, "Replay.lean"], tmp, env).splitlines()
    counts = {r.split("\t")[1]: int(r.split("\t")[2]) for r in rows if r.startswith("R\t")}
    if set(counts) != set(modules) | {"Formal"} or any(not counts[k] for k in modules):
        raise SystemExit("Replay module list mismatch")
    for line in rows:
        if line.startswith("E\t"):
            print("Repeated identical theorem replayed:", line[2:])
        elif line.startswith("P\t"):
            print("Independent private helper replayed with module prefix:", line[2:])
        elif line.startswith("G\t"):
            print("Generated recursor excluded, safe parent replayed:", line[2:])
        elif not line.startswith("R\t"):
            raise SystemExit(f"Unexpected replay output: {line}")
    print(f"PASS: {sum(counts.values())} safe declarations replayed over external imports only")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    for name in ("intervene", "pairing", "return", "handoff", "link_records", "pulses",
                 "visibility", "decision", "phase_cost", "pattern", "budget", "sealed",
                 "filters", "audit", "renew", "evidence", "accuracy", "pointer", "seed", "questions",
                 "nearest", "frontier", "design"):
        if not v.experiment(v.ROOT / "studies/formal" / f"check_clock_{name}.py"):
            raise SystemExit(f"Experiment changed: {name}")
        print("Reproduced", name, flush=True)
    with tempfile.TemporaryDirectory(prefix="clock-interventions-") as scratch:
        audit(Path(scratch), args.jobs)


if __name__ == "__main__":
    main()
