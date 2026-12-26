#!/usr/bin/env python3
"""Verify this standalone Lean 4.24.0 suite with --trust=0 -DwarningAsError=true."""
from __future__ import annotations

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
from shutil import which
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
EXPECTED_AXIOMS = 10
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PACKAGES = "papers/cycle-obstruction/formal/.lake/packages"
LEAN = which(os.environ.get("LEAN", "lean"))
WORKERS = int(os.environ.get("WORKERS", "6"))
IMPORT_RE = re.compile(r"^(?:public\s+)?import\s+([\w.]+)\b", re.M)


def execute(argv, workdir, env):
    p = subprocess.run(argv, env=env, cwd=workdir, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout)
        raise SystemExit(f"{argv[-1]} exited {p.returncode}")
    return p.stdout


def library():
    roots = []
    if os.environ.get("LEAN_PACKAGES"):
        roots.append(Path(os.environ["LEAN_PACKAGES"]))
    roots.append(HERE / ".lake/packages")
    roots.append(HERE.parents[1] / PACKAGES)
    git = subprocess.run(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
                         cwd=HERE, text=True, capture_output=True)
    if git.returncode == 0 and git.stdout.strip():
        roots.append(Path(git.stdout.strip()).parent / PACKAGES)
    for root in roots:
        paths = sorted(root.glob("*/.lake/build/lib/lean"))
        if paths:
            return paths
    raise SystemExit("No compiled Mathlib found. Run `lake build` or set LEAN_PACKAGES.")


def check_sources():
    listed = {}
    for line in (HERE / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, rel = line.split("  ", 1)
        p = HERE / rel
        if not p.is_file() or hashlib.sha256(p.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Checksum mismatch: {rel}")
        listed[rel] = p
    lean_files = {p.relative_to(HERE).as_posix() for p in HERE.rglob("*.lean")
                  if ".lake" not in p.parts}
    if set(listed) != lean_files:
        raise SystemExit(f"Unexpected Lean file set: {sorted(set(listed) ^ lean_files)}")
    for rel, path in sorted(listed.items()):
        text = path.read_text(encoding="utf-8")
        stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", stripped):
            raise SystemExit(f"Forbidden token in {rel}")
    modules = {}
    for rel, path in listed.items():
        if rel == "Audit.lean":
            continue
        mod = rel[:-5].replace("/", ".")
        modules[mod] = path
    return modules


def audit_axioms(out, expected):
    seen = []
    for name, used in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out):
        keys = {a.strip() for a in used.split(",") if a.strip()}
        if not keys <= AXIOMS:
            raise SystemExit(f"{name} has unexpected axioms {keys - AXIOMS}")
        seen.append(name)
    seen += re.findall(r"'([^']+)' does not depend on any axioms", out)
    if len(seen) != expected or len(set(seen)) != len(seen):
        raise SystemExit(f"Audit.lean: expected {expected} distinct axiom reports, received {len(seen)}")
    if "sorryAx" in out or "error:" in out or "warning:" in out:
        raise SystemExit("Audit.lean: unexpected error, warning, or admission")
    return len(seen)


def main():
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10+ without optimization")
    if not LEAN:
        raise SystemExit("Add Lean 4.24.0 to PATH, or set LEAN to its executable.")
    modules = check_sources()
    env = dict(os.environ, LEAN=LEAN, LEAN_PATH=os.pathsep.join(map(str, library())),
               PYTHONDONTWRITEBYTECODE="1")
    version = execute([LEAN, "--version"], HERE, env).strip()
    if "version 4.24.0," not in version:
        raise SystemExit(f"Use pinned Lean 4.24.0 (got: {version})")
    print(version)
    print(f"Checking {len(modules)} modules + Audit.lean with --trust=0 -DwarningAsError=true (WORKERS={WORKERS})",
          flush=True)
    graph = TopologicalSorter({
        mod: set(IMPORT_RE.findall(path.read_text(encoding="utf-8"))) & modules.keys()
        for mod, path in modules.items()
    })
    graph.prepare()
    with tempfile.TemporaryDirectory() as built:
        env["LEAN_PATH"] = built + os.pathsep + env["LEAN_PATH"]

        def compile_one(mod):
            src = modules[mod]
            olean = Path(built).joinpath(*mod.split(".")).with_suffix(".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            execute([LEAN, "--trust=0", "-DwarningAsError=true", "-o", str(olean), str(src)],
                    HERE, env)
            return mod

        done_count = 0
        with ThreadPoolExecutor(WORKERS) as pool:
            pending = {}
            while graph.is_active():
                for mod in graph.get_ready():
                    pending[pool.submit(compile_one, mod)] = mod
                done, _ = wait(pending, return_when=FIRST_COMPLETED)
                for fut in done:
                    mod = pending.pop(fut)
                    fut.result()
                    graph.done(mod)
                    done_count += 1
                    if done_count == len(modules) or done_count % 50 == 0:
                        print(f"  compiled {done_count}/{len(modules)} modules", flush=True)

        out = execute([LEAN, "--trust=0", "-DwarningAsError=true", "Audit.lean"], HERE, env)
        print(out.strip(), flush=True)
        reports = audit_axioms(out, EXPECTED_AXIOMS)
    print(f"\nPASS: {len(modules)} modules + Audit.lean, {reports} standard-only axiom reports.")


if __name__ == "__main__":
    main()
