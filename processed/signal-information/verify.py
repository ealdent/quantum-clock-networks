#!/usr/bin/env python3
"""Verify pending/signal-information with Lean 4.24.0 (--trust=0 -DwarningAsError=true)."""
import os
import re
from pathlib import Path
from shutil import which
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ORDER = [
    ("VonNeumann.lean", True),
    ("JozsaSchlienzOpt.lean", True),
    ("JozsaSchlienzCounterexamples.lean", True),
    ("FannesCounterexample.lean", True),
    ("Main.lean", False),
]
EXPECTED_AXIOMS = 10
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PACKAGES = "papers/cycle-obstruction/formal/.lake/packages"
LEAN = which(os.environ.get("LEAN", "lean"))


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
    roots.append(HERE.parents[1] / PACKAGES)
    git = subprocess.run(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
                         cwd=HERE, text=True, capture_output=True)
    if git.returncode == 0 and git.stdout.strip():
        roots.append(Path(git.stdout.strip()).parent / PACKAGES)
    for root in roots:
        paths = sorted(root.glob("*/.lake/build/lib/lean"))
        if paths:
            return paths
    raise SystemExit("No compiled Mathlib found. Build papers/cycle-obstruction/formal, "
                     "or set LEAN_PACKAGES to its .lake/packages folder.")


def audit_axioms(out, expected):
    seen = []
    for name, used in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out):
        keys = {a.strip() for a in used.split(",") if a.strip()}
        if not keys <= AXIOMS:
            raise SystemExit(f"{name} has unexpected axioms {keys - AXIOMS}")
        seen.append(name)
    seen += re.findall(r"'([^']+)' does not depend on any axioms", out)
    if len(seen) != expected or len(set(seen)) != len(seen):
        raise SystemExit(f"Main.lean: expected {expected} distinct axiom reports, received {len(seen)}")
    if "sorryAx" in out or "error:" in out or "warning:" in out:
        raise SystemExit("Main.lean: unexpected error, warning, or admission")
    return len(seen)


def main():
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10+ without optimization")
    if not LEAN:
        raise SystemExit("Add Lean 4.24.0 to PATH, or set LEAN to its executable.")
    env = dict(os.environ, LEAN=LEAN, LEAN_PATH=os.pathsep.join(map(str, library())),
               PYTHONDONTWRITEBYTECODE="1")
    version = execute([LEAN, "--version"], HERE, env).strip()
    if "version 4.24.0," not in version:
        raise SystemExit(f"Use pinned Lean 4.24.0 (got: {version})")
    print(version)
    print("Lean --trust=0 -DwarningAsError=true", flush=True)
    for fname, _ in ORDER:
        text = (HERE / fname).read_text()
        stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", stripped):
            raise SystemExit(f"Forbidden token in {fname}")
    with tempfile.TemporaryDirectory() as built:
        env["LEAN_PATH"] += os.pathsep + built
        reports = 0
        for fname, emit_olean in ORDER:
            args = [LEAN, "--trust=0", "-DwarningAsError=true"]
            if emit_olean:
                args += ["-o", str(Path(built) / f"{Path(fname).stem}.olean")]
            args.append(fname)
            out = execute(args, HERE, env)
            print(f"[{fname}] OK", flush=True)
            if fname == "Main.lean":
                print(out.strip(), flush=True)
                reports = audit_axioms(out, EXPECTED_AXIOMS)
    print(f"\nPASS: {len(ORDER)} Lean files, {reports} standard-only axiom reports.")


if __name__ == "__main__":
    main()
