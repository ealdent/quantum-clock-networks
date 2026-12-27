#!/usr/bin/env python3
"""Replay from this checkout without changing tracked files or fetching packages."""
import os
import re
from pathlib import Path
from shutil import which
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FOLDERS = ("chronology", "recording", "causality", "selection")
CACHE = HERE.parents[1] / "papers/cycle-obstruction/formal/.lake/packages"
LEAN = which(os.environ.get("LEAN","lean"))
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def execute(argv, workdir, env):
    p = subprocess.run(argv, env=env, cwd=workdir, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout)
        raise SystemExit(f"{argv[-1]} exited {p.returncode}")
    return p.stdout


def check_audit(out, files):
    seen = []
    for name, used in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out):
        keys = {a.strip() for a in used.split(",") if a.strip()}
        if not keys <= AXIOMS:
            raise SystemExit(f"{name} has unexpected axioms {keys-AXIOMS}")
        seen.append(name)
    seen += re.findall(r"'([^']+)' does not depend on any axioms",out)
    expected = sum(x.read_text().count("#print axioms ") for x in files)
    if not seen or len(seen)!=expected or len(set(seen))!=len(seen):
        raise SystemExit(f"Expected {expected} distinct axiom reports, received {len(seen)}")
    if "sorryAx" in out or "error:" in out:
        raise SystemExit("Unexpected proof error or admission")
    return len(seen)


def main():
    if not __debug__ or sys.version_info < (3,10):
        raise SystemExit("Use Python 3.10+ without optimization")
    if not LEAN:
        raise SystemExit("Add Lean 4.24.0 to PATH, or set LEAN to its executable.")
    paths = sorted(CACHE.glob("*/.lake/build/lib/lean"))
    if not paths:
        raise SystemExit("No cycle-obstruction Mathlib cache. See README for instructions.")
    env = dict(os.environ, LEAN=LEAN, LEAN_PATH=os.pathsep.join(map(str,paths)),
               PYTHONDONTWRITEBYTECODE="1")
    version = execute([LEAN, "--version"], HERE, env).strip()
    if "version 4.24.0," not in version:
        raise SystemExit("Use pinned Lean 4.24.0")
    print(version,flush=True)
    count = files_checked = 0
    for folder in FOLDERS:
        sub = HERE/folder
        print(f"\n[{folder}]",flush=True)
        files = sorted(sub.glob("*.lean"))
        if not files:
            raise SystemExit(f"Missing Lean proofs in {sub}")
        for f in files:
            if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", f.read_text()):
                raise SystemExit(f"Review forbidden declaration or token in {f}")
        if folder=="selection":
            jobs = [([sys.executable,"-B","verify.py"],files)]
        else:
            jobs = [([LEAN,"--trust=0","-DwarningAsError=true",f.name],[f]) for f in files]
        for argv, group in jobs:
            out = execute(argv,sub,env)
            print(out.strip(),flush=True)
            count += check_audit(out, group)
            files_checked += len(group)
        for name in {"chronology":["check_chronology.py"],"recording":["verify.py"],
                     "causality":["check.py"],"selection":[]}[folder]:
            print(execute([sys.executable,"-B",name],sub,env).strip(),flush=True)
    print(f"\nPASS: {files_checked} standalone Lean files, {count} axiom reports, "
          "all three exact check scripts. No nonstandard axioms in printed reports.")


if __name__=="__main__":
    main()
