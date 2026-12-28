# SPDX-License-Identifier: Apache-2.0
"""Verify this standalone source archive with Python 3.10+, Lean 4.24.0, Lake and Git."""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
from shutil import which
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ENV = os.environ.copy()
for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR", "LAKE_HOME"):
    ENV.pop(key, None)

# Compilation order for --offline mode (when precompiled Mathlib is provided via LEAN_PACKAGES).
ORDER = [
    "SignalInfo.Imports",
    "SignalInfo.VonNeumann",
    "SignalInfo.Domination",
    "SignalInfo.JozsaSchlienzOpt",
    "SignalInfo.JozsaSchlienzCounterexamples",
    "SignalInfo.FannesCounterexample",
    "SignalInfo",
]
PACKAGES = "papers/cycle-obstruction/formal/.lake/packages"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*cmd, show=False, env=None):
    result = subprocess.run(cmd, cwd=ROOT, env=env or ENV, encoding="utf-8",
                            stdout=None if show else subprocess.PIPE,
                            stderr=subprocess.STDOUT if not show else None)
    if result.returncode:
        if result.stdout:
            print(result.stdout, end="")
        raise SystemExit(f"Command failed ({result.returncode}): {' '.join(map(str, cmd[:6]))}")
    return result.stdout or ""


def sha(content):
    return hashlib.sha256(content).hexdigest()


def sources():
    listed = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, path = line.split("  ", 1)
        p = ROOT / path
        require(p.resolve().is_relative_to(ROOT) and not p.is_symlink(), f"Bad path {path}")
        require(path not in listed and sha(p.read_bytes()) == digest, f"Checksum failure {path}")
        listed[path] = digest
    lean = {p.relative_to(ROOT).as_posix() for p in ROOT.glob("SignalInfo/**/*.lean")}
    lean.update(p.name for p in ROOT.glob("*.lean"))
    require(lean == {p for p in listed if p.endswith(".lean")}, "Unexpected Lean file list")
    for rel in sorted(lean):
        if rel == "Audit.lean":
            continue
        text = (ROOT / rel).read_text(encoding="utf-8")
        stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        require(not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", stripped),
                f"Forbidden token in {rel}")
    print(f"Checked {len(listed)} source files. No local imports outside this distribution are needed.")
    return {p[:-5].replace("/", ".") for p in lean if p != "Audit.lean"}


def table(name):
    with (ROOT / name).open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    ix = {r["declaration"]: r for r in rows}
    require(len(rows) == len(ix) > 0, f"Invalid inventory {name}")
    return ix


def offline_library():
    roots = []
    if os.environ.get("LEAN_PACKAGES"):
        roots.append(Path(os.environ["LEAN_PACKAGES"]))
    roots.append(ROOT / ".lake/packages")
    if len(ROOT.parents) >= 3:
        roots.append(ROOT.parents[2] / PACKAGES)
    git = subprocess.run(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
                         cwd=ROOT, text=True, capture_output=True)
    if git.returncode == 0 and git.stdout.strip():
        roots.append(Path(git.stdout.strip()).parent / PACKAGES)
    for root in roots:
        paths = sorted(root.glob("*/.lake/build/lib/lean"))
        if paths:
            return paths
    raise SystemExit("No compiled Mathlib found. Run `python3 verify.py --cache` or set LEAN_PACKAGES.")


def dependencies(cache):
    version = run("lean", "--version").strip()
    require("version 4.24.0," in version, f"Expected Lean 4.24.0, got {version}")
    print(version)
    if cache:
        modules = re.findall(r"^import (Mathlib\.\S+)$",
                             (ROOT / "SignalInfo/Imports.lean").read_text(encoding="utf-8"), re.M)
        require(bool(modules), "Could not read Mathlib roots")
        run("lake", "exe", "cache", "get", *modules, show=True)
    prefix = Path(run("lake", "env", "lean", "--print-prefix").strip()).resolve()
    paths = run("lake", "env", "printenv", "LEAN_PATH").strip().split(os.pathsep)
    for item in paths:
        location = (ROOT / item).resolve()
        require(location.is_relative_to(ROOT) or location.is_relative_to(prefix),
                f"Unexpected package search path {location}")
    packages = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    for dep in packages:
        folder = ROOT / ".lake/packages" / dep["name"]
        require(folder.resolve().is_relative_to(ROOT), f"External checkout {folder}")
        actual = run("git", "-C", str(folder), "rev-parse", "HEAD").strip()
        require(actual == dep["rev"], f"Wrong commit for {dep['name']}")
    print(f"Matched {len(packages)} dependency revisions. Package search path is local to the toolchain and project.")


def audit(log, expected, modules):
    seen, found = set(), set()
    count = 0
    for line in log.splitlines():
        fields = line.split("\t")
        if fields[0] == "M":
            _, module, size = fields
            require(module not in seen, f"Repeated module {module}")
            seen.add(module)
            count += int(size)
            continue
        require(fields[0] == "T", f"Unexpected checker output {line[:240]}")
        _, module, name, first, last, deps, sig = fields
        if name not in expected:
            continue
        r = expected[name]
        require(name not in found, f"Repeated declaration {name}")
        found.add(name)
        axioms = ",".join(sorted(filter(None, deps.split(",")))) or "-"
        require((module, first, last) == (r["module"], r["first"], r["last"]),
                f"Source moved for {name}")
        require(sha(sig.encode("utf-8")) == r["signature_sha256"], f"Signature changed for {name}")
        require(axioms == r["axioms"], f"Axioms changed for {name}")
    require(seen == modules, f"Unexpected module set {seen ^ modules}")
    require(found == expected.keys(), f"Missing source theorems {expected.keys() - found}")
    print(f"PASS  {len(seen)} modules, {count} local constants checked for forbidden axioms.")
    print(f"PASS  {len(found)} named theorem locations, printed signatures and axiom sets agree.")
    return count


# Lean source for the kernel replay. Environment.replay is part of the Lean distribution.
REPLAY = r"""import Lean
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let full <- importModules #[{ module := `SignalInfo }] {}
  let mut outside : Array Import := #[]
  let mut consts : Std.HashMap Name ConstantInfo := {}
  let mut lines : Array String := #[]
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if !(`SignalInfo).isPrefixOf mod then continue
    lines := lines.push s!"R\t{mod}\t{data.constants.size}"
    for c in data.constants do
      if consts.contains c.name then throwError "repeated constant {c.name}"
      consts := consts.insert c.name c
    for i in data.imports do
      unless (`SignalInfo).isPrefixOf i.module do outside := outside.push i
  let base <- importModules outside {}
  for (n, _) in consts do
    if base.contains n then throwError "constant {n} is already in an imported library"
  let checked <- base.replay consts
  for (n, _) in consts do
    unless checked.contains n do throwError "constant {n} was not replayed"
  for line in lines do IO.println line
"""


def replay(modules, count, lean_cmd, env, tmp_root=None):
    """Send every constant of the compiled project modules back through the Lean kernel."""
    with tempfile.TemporaryDirectory(dir=tmp_root) as temp:
        target = Path(temp) / "Replay.lean"
        target.write_text(REPLAY, encoding="utf-8")
        report = run(*lean_cmd, "-DwarningAsError=true", str(target), env=env)
    sizes = {}
    for line in report.splitlines():
        hit = re.fullmatch(r"R\t(\S+)\t(\d+)", line)
        require(hit and hit[1] not in sizes, f"Unexpected replay report {line[:240]}")
        sizes[hit[1]] = int(hit[2])
    require(sizes.keys() == modules and sum(sizes.values()) == count,
            "The replay covered a different set of modules or constants")
    print(f"PASS  {len(sizes)} modules, {count} local constants accepted again by the Lean kernel.")


def headlines(expected, lean_cmd, env, tmp_root=None):
    examples = table("theorems.tsv")
    require(examples.keys() <= expected.keys(), "A mapped theorem has no inventory entry")
    source = "import SignalInfo\n" + "".join(f"#print axioms {name}\n" for name in examples)
    with tempfile.TemporaryDirectory(dir=tmp_root) as temp:
        target = Path(temp) / "Headlines.lean"
        target.write_text(source, encoding="utf-8")
        report = run(*lean_cmd, "-DwarningAsError=true", str(target), env=env)
    records = {}
    for line in report.splitlines():
        hit = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
        require(hit, f"Unexpected axiom report {line[:240]}")
        name, deps = hit.groups()
        records[name] = ",".join(sorted(deps.split(", "))) if deps else "-"
    require(records == {n: expected[n]["axioms"] for n in examples}, "Headline axiom check failed")
    print(report, end="")
    print(f"PASS  {len(records)} paper links independently checked with #print axioms.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cache", action="store_true", help="Fetch the pinned Mathlib binary cache first.")
    cli.add_argument("--fresh", action="store_true", help="Refuse prior project objects. Run in a new extraction.")
    cli.add_argument("--offline", action="store_true",
                     help="Compile directly with Lean 4.24.0 against precompiled Mathlib (LEAN / LEAN_PACKAGES).")
    opts = cli.parse_args()
    modules = sources()
    if opts.fresh:
        for base in (ROOT / ".lake/build", ROOT / "SignalInfo", ROOT):
            prior = base.glob("*.olean") if base == ROOT else base.rglob("*.olean")
            require(not any(prior), "Found a prior project object. Extract a new copy for --fresh.")
        print("Fresh project object check passed.")
    expected = table("inventory.tsv")
    if opts.offline or os.environ.get("LEAN_PACKAGES"):
        lean = which(os.environ.get("LEAN", "lean"))
        require(bool(lean), "Add Lean 4.24.0 to PATH, or set LEAN to its executable.")
        env = dict(ENV, LEAN=lean, LEAN_PATH=os.pathsep.join(map(str, offline_library())),
                   PYTHONDONTWRITEBYTECODE="1")
        version = run(lean, "--version", env=env).strip()
        require("version 4.24.0," in version, f"Expected Lean 4.24.0, got {version}")
        print(version)
        print("Compiling the proof library with --trust=0 -DwarningAsError=true.", flush=True)
        with tempfile.TemporaryDirectory() as built:
            env["LEAN_PATH"] = built + os.pathsep + env["LEAN_PATH"]
            require(set(ORDER) == modules, f"Unexpected module set {set(ORDER) ^ modules}")
            for mod in ORDER:
                src = ROOT.joinpath(*mod.split(".")).with_suffix(".lean")
                olean = Path(built).joinpath(*mod.split(".")).with_suffix(".olean")
                olean.parent.mkdir(parents=True, exist_ok=True)
                run(lean, "--trust=0", "-DwarningAsError=true", "-o", str(olean), str(src), env=env)
                print(f"  [{mod}] OK", flush=True)
            print("Auditing transitive axiom use in the compiled modules.", flush=True)
            count = audit(run(lean, "--trust=0", "-DwarningAsError=true", "Audit.lean", env=env),
                          expected, modules)
            print("Replaying the compiled project modules through the Lean kernel.", flush=True)
            replay(modules, count, [lean], env)
            headlines(expected, [lean], env)
    else:
        dependencies(opts.cache)
        print("Compiling the proof library with warnings as errors.", flush=True)
        run("lake", "build", "SignalInfo", show=True)
        print("Auditing transitive axiom use in the compiled modules.", flush=True)
        count = audit(run("lake", "env", "lean", "--trust=0", "-DwarningAsError=true", "Audit.lean"),
                      expected, modules)
        print("Replaying the compiled project modules through the Lean kernel.", flush=True)
        replay(modules, count, ["lake", "env", "lean"], ENV, tmp_root=ROOT / ".lake")
        headlines(expected, ["lake", "env", "lean"], ENV, tmp_root=ROOT / ".lake")
    sources()
    print("PASS  Signal information verification complete.")


if __name__ == "__main__":
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or newer.")
    main()
