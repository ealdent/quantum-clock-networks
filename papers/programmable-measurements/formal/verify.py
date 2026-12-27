# SPDX-License-Identifier: Apache-2.0
"""Verify this standalone Lean 4.24.0 archive with Python 3.10+, Lean, and Lake (or precompiled Mathlib)."""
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
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PACKAGES = "papers/cycle-obstruction/formal/.lake/packages"
BUILD_ORDER = [
    ("ProgMeas.Basic", "ProgMeas/Basic.lean"),
    ("ProgMeas.Dilation", "ProgMeas/Dilation.lean"),
    ("ProgMeas.LowerBound", "ProgMeas/LowerBound.lean"),
    ("ProgMeas.UpperBound", "ProgMeas/UpperBound.lean"),
    ("ProgMeas.Main", "ProgMeas/Main.lean"),
    ("ProgMeas", "ProgMeas.lean"),
]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*cmd, env, show=False):
    result = subprocess.run(cmd, cwd=ROOT, env=env, encoding="utf-8",
                            stdout=None if show else subprocess.PIPE,
                            stderr=None if show else subprocess.STDOUT)
    if result.returncode:
        if result.stdout:
            print(result.stdout, end="")
        raise SystemExit(f"Command failed ({result.returncode}): {' '.join(map(str, cmd[:6]))}")
    return result.stdout or ""


def sha(content: bytes) -> str:
    return hashlib.sha256(content).hexdigest()


def sources(check_manifest=True):
    lean = {p.relative_to(ROOT).as_posix() for p in ROOT.glob("ProgMeas/**/*.lean")}
    lean.update(p.name for p in ROOT.glob("*.lean"))
    if check_manifest:
        listed = {}
        for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            digest, path = line.split("  ", 1)
            p = ROOT / path
            require(p.resolve().is_relative_to(ROOT) and not p.is_symlink(), f"Bad path {path}")
            require(path not in listed and sha(p.read_bytes()) == digest, f"Checksum failure {path}")
            listed[path] = digest
        require(lean == {p for p in listed if p.endswith(".lean")}, "Unexpected Lean file list")
        print(f"Checked {len(listed)} source files. No local imports outside this distribution are needed.")
    for rel in sorted(lean):
        if rel == "Audit.lean":
            continue
        text = (ROOT / rel).read_text(encoding="utf-8")
        stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        require(not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", stripped),
                f"Forbidden token in {rel}")
    return {p[:-5].replace("/", ".") for p in lean if p != "Audit.lean"}


def table(name):
    with (ROOT / name).open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    ix = {r["declaration"]: r for r in rows}
    require(len(rows) == len(ix) > 0, f"Invalid inventory {name}")
    return ix


def find_precompiled_packages():
    roots = []
    if os.environ.get("LEAN_PACKAGES"):
        roots.append(Path(os.environ["LEAN_PACKAGES"]))
    if (ROOT / ".lake/packages").is_dir():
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
            return root, paths
    return None, None


def lake_dependencies(cache, env):
    version = run("lean", "--version", env=env).strip()
    require("version 4.24.0," in version, f"Expected Lean 4.24.0, got {version}")
    print(version)
    if cache:
        imports = sorted({
            m for _, rel in BUILD_ORDER
            for m in re.findall(r"^import\s+(Mathlib\.\S+)$",
                                (ROOT / rel).read_text(encoding="utf-8"), re.M)
        })
        require(bool(imports), "Could not read Mathlib roots")
        run("lake", "exe", "cache", "get", *imports, env=env, show=True)
    prefix = Path(run("lake", "env", "lean", "--print-prefix", env=env).strip()).resolve()
    paths = run("lake", "env", "printenv", "LEAN_PATH", env=env).strip().split(os.pathsep)
    for item in paths:
        location = (ROOT / item).resolve()
        require(location.is_relative_to(ROOT) or location.is_relative_to(prefix),
                f"Unexpected package search path {location}")
    packages = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    for dep in packages:
        folder = ROOT / ".lake/packages" / dep["name"]
        require(folder.resolve().is_relative_to(ROOT), f"External checkout {folder}")
        actual = run("git", "-C", str(folder), "rev-parse", "HEAD", env=env).strip()
        require(actual == dep["rev"], f"Wrong commit for {dep['name']}")
    print(f"Matched {len(packages)} dependency revisions. Package search path is local to the toolchain and project.")


def parse_audit(log, modules):
    seen, rows = set(), []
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
        axioms = ",".join(sorted(filter(None, deps.split(",")))) or "-"
        keys = set(filter(None, deps.split(",")))
        require(keys <= AXIOMS, f"Unexpected axioms for {name}: {keys - AXIOMS}")
        rows.append({
            "declaration": name,
            "module": module,
            "first": first,
            "last": last,
            "axioms": axioms,
            "signature_sha256": sha(sig.encode("utf-8")),
        })
    require(seen == modules, f"Unexpected module set {seen ^ modules}")
    return count, rows


def audit(log, expected, modules):
    count, rows = parse_audit(log, modules)
    found = set()
    for row in rows:
        name = row["declaration"]
        if name not in expected:
            continue
        r = expected[name]
        require(name not in found, f"Repeated declaration {name}")
        found.add(name)
        require((row["module"], row["first"], row["last"]) == (r["module"], r["first"], r["last"]),
                f"Source moved for {name}")
        require(row["signature_sha256"] == r["signature_sha256"], f"Signature changed for {name}")
        require(row["axioms"] == r["axioms"], f"Axioms changed for {name}")
    require(found == expected.keys(), f"Missing source theorems {expected.keys() - found}")
    print(f"PASS  {len(modules)} modules, {count} local constants checked for forbidden axioms.")
    print(f"PASS  {len(found)} named theorem locations, printed signatures and axiom sets agree.")
    return count


# Lean source for the kernel replay. Environment.replay is part of the Lean distribution.
REPLAY = r"""import Lean
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let full ← importModules #[{ module := `ProgMeas }] {}
  let mut outside : Array Import := #[]
  let mut consts : Std.HashMap Name ConstantInfo := {}
  let mut lines : Array String := #[]
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if !(`ProgMeas).isPrefixOf mod then continue
    lines := lines.push s!"R\t{mod}\t{data.constants.size}"
    for c in data.constants do
      if consts.contains c.name then throwError "repeated constant {c.name}"
      consts := consts.insert c.name c
    for i in data.imports do
      unless (`ProgMeas).isPrefixOf i.module do outside := outside.push i
  let base ← importModules outside {}
  for (n, _) in consts do
    if base.contains n then throwError "constant {n} is already in an imported library"
  let checked ← base.replay consts
  for (n, _) in consts do
    unless checked.contains n do throwError "constant {n} was not replayed"
  for line in lines do IO.println line
"""


def replay(modules, count, lean_cmd, env, tmp_base=None):
    """Send every constant of the compiled project modules back through the Lean kernel."""
    with tempfile.TemporaryDirectory(dir=tmp_base) as temp:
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


def headlines(expected, lean_cmd, env, tmp_base=None):
    examples = table("theorems.tsv")
    require(examples.keys() <= expected.keys(),
            f"Mapped theorems missing from inventory: {sorted(examples.keys() - expected.keys())}")
    source = "import ProgMeas\n" + "".join(f"#print axioms {name}\n" for name in examples)
    with tempfile.TemporaryDirectory(dir=tmp_base) as temp:
        target = Path(temp) / "Headlines.lean"
        target.write_text(source, encoding="utf-8")
        report = run(*lean_cmd, "-DwarningAsError=true", str(target), env=env)
    records = {}
    for line in report.splitlines():
        hit = re.fullmatch(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
            line,
        )
        require(hit, f"Unexpected axiom report {line[:240]}")
        name, deps = hit.groups()
        records[name] = ",".join(sorted(deps.split(", "))) if deps else "-"
    require(records == {n: expected[n]["axioms"] for n in examples}, "Headline axiom check failed")
    print(report, end="")
    print(f"PASS  {len(records)} paper links independently checked with #print axioms.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cache", action="store_true", help="Fetch the pinned Mathlib binary cache first (Lake mode).")
    cli.add_argument("--fresh", action="store_true", help="Refuse prior project objects. Run in a new extraction.")
    cli.add_argument("--direct", action="store_true",
                     help="Compile directly with LEAN + precompiled LEAN_PACKAGES instead of Lake.")
    cli.add_argument("--write-inventory", action="store_true",
                     help="Regenerate inventory.tsv from Audit.lean (maintenance only).")
    opts = cli.parse_args()

    modules = sources(check_manifest=not opts.write_inventory)
    if opts.fresh:
        for base in (ROOT / ".lake/build", ROOT / "ProgMeas", ROOT):
            prior = base.glob("*.olean") if base == ROOT else base.rglob("*.olean")
            require(not any(prior), "Found a prior project object. Extract a new copy for --fresh.")
        print("Fresh project object check passed.")

    use_direct = opts.direct or bool(os.environ.get("LEAN_PACKAGES")) or not which("lake")
    if use_direct:
        lean = which(os.environ.get("LEAN", "lean"))
        require(bool(lean), "Add Lean 4.24.0 to PATH, or set LEAN to its executable.")
        pkg_root, lib_paths = find_precompiled_packages()
        require(bool(lib_paths), "No compiled Mathlib found. Run `lake build` or set LEAN_PACKAGES.")
        env = dict(os.environ, LEAN=lean, LEAN_PATH=os.pathsep.join(map(str, lib_paths)),
                   PYTHONDONTWRITEBYTECODE="1")
        version = run(lean, "--version", env=env).strip()
        require("version 4.24.0," in version, f"Expected Lean 4.24.0, got {version}")
        print(version)
        print(f"Using precompiled Mathlib packages from {pkg_root}")
        with tempfile.TemporaryDirectory() as built:
            env["LEAN_PATH"] = built + os.pathsep + env["LEAN_PATH"]
            print("Compiling the proof library with --trust=0 -DwarningAsError=true.", flush=True)
            for mod, rel in BUILD_ORDER:
                olean = Path(built).joinpath(*mod.split(".")).with_suffix(".olean")
                olean.parent.mkdir(parents=True, exist_ok=True)
                run(lean, "--trust=0", "-DwarningAsError=true", "-o", str(olean), rel, env=env)
                print(f"  [{rel}] OK", flush=True)
            print("Auditing transitive axiom use in the compiled modules.", flush=True)
            audit_log = run(lean, "--trust=0", "-DwarningAsError=true", "Audit.lean", env=env)
            if opts.write_inventory:
                count, rows = parse_audit(audit_log, modules)
                with (ROOT / "inventory.tsv").open("w", encoding="utf-8", newline="") as f:
                    w = csv.DictWriter(
                        f,
                        fieldnames=["declaration", "module", "first", "last", "axioms", "signature_sha256"],
                        delimiter="\t",
                        lineterminator="\n",
                    )
                    w.writeheader()
                    w.writerows(rows)
                print(f"Wrote inventory.tsv ({len(rows)} declarations across {len(modules)} modules, {count} constants).")
                return
            expected = table("inventory.tsv")
            count = audit(audit_log, expected, modules)
            print("Replaying the compiled project modules through the Lean kernel.", flush=True)
            replay(modules, count, [lean], env)
            headlines(expected, [lean], env)
    else:
        env = os.environ.copy()
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR", "LAKE_HOME"):
            env.pop(key, None)
        lake_dependencies(opts.cache, env)
        print("Compiling the proof library with warnings as errors.", flush=True)
        run("lake", "build", "ProgMeas", env=env, show=True)
        print("Auditing transitive axiom use in the compiled modules.", flush=True)
        audit_log = run("lake", "env", "lean", "--trust=0", "-DwarningAsError=true", "Audit.lean", env=env)
        expected = table("inventory.tsv")
        count = audit(audit_log, expected, modules)
        print("Replaying the compiled project modules through the Lean kernel.", flush=True)
        replay(modules, count, ["lake", "env", "lean"], env, tmp_base=ROOT / ".lake")
        headlines(expected, ["lake", "env", "lean"], env, tmp_base=ROOT / ".lake")

    sources(check_manifest=True)
    print("PASS  Programmable measurements verification complete.")


if __name__ == "__main__":
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10+ without optimization.")
    main()
