# SPDX-License-Identifier: Apache-2.0
"""Verify the standalone Paper V sources with Python 3.10+ and Lean 4.24.0."""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
from graphlib import TopologicalSorter
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ENV = os.environ.copy()
for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR", "LAKE_HOME"):
    ENV.pop(key, None)

IMPORT = re.compile(r"^(?:public\s+)?import\s+([\w.]+)\b", re.M)
DECL = re.compile(r"^\s*(?:@\[[^]]+\]\s*)*(?:private\s+)?(?:lemma|theorem)\s+(\S+)")
COLUMNS = ("module", "declaration", "first", "last", "axioms", "signature_sha256")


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


def project(lean):
    """Derive one dependency order for every source, and all Mathlib cache roots."""
    paths = {rel[:-5].replace("/", "."): ROOT / rel for rel in sorted(lean) if rel != "Audit.lean"}
    deps, external = {}, set()
    for mod, path in paths.items():
        text = path.read_text(encoding="utf-8")
        stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        require(not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", stripped),
                f"Forbidden token in {mod}")
        refs = set(IMPORT.findall(stripped))
        deps[mod] = refs & paths.keys()
        external.update(refs - paths.keys())
    bad = {name for name in external if not name.startswith("Mathlib.")}
    require(external and not bad, f"Missing or unexpected imports: {sorted(bad)}")
    roots = paths.keys() - set().union(*deps.values())
    require(roots == {"SignalInfo"}, f"SignalInfo must import the entire library. Roots: {sorted(roots)}")
    order = TopologicalSorter({m: sorted(d) for m, d in deps.items()}).static_order()
    return {name: paths[name] for name in order}, sorted(external)


def sources():
    listed = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, path = line.split("  ", 1)
        p = ROOT / path
        require(p.resolve().is_relative_to(ROOT) and p.resolve() == p and p.is_file(), f"Bad path {path}")
        require(path not in listed and sha(p.read_bytes()) == digest, f"Checksum failure {path}")
        listed[path] = digest
    needed = {"verify.py", "proof_links.py", "inventory.tsv", "theorems.tsv", "SignalInfo.lean",
              "Audit.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"}
    require(needed <= listed.keys(), f"Missing source hashes: {needed - listed.keys()}")
    lean = {p.relative_to(ROOT).as_posix() for p in ROOT.glob("SignalInfo/**/*.lean")}
    lean.update(p.name for p in ROOT.glob("*.lean"))
    require(lean == {p for p in listed if p.endswith(".lean")}, "Unexpected Lean file list")
    print(f"Checked {len(listed)} source files against SHA256SUMS.")
    return project(lean)


def table(name):
    with (ROOT / name).open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    ix = {r["declaration"]: r for r in rows}
    require(len(rows) == len(ix) > 0, f"Invalid inventory {name}")
    return ix


def packages():
    return json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]


def check_revisions(root, offline=False):
    checked = 0
    for dep in packages():
        folder = root / dep["name"]
        if offline and not (folder / ".git").exists():
            continue
        require(folder.resolve().is_relative_to(root), f"External checkout {folder}")
        actual = run("git", "-C", str(folder), "rev-parse", "HEAD").strip()
        require(actual == dep["rev"], f"Wrong commit for {dep['name']}")
        checked += 1
    print(f"Matched {checked}/{len(packages())} pinned Git revisions.")
    if checked != len(packages()):
        print("Trusting user-supplied offline dependencies without Git metadata.")


def check_version(lean):
    version = run(lean, "--version").strip()
    require("version 4.24.0," in version, f"Expected Lean 4.24.0, got {version}")
    print(version)


def offline_environment(built, external):
    lean = shutil.which(ENV.get("LEAN", "lean"))
    require(lean, "Add Lean 4.24.0 to PATH, or set LEAN to its executable.")
    lean = os.path.abspath(lean)
    check_version(lean)
    root = Path(ENV.get("LEAN_PACKAGES", ROOT / ".lake/packages")).expanduser().resolve()
    libraries = [root / dep["name"] / ".lake/build/lib/lean" for dep in packages()]
    mathlib = root / "mathlib"
    cache = mathlib / ".lake/build/lib/lean/Mathlib"
    require(cache.is_dir(), "No precompiled Mathlib found. Set LEAN_PACKAGES or use --cache.")
    check_revisions(root, offline=True)
    overlay = built / "imports"
    paths = [built, overlay, *(p for p in libraries if p.is_dir())]
    env = dict(ENV, LEAN=lean, LEAN_PATH=os.pathsep.join(map(str, paths)))

    def ensure(key):
        # Lean resolves the entire Mathlib namespace from its first directory.
        # Supply any missing imports in a temporary view of the partial cache.
        if not key.startswith("Mathlib."):
            return
        stem = Path(*key.split("."))
        target = (overlay / stem).with_suffix(".olean")
        if target.is_file() or (cache.parent / stem).with_suffix(".olean").is_file():
            return
        if not overlay.exists():
            shutil.copytree(cache, overlay / "Mathlib", copy_function=os.symlink,
                            ignore=shutil.ignore_patterns("*.hash", "*.trace", "*.ilean"))
        source = stem.with_suffix(".lean")
        require((mathlib / source).is_file(), f"Missing offline source and object for {key}")
        for dep in IMPORT.findall((mathlib / source).read_text(encoding="utf-8")):
            ensure(dep)
        target.parent.mkdir(exist_ok=True, parents=True)
        print(f"Filling partial cache in temporary directory: {key}", flush=True)
        subprocess.run([lean, "-o", str(target), str(source)], cwd=mathlib, env=env, check=True)

    for key in external:
        ensure(key)
    return lean, env


def dependencies(cache, external):
    check_version("lean")
    if cache:
        print(f"Requesting the cache for all {len(external)} direct Mathlib imports.", flush=True)
        run("lake", "exe", "cache", "get", *external, show=True)
    prefix = Path(run("lake", "env", "lean", "--print-prefix").strip()).resolve()
    paths = run("lake", "env", "printenv", "LEAN_PATH").strip().split(os.pathsep)
    for item in paths:
        location = (ROOT / item).resolve()
        require(location.is_relative_to(ROOT) or location.is_relative_to(prefix),
                f"Unexpected package search path {location}")
    check_revisions(ROOT / ".lake/packages")
    print("Package search path is local to the toolchain and project.")


def local_references(start, names, graph):
    """Follow definitions and generated helpers to the first named theorems."""
    todo, visited, found = [start], {start}, set()
    while todo:
        for dep in graph.get(todo.pop(), ()):
            if dep not in visited:
                visited.add(dep)
                if dep in names:
                    found.add(names[dep])
                else:
                    todo.append(dep)
    return found


def inventory(log, modules):
    sizes, candidates, graph = {}, {}, {}
    for line in log.splitlines():
        fields = line.split("\t")
        if fields[0] == "M":
            _, mod, size = fields
            require(mod not in sizes, f"Repeated module {mod}")
            sizes[mod] = int(size)
        elif fields[0] == "R":
            _, raw, *refs = fields
            graph.setdefault(raw, set()).update(refs)
        else:
            require(fields[0] == "T", f"Unexpected checker output {line[:240]}")
            _, mod, name, first, last, deps, sig, raw = fields
            axioms = ",".join(sorted(filter(None, deps.split(",")))) or "-"
            entry = dict(zip(COLUMNS, (mod, name, first, last, axioms, sha(sig.encode("utf-8")))))
            candidates.setdefault((mod, int(first)), []).append((raw, entry))
    require(sizes.keys() == modules.keys(), f"Unexpected module set {sizes.keys() ^ modules.keys()}")
    entries, names = {}, {}
    for mod, path in modules.items():
        for num, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            match = DECL.match(line)
            if not match:
                continue
            short = match[1]
            hits = [(raw, row) for raw, row in candidates.get((mod, num), ())
                    if row["declaration"] == short or row["declaration"].endswith("." + short)]
            require(len(hits) == 1, f"Expected one source theorem at {mod}:{num} ({short})")
            raw, row = hits[0]
            name = row["declaration"]
            require(name not in entries and raw not in names, f"Repeated source theorem {name}")
            names[raw] = name
            entries[name] = row
    links = {name: local_references(raw, names, graph) for raw, name in names.items()}
    TopologicalSorter(links).prepare()
    return entries, sizes, links


def audit(log, expected, modules):
    from proof_links import check_links
    rows, sizes, links = inventory(log, modules)
    require(rows.keys() == expected.keys(), f"Unexpected theorem set: {rows.keys() ^ expected.keys()}")
    for name, row in rows.items():
        require(row == expected[name], f"Location, signature or axiom mismatch for {name}")
    print(f"PASS  {len(sizes)} modules, {sum(sizes.values())} local constants checked for forbidden axioms.")
    print(f"PASS  {len(rows)} named theorem locations, printed signatures and axiom sets agree.")
    require("SignalRead.loss" in links["SignalRead.unique"] and
            "SignalRead.strong_entropy" in links["SignalRead.loss"], "Missing quantitative uniqueness proof")
    check_links(links, {n: row["axioms"] for n, row in rows.items()}, sharp=True)
    return sizes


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
      if c.isPartial || c.isUnsafe then throwError "non-logical constant {c.name}"
      if let some prev := consts[c.name]? then
        -- Sibling modules generate identical simp or equation lemmas. Check
        -- every field, including the proof, then replay the extra copy too.
        let (.thmInfo a, .thmInfo b) := (prev, c) | throwError "duplicate {c.name}"
        unless c.name.getString! ∈ ["congr_simp", "eq_1"] && a == b && b.all == [c.name] do
          throwError "unexpected duplicate {c.name}"
        let fresh := `_signalReplay ++ mod ++ c.name
        if consts.contains fresh then throwError "replay name collision {fresh}"
        consts := consts.insert fresh (.thmInfo { b with name := fresh, all := [fresh] })
        lines := lines.push s!"E\t{mod}\t{c.name}"
      else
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


def replay(expected_sizes, lean_cmd, env, tmp_root=None):
    """Send every constant of the compiled project modules back through the Lean kernel."""
    with tempfile.TemporaryDirectory(dir=tmp_root) as temp:
        target = Path(temp) / "Replay.lean"
        target.write_text(REPLAY, encoding="utf-8")
        report = run(*lean_cmd, "-DwarningAsError=true", str(target), env=env)
    sizes = {}
    for line in report.splitlines():
        if extra := re.fullmatch(r"E\t(\S+)\t(\S+)", line):
            require(extra[1] in expected_sizes, "Unexpected replay source")
            print(f"Replayed identical generated lemma {extra[2]} from {extra[1]} under a fresh name.")
            continue
        hit = re.fullmatch(r"R\t(\S+)\t(\d+)", line)
        require(hit and hit[1] not in sizes, f"Unexpected replay report {line[:240]}")
        sizes[hit[1]] = int(hit[2])
    require(sizes == expected_sizes,
            "The replay covered a different set of modules or constants")
    print(f"PASS  {len(sizes)} modules, {sum(sizes.values())} local constants accepted again by the Lean kernel.")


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


def verify_build(modules, lean_cmd, env, tmp_root=None):
    print("Auditing transitive axiom use in the compiled modules.", flush=True)
    log = run(*lean_cmd, "--trust=0", "-DwarningAsError=true", "Audit.lean", env=env)
    expected = table("inventory.tsv")
    sizes = audit(log, expected, modules)
    print("Replaying the compiled project modules through the Lean kernel.", flush=True)
    replay(sizes, lean_cmd, env, tmp_root)
    headlines(expected, lean_cmd, env, tmp_root)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    modes = cli.add_mutually_exclusive_group()
    modes.add_argument("--cache", action="store_true", help="Fetch the pinned Mathlib binary cache first.")
    modes.add_argument("--offline", action="store_true",
                       help="Compile directly against precompiled Mathlib (LEAN / LEAN_PACKAGES).")
    cli.add_argument("--fresh", action="store_true", help="Refuse prior project objects. Run in a new extraction.")
    opts = cli.parse_args()
    modules, external = sources()
    if opts.fresh:
        for base in (ROOT / ".lake/build", ROOT / "SignalInfo", ROOT):
            prior = base.glob("*.olean") if base == ROOT else base.rglob("*.olean")
            require(not any(prior), "Found a prior project object. Extract a new copy for --fresh.")
        print("Fresh project object check passed.")
    if opts.offline or (ENV.get("LEAN_PACKAGES") and not opts.cache):
        with tempfile.TemporaryDirectory() as tmp:
            built = Path(tmp)
            lean, env = offline_environment(built, external)
            print("Compiling the proof library with --trust=0 -DwarningAsError=true.", flush=True)
            for i, (mod, src) in enumerate(modules.items(), 1):
                obj = (built / src.relative_to(ROOT)).with_suffix(".olean")
                obj.parent.mkdir(parents=True, exist_ok=True)
                run(lean, "--trust=0", "-DwarningAsError=true", "-o", str(obj), str(src), env=env)
                print(f"  [{i}/{len(modules)}] {mod} OK", flush=True)
            verify_build(modules, [lean], env)
    else:
        dependencies(opts.cache, external)
        print("Compiling the proof library with warnings as errors.", flush=True)
        run("lake", "build", "SignalInfo", show=True)
        verify_build(modules, ["lake", "env", "lean"], ENV, ROOT / ".lake")
    sources()
    print("PASS  Signal information verification complete.")


if __name__ == "__main__":
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or newer.")
    sys.dont_write_bytecode = True
    main()
