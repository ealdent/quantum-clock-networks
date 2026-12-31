"""Verify the areal-time draft and its local Gowdy imports, without a branch switch."""
from __future__ import annotations

import argparse
import importlib.util
import re
import shutil
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent
STUDY = PAPER.parents[1] / "studies/emergence-research"
spec = importlib.util.spec_from_file_location("study", STUDY / "verify.py")
study = importlib.util.module_from_spec(spec)
spec.loader.exec_module(study)
older = study.older


def sources():
    files = {}

    def visit(name):
        if name in files or name.startswith("Mathlib."):
            return
        if not re.fullmatch(r"ModularTime\.(Area|Gow)\w+", name):
            raise SystemExit(f"Unexpected local import: {name}")
        source = PAPER / "formal" if name.startswith("ModularTime.Area") else STUDY
        path = source.joinpath(*name.split(".")).with_suffix(".lean")
        text = path.read_text()
        if path.is_symlink() or re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", text):
            raise SystemExit(f"Review {path}")
        files[name] = path
        for dep in older.IMPORT.findall(text):
            visit(dep)

    for name in ("GowTimeLock", "GowMinimax", "GowAdiabatic"):
        visit("ModularTime." + name)
    for path in sorted((PAPER / "formal/ModularTime").glob("*.lean")):
        visit("ModularTime." + path.stem)
    return dict(sorted(files.items()))


def build(tmp, jobs):
    files = sources()
    print(f"Checking {len(files)} modules", flush=True)
    cmd, env = study.environment(tmp, files)
    targets = {}
    for name, path in files.items():
        dest = tmp.joinpath(*name.split(".")).with_suffix(".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, dest)
        targets[name] = dest

    def compile_one(name):
        path = targets[name]
        older.run([*cmd, "-o", str(path.with_suffix(".olean")), str(path)], tmp, env)
        print("Checked", name, flush=True)

    older.compile_ordered(targets, compile_one, jobs)
    return files, targets, cmd, env


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--write", action="store_true", help="refresh the two local reports")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="areal-lean-") as scratch:
        tmp = Path(scratch).resolve()
        files, targets, cmd, env = build(tmp, args.jobs)
        study.HERE = HERE  # Keep our subset inventory separate from the whole study.
        study.audit(tmp, files, targets, cmd, env, args.write)


if __name__ == "__main__":
    main()
