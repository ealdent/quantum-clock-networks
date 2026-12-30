"""Rebuild the local gravity extensions and exactly their Lean dependencies."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import importlib.util
import re

from census import ROOT, snapshot
from gauge import old, replay_all

REVISION = "4642c45e8534ef6c0f799bedee2c5fdfa71a30d9"
HERE = Path(__file__).resolve().parent


def sources(tmp):
    available = {}
    files = {}
    entries = []

    def add(name, key, raw):
        if name in available:
            raise ValueError(f"Duplicate module {name}")
        files[name] = key
        available[name] = raw

    for path, raw in snapshot(REVISION, "pending/time-gauge").items():
        if path.endswith(".lean"):
            add(Path(path).stem, path, raw)
    for path in sorted((HERE.parent/"ModularTime").glob("Gow*.lean")):
        add("ModularTime."+path.stem, str(path.relative_to(ROOT)), path.read_bytes())
    for path in sorted(HERE.glob("Gowdy*.lean.in")):
        name = Path(path.stem).stem
        entries.append(name)
        add(name, str(path.relative_to(ROOT)), path.read_bytes())

    modules = {}

    def visit(name):
        if name in modules or name.startswith("Mathlib."):
            return
        raw = available[name]
        if re.search(rb"\b(sorry|admit|native_decide|axiom|unsafe)\b", raw):
            raise ValueError(files[name])
        target = tmp.joinpath(*name.split(".")).with_suffix(".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
        modules[name] = target
        for dep in old.IMPORT.findall(raw.decode()):
            visit(dep)

    if not entries:
        raise ValueError("Missing extensions")
    for name in entries:
        visit(name)
    return modules, {name: files[name] for name in modules}


def environment(tmp, modules):
    spec = importlib.util.spec_from_file_location("study", HERE.parent/"verify.py")
    study = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(study)
    return study.environment(tmp, modules)


def check(jobs, write):
    with TemporaryDirectory(prefix="gowdy-lean-") as folder:
        tmp = Path(folder).resolve()
        modules, files = sources(tmp)
        cmd, env = environment(tmp, modules)

        def build(name):
            source = modules[name]
            old.run([*cmd, "-o", str(source.with_suffix(".olean")), str(source)], tmp, env)
            print("Checked", name, flush=True)

        old.compile_ordered(modules, build, jobs)
        replay_all(tmp, modules, cmd[0], env, write, files=files, revision=REVISION, stem="gravity")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--write", action="store_true", help="regenerate the gravity reports")
    args = parser.parse_args()
    check(args.jobs, args.write)
