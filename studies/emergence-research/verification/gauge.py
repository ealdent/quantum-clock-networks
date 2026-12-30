"""Recompile the pinned time-gauge snapshot in a temporary directory.

Only Lean sources are compiled. The other branch's Python programs and
release machinery are never run. The requests for axiom reports are the
ones in those sources. Some files contain more statements than requests.
"""
import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from census import AXIOMS, GAUGE, ROOT, snapshot
import sys
sys.path.insert(0, str(ROOT/"tools"))
import verify_frontiers as old


def replay_all(tmp, modules, lean, env, write=False, *, files=None, revision=GAUGE, stem="gauge"):
    """Audit every local constant and replay against external imports alone."""
    import json
    here = Path(__file__).resolve().parent
    cmd = [lean, "--trust=0", "-DwarningAsError=true"]
    imports = "\n".join(f"import {m}" for m in sorted(modules))+"\n"
    key = stem.capitalize()+"Snapshot"
    if files is None:
        files = {Path(f).stem: f for f in snapshot(revision, "pending/time-gauge") if f.endswith(".lean")}
    assert files.keys() == modules.keys()
    (tmp/(key+".lean")).write_text(imports)
    old.run([*cmd, "-o", key+".olean", key+".lean"], tmp, env)
    script = (here/"GaugeAudit.lean.in").read_text().replace("-- INSERT GAUGE IMPORTS", imports)
    (tmp/"CheckSnapshot.lean").write_text(script)
    actual, axioms = [], []
    for line in old.run([*cmd, "CheckSnapshot.lean"], tmp, env).splitlines():
        parts = line.split("\t")
        if len(parts) == 2 and parts[0] == "A":
            axioms.append(parts[1])
        elif len(parts) == 5 and parts[0] == "T":
            _, m, i, j, name = parts
            if m not in files:
                raise ValueError(m)
            actual.append((files[m], int(i), int(j), name))
        else:
            raise ValueError(line[:240])
    assert axioms and set(axioms) <= AXIOMS and actual
    print(f"Global axiom audit {len(actual)} named locations, {sorted(axioms)}", flush=True)
    replay = here/"GravityReplay.lean.in" if stem == "gravity" else ROOT/"tools/FrontierReplay.lean"
    text = replay.read_text()
    text = text.replace("module := `Frontiers", "module := `"+key)
    names = ", ".join("`"+m for m in sorted([*modules, key]))
    text = text.replace("  let mut outside", "  let mine : Array Name := #["+names+"]\n  let mut outside")
    for k in ("mod", "imp.module"):
        text = text.replace("(`Frontiers).isPrefixOf "+k, "mine.contains "+k)
    assert "`Frontiers" not in text
    (tmp/"RepeatSnapshot.lean").write_text(text)
    counts, generated, renamed = {}, [], []
    for line in old.run([*cmd, "RepeatSnapshot.lean"], tmp, env).splitlines():
        parts = line.split("\t")
        if parts[0] == "R" and len(parts) == 3 and parts[1] not in counts:
            counts[parts[1]] = int(parts[2])
        elif parts[0] == "G" and len(parts) == 2:
            generated.append(parts[1])
        elif parts[0] in {"C", "E", "P"} and len(parts) == 3 and parts[1] in modules:
            renamed.append(parts)
        else:
            raise ValueError(line[:240])
    if counts.keys() != modules.keys() | {key} or any(counts[m] == 0 for m in modules):
        raise ValueError(f"Missing: {modules.keys()-counts.keys()}")
    report = {"revision": revision, "logical": counts, "axioms": sorted(axioms),
              "generated": sorted(generated), "renamed": sorted(renamed),
              "locations": len(actual)}
    if stem == "gravity":
        report["sourceSHA256"] = {m: old.digest(path) for m, path in modules.items()}
    print(f"PASS replay {sum(counts.values())} logical declarations", flush=True)
    lines = ["source\tstart\tend\tdeclaration"]+["\t".join(map(str,r)) for r in sorted(actual)]
    for name, data in {stem+"-replay.json": json.dumps(report, sort_keys=True, indent=2, ensure_ascii=False)+"\n",
                       stem+"-locations.tsv": "\n".join(lines)+"\n"}.items():
        path = here/name
        if write:
            path.write_text(data)
        elif path.read_text() != data:
            raise ValueError(f"Review {name}")


def check(jobs, write=False):
    pack = snapshot(GAUGE, "pending/time-gauge")
    with TemporaryDirectory(prefix="gauge-lean-") as folder:
        tmp = Path(folder).resolve()
        modules = {}
        for path, raw in pack.items():
            if path.endswith(".lean"):
                if re.search(rb"\b(sorry|admit|native_decide|axiom|unsafe)\b", raw):
                    raise ValueError(path)
                target = tmp/Path(path).name
                assert target.stem not in modules
                target.write_bytes(raw)
                modules[target.stem] = target
        lean, env = old.environment(tmp, modules)

        def compile_one(name):
            source = modules[name]
            out = old.run([lean, "--trust=0", "-DwarningAsError=true", "-o",
                           str(source.with_suffix(".olean")), source.name], tmp, env)
            logged = re.findall(r"'([^\n]+)' depends on axioms:\s*\[([^\]]*)\]", out)
            names = re.findall(r"'([^\n]+)' does not depend on any axioms", out)
            for key, deps in logged:
                assert set(d.strip() for d in deps.split(",")) <= AXIOMS, (key, deps)
                names.append(key)
            assert len(set(names)) == len(names) == source.read_text().count("#print axioms "), name
            assert not any(w in out for w in ("warning:", "error:", "sorryAx")), name
            print(name, len(names), flush=True)
            return len(names)

        outputs = old.compile_ordered(modules, compile_one, jobs)
        print(f"PASS {GAUGE}: {len(outputs)} files, {sum(outputs)} axiom reports", flush=True)
        replay_all(tmp, modules, lean, env, write)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--write", action="store_true", help="regenerate local gauge reports")
    args = parser.parse_args()
    check(args.jobs, args.write)
