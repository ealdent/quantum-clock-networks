"""Build the new Lean study with its transitive local imports and replay all of them."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parents[1] / "tools"
sys.path.insert(0, str(TOOLS))
import verify_frontiers as older


def sources(tmp):
    new = {}
    for file in sorted((HERE / "ModularTime").glob("*.lean")):
        if file.is_symlink() or re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", file.read_text()):
            raise SystemExit(f"Review {file}")
        name = "ModularTime." + file.stem
        dest = tmp / "ModularTime" / file.name
        dest.parent.mkdir(exist_ok=True)
        shutil.copyfile(file, dest)
        new[name] = file
    if not new:
        raise SystemExit("Missing study sources")
    archive = older.prepare_modules(tmp, {
        key: path for key, path in older.files().items()
        if key.endswith(".lean") and key.split("/")[0] in {
            "path-capacity", "curve-information", "signal-information"
        }
    })
    build = {name: tmp / "ModularTime" / file.name for name, file in new.items()}

    def visit(path):
        for imp in older.IMPORT.findall(path.read_text()):
            if imp in build or imp.startswith("Mathlib."):
                continue
            if imp not in archive:
                raise SystemExit(f"Unexpected import in {path.name}: {imp}")
            build[imp] = archive[imp]
            visit(archive[imp])
    for file in new.values():
        visit(file)
    return new, build


def environment(tmp, build):
    # Match the pinned Mathlib elaboration options when the Paper I cache
    # is partial. The overlay is built only inside the temporary directory.
    original = older.run

    def run(cmd, directory, *args, **kwargs):
        if (Path(directory).name == "mathlib" and "-o" in cmd
                and str(cmd[-1]).startswith("Mathlib/")):
            cmd = [cmd[0], "-DautoImplicit=false", "-DmaxSynthPendingDepth=3", *cmd[1:]]
        return original(cmd, directory, *args, **kwargs)
    older.run = run
    try:
        lean, env = older.environment(tmp, build)
    finally:
        older.run = original
    return [lean, "--trust=0", "-DwarningAsError=true"], env


def replay(tmp, cmd, env, imports, build):
    (tmp / "ModularTime.lean").write_text(imports + "\n")
    older.run([*cmd, "-o", "ModularTime.olean", "ModularTime.lean"], tmp, env)
    text = (TOOLS / "FrontierReplay.lean").read_text()
    # Include both the archived dependency closure and the new declarations.
    text = text.replace("module := `Frontiers", "module := `ModularTime")
    for key in ("mod", "imp.module"):
        before = "(`Frontiers).isPrefixOf " + key
        text = text.replace(before, "(" + before + " || " + before.replace("Frontiers", "ModularTime") + ")")
    (tmp / "Replay.lean").write_text(text)
    log = older.run([*cmd, "Replay.lean"], tmp, env)
    counts, generated, renamed = {}, [], []
    for line in log.splitlines():
        parts = line.split("\t")
        if parts[0] == "G" and len(parts) == 2:
            generated.append(parts[1])
        elif parts[0] in {"C", "E", "P"} and len(parts) == 3 and parts[1] in build:
            renamed.append(parts)
        elif parts[0] == "R" and len(parts) == 3 and parts[1] not in counts:
            counts[parts[1]] = int(parts[2])
        else:
            raise SystemExit(f"Unexpected replay output: {line[:150]}")
    if (counts.keys() != build.keys() | {"ModularTime"}
            or any(counts[k] == 0 for k in build)):
        raise SystemExit(f"Incomplete replay: {set(build) ^ set(counts)}")
    print(f"PASS: kernel replay of {sum(counts.values())} logical declarations")
    return {"logical": counts, "generated": sorted(generated), "renamed": sorted(renamed)}


def audit(tmp, new, build, cmd, env, write):
    imports = "\n".join("import " + m for m in new)
    script = (TOOLS / "ProofAudit.lean").read_text().replace("-- INSERT PROJECT IMPORTS", imports)
    (tmp / "Audit.lean").write_text(script)
    records = older.run([*cmd, "Audit.lean"], tmp, env)
    lines, proofs = older.inventory(records, new)
    if not proofs:
        raise SystemExit("No declarations")
    print(f"PASS: {len(proofs)} named theorems or lemmas in {len(new)} files, "
          "only standard axioms", flush=True)
    verified = replay(tmp, cmd, env, imports, build)
    verified["sourceSHA256"] = {module: hashlib.sha256(path.read_bytes()).hexdigest()
                                for module, path in build.items()}
    verified["theorems"] = len(proofs)
    outputs = {"lean.tsv": "\n".join(lines) + "\n",
               "replay.json": json.dumps(verified, indent=2, ensure_ascii=False, sort_keys=True) + "\n"}
    for name, data in outputs.items():
        output = HERE / name
        if write:
            output.write_text(data)
        elif data != output.read_text():
            raise SystemExit(f"Review differences in {name}")
    print("PASS: " + ("recorded" if write else "matched") + " theorem inventory and replay counts")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", default=3, type=int)
    parser.add_argument("--write", action="store_true", help="replace the local proof reports")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="emergence-lean-") as scratch:
        tmp = Path(scratch).resolve()
        new, build = sources(tmp)
        print(f"New modules {len(new)}, local dependencies {len(build)-len(new)}", flush=True)
        cmd, env = environment(tmp, build)

        def compile_one(name):
            path = build[name]
            older.run([*cmd, "-o", str(path.with_suffix(".olean")), str(path)], tmp, env)
            print("Checked", name, flush=True)
        older.compile_ordered(build, compile_one, args.jobs)
        audit(tmp, new, build, cmd, env, args.write)


if __name__ == "__main__":
    main()
