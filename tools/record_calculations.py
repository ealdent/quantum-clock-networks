"""Run the later calculations. Clock flow and the original reader have separate archives."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "explainer/src/calculations.json"
GAUGE = Path("pending/time-gauge")
AREAL = Path("papers/areal-time/checks")
STUDY = Path("studies/emergence-research/verification")


def scripts():
    for folder, pattern, omit in ((GAUGE, "*/*.py", set()), (AREAL, "*.py", {"check"}),
                                  (STUDY, "*.py", {"gauge", "gravity", "census"})):
        for path in (ROOT / folder).glob(pattern):
            if path.stem not in omit:
                yield path.relative_to(ROOT)


def digest(path):
    return hashlib.sha256((ROOT/path).read_bytes()).hexdigest()


def comparable(path, output):
    # Ignore runtime annotations, retaining all physical delays and measurements.
    if path.startswith("pending/time-gauge/cosmos/"):
        output = re.sub(r"^   \[\d+ s\]\n", "", output, flags=re.M)
        output = re.sub(r" +\(\d+ s\)$", "", output)
    return output


def validate(records):
    expected = {p.as_posix() for p in scripts()}
    if expected != records.keys():
        raise ValueError(f"Check calculation coverage: {sorted(expected ^ records.keys())}")
    for path, rec in records.items():
        if digest(path) != rec["sha256"] or not rec["output"].strip():
            raise ValueError(f"Check source or recorded output for {path}")


def record(tmp, jobs):
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", VECLIB_MAXIMUM_THREADS="1")
    for folder in (AREAL, STUDY):
        shutil.copytree(ROOT/folder, tmp/folder, ignore=shutil.ignore_patterns("__pycache__"))
    figure = AREAL.parent / "paper/clock-curves.tex"
    (tmp/figure).parent.mkdir()
    shutil.copyfile(ROOT/figure, tmp/figure)

    def run(path):
        source = (ROOT if GAUGE in path.parents else tmp) / path
        cmd = [sys.executable, "-B", "-Werror", source.name]
        output = subprocess.check_output(cmd, env=env, cwd=source.parent, text=True).strip()
        if path == STUDY/"curve.py":
            svg = STUDY.parent/"bandwidth.svg"
            if (tmp/svg).read_bytes() != (ROOT/svg).read_bytes():
                raise ValueError(f"{svg} was not reproduced")
            output = "Reproduced bandwidth.svg byte for byte."
        return str(path), {"sha256": digest(path), "output": output}

    with ThreadPoolExecutor(jobs) as pool:
        records = dict(pool.map(run, sorted(scripts())))
    validate(records)
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--write", action="store_true", help="Replace the archived results")
    args = parser.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        parser.error("Enable Python assertions to run the checks.")
    with tempfile.TemporaryDirectory() as tmp:
        results = record(Path(tmp), args.jobs)
    if args.write:
        ARCHIVE.write_text(json.dumps(results, sort_keys=True, ensure_ascii=False, indent=2) + "\n")
    else:
        old = json.loads(ARCHIVE.read_text())
        validate(old)
        changed = [p for p in results if comparable(p, results[p]["output"]) != comparable(p, old[p]["output"])]
        if changed:
            raise SystemExit(f"Output differs, check rounding or inputs for {changed}")
    print(f"PASS: {len(results)} recorded calculations")
