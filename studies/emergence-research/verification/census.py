"""Compare the archived theorem tables to the source text. This does not invoke Lean."""
from __future__ import annotations
from collections import Counter, defaultdict
from csv import DictReader, QUOTE_NONE
from io import BytesIO
from pathlib import Path
import ast
import hashlib
import re
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FLOW = "496c6793424de8084957450ffa1762e59ae6d61a"
GAUGE = "0c71d66906becf76f88ad89c69a85f1a6df14b62"
TABLES = [
    "studies/lean-audit.tsv",
    "studies/frontiers/lean.tsv",
    "studies/direction-window/lean/inventory.tsv",
    "papers/direction-window/formal/inventory.tsv",
    "papers/programmable-measurements/formal/inventory.tsv",
    "papers/signal-information/formal/inventory.tsv",
    "studies/clock-flow/lean.tsv",
    "studies/emergence-research/lean.tsv",
]
PATTERN = re.compile(r'^\s*(?:@\[.*?\]\s*)?(?:noncomputable )?(?:protected )?(?:theorem|lemma)\s+')
AXIOMS = {"-", "", "Classical.choice", "Quot.sound", "propext"}


def snapshot(ref, path):
    data = subprocess.check_output(["git", "archive", ref, path], cwd=ROOT)
    with tarfile.open(fileobj=BytesIO(data)) as archive:
        return {f.name: archive.extractfile(f).read() for f in archive
                if f.isfile() and f.name.endswith((".lean", "lean.tsv", "verify.py"))}


def entries(path, data):
    for row in DictReader(data.decode().splitlines(), delimiter="\t", quoting=QUOTE_NONE):
        if "module" in row:
            file = str(Path(path).parent / (row["module"].replace(".", "/")+".lean"))
            start, end = row["first"], row["last"]
        else:
            file = row["source"]
            start, end = row["start"], row["end"]
        assert set(row["axioms"].split(",")) <= AXIOMS, (file, row["axioms"])
        yield file, int(start), int(end), row["declaration"]


def survey():
    flow = snapshot(FLOW, "studies/clock-flow")
    gauge = snapshot(GAUGE, "pending/time-gauge")
    files = {p.relative_to(ROOT).as_posix(): p.read_bytes()
             for top in ("papers", "studies", "processed", "pending", "tools")
             for p in (ROOT/top).rglob("*.lean")
             if not any(k.startswith(".") for k in p.relative_to(ROOT).parts)}
    disk = set(files)
    files.update({p: v for p, v in flow.items() if p.endswith(".lean")})
    source = {path: value.decode().splitlines() for path, value in files.items()}
    where = defaultdict(set)
    digest = set()
    names = set()
    areas = defaultdict(Counter)
    table_rows = []
    for table in TABLES:
        rows, fresh = 0, 0
        paths = set()
        body = flow[table] if table in flow else (ROOT/table).read_bytes()
        for path, i, j, name in entries(table, body):
            lines = source[path]
            assert 1 <= i <= j <= len(lines) and i not in where[path], (path, i, j)
            field = name.startswith("ProgMeas.QueryCircuit.") and name.split(".")[-1] in {
                "K_iso", "init_norm", "K_end_iso"}
            assert name.split(".")[-1] in lines[i-1] and (field or re.search(
                r"\b(theorem|lemma)\b", "\n".join(lines[i-1:j]))), (path, i, j, name)
            paths.add(path)
            where[path].add(i)
            digest.add(hashlib.sha256(files[path]).digest())
            area = "/".join(path.split("/")[:2])
            if area in {"studies/frontiers", "studies/formal"}:
                area += "/" + (path.split("/")[2] if area.endswith("frontiers") else
                               ("Ring" if Path(path).stem.startswith("Ring") else "Clock"))
            areas[area]["files"] += len(where[path]) == 1
            areas[area]["statements"] += 1
            areas[area]["first_name"] += name not in names
            rows += 1
            fresh += name not in names
            names.add(name)
        table_rows.append([table, len(paths), rows, fresh])
    # Map secondary copies to the actual files in Paper V's inventory.
    copies = set()
    for p in files:
        for folder, group in (("extension", "Extension"), ("equivalence", "GMT")):
            prefix = "papers/signal-information/" + folder + "/"
            if not p.startswith(prefix):
                continue
            inventory_path = p.replace(prefix, "papers/signal-information/formal/SignalInfo/"+group+"/")
            fixed = files[p].decode().replace("import Frontiers.GMT.", "import SignalInfo.GMT.")
            fixed = fixed.replace("import Frontiers.Extension.", "import SignalInfo.Extension.")
            fixed = fixed.replace("import Frontiers.signal_information.extensions.", "import SignalInfo.Mixed.")
            fixed = re.sub(r"\bInformationGraph\b", "SignalInfo.BlockDomination", fixed)
            assert fixed.encode() == files[inventory_path], p
            assert inventory_path in where
            copies.add(p)
    print("Paper V authoring copies in the formal package", len(copies))
    standalones = [p for p in (ROOT/"standalone").rglob("*.lean")
                   if p.name != "Audit.lean" and not any(k.startswith(".") for k in p.parts)]
    assert all(hashlib.sha256(p.read_bytes()).digest() in digest for p in standalones)
    print("Byte-identical standalone copies", len(standalones))
    gaps = [(p, i, l) for p, ls in source.items() if p not in copies for i, l in enumerate(ls, 1)
            if PATTERN.match(l) and i not in where[p]]
    if gaps:
        print("Public theorem lines to investigate", len(gaps))
        print(*gaps[:10], sep="\n")
    print("Theorem tables | files | source declarations | first occurrence of name")
    for r in table_rows:
        print(*r)
    print("Total", sum(len(v)>0 for v in where.values()), sum(len(v) for v in where.values()), len(names))
    print("Disk Lean files", len(disk), "plus pinned flow", len(files)-len(disk))
    print("Distinct SHA256 on indexed files", len(digest))
    # Parse the manifest as data. Never execute the other branch's verifier.
    tree = ast.parse(gauge["pending/time-gauge/verify.py"].decode())
    expected, = (ast.literal_eval(node.value) for node in tree.body
                 if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name)
                 and t.id == "EXPECTED" for t in node.targets))
    assert {p for p in gauge if p.endswith(".lean")} == {
        "pending/time-gauge/"+p for p in expected}
    known = set(files.values())
    groups = defaultdict(Counter)
    for rel, n in expected.items():
        raw = gauge["pending/time-gauge/"+rel]
        text = raw.decode()
        assert text.count("#print axioms ") == n, rel
        kind = "duplicate" if raw in known else "additional"
        groups[kind]["files"] += 1
        groups[kind]["requests"] += n
        groups[kind]["statements"] += sum(bool(PATTERN.match(l)) for l in text.splitlines())
    print("Pinned time-gauge manifest, counted separately", dict(groups))
    print("Area | files | statements | first occurrence")
    for area, count in sorted(areas.items()):
        print(area, count["files"], count["statements"], count["first_name"])
    if gaps:
        raise ValueError("Unindexed statements")


if __name__ == "__main__":
    survey()
