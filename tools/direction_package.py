"""Check the standalone paper sources against the local source and theorem inventories.

This lives in the parent project only. The portable directory has its own verifier.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import io
from pathlib import Path
import re
import unicodedata
import zipfile

ROOT = Path(__file__).resolve().parents[1]
DRAFT = ROOT / "studies/direction-window"
BASE = DRAFT / "lean"
MARKER = re.compile(r"^-- (Clock\w+\.lean)$")
DECL = re.compile(r"^(?:theorem|lemma) (\S+)")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def original():
    by_file = {}
    with (ROOT / "studies/lean-audit.tsv").open(encoding="utf-8") as file:
        for r in csv.DictReader(file, delimiter="\t"):
            if r["source"].startswith("studies/formal/"):
                by_file.setdefault(Path(r["source"]).name, []).append(r)
    return by_file


def check_dependencies(included, sources):
    """Follow the parent audit's proof links, independently of the merged imports."""
    with (BASE / "theorems.tsv").open(encoding="utf-8") as f:
        roots = [r["declaration"] for r in csv.DictReader(f, delimiter="\t")]
    if not roots or len(set(roots)) != len(roots) or not set(roots) <= included:
        raise ValueError("Expected distinct paper declarations present in the package")
    uses = {r["declaration"]: set(r["uses"].split(",")) - {"-", ""}
            for rows in sources.values() for r in rows if r["declaration"] in included}
    for name, deps in uses.items():
        if deps - included:
            raise ValueError(f"Missing named dependencies of {name}: {sorted(deps - included)}")
    reached, pending = set(), set(roots)
    while pending:
        name = pending.pop()
        reached.add(name)
        pending.update(uses[name] - reached)
    print(f"All named dependencies included. {len(roots)} paper links reach "
          f"{len(reached)} of the {len(included)} packaged results.")


def inventory():
    """Require an exact source match for each theorem, including the proof body."""
    sources = original()
    lines = ["module\tfirst\tlast\tdeclaration\taxioms\tsignature_sha256\torigin\tline"]
    seen = set()
    for path in sorted((BASE / "Direction").glob("*.lean")):
        text = path.read_text(encoding="utf-8").splitlines()
        module = "Direction." + path.stem
        here = None
        for first, line in enumerate(text, 1):
            if m := MARKER.fullmatch(line):
                here = m[1]
                if here not in sources:
                    raise ValueError(f"Unknown source for {module} {here}")
                before = (ROOT / "studies/formal" / here).read_text(encoding="utf-8").splitlines()
            if not (m := DECL.match(line)):
                continue
            matches = []
            for r in sources[here]:
                if not r["declaration"].endswith("." + m[1]):
                    continue
                lo, hi = int(r["start"]), int(r["end"])
                last = first + hi - lo
                if text[first-1:last] == before[lo-1:hi]:
                    matches.append((r, last))
            if len(matches) != 1:
                raise ValueError(f"No unique proof body for {module} line {first} in {here}")
            row, end = matches[0]
            if row["declaration"] in seen:
                raise ValueError(f"Repeated proof {row['declaration']}")
            seen.add(row["declaration"])
            sig = sha(row["signature"].encode("utf-8"))
            lines.append("\t".join((module, str(first), str(end), row["declaration"],
                                    row["axioms"], sig, here, row["start"])))
    check_dependencies(seen, sources)
    return ("\n".join(lines) + "\n").encode("utf-8")


def checked(path, data, update):
    if update:
        path.write_bytes(data)
    elif not path.is_file() or data != path.read_bytes():
        raise SystemExit(f"Stale artifact {path.relative_to(ROOT)}")


def contents():
    # Whitelist the distribution, keeping any local caches and private notes out.
    paths = [BASE / s for s in ("README.md", "NOTICE.md", "lean-toolchain", "lakefile.toml",
             "lake-manifest.json", "verify.py", "Audit.lean", "Direction.lean",
             "theorems.tsv", "inventory.tsv")]
    paths.extend((BASE / "Direction").glob("*.lean"))
    return {p.relative_to(BASE).as_posix(): p.read_bytes() for p in sorted(paths)}


def compressed(files, prefix):
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w") as archive:
        for filename, data in sorted(files.items()):
            z = zipfile.ZipInfo(prefix + filename, (1980, 1, 1, 0, 0, 0))
            z.create_system = 3
            z.external_attr = 0o100644 << 16
            archive.writestr(z, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    return buf.getvalue()


def archive(path, files, prefix, update):
    if update:
        path.write_bytes(compressed(files, prefix))
    # Compare decompressed entries so checks work across zlib versions.
    with zipfile.ZipFile(path) as z:
        if sorted(z.namelist()) != sorted(prefix + p for p in files):
            raise SystemExit(f"Wrong file list in {path.name}")
        for name, data in files.items():
            if z.read(prefix + name) != data:
                raise SystemExit(f"Stale archive entry {name}")
    print(f"Verified {len(files)} files in {path.name}.")


def check_package(update=False):
    checked(BASE / "inventory.tsv", inventory(), update)
    files = contents()
    sums = "".join(f"{sha(data)}  {name}\n" for name, data in files.items()).encode("utf-8")
    checked(BASE / "SHA256SUMS", sums, update)
    files["SHA256SUMS"] = sums
    archive(DRAFT / "direction-lean.zip", files, "direction-lean/", update)
    print("Matched all named proof bodies.")
    # One TeX entry point. The standalone TikZ generator lives next to the archive.
    paper = {f: (DRAFT / f).read_bytes() for f in ("direction-window.tex", "clock-window.pdf")}
    archive(DRAFT / "direction-source.zip", paper, "", update)


def check_pdf(path):
    """Check page-dependent proof links and bibliography targets after a TeX build."""
    import pymupdf

    source = (DRAFT / "direction-window.tex").read_text(encoding="utf-8")
    parts = re.split(r"^\\head\{(\d+)\}\{([^}]+)\}", source, flags=re.M)
    title = re.search(r"\\pdfbookmark\[0\]\{([^}]+)\}", source)[1]
    pages = [(1, title, parts[0])]
    pages += [(int(n), t, s) for n, t, s in zip(parts[1::3], parts[2::3], parts[3::3], strict=True)]
    with (BASE / "theorems.tsv").open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    mapped = {(row["item"], int(n)) for row in rows for n in row["pages"].split(",")}
    bib = {key: n for n, _, tex in pages for key in re.findall(r"\\bibitem\{(\w+)\}", tex)}
    cited = set()
    count = 0
    with pymupdf.open(path) as doc:
        if (len(doc) != len(pages) or [n for n, _, _ in pages] != list(range(1, len(doc)+1))
                or [(t, n) for _, t, n in doc.get_toc()] != [(t, n) for n, t, _ in pages]):
            raise ValueError("PDF page count or bookmarks disagree with manuscript sections")
        if not all(1 <= n <= len(doc) for _, n in mapped):
            raise ValueError("Theorem map refers to a missing page")
        for n, heading, tex in pages:
            page = doc[n-1]
            text = " ".join(unicodedata.normalize("NFKC", page.get_text()).split())
            if heading not in text or "??" in text:
                raise ValueError(f"Missing title or unresolved cross-reference on page {n}")
            for item in re.findall(r"\\result\{(\w+ \d+) ", tex):
                if (item, n) not in mapped or item + " (" not in text:
                    raise ValueError(f"Missing PDF statement or Lean link for {item} on page {n}")
                count += 1
            cites = [key for group in re.findall(r"\\cite\{([\w,]+)\}", tex) for key in group.split(",")]
            cited.update(cites)
            links = page.get_links()
            expected = [(f"cite.{key}", bib[key]-1) for key in cites]
            actual = [(l.get("nameddest"), l.get("page")) for l in links if "uri" not in l]
            if actual != expected:
                raise ValueError(f"Citation targets disagree on page {n}")
            if {l["uri"] for l in links if "uri" in l} != set(re.findall(r"\\href\{(.*?)\}", tex)):
                raise ValueError(f"External links disagree on page {n}")
    if cited != bib.keys():
        raise ValueError("Unused bibliography entries")
    print(f"Verified {len(pages)} PDF pages, {count} mapped statements and {len(bib)} cited references.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true", help="Refresh inventory, checksums and archives")
    cli.add_argument("--pdf", type=Path, help="Also check the given PDF with PyMuPDF")
    args = cli.parse_args()
    check_package(args.write)
    if args.pdf:
        check_pdf(args.pdf)
