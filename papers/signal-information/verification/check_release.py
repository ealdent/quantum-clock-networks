# SPDX-License-Identifier: Apache-2.0
"""Check the four release files against the paper and proof sources. Python 3.10+."""
from csv import DictReader
from hashlib import sha256
import re
from pathlib import Path
from stat import S_ISREG
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
RELEASE = ROOT / "release"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def check_manifest(folder):
    manifest = folder / "SHA256SUMS"
    require(manifest.is_file() and not manifest.is_symlink(), f"Missing regular manifest in {folder}")
    paths = set()
    for line in manifest.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, name = line.split("  ", 1)
        path = folder / name
        require(name not in paths and path.is_file() and not path.is_symlink()
                and path.resolve() == path and path.is_relative_to(folder),
                f"Unexpected path {name} in {folder.name} manifest")
        require(sha256(path.read_bytes()).hexdigest() == digest, f"Checksum failed for {name}")
        paths.add(name)
    return paths


def check_archive(stem, root, names):
    expected = {f"{stem}/{name}": root / name for name in names}
    with ZipFile(RELEASE / f"{stem}.zip") as archive:
        require(not archive.comment and sorted(archive.namelist()) == sorted(expected),
                f"Unexpected archive contents in {stem}")
        for info in archive.infolist():
            require(S_ISREG(info.external_attr >> 16) and not (info.extra or info.comment),
                    f"Unexpected file metadata for {info.filename}")
            require(archive.read(info) == expected[info.filename].read_bytes(),
                    f"Archive differs from source at {info.filename}")
    print(f"PASS  {stem}.zip matches {len(names)} files.")


def check_paper_tags(paper, formal):
    """Keep public proof tags covered by the standalone verifier's axiom checks."""
    tex = (paper / "signal-information.tex").read_text(encoding="utf-8")
    tags = {name.replace(r"\allowbreak ", "").replace(r"\_", "_")
            for name in re.findall(r"\\leantag\{([^{}]+)\}", tex)}
    with (formal / "theorems.tsv").open(encoding="utf-8", newline="") as f:
        mapped = {row["declaration"] for row in DictReader(f, delimiter="\t")}
    require(tags and tags <= mapped, f"Missing or unindexed Lean tags: {sorted(tags - mapped)}")
    print(f"PASS  All {len(tags)} distinct manuscript tags are in the theorem index.")


def main():
    assets = {"signal-information.pdf", "signal-information-source.zip", "signal-information-lean.zip"}
    require(check_manifest(RELEASE) == assets, "Unexpected release manifest")
    allowed = assets | {"SHA256SUMS"}
    unexpected = {p.name for p in RELEASE.iterdir()} - allowed
    require(not unexpected, f"Unexpected file in the release directory: {sorted(unexpected)!r}")
    formal = ROOT / "formal"
    names = check_manifest(formal) | {"SHA256SUMS"}
    expected = {"Audit.lean", "SignalInfo.lean", "NOTICE.md", "README.md", "SHA256SUMS",
                "CITATION.cff", "CITATION.bib", "LICENSE", "CC-BY-4.0.txt",
                "inventory.tsv", "lake-manifest.json", "lakefile.toml", "lean-toolchain",
                "theorems.tsv", "verify.py"}
    expected.update(p.relative_to(formal).as_posix() for p in (formal / "SignalInfo").glob("*.lean"))
    require(names == expected, f"Unexpected proof file list: {sorted(names ^ expected)}")
    check_archive("signal-information-lean", formal, names)
    paper = ROOT / "paper"
    check_paper_tags(paper, formal)
    shared = {"CC-BY-4.0.txt", "CITATION.bib"}
    check_archive("signal-information-source", paper,
                  {"signal-information.tex", "signal-figures.tex", "signal-figures.pdf"} | shared)
    for name in shared:
        require((paper / name).read_bytes() == (formal / name).read_bytes(),
                f"Paper and proof packages disagree on {name}")
    print("PASS  Release file list and checksums agree.")


if __name__ == "__main__":
    main()
