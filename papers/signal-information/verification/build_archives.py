# SPDX-License-Identifier: Apache-2.0
"""Build the three Paper V ZIPs into an empty output directory, without publishing."""
import argparse
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from check_release import ROOT, check_manifest
from export_companions import check_companions


def archive(out, stem, source, files, *, flat=False):
    dest = out / (stem + ".zip")
    with ZipFile(dest, "x") as z:
        for name in sorted(files):
            path = source / name
            if not path.is_file() or path.resolve() != path or not path.is_relative_to(source):
                raise SystemExit(f"Unexpected source path {path}")
            # Stable timestamps and Unix modes, even across independent checkouts.
            entry = ZipInfo(name if flat else f"{stem}/{name}")
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            z.writestr(entry, path.read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9)
    print(f"Built {dest.name} from {len(files)} files.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    out = parser.parse_args().output
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise SystemExit("Use an empty output directory.")
    check_companions()
    formal = ROOT / "formal"
    paper = ROOT / "paper"
    archive(out, "signal-information-lean", formal, check_manifest(formal) | {"SHA256SUMS"})
    inputs = {"signal-information.tex", "signal-figures.pdf"}
    archive(out, "signal-information-arxiv", paper, inputs, flat=True)
    archive(out, "signal-information-source", paper, inputs |
            {"CC-BY-4.0.txt", "CITATION.bib", "signal-figures.tex"})


if __name__ == "__main__":
    main()
