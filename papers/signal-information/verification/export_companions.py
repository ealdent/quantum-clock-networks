# SPDX-License-Identifier: Apache-2.0
"""Export the current Paper V companion sources into the standalone Lean project."""
from pathlib import Path
import re

PAPER = Path(__file__).resolve().parents[1]
FORMAL = PAPER / "formal"

# These are the authoring directories. Keep a single copy of each common
# result in the archive, using the standalone versions of Theorems 2 and 6.
GROUPS = {
    "Mixed": PAPER.parents[1] / "studies/frontiers/signal-information",
    "GMT": PAPER / "equivalence",
    "Extension": PAPER / "extension",
}
IMPORTS = {
    "Frontiers.signal_information.extensions.": "SignalInfo.Mixed.",
    "Frontiers.signal_information.": "SignalInfo.",
    "Frontiers.curve_information.Domination": "SignalInfo.Domination",
    "Frontiers.GMT.": "SignalInfo.GMT.",
    "Frontiers.Extension.": "SignalInfo.Extension.",
}


def standalone_sources():
    """Adjust module paths, the block namespace and the renamed four-state result."""
    for group, origin in GROUPS.items():
        files = sorted(origin.glob("*.lean"))
        if not files:
            raise SystemExit(f"No companion sources in {origin}")
        for src in files:
            if src.is_symlink() or not src.is_file():
                raise SystemExit(f"Unexpected companion source: {src}")
            text = src.read_text(encoding="utf-8")
            for before, after in IMPORTS.items():
                text = text.replace("import " + before, "import " + after)
            text = re.sub(r"\bInformationGraph\b", "SignalInfo.BlockDomination", text)
            # The archived theorem's old name suggested a three-state claim.
            text = text.replace("fannes_conjecture1_counterexample", "fannes_four_state_counterexample")
            if "Frontiers." in text:
                raise SystemExit(f"Unresolved repository module in {src}")
            yield FORMAL / "SignalInfo" / group / src.name, text.encode("utf-8")


def check_companions():
    expected = dict(standalone_sources())
    present = {p for group in GROUPS for p in (FORMAL / "SignalInfo" / group).rglob("*.lean")}
    if present != expected.keys():
        raise SystemExit(f"Unexpected standalone companion files: {present ^ expected.keys()}")
    for path, source in expected.items():
        if path.is_symlink() or path.read_bytes() != source:
            raise SystemExit(f"Standalone companion differs from its source: {path}")
    print(f"PASS  {len(expected)} standalone companion modules match the authoring sources.")


if __name__ == "__main__":
    for file, data in standalone_sources():
        file.parent.mkdir(parents=True, exist_ok=True)
        if file.is_symlink():
            raise SystemExit(f"Unexpected link: {file}")
        if not file.exists() or file.read_bytes() != data:
            file.write_bytes(data)
    check_companions()
