# SPDX-License-Identifier: Apache-2.0
"""Fresh build of Paper V, Appendix A and optionally all companion results, with kernel replay."""
import argparse
from csv import DictReader
from hashlib import sha256
from pathlib import Path
import sys
import tempfile

PAPER = Path(__file__).resolve().parents[1]
TOOLS = PAPER.parents[1] / "tools"
sys.path.insert(0, str(TOOLS))
sys.path.insert(1, str(PAPER / "formal"))
import verify_frontiers as audit
from proof_links import check_links
from export_companions import GROUPS

ENTRY = "Frontiers.GMT.Equivalence"


def sources(tmp, extension=False):
    # Qualify the archived study imports in scratch space just as in the
    # full frontier audit. Only build the entry point's transitive imports.
    candidates = {k: p for k, p in audit.files().items() if k.endswith(".lean")
                  and (k.startswith("signal-information/") or k == "curve-information/Domination.lean")}
    candidates.update({"GMT/" + p.name: p for p in (PAPER / "equivalence").glob("*.lean")})
    if extension:
        candidates.update({"Extension/" + p.name: p for p in (PAPER / "extension").glob("*.lean")})
    copies = audit.prepare_modules(tmp, candidates)
    needed = set()

    def visit(name):
        if name.startswith("Mathlib.") or name in needed:
            return
        needed.add(name)
        for dep in audit.IMPORT.findall(copies[name].read_text()):
            visit(dep)

    if extension:
        # The quantitative uniqueness result is independent of the three extension roots.
        visit("Frontiers.signal_information.extensions.Loss")
        for root in ("Capacity", "GoldenDeficiency", "GoldenRigidity"):
            visit("Frontiers.Extension." + root)
    else:
        visit(ENTRY)
    omitted = {name for name in copies if name.startswith(("Frontiers.GMT.", "Frontiers.Extension."))} - needed
    if omitted:
        raise SystemExit(f"Unimported Paper V modules: {omitted}")
    return {k: p for k, p in candidates.items() if audit.module(k) in needed}


def check_exported_theorems(lines, modules):
    """Compare the original companion build with the independent archive audit."""
    root = PAPER.parents[1]
    paths = {str(p.relative_to(root)): f"SignalInfo.{group}.{p.stem}"
             for group, folder in GROUPS.items() for p in folder.glob("*.lean")}
    missing = paths.keys() - {str(p.relative_to(root)) for p in modules.values()}
    if missing:
        raise SystemExit(f"Unbuilt companion modules: {sorted(missing)}")
    actual = {}
    for line in lines[1:]:
        path, start, end, name, axioms, signature, _ = line.split("\t")
        if path in paths:
            actual[name] = (paths[path], start, end, axioms, sha256(signature.encode("utf-8")).hexdigest())
    with (PAPER / "formal/inventory.tsv").open(encoding="utf-8", newline="") as f:
        expected = {r["declaration"]: (r["module"], r["first"], r["last"], r["axioms"], r["signature_sha256"])
                    for r in DictReader(f, delimiter="\t") if r["module"] in paths.values()}
    if not actual or actual != expected:
        changed = {k for k in actual.keys() | expected.keys() if actual.get(k) != expected.get(k)}
        raise SystemExit(f"Companion theorem mismatch: {sorted(changed)}")
    print(f"PASS: {len(paths)} companion modules, {len(actual)} theorem records match the standalone inventory.")


def check_proofs(rows, modules, extension=False):
    lines, proofs = audit.inventory(rows, modules)
    links = {}
    for row in lines[1:]:
        fields = row.split("\t")
        links[fields[3]] = set(fields[-1].split(",")) - {"-"}

    check_links(links, proofs, extension)
    if extension:
        check_exported_theorems(lines, modules)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extension", action="store_true", help="include the full Paper V companion development")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="paper-v-equivalence-") as work:
        tmp = Path(work)
        files = sources(tmp, args.extension)
        command, env, _ = audit.compile_modules(tmp, files, jobs=1)
        modules = {audit.module(k): p for k, p in files.items()}
        imports = "\n".join("import " + name for name in modules)
        program = (TOOLS / "ProofAudit.lean").read_text()
        if args.extension:
            # Proof irrelevance makes rfl possible precisely when the two
            # full propositions, including all binders, agree definitionally.
            program += "\nexample : @SignalRead.Extension.goldenRigidity = @SignalRead.Extension.rigidity := rfl\n"
        (tmp / "Audit.lean").write_text(program.replace("-- INSERT PROJECT IMPORTS", imports))
        check_proofs(audit.run([*command, "Audit.lean"], tmp, env), modules, args.extension)
        audit.replay(tmp, modules, imports, command, env)


if __name__ == "__main__":
    main()
