"""Run all proofs with the repository mathlib cache and all computational checks."""
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CACHE = HERE.parents[1] / "papers/cycle-obstruction/formal/.lake/packages"
LEAN = shutil.which(os.environ.get("LEAN","lean"))
AUDIT = {"Domination.lean":4, "Gibbs.lean":3, "Gaussian.lean":6, "Fourier.lean":5,
         "local/Chart.lean":6, "local/Split.lean":13, "Optics.lean":8,
         "readout/Endpoint.lean":6, "readout/Alphabet.lean":5}
SCRIPTS = ["local/check_local.py","readout/check_readout.py","check_curves.py",
           "check_optics.py","graph_solver.py"]


def run(args):
    p = subprocess.run(args,cwd=HERE,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(p.stdout.strip(),flush=True)
    p.check_returncode()
    return p.stdout


def main():
    if not LEAN or not __debug__:
        raise SystemExit("Set LEAN to the Lean 4.24.0 executable, use Python without -O")
    if "version 4.24.0," not in run([LEAN,"--version"]):
        raise SystemExit("Use Lean 4.24.0")
    paths = sorted(CACHE.glob("*/.lake/build/lib/lean"))
    if not paths:
        raise SystemExit("Need the repository mathlib cache")
    os.environ.update(LEAN_PATH=os.pathsep.join(map(str,paths)), PYTHONDONTWRITEBYTECODE="1")
    assert set(AUDIT) == {str(p.relative_to(HERE)) for p in HERE.rglob("*.lean")}
    assert set(SCRIPTS+["verify.py"]) == {str(p.relative_to(HERE)) for p in HERE.rglob("*.py")}
    print("Lean --trust=0 -DwarningAsError=true")
    names=set()
    for name, count in AUDIT.items():
        print(f"\n[{name}]",flush=True)
        source=(HERE/name).read_text()
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",source)
        out=run([LEAN,"--trust=0","-DwarningAsError=true",name])
        found=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out)
        assert len(found) == count == source.count("#print axioms ")
        assert "sorryAx" not in out
        declared=set(re.findall(r"^theorem\s+(\w+)",source,re.M))
        assert declared == {n.split(".")[-1] for n,_ in found}
        for n,deps in found:
            assert n not in names
            names.add(n)
            assert {x.strip() for x in deps.split(",")} <= {"propext","Classical.choice","Quot.sound"}
    print("\nPython",sys.version.split()[0])
    for name in SCRIPTS:
        print(f"\n[{name}]",flush=True)
        if name=="graph_solver.py":
            import numpy as np
            import scipy
            print(f"NumPy {np.__version__}, SciPy {scipy.__version__}",flush=True)
        run([sys.executable,"-B",name])
    for p in HERE.rglob("*.md"):
        for link in re.findall(r"\]\((?!https?://)([^)#]+)",p.read_text()):
            assert (p.parent/link).is_file(),(p,link)
    print(f"\nPASS {len(AUDIT)} Lean files, {len(names)} standard-only axiom reports, "
          "four rational suites, one numerical suite, relative documentation links.")


if __name__ == "__main__":
    main()
