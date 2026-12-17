#!/usr/bin/env python3
"""Do the shipped checks fail when they should? Not part of the original repository.

Each case makes one small wrong edit to a copy of a script or Lean file and
expects the corresponding check to reject it. A check that still passes after
the edit is not testing that line. Nothing in the repository is modified: the
edited copies are temporary files.

With --lean it also compiles review/NonVacuity.lean, one concrete instance of
the tree theorem, to show that the theorem's hypotheses can hold together.

Run from the repository root:
    python review/mutation_checks.py            # Python checks only
    python review/mutation_checks.py --lean     # also the Lean cases

The Lean cases need lake on PATH and the Mathlib build in formal/.lake (see
the repository README). The edits match the source text at commit c8f572b.
"""
from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

PYTHON_CASES = [
    # (script, old text, new text, what the edit breaks)
    ("check_certificates.py", "split(a,[3],['122'])", "split(a,[3],['121'])",
     "three-arc path: wrong inserted word"),
    ("check_certificates.py", "assert [d[e] for e in three]==[2,1,2,1,2]", "assert [d[e] for e in three]==[2,1,1,1,2]",
     "three-arc path: wrong flip count"),
    ("check_certificates.py", "split(a,[4],['1202'])", "split(a,[4],['1203'])",
     "alternating path: wrong inserted word"),
    ("check_certificates.py", "d=distances(4,[(1,),(3,)])", "d=distances(4,[(1,),(2,)])",
     "nonalternating case: wrong tested arcs"),
    ("check_certificates.py", "amp*=2**(-0.5 if q==1 else -0.25)", "amp*=2**(-0.5 if q==1 else -0.3)",
     "triangle filter: wrong amplitude"),
    ("check_certificates.py", "s=[r[0],r[2],r[1]]", "s=[r[0],r[1],r[2]]",
     "square: wrong column order of the middle block"),
    ("bound_checks.py", "assert_allclose(prob.mean(axis=(0,1)),1+np.cos(S)/4)", "assert_allclose(prob.mean(axis=(0,1)),1+np.cos(S)/3)",
     "relay: wrong outcome weight"),
    ("bound_checks.py", "assert_allclose(lo,np.sqrt(3)/4+1/8)", "assert_allclose(lo,np.sqrt(3)/4+1/7)",
     "relay: wrong consistent score"),
    ("bound_checks.py", "ends=np.cumsum(K*lam)", "ends=np.cumsum(K*lam*1.01)",
     "concentration: sampler not normalised"),
    ("network_checks.py", "delta = 2 * np.pi * np.array([0, j, l]) / d", "delta = 2 * np.pi * np.array([0, j, l]) / (d + 1)",
     "tree relay: wrong Fourier angles"),
    ("network_checks.py", "correction = np.exp(1j * (N[:, 1:] @ delta))", "correction = np.exp(-1j * (N[:, 1:] @ delta))",
     "tree relay: wrong sign of the leaf correction"),
    # Known gaps: these edits are NOT expected to be caught (see review/REVIEW.md).
    ("check_certificates.py", "central.update([('a',k),('a',j),", "central.update([('a',i),('a',j),",
     "EXPECTED TO SURVIVE: Section 11 leg relabelled; only totals over all six orderings are counted"),
    ("bound_checks.py", "-2.1)**2/432", "-2.1)**2/400",
     "EXPECTED TO SURVIVE: the Section 5 bound is printed, never checked"),
    ("bound_checks.py", "coeff=np.sqrt((b-a)/(K*lam[chosen]))\n            assert_allclose(np.sqrt(lam[chosen])*coeff,np.sqrt((b-a)/K))",
     "coeff=np.sqrt((b-a)/(K*lam[chosen]))\n            assert_allclose(np.sqrt(lam[chosen])*coeff,np.sqrt(lam[chosen])*coeff)",
     "EXPECTED TO SURVIVE: this assertion restates the line above it"),
]

LEAN_CASES = [
    # (file, old text, new text, what the edit breaks)
    ("Cycle.lean", "  linarith only [h, hp, hq]", "  exact absurd h (by sorry)",
     "cycle_obstruction: proof replaced by sorry"),
    ("Cycle.lean",
     "    (hxy : ∑ s, corner (a s) (b s) (c s) false false false *\n        conj (corner (a s) (b s) (c s) true true true) = 0)\n    (hp :",
     "    (hxy : ∑ s, corner (a s) (b s) (c s) false false false *\n        conj (corner (a s) (b s) (c s) true true true) = 1)\n    (hp :",
     "cycle_obstruction: orthogonality of the constant corners weakened"),
    ("Cycle.lean", "    (hq : ∑ s, normSq (probe (a s) (b s) (c s) true false) ≤ 1) :\n    False := by",
     "    (hq : ∑ s, normSq (probe (a s) (b s) (c s) true false) ≤ 2) :\n    False := by",
     "cycle_obstruction: probe norm bound loosened from 1 to 2"),
    ("Cycle.lean", "normSq (corner a b c false false false + corner a b c true true true) / 4 +",
     "normSq (corner a b c false false false + corner a b c true true true) / 8 +",
     "branch_bound: constant 1/4 replaced by 1/8"),
    ("Cycle.lean", "(hx : 1/2 ≤ x) (hz : 1/2 < z) (hz' : 4*z^2 = 3) :\n    (6*(2*z-1)) * (share x - share z) ≤ flux x",
     "(hx : 1/2 ≤ x) (hz : 1/2 < z) (hz' : 4*z^2 = 3) :\n    (7*(2*z-1)) * (share x - share z) ≤ flux x",
     "tangent: wrong slope of the supporting line"),
    ("Tree.lean", "    (hn : ∀ e, ∑ j, ‖r e j j‖ = 1) (hr : ∀ e i j, ‖r e i j‖ = ‖r e j i‖)\n    (pos : ∀ e i j, r e i j = (‖r e i j‖ : ℂ)) (a b : V) (k : ℤ) :\n    ∑ t : V → E → Fin d, T.branchMoment l h r t a b k =",
     "    (hn : ∀ e, ∑ j, ‖r e j j‖ = 1) (hr : ∀ e i j, ‖r e i j‖ = ‖r e j i‖)\n    (pos : ∀ e i j, ‖r e i j‖ = ‖r e i j‖) (a b : V) (k : ℤ) :\n    ∑ t : V → E → Fin d, T.branchMoment l h r t a b k =",
     "tree_synchronization: nonnegativity of the link entries dropped"),
    ("Tree.lean", "    (minor : ∀ s, ‖D s‖^2 ≤ p s * q s) :\n    ∑ s, ‖D s‖ ≤ 1 := by",
     "    (minor : ∀ s, ‖D s‖^2 ≤ 2 * p s * q s) :\n    ∑ s, ‖D s‖ ≤ 1 := by",
     "Response.contraction: two-by-two minor bound loosened"),
]


def mutate(src: str, old: str, new: str) -> str:
    assert src.count(old) == 1, f"pattern must occur exactly once: {old[:50]!r} ({src.count(old)} found)"
    return src.replace(old, new)


def python_cases() -> int:
    bad = 0
    print("Python checks under one wrong edit each")
    for script, old, new, what in PYTHON_CASES:
        src = (ROOT / "verification" / script).read_text()
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / script
            target.write_text(mutate(src, old, new))
            run = subprocess.run([sys.executable, str(target)], capture_output=True, text=True)
        rejected = run.returncode != 0
        survive_expected = what.startswith("EXPECTED TO SURVIVE")
        if survive_expected:
            verdict = "survives, as noted" if not rejected else "now rejected (gap closed?)"
        else:
            verdict = "rejected" if rejected else "NOT DETECTED"
            bad += not rejected
        print(f"  {verdict:<26} {script:<22} {what}")
    return bad


def lean_cases() -> int:
    bad = 0
    formal = ROOT / "formal"
    print("Lean files under one wrong edit each (unedited, both files pass formal/audit.py)")
    for name, old, new, what in LEAN_CASES:
        src = (formal / name).read_text()
        with tempfile.NamedTemporaryFile("w", suffix=".lean", prefix="CheckMut", dir=formal) as tmp:
            tmp.write(mutate(src, old, new))
            tmp.flush()
            run = subprocess.run(["lake", "env", "lean", Path(tmp.name).name], cwd=formal,
                                 capture_output=True, text=True)
        out = run.stdout + run.stderr
        rejected = run.returncode != 0 or "sorry" in out
        first = next((ln for ln in out.splitlines() if "error" in ln or "sorry" in ln), "").strip()
        first = first.split(": ", 1)[-1][:70]
        print(f"  {'rejected' if rejected else 'NOT DETECTED':<26} {name:<22} {what}" + (f"   [{first}]" if first else ""))
        bad += not rejected

    print("Lean: the tree theorem applied to one concrete network (review/NonVacuity.lean)")
    src = (formal / "Tree.lean").read_text() + (ROOT / "review" / "NonVacuity.lean").read_text()
    with tempfile.NamedTemporaryFile("w", suffix=".lean", prefix="CheckInstance", dir=formal) as tmp:
        tmp.write(src)
        tmp.flush()
        run = subprocess.run(["lake", "env", "lean", Path(tmp.name).name], cwd=formal,
                             capture_output=True, text=True)
    out = (run.stdout + run.stderr).strip()
    expected = "'ReviewSanity.instance_value' depends on axioms: [propext, Classical.choice, Quot.sound]"
    ok = run.returncode == 0 and out == expected
    print(f"  {'compiles' if ok else 'FAILED':<26} {'Tree.lean':<22} two stations, one balanced two-level link: "
          "summed branch moments = 1/2")
    if not ok:
        print("    " + out[:400].replace("\n", "\n    "))
    bad += not ok
    return bad


def main() -> None:
    bad = python_cases()
    if "--lean" in sys.argv:
        if shutil.which("lake") is None:
            print("\nlake is not on PATH, so the Lean cases were not run.")
            sys.exit(2)
        bad += lean_cases()
    print("\nAll intended failures were detected." if not bad else f"\n{bad} edit(s) went undetected.")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
