#!/usr/bin/env python3
"""Recheck the order and witness studies without fetching or building."""
import os
import re
from pathlib import Path
from shutil import which
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CACHE = HERE.parents[1] / "papers/cycle-obstruction/formal/.lake/packages"
LEAN = which(os.environ.get("LEAN","lean"))
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def execute(argv, workdir, env):
    p = subprocess.run(argv, env=env, cwd=workdir, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout)
        raise SystemExit(f"{argv[-1]} exited {p.returncode}")
    return p.stdout


def check_audit(out, files):
    seen = []
    for name, used in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out):
        keys = {a.strip() for a in used.split(",") if a.strip()}
        if not keys <= AXIOMS:
            raise SystemExit(f"{name} has unexpected axioms {keys-AXIOMS}")
        seen.append(name)
    seen += re.findall(r"'([^']+)' does not depend on any axioms",out)
    expected = sum(x.read_text().count("#print axioms ") for x in files)
    if not seen or len(seen)!=expected or len(set(seen))!=len(seen):
        raise SystemExit(f"Expected {expected} distinct axiom reports, received {len(seen)}")
    if "sorryAx" in out or "error:" in out:
        raise SystemExit("Unexpected proof error or admission")
    return len(seen)



EXPECTED = {
    'history/Joint.lean': 8, 'history/Clock.lean': 7, 'history/Bridge.lean': 5,
    'history/Records.lean': 6, 'history/Price.lean': 6,
    'history/Score.lean': 7, 'history/Preference.lean': 11,
    'witness/Wire.lean': 11, 'witness/Witness.lean': 9,
    'archive/Exchange.lean': 9, 'archive/Report.lean': 7,
    'orientation/Return.lean': 13, 'orientation/Overlap.lean': 10,
}
TESTS = ['history/check.py', 'history/check_bridge.py', 'history/check_joint.py', 'witness/check.py', 'archive/check.py', 'orientation/check.py']


def main():
    if not __debug__ or sys.version_info < (3,10):
        raise SystemExit('Use Python 3.10+ without optimization.')
    paths = sorted(CACHE.glob('*/.lake/build/lib/lean'))
    if not LEAN or not paths:
        raise SystemExit('Need Lean 4.24.0 and the repository Mathlib cache. See README.')
    env = dict(os.environ, LEAN=LEAN, LEAN_PATH=os.pathsep.join(map(str, paths)),
               PYTHONDONTWRITEBYTECODE='1')
    version = execute([LEAN,'--version'],HERE,env).strip()
    if 'version 4.24.0,' not in version:
        raise SystemExit('Need Lean 4.24.0.')
    print(version,flush=True)
    print('Lean --trust=0 -DwarningAsError=true',flush=True)
    if {str(f.relative_to(HERE)) for f in HERE.rglob('*.lean')} != set(EXPECTED):
        raise SystemExit('Check Lean manifest.')
    if {str(f.relative_to(HERE)) for f in HERE.rglob('check*.py')} != set(TESTS):
        raise SystemExit('Check script manifest.')
    total=0
    for name, expected in EXPECTED.items():
        print(f'\n[{name}]',flush=True)
        f=HERE/name
        if re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b',f.read_text()):
            raise SystemExit(f'Review proof token in {name}.')
        if len(re.findall(r"^theorem ",f.read_text(),re.M)) != expected:
            raise SystemExit(f"Check theorem count in {name}.")
        out=execute([LEAN,'--trust=0','-DwarningAsError=true',f.name],f.parent,env)
        print(out.strip(),flush=True)
        count=check_audit(out,[f])
        if count!=expected:
            raise SystemExit(f'Unexpected axiom report count in {name}.')
        total+=count
    for name in TESTS:
        f=HERE/name
        print(f'\n[{name}]',flush=True)
        print(execute([sys.executable,'-B',f.name],f.parent,env).strip(),flush=True)
    print(f'\nPASS: {len(EXPECTED)} Lean files, {total} standard-only axiom reports, '
          f'{len(TESTS)} exact calculation scripts.')


if __name__=='__main__':
    main()
