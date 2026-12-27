"""Verify the stationary internal observer studies, using the pinned local cache."""
import os
import re
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
previous = runpy.run_path(str(HERE.parent / 'clock-emergence' / 'verify.py'))
cache, lean = previous['CACHE'], previous['LEAN']
execute, audit = previous['execute'], previous['check_audit']
EXPECTED = {
    'direction/Response.lean': 14, 'direction/Identify.lean': 5,
    'direction/Capacity.lean': 6, 'direction/Retention.lean': 10,
    'direction/Counterfeit.lean': 10, 'direction/Sampling.lean': 6,
    'mediator/Exchange.lean': 20, 'audit/Receipt.lean': 20,
    'choice/Choice.lean': 18, 'choice/Bands.lean': 9,
}
TESTS = ['direction/check.py', 'mediator/check.py', 'audit/check.py', 'choice/check.py']


def main():
    if not __debug__ or sys.version_info < (3,10):
        raise SystemExit('Use Python 3.10+ without optimization.')
    paths = sorted(cache.glob('*/.lake/build/lib/lean'))
    if not lean or not paths:
        raise SystemExit('Need Lean 4.24.0 and the repository Mathlib cache. See README.')
    env = dict(os.environ, LEAN=lean, LEAN_PATH=os.pathsep.join(map(str, paths)),
               PYTHONDONTWRITEBYTECODE='1')
    version = execute([lean,'--version'],HERE,env).strip()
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
        out=execute([lean,'--trust=0','-DwarningAsError=true',f.name],f.parent,env)
        print(out.strip(),flush=True)
        count=audit(out,[f])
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
