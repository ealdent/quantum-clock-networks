"""Verify the JT capacity studies, using the pinned local cache."""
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
    'gravity/Geometry.lean': 5, 'gravity/Entropy.lean': 7,
    'gravity/Transfer.lean': 9, 'gravity/Record.lean': 12, 'gravity/Parity.lean': 4,    'gravity/Spectrum.lean': 7,
    'ticks/Entropy.lean': 8, 'ticks/Guess.lean': 10, 'ticks/Rigidity.lean': 5,
    'stalls/Turns.lean': 8, 'stalls/Counter.lean': 10, 'stalls/Gap.lean': 8,
    'connection/Gap.lean': 9, 'connection/Strain.lean': 8,
}
TESTS = ['gravity/check.py', 'ticks/check.py', 'connection/check.py', 'stalls/check.py']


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
          f'{len(TESTS)} calculation scripts.')


if __name__=='__main__':
    main()
