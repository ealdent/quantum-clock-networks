"""Read only the checkout's existing Mathlib, build missing oleans in temporary storage."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PACKAGES = HERE.parents[2] / 'papers/cycle-obstruction/formal/.lake/packages'
LEAN = os.environ.get('LEAN', 'lean')


def run(scratch: Path):
    paths = sorted(PACKAGES.glob('*/.lake/build/lib/lean'))
    if not paths:
        raise SystemExit('Missing Mathlib cache. Run in a Lake project with mathlib 4.24 instead.')
    mathlib = PACKAGES / 'mathlib'
    cache = mathlib / '.lake/build/lib/lean'
    overlay = scratch / 'imports'
    if not overlay.exists():
        shutil.copytree(cache / 'Mathlib', overlay / 'Mathlib', copy_function=os.symlink,
                        ignore=lambda d, files: [f for f in files if f.endswith(('.trace', '.hash', '.ilean'))])
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(map(str, [overlay, *paths]))
    seen = set()

    def load_imports(path: Path):
        for line in path.read_text().splitlines():
            if not line.startswith('import Mathlib.'):
                continue
            name = line.split()[1]
            if name in seen:
                continue
            seen.add(name)
            stem = Path(*name.split('.'))
            out = (overlay / stem).with_suffix('.olean')
            if out.exists():
                continue
            source = stem.with_suffix('.lean')
            load_imports(mathlib / source)
            out.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run([LEAN, '-o', out, source], cwd=mathlib, env=env, check=True)

    for path in sorted(HERE.glob('*.lean')):
        load_imports(path)
        subprocess.run([LEAN, '--trust=0', '-DwarningAsError=true', path.name], cwd=HERE, env=env, check=True)


if __name__ == '__main__':
    with TemporaryDirectory(dir=HERE) as tmp:
        run(Path(tmp))
