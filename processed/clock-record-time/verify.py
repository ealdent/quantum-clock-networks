"""Run with Python 3.10+, NumPy and Lean 4.24.0. No downloads or builds."""
from pathlib import Path
import os
import re
from shutil import which
import subprocess
import sys

HERE=Path(__file__).resolve().parent
CACHE=HERE.parents[1]/'papers/cycle-obstruction/formal/.lake/packages'

def main():
    if not __debug__ or sys.version_info<(3,10):
        raise SystemExit("Use Python 3.10+ with assertions enabled")
    import numpy
    lean=which(os.environ.get('LEAN','lean'))
    if lean is None:
        raise SystemExit("Set LEAN to the pinned executable")
    paths=sorted(CACHE.glob('*/.lake/build/lib/lean'))
    if not paths:
        raise SystemExit("Need the repository cycle-obstruction Mathlib build")
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),PYTHONDONTWRITEBYTECODE='1')
    def call(*args):
        result=subprocess.run(args,cwd=HERE,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(result.stdout,end='',flush=True)
        result.check_returncode()
        return result.stdout
    print("Python",sys.version.split()[0],"NumPy",numpy.__version__)
    assert "version 4.24.0," in call(lean,'--version')
    all_names=set()
    for file in ['Exchange.lean','Record.lean','Clock.lean','Geometry.lean']:
        print(file,flush=True)
        source=(HERE/file).read_text()
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',source)
        expected=re.findall(r'^#print axioms (\S+)',source,re.M)
        assert len(re.findall(r'^theorem ',source,re.M))==len(expected)>0
        log=call(lean,'--trust=0','-DwarningAsError=true',file)
        names=re.findall(r"'([^']+)' does not depend on any axioms",log)
        for name,used in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log):
            assert set(map(str.strip,used.split(',')))<={'propext','Classical.choice','Quot.sound'}
            names.append(name)
        assert sorted(names)==sorted(expected)
        assert not all_names.intersection(names)
        all_names.update(names)
    for file in ['check_record.py','check_clock.py']:
        print(file,flush=True)
        call(sys.executable,'-B',file)
    print(f'PASS: 4 Lean files, {len(all_names)} audited declarations and 2 numerical scripts')

if __name__=='__main__':
    main()
