from pathlib import Path
import sys, os, re, subprocess, shutil
here = Path(__file__).resolve().parent
os.chdir(here)
cache = here.parents[1]/"papers/cycle-obstruction/formal/.lake/packages"
os.environ['LEAN_PATH'] = os.pathsep.join(map(str,sorted(cache.glob('*/.lake/build/lib/lean'))))
lean = os.environ.get("LEAN") or shutil.which("lean")
if not lean or not __debug__:
    raise SystemExit("Provide LEAN and use enabled assertions")
def run(cmd):
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(p.stdout.strip(),flush=True)
    p.check_returncode()
    return p.stdout
assert 'version 4.24.0,' in run([lean,'--version'])
num = 0
for file in sorted(here.glob('*.lean')):
    print(file.name,flush=True)
    source = file.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',source)
    out = run([lean,'--trust=0','-DwarningAsError=true',file.name])
    found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out)
    assert len(found) == source.count("#print axioms ") > 0
    assert {n.split('.')[-1] for n,_ in found} == set(re.findall(r'^theorem (\w+)',source,re.M))
    for name,deps in found:
        assert {x.strip() for x in deps.split(",")} <= {"propext","Classical.choice","Quot.sound"}
    num += len(found)
print('Audited declarations:',num)
run([sys.executable,'-B','certificate.py'])
