"""Run either or both verification suites in a temporary workspace."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

root=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument("--only",choices=["lean","python"])
ap.add_argument("--skip-spectrum",action="store_true")
ap.add_argument("--save",type=Path)
args=ap.parse_args()
out={}
env=dict(os.environ,OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1")
def cmd(argv,wd=root):
    r=subprocess.run(argv,cwd=wd,capture_output=True,text=True,env=env)
    if r.returncode: raise RuntimeError(r.stdout+r.stderr)
    return r.stdout

def checklean(tmp):
    exe=shutil.which(os.environ.get("LEAN","lean"))
    if not exe: raise SystemExit("Put lean 4.24.0 on PATH or set LEAN to its absolute path")
    exe=os.path.abspath(exe)
    env["LEAN_PATH"]=str(tmp)
    (tmp/"lean-toolchain").write_text((root/"lean-toolchain").read_text())
    version=cmd([exe,"--version"],tmp).strip()
    results={}
    allowed={"propext","Quot.sound","Classical.choice"}
    for f in sorted(root.glob("*.lean"),key=lambda f:(f.name=="Certification.lean",f.name)):
        s=f.read_text()
        assert not re.search(r'(?m)^\s*(?:axiom|opaque|unsafe)\s|\b(sorry|admit|native_decide)\b',s)
        ns=re.findall(r"^namespace (\w+)",s,re.M)
        assert len(ns)==1
        n=ns[0]
        names=re.findall(r"^(?:private )?theorem\s+([\w']+)",s,re.M)
        assert names and len(names)==len(set(names))
        before,after=s.rsplit("end "+n,1)
        assert not after.strip()
        (tmp/f.name).write_text(before+"\n"+"\n".join("#print axioms "+x for x in names)+"\nend "+n+"\n")
        audit=cmd([exe,"-DwarningAsError=true","-o",f.stem+".olean",f.name],tmp)
        lines=audit.strip().splitlines()
        assert len(lines)==len(names),audit
        data={}
        for name,line in zip(names,lines):
            if "does not depend on any axioms" in line: deps=[]
            else:
                m=re.search(r'depends on axioms: \[([^\]]*)\]',line)
                assert m,line
                deps=m[1].split(", ")
            assert set(deps)<=allowed,line
            data[n+"."+name]=deps
        results[f.name]={"sha256":hashlib.sha256(s.encode()).hexdigest(),"declarations":len(names),"axioms":data}
        print(f.name,len(names),flush=True)
    count=sum(item["declarations"] for item in results.values())
    print("Lean declarations",count,flush=True)
    return dict(version=version,count=count,files=results)
if args.only!="python":
    with tempfile.TemporaryDirectory() as tmp: out["lean"]=checklean(Path(tmp))
if args.only!="lean":
    assert __debug__, "do not disable Python assertions"
    out["python"]=dict(version=sys.version)
    for script in ["autonomous","fields","quantum","stationary","cycles","graphs","pathcheck"]:
        extra=["--skip-spectrum"] if args.skip_spectrum and script=="pathcheck" else []
        out["python"][script]=json.loads(cmd([sys.executable,script+".py"]+extra))
        print(script,"passed",flush=True)
if args.save: args.save.write_text(json.dumps(out,indent=2)+"\n")
