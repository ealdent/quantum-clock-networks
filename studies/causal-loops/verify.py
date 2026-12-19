"""Run from this directory. Use LEAN=/path/to/lean if needed."""
import tempfile, subprocess, sys, os, re, shutil
from pathlib import Path
root = Path(__file__).resolve().parent
lean = shutil.which(os.environ.get("LEAN","lean"))
if not lean: raise SystemExit("Lean not found. Set LEAN to the Lean 4.24.0 executable.")
lean = str(Path(lean).absolute())
print(subprocess.check_output([lean,"--version"],text=True).strip())
if sys.flags.optimize: raise SystemExit("Python assertions must be enabled.")
with tempfile.TemporaryDirectory() as tmp:
    env = dict(os.environ, LEAN_PATH=tmp, OPENBLAS_NUM_THREADS="1")
    total=0
    for src in sorted(root.glob("*.lean")):
        source = src.read_text()
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b",source)
        ns = re.search(r"^namespace (\S+)",source,re.M).group(1)
        names = re.findall(r"^(?:private )?theorem (\w+)",source,re.M)
        assert len(names) and len(names)==len(set(names))
        assert source.count("end "+ns)==1
        print(src.name, len(names), "theorems")
        out=Path(tmp)/src.name
        out.write_text(source.replace("end "+ns,"".join("#print axioms "+s+"\n" for s in names)+"end "+ns))
        p=subprocess.run([lean,"-DwarningAsError=true","-o",out.stem+".olean",out.name],cwd=tmp,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(p.stdout.strip())
        p.check_returncode()
        deps=re.findall(r"depends on axioms: \[([^\]]+)\]",p.stdout)
        assert len(deps)+p.stdout.count("does not depend on any axioms")==len(names)
        for dep in deps:
            assert set(x.strip() for x in dep.split(",")) <= {"propext","Classical.choice","Quot.sound"}
        total+=len(names)
    print(f"Lean audit passed for {total} theorem declarations (including helpers).")
    for src in sorted(root.glob("check_*.py")):
        print(src.name,flush=True)
        subprocess.run([sys.executable,str(src)],env=env,cwd=tmp,check=True)
