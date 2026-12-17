"""Run from the Lean project root. The project must already have mathlib."""
from pathlib import Path
import subprocess, re, tempfile, sys
def command(*args):
    return subprocess.run(list(args), check=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True).stdout
print(command("lake","env","lean","--version").strip(),flush=True)
total = 0
for stem in ['Tree','Cycle']:
    src=Path(stem+'.lean').read_text()
    if re.search(r'^\s*(axiom|sorry|admit)\b',src,re.M): raise ValueError(stem)
    stack=[]
    names=[]
    for line in src.splitlines():
        if line.startswith("namespace "): stack.append(line.split()[1])
        if line.startswith("end ") and stack and line.split()[1]==stack[-1]: stack.pop()
        m=re.match(r"^(?:theorem|lemma) ([a-zA-Z_0-9']+)",line)
        if m: names.append(".".join(stack+[m.group(1)]))
    print("\n"+stem+".lean",len(names),"theorems / lemmas",flush=True)
    with tempfile.NamedTemporaryFile('w',suffix='.lean',prefix='Check',dir='.') as file:
        file.write(src+'\n'+'\n'.join('#print axioms '+n for n in names)+'\n')
        file.flush()
        try:
            out=command("lake","env","lean",Path(file.name).name)
        except subprocess.CalledProcessError as err:
            print(err.stdout); raise
        print(out,flush=True)
        for name in names:
            if "'"+name+"' " not in out: raise ValueError('missed '+name)
        for part in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',out):
            if set(a.strip() for a in part.split(','))-{'propext','Classical.choice','Quot.sound'}:
                raise ValueError(part)
        if 'warning:' in out or 'sorryAx' in out: raise ValueError('Check diagnostics')
    total+=len(names)
print("PASS:",total,"named theorems and lemmas, 2 modules. No extra axioms reported.")
