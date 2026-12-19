#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
"$LEAN" --version
for f in *.lean; do
  echo "Checking $f"
  "$LEAN" -DwarningAsError=true "$f"
done
python3 - <<'PY'
import pathlib,re
names=0
for p in sorted(pathlib.Path('.').glob('*.lean')):
 s=p.read_text()
 assert not re.search(r'\b(sorry|admit|unsafe)\b|^axiom\s',s,re.M),p
 ts=set(re.findall(r'^theorem (\w+)',s,re.M))
 audits=set(re.findall(r'^#print axioms (\w+)',s,re.M))
 assert not ts-audits,(p,ts-audits)
 print(p,len(ts),'theorems and',len(audits),'audits')
 names+=len(ts)
print(names,'theorem declarations')
PY
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for f in *_checks.py; do
  echo "Running $f"
  python3 -Werror "$f"
done
