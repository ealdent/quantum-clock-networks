#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
export OPENBLAS_NUM_THREADS=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for f in *_checks.py
do
  python3 -Werror "$f" > "$work/result"
  diff -u "$(basename "$f" .py).txt" "$work/result"
  printf '%s passed\n' "$f"
done
for f in *.lean
do
  lean -DwarningAsError=true "$f" >> "$work/lean.txt"
done
diff -u lean.txt "$work/lean.txt"
test "$(wc -l < "$work/lean.txt")" -eq 101
if grep -q 'sorryAx' "$work/lean.txt"; then exit 1; fi
echo "All 101 axiom reports reproduced."
