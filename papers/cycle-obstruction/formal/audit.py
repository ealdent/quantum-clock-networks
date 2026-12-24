"""Run from the Lean project root after fetching the pinned Mathlib cache."""
from pathlib import Path
import re
import subprocess
import tempfile


MODULES = ("Tree", "Cycle", "Readout")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def code_only(src):
    """Mask line comments, nested block comments and ordinary strings, keeping line numbers."""
    tokens = re.compile(r'--[^\n]*|"(?:\\.|[^"\\])*"|/-')
    blocks = re.compile(r"/-|-/")
    start = 0
    while match := tokens.search(src, start):
        yield src[start:match.start()]
        end = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                marker = blocks.search(src, end)
                if not marker:
                    raise ValueError("Unclosed block comment")
                depth += 1 if marker[0] == "/-" else -1
                end = marker.end()
        yield " " + "\n" * src.count("\n", match.start(), end)
        start = end
    yield src[start:]


def declarations(src):
    """Read the named theorems and lemmas in this project's namespace style."""
    stack = []
    names = []
    for number, line in enumerate("".join(code_only(src)).splitlines(), 1):
        if token := re.search(r"\b(axiom|sorry|sorryAx|admit)\b", line):
            raise ValueError(f"Forbidden {token[0]} on line {number}")
        words = line.split()
        if not words:
            continue
        if words[0] == "namespace":
            stack.append(words[1])
        elif words[0] == "end" and stack and words[1:] == stack[-1:]:
            stack.pop()
        elif match := re.search(r"\b(?:theorem|lemma)\s+([\w'.]+)", line):
            names.append(".".join([*stack, match[1]]))
    if not names:
        raise ValueError("No named theorems or lemmas found")
    return names


def check_output(names, out):
    if "warning:" in out or "sorryAx" in out:
        raise ValueError("Check Lean diagnostics")
    reports = re.findall(
        r"^'(.+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",
        out, re.M,
    )
    if [name for name, _ in reports] != names:
        raise ValueError("Expected one axiom report per declaration, in source order")
    for name, deps in reports:
        extra = {a.strip() for a in deps.split(",") if a.strip()} - ALLOWED
        if extra:
            raise ValueError(f"{name} depends on unexpected axioms {sorted(extra)}")


def lean(arg):
    result = subprocess.run(
        ["lake", "env", "lean", arg], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
    )
    print(result.stdout.rstrip(), flush=True)
    result.check_returncode()
    return result.stdout


def main():
    lean("--version")
    total = 0
    for stem in MODULES:
        src = Path(stem + ".lean").read_text(encoding="utf-8")
        names = declarations(src)
        print(f"\n{stem}.lean {len(names)} theorems / lemmas", flush=True)
        with tempfile.NamedTemporaryFile(
            "w", suffix=".lean", prefix="Check", dir=".", encoding="utf-8"
        ) as file:
            file.write(src + "\n")
            for name in names:
                file.write(f"#print axioms {name}\n")
            file.flush()
            check_output(names, lean(Path(file.name).name))
        total += len(names)
    print(f"PASS: {total} named theorems and lemmas, {len(MODULES)} modules. No extra axioms reported.")


if __name__ == "__main__":
    main()
