"""Build the program-wide index alongside the original offline reader."""
from collections import defaultdict
from html import unescape
import json
from pathlib import Path
import re
import runpy
import subprocess

import record_calculations
from verify import reference

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "explainer"
CENSUS = runpy.run_path(str(ROOT / "studies/emergence-research/verification/census.py"))
AREAS = {
    "pending/time-gauge/gravity/": "Gravitational constraints",
    "pending/time-gauge/": "Clock choice and spacetime",
    "studies/emergence-research/": "Emergence and inference",
    "papers/areal-time/": "Areal time",
    "studies/clock-flow/": "Clock flow",
    "studies/frontiers/": "Studies 15–30",
    "processed/": "Studies 15–30",
    "papers/": "Network and information papers",
    "standalone/": "Standalone copies",
}


def markdown(source):
    html = subprocess.run(["pandoc", "--sandbox", "-f", "markdown-raw_html+tex_math_dollars",
                           "-t", "html5", "--math-method=mathml", "--wrap=none"],
                          text=True, input=source, check=True, capture_output=True).stdout
    if re.search(r'<span class="math (?:inline|display)">\$', html):
        raise ValueError("Pandoc left an unconverted formula in the program guide")

    def relative(m):
        link = unescape(m[1])
        if link.startswith(("https://", "http://", "#")):
            return m[0]
        if link.startswith("explainer/program.html#"):
            return 'href="#' + m[1].split("#", 1)[1] + '"'
        if link == "DISCOVERIES.md" or link.startswith("DISCOVERIES.md#"):
            return 'href="#review' + m[1][len("DISCOVERIES.md"):].replace("#", "/") + '"'
        if not (ROOT / link.split("#")[0]).is_file():
            raise ValueError(f"Missing program link: {link}")
        return 'href="../' + m[1] + '"'

    return re.sub(r'href="([^"]+)"', relative, html)


def summary(text):
    text = re.sub(r'\[([^\]]+)\]\([^)]+\)', r'\1', text)
    text = re.sub(r'\s+', ' ', text.replace('**', '').replace(chr(96), '')).strip()
    if len(text) <= 350:
        return text
    short = text[:350].rsplit(' ', 1)[0]
    return short[:short.rindex('. ')+1] if short.rfind('. ') > 140 else short + '…'


def entries(data):
    # Type, family, title, text, link and optional identifiers.
    for group in data["frontiers"]:
        yield ["Study", "Studies 15–30", group["short"], group["status"], "index.html#"+group["route"]]
        for case in group["experiments"]:
            yield ["Experiment", "Studies 15–30", case["title"],
                   case["finding"] + " " + case["limits"], "index.html#"+case["route"], case["lean"]]
    for kind in ("ring", "emergence"):
        for item in data[kind]:
            yield ["Derivation", "Earlier studies", item["title"], summary(item["tex"].split("\n\n")[0]),
                   f'index.html#{kind}/{item["n"]}']
    programs = {c["path"]: c for c in data["checks"]}
    flow = json.loads((ROOT / "studies/clock-flow/checks.json").read_text())
    recorded = json.loads(record_calculations.ARCHIVE.read_text())
    record_calculations.validate(recorded)
    outputs = {path: entry["output"] for path, entry in recorded.items()}
    outputs.update({"studies/clock-flow/checks/" + name: text for name, text in flow.items()})
    paper_checks = {
        "papers/direction-window/verification/check_clock_delay.py",
        "papers/programmable-measurements/verification/check_programmable.py",
        "papers/signal-information/verification/check_signal_information.py",
    }
    names = defaultdict(dict)
    for path in CENSUS["TABLES"]:
        for file, start, _, row in CENSUS["entries"](path, (ROOT / path).read_bytes()):
            names[file][start] = row["declaration"]
    # Exclude private, untracked notes and build caches. Exports have the root manifest.
    if (ROOT / ".git").exists():
        tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")
    else:
        tracked = [line.split("  ", 1)[1] for line in (ROOT / "SHA256SUMS").read_text().splitlines()]
    paths = [p for p in tracked
             if p.startswith(("studies/", "papers/", "pending/time-gauge/", "processed/", "standalone/"))
             and p.endswith((".md", ".lean", ".lean.in", ".py", "explorer_test.js"))]
    for name in sorted(paths):
        path = ROOT / name
        text = path.read_text()
        url = "../"+name
        family = next((label for prefix, label in AREAS.items() if name.startswith(prefix)),
                      "Earlier studies")
        if name.endswith(".md"):
            heading = re.search(r'^# (.+)', text, re.M)
            body = text[heading.end():] if heading else text
            title = summary(heading[1]) if heading else path.stem
            first = next((p for p in re.split(r'\n\s*\n', body.strip())
                          if len(p) > 65 and not p.startswith(('#', '|', '$', '[', '~~~', '>'))), '')
            links = re.findall(r'\(([^()\s]+(?:\.lean(?:\.in)?|\.py))\)', text)
            yield ["Note", family, title, summary(first), url, ' '.join(dict.fromkeys(links))]
        elif name.endswith((".lean", ".lean.in")):
            if name in names:
                ids = list(names.pop(name).values())
                status = f"{len(ids)} indexed source locations"
            elif name.startswith("pending/time-gauge/"):
                ids = re.findall(r"^#print axioms (\S+)", text, re.M)
                status = f"{len(ids)} axiom report requests"
                # These names are printed in local namespaces, unlike the inventories.
                ids.extend(re.findall(r"^namespace (\S+)", text, re.M))
                extra = []
                reported = {x.split(".")[-1] for x in ids}
                for line in text.splitlines():
                    match = CENSUS["PATTERN"].match(line)
                    if match and (words := line[match.end():].split()):
                        if words[0].split(".")[-1] not in reported:
                            extra.append(words[0])
                if extra:
                    ids.append("\nAdditional names from source text · " + " ".join(extra))
            else:
                ids = re.findall(r"^(?:theorem|lemma) (\S+)", text, re.M)
                status = "Source only · outside the nine tables"
            yield ["Lean", family, path.name, status, url, " ".join(ids)]
        elif name in outputs:
            output = outputs.pop(name)
            title = (path.parent.name + " / " if name.startswith("pending/time-gauge/") else "") + path.name
            yield ["Recorded calculation", family, title, summary(output), url, output]
        elif name in paper_checks:
            output = reference(path)
            yield ["Paper check", family, path.name, summary(output), url, output]
        elif name in programs:
            c = programs.pop(name)
            route = c.get("route", f'check/{c["book"]}/{path.stem}')
            caption = c["scope"].get("purpose") or c["scope"].get("title")
            yield ["Reader check", family, path.name, caption, "index.html#" + route, name]
        else:
            doc = re.search(r'"""(.*?)"""', text, re.S)
            caption = summary(doc[1]) if doc else ""
            yield ["Calculation or tool", family, path.name, caption or "Source and reproduction instructions", url, name]
    if programs:
        raise ValueError(f"Reader checks missing from program: {list(programs)[:3]}")
    if outputs:
        raise ValueError(f"Recorded calculations missing from program: {list(outputs)[:3]}")
    if names:
        raise ValueError(f"Indexed files missing from program: {list(names)[:3]}")


def build(data, check=False):
    overview, papers = (ROOT/"PROGRAM.md").read_text().split("\n## Manuscripts\n")
    rows = list(entries(data))
    template = (OUT/"src/program.html.in").read_text()
    for token, source in (("OVERVIEW", overview), ("PAPERS", "## Manuscripts\n"+papers),
                          ("REVIEW", (ROOT/"DISCOVERIES.md").read_text())):
        template = template.replace("{{"+token+"}}", markdown(source))
    payload = json.dumps(rows, separators=(",", ":"), ensure_ascii=False).replace("</", r"<\/")
    result = template.replace("{{RECORDS}}", payload)
    page = OUT/"program.html"
    if check:
        if page.read_text() != result:
            raise SystemExit("Rebuild the program index with tools/build_explainer.py")
    else:
        page.write_text(result)
    print(f"Program index: {len(rows):,} entries including source files and reader sections.")
