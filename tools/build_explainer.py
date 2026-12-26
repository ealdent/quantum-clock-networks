"""Generate the offline reader from the local manuscripts and the Lean audit."""
from __future__ import annotations

import argparse
import base64
import csv
from collections import defaultdict
from html import escape
import json
from pathlib import Path
import re
from runpy import run_path
import subprocess

import frontier_reader
from verify import ROOT, AUDIT, DIRECTION, checks, integrity, proofs, reference

OUT = ROOT / "explainer"
# The two pairs of companions share packages and reference outputs.
BOOKS = {
    "phase": "papers/cycle-obstruction/paper/cycle-obstruction",
    "readout": "papers/ring-readout/paper/ring-readout",
    "cost": "studies/relational-time/Ring_Cost",
    "time": "studies/relational-time/Relational_Time",
    "arrow": "studies/arrow-of-time/Arrow_of_Time",
    "choice": "studies/clock-choice/What_Survives_a_Clock_Change",
    "order": "studies/causal-order/Causal_Order",
    "boundary": "studies/causal-order/Bell_Boundary",
    "loops": "studies/causal-loops/Clocks_and_Causal_Loops",
    "observer": "studies/stationary-observers/Stationary_Observers",
    "feedback": "studies/quantum-feedback/Quantum_Feedback",
    "dimension": "studies/temporal-dimension/Temporal_Dimension",
    "internal": "studies/internal-interventions/Internal_Interventions",
    "direction": "studies/direction-window/direction-window",
}
BY_DIR = {path.split("/")[1]: key for key, path in BOOKS.items()}
BY_DIR["causal-order"] = "order"
BELL_FILES = {"BellPath", "ChargeParity", "CycleWitness", "UnorientedPorts", "Orientation",
              "RecordOrder", "OperationalCuts", "boundary_checks"}


def book(path):
    folder = path.relative_to(ROOT).parts[1]
    if folder == "causal-order" and path.stem in BELL_FILES:
        return "boundary"
    if folder == "formal":
        if path.stem.startswith(("Ring", "check_ring_")):
            return "cost"
        if path.stem != "ClockMatching" and path.stem.startswith(("Clock", "check_clock_")):
            return "time"
        return {"ClockMatching": "choice", "QuantumMatching": "choice"}[path.stem]
    if folder == "relational-time" and path.stem == "ring_algebra":
        return "cost"
    return BY_DIR[folder]


def expanded(path):
    def include(match):
        return expanded(path.with_name(match[1] + ".tex"))
    return re.sub(r"\\input\{([\w-]+)\}", include, path.read_text())


# The manuscripts use one bookmark per page. Preserve the authors' mathematical
# macros but replace page-layout commands with semantic headings and quotations.
HEAD = re.compile(r"\\(?:head|pg|page)\{([\w-]+)\}\{([^{}]+)\}")
START = re.compile(r"\\pdfbookmark\[\d\]\{([^{}]+)\}\{(?:start|answer|front)\}")
LAYOUT = r"""
\newcommand{\sub}[1]{\subsection*{#1}}
\newcommand{\hd}[1]{\subsection*{#1}}
\newcommand{\heading}[1]{\subsection*{#1}}
\newcommand{\capn}[1]{\par\emph{#1}\par}
\newcommand{\point}[1]{\begin{quote}#1\end{quote}}
\newcommand{\take}[1]{\begin{quote}#1\end{quote}}
\newcommand{\boxtext}[1]{\begin{quote}#1\end{quote}}
\newcommand{\smallnote}[1]{\par #1\par}
\newcommand{\source}[3]{\par #1. \href{#2}{#3}}
\newcommand{\result}[1]{\textbf{#1.} }
\newcommand{\refp}[1]{[#1]}
"""


def paper_citations(source, book_id):
    """Keep the original page TeX intact and link citations to the local bibliography."""
    refs = {}
    for page in re.split(r"\\section\*\{QCNpage", source)[1:]:
        n = 1 + int(page.split("}", 1)[0])  # QCNpage markers start at zero.
        for key in re.findall(r"\\bibitem\{(\w+)\}", page):
            if key in refs:
                raise ValueError(f"Repeated reference {key}")
            refs[key] = (n, len(refs) + 1)
    cited = set()

    def cite(m):
        links = []
        for key in m[2].split(","):
            cited.add(key)
            n, i = refs[key]
            links.append(rf"\href{{#page/{book_id}/{n}?cite={i}}}{{{i}}}")
        if m[1]:
            links.append(m[1])
        return "[" + ", ".join(links) + "]"

    source = re.sub(r"\\cite(?:\[([^\]]+)\])?\{([\w,]+)\}", cite, source)
    if set(refs) != cited:
        raise ValueError(f"Check {book_id} bibliography and citations")
    source = re.sub(r"\\(?:begin|end)\{thebibliography\}(?:\{99\})?", "", source)
    return re.sub(r"\\bibitem\{(\w+)\}", lambda m: rf"\textbf{{[{refs[m[1]][1]}]}}", source)


def paper_display(match):
    """Reflow the long displays at mathematical breaks. Keep the TeX tab unmodified."""
    body = re.sub(r"\\tag\{\d+\}", "", match[1]).strip()
    if r"\begin{aligned}" in body:
        # Keep the Bernoulli estimate and the definition by cases on separate rows.
        body = body.replace(r" R_d(a)+", r" &R_d(a)+").replace(r"&=(1-m^2)", r"\\&=(1-m^2)")
        if r"\begin{cases}" in body and r"\qquad" in body:
            body = body.replace(r"\qquad", r"\\")
            body = body.replace("{aligned}", "{gathered}").replace("&=", "=")
    elif r"\qquad" in body and len(body) > 40:
        rows = body.split(r"\qquad")
        if len(rows) == 4:
            rows = [r"\quad".join(rows[:2]), r"\quad".join(rows[2:])]
        body = r"\begin{gathered}" + r"\\".join(rows) + r"\end{gathered}"
    elif body.startswith("D(k)="):
        body = r"\begin{aligned}&" + body.replace("-6[I", r"\\&\quad-6[I") + r"\end{aligned}"
    return r"\[" + body + r"\]"


def mathml(html):
    # The macron Pandoc emits can render as a minus over just one factor.
    # A stretchy overline covers the full conjugated expression in Chromium.
    html = html.replace('<mo accent="true">¯</mo>', '<mo accent="true" stretchy="true">‾</mo>')
    return html.replace(' xmlns="http://www.w3.org/1998/Math/MathML"', "")


def pages(key):
    stem = ROOT / BOOKS[key]
    raw = expanded(stem.with_suffix(".tex"))
    header, title, body = START.split(raw)
    macros = [s for s in header.splitlines() if s.startswith(r"\newcommand")
              and not re.match(r"\\newcommand\{\\(head|sub|heading|take|point|pg|page|hd|running|capn|refp|fig|source|result|boxtext|smallnote|fronttitle|closeproof)\}", s)]
    pieces = HEAD.split(body.split(r"\end{document}")[0])
    sections = [("", title, pieces[0]), *zip(pieces[1::3], pieces[2::3], pieces[3::3])]
    if key == "phase":
        # Paper I spans two pages of related work and two of references
        # without numbered headings for the continuation pages.
        titles = iter(["Related work continued", "References", "References continued"])
        split = []
        for no, heading, text in sections:
            first, *more = re.split(r"\\(?:clearpage|newpage)\b", text)
            split.append((no, heading, first))
            split.extend(("", next(titles), part) for part in more)
        sections = split
    info = subprocess.check_output(["pdfinfo", stem.with_suffix(".pdf")], text=True)
    count = int(re.search(r"^Pages:\s*(\d+)", info, re.M)[1])
    if count != len(sections):
        raise ValueError(f"{key}: {count} PDF pages, {len(sections)} TeX sections")
    source = "\n".join(macros) + LAYOUT + "\n".join(
        r"\section*{QCNpage%d}" % n + "\n" + text for n, (_, _, text) in enumerate(sections))
    source = source.replace(r"\begingroup", "").replace(r"\endgroup", "")
    source = re.sub(r"\\setlength\\\w+\{[^}]+\}", "", source)
    source = re.sub(r"\\fig\{([\w-]+)\}", r"\\includegraphics{\1.pdf}", source)
    if key == "direction":
        source = paper_citations(source.replace(r"\fronttitle", "").replace(r"\closeproof", ""), key)
        source = re.sub(r"\\\[(.*?)\\\]", paper_display, source, flags=re.S)
    else:
        source = re.sub(r"\\tag\{(\d+)\}", r"\\qquad(\1)", source)
        if key == "phase":
            source = paper_citations(source, key)
            # Strip only the bibliography's layout commands. Keep its note
            # about the cited versions and start each item in a new paragraph.
            source = re.sub(r"^\\(?:pdfbookmark|renewcommand\{\\refname\}|setlength\{|raggedright\\interlinepenalty).*",
                            "", source, flags=re.M)
            source = source.replace(r"\item[]\hspace*{-\leftmargin}", "")
            source = source.replace(r"{\sffamily\large\bfseries\color{sea}References continued}", "")
            source = re.sub(r"\\textbf\{\[(\d+)\]\}", r"\n\n\\textbf{[\1]}", source)
    source = re.sub(r"\{\\rm\s+([^{}]+)\}", r"{\\mathrm{\1}}", source)
    result = subprocess.run(["pandoc", "--sandbox", "-f", "latex", "-t", "html5",
                             "--math-method=mathml", "--wrap=none"], input=source, text=True,
                            capture_output=True)
    if result.stderr:
        raise ValueError(f"{key}: {result.stderr}")
    result.check_returncode()
    html = re.split(r'<h1[^>]*>QCNpage\d+</h1>', result.stdout)
    if len(html) != count + 1 or html[0].strip():
        raise ValueError(f"{key}: unexpected page boundaries, {len(html)-1}/{count} {html[0][:150]}")
    return [(no, heading, text.strip(), h.strip())
            for (no, heading, text), h in zip(sections, html[1:])]


def chapter(key, descriptions):
    stem = ROOT / BOOKS[key]
    result = []
    for no, heading, text, html in pages(key):
        labels = []

        def figure(m):
            source = stem.with_name(m[1])
            alt = descriptions.pop((key, source.stem))
            words = subprocess.check_output(["pdftotext", "-raw", str(source), "-"], text=True)
            labels.append(dict(alt=alt, text=" · ".join(words.strip().splitlines())))
            png = subprocess.check_output(["pdftoppm", "-png", "-singlefile", "-scale-to",
                                           "1240", str(source)])
            img = base64.b64encode(png).decode("ascii")
            return (f'<a class="figure" href="../{source.relative_to(ROOT)}">'
                    f'<img alt="{escape(alt, quote=True)}" src="data:image/png;base64,{img}"></a>')

        html = re.sub(r'<embed src="([\w-]+\.pdf)"[^>]*>', figure, html)
        html = re.sub(r' id="[^"]+"', "", html)
        html = html.replace("2026PRIVATE DRAFT", "2026 · PRIVATE DRAFT")
        html = html.replace("Jason Adams<span>", "Jason Adams <span>")
        html = html.replace(' style="color: sea"', "")
        html = mathml(html)
        if key in {"direction", "phase"}:
            html = re.sub(r'<p><strong>\[(\d+)\]</strong>', r'<p data-cite="\1"><strong>[\1]</strong>', html)
        if key == "direction":
            displays = re.findall(r"\\\[(.*?)\\\]", text, re.S)
            if html.count('display="block"') != len(displays):
                raise ValueError(f"Missing display math on direction page {no}")
            def number(_):
                tag = re.search(r"\\tag\{(\d+)\}", displays.pop(0))
                return 'display="block"' + (f' data-tag="{tag[1]}"' if tag else "")
            html = re.sub(r'display="block"', number, html)
        if re.search(r'<(?:embed|script|object|iframe|form)\b|(?:src|href)="(?!https://|\.\./|data:image/png|#page/(?:direction|phase)/\d+\?cite=\d+")', html):
            raise ValueError(f"Unexpected markup in {key} §{no}")
        result.append(dict(section=no, title=heading, tex=text, html=html, figures=labels))
    return result


def file_entry(path):
    return dict(book=book(path), path=str(path.relative_to(ROOT)), source=path.read_text())


def mapped_files(paths, table, column):
    """Require an explicit link between every proof or check and its manuscript."""
    with (OUT / "src" / table).open() as f:
        scope = {}
        for row in csv.DictReader(f, delimiter="\t"):
            key = row.pop("study"), row.pop(column)
            if key in scope:
                raise ValueError(f"Duplicate scope for {key}")
            row["pages"] = [int(n) for n in row["pages"].split(",")]
            scope[key] = row
    for path in paths:
        entry = file_entry(path)
        entry["scope"] = scope.pop((entry["book"], path.stem))
        yield path, entry
    if scope:
        raise ValueError(f"Unused scope notes: {list(scope)}")


def modules():
    named = defaultdict(list)
    with AUDIT.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            named[row["source"]].append([row["declaration"], int(row["start"]),
                                          int(row["end"]), row["axioms"],
                                          row["signature"].replace("\\n", "\n"),
                                          [] if row["uses"] == "-" else row["uses"].split(",")])
    result = []
    for path, entry in mapped_files(proofs(), "proofs.tsv", "module"):
        declarations = named.pop(entry["path"])
        lines = entry["source"].splitlines()
        for name, first, last, *_ in declarations:
            if name.split(".")[-1] not in lines[first - 1] or last > len(lines):
                raise ValueError(f"{name}: audit is stale")
        result.append(dict(**entry, declarations=declarations))
    if named:
        raise ValueError("Removed Lean files in inventory")
    all_names = {d[0] for m in result for d in m["declarations"]}
    for m in result:
        for name, *_, uses in m["declarations"]:
            if not all(dep in all_names and dep != name for dep in uses):
                raise ValueError(f"Invalid proof reference for {name}")
    return result


def direction_index(data):
    """Cross-reference the paper to existing declarations, without duplicating them."""
    manuscript = data["books"]["direction"]
    pages = manuscript["pages"]
    source = ROOT / "studies/direction-window/lean"
    with (source / "inventory.tsv").open() as f:
        available = {r["declaration"] for r in csv.DictReader(f, delimiter="\t")}
    original = {d[0] for m in data["modules"] if m["book"] == "time" for d in m["declarations"]}
    if not available <= original:
        raise ValueError("Direction proofs absent from the audited clock sources")
    entries = {}
    with (source / "theorems.tsv").open() as f:
        for r in csv.DictReader(f, delimiter="\t"):
            name = r.pop("declaration")
            r["pages"] = [int(n) for n in r["pages"].split(",")]
            if name not in available or name in entries or not all(1 <= p <= len(pages) for p in r["pages"]):
                raise ValueError(f"Invalid direction proof link for {name}")
            entries[name] = r
    for i, page in enumerate(pages, 1):
        for label in re.findall(r"\\result\{(\w+ \d+) ", page["tex"]):
            if not any(r["item"] == label and i in r["pages"] for r in entries.values()):
                raise ValueError(f"No Lean links for {label} on paper page {i}")
    manuscript["proofsByName"] = entries
    for c in data["checks"]:
        if c["path"] == "studies/formal/check_clock_delay.py":
            c["directionPages"] = [3, 8, 13, 16, 17, 20, 21, 22]
            break
    else:
        raise ValueError("Missing clock delay experiment")


def numbered_notes(filename):
    source = (ROOT / "studies/formal" / filename).read_text()
    chunks = re.split(r"^## (\d+)\. (.+)$", source, flags=re.M)
    for n, (num, title, body) in enumerate(zip(chunks[1::3], chunks[2::3], chunks[3::3]), 1):
        if int(num) != n:
            raise ValueError(f"Expected consecutive sections in {filename}")
        yield n, title, body


def note(path, n, title, body, *, citations=False):
    md = body.strip().replace("../../explainer/index.html#", "#")
    result = subprocess.run(["pandoc", "--sandbox", "-f", "markdown-raw_html",
                             "-t", "html5", "--math-method=mathml", "--wrap=none"],
                            input=md, text=True, capture_output=True, check=True)
    if result.stderr:
        raise ValueError(f"{path} section {n}: {result.stderr}")
    html = re.sub(r' id="[^"]+"', "", result.stdout.strip())
    html = mathml(html)
    if re.search(r'<(?:embed|script|object|iframe|form|img)\b', html):
        raise ValueError(f"Unexpected markup in {path} section {n}")
    for target in re.findall(r'href="([^"]*)"', html):
        if target.startswith("#"):
            continue
        if not citations or not re.fullmatch(
            r"https://(?:arxiv\.org/(?:abs|pdf)/(?:(?:quant-ph|math|astro-ph)/)?[\d.]+"
            r"|doi\.org/10\.\d+/[\w.-]+|dlmf\.nist\.gov/18\.38"
            r"|galton\.uchicago\.edu/~pmcc/courses/stat306/2017/cumulants\.pdf)", target
        ):
            raise ValueError(f"Unexpected link in {path} section {n}: {target}")
    return dict(n=n, title=title, tex=md, html=html)


def literature():
    filename = "RELATED_WORK.md"
    labels = [("", "Overview"), ("time", "Measurement cost"), ("time", "Reflections"),
              ("time", "Packing"), ("time", "Agreement"), ("time", "Phase cloning"),
              ("cost", "Ring readout"), ("time", "Event timing"), ("time", "Phase readout"),
              ("time", "Orientation"), ("time", "Phase products"), ("time", "Two frequencies"),
              ("time", "Entanglement"), ("time", "Two copies"),
              ("time", "Certain reports"), ("time", "How many copies?"),
              ("time", "Missing phases"), ("time", "Grid design"),
              ("time", "Calibration"), ("time", "Relational time"),
              ("time", "Circle bound"), ("time", "Date counts"), ("time", "Date errors"),
              ("time", "Sharp errors"), ("time", "Pyramids"),
              ("time", "Three ports"), ("time", "Spectral spread"),
              ("time", "Pure records"), ("time", "Words and dates"), ("time", "Collective phase"),
              ("time", "Geometric moments"), ("time", "Chebyshev bound"), ("time", "Unknown source"),
              ("time", "Sign degree"), ("time", "Coin factories"),
              ("time", "Comparison"), ("time", "Relative direction"), ("time", "Short grids"),
              ("time", "Algebra chains"), ("time", "Real predecessor"), ("time", "Calibration and periods"), ("time", "Cycle scores"), ("time", "Continuous delays"),
              ("time", "Reversible records"), ("time", "Local operation"), ("time", "No initial state"),
              ("time", "Memory and passage"), ("time", "Matching records")]
    result = []
    for (book_key, label), (n, title, body) in zip(labels, numbered_notes(filename), strict=True):
        entry = note(filename, n, title, body, citations=True)
        result.append(dict(entry, book=book_key, label=label,
                           route="literature" if n == 1 else f"literature/{n}"))
    return result


def derivation(data, key, filename):
    """Keep extensions separate from the original manuscripts. Require complete coverage."""
    files = {Path(m["path"]).name: m for m in data["modules"] + data["checks"]
             if m["book"] == key and m["path"].startswith("studies/formal/")}
    # Cross-study derivations live in the research guide. Require a
    # direct link there for each file just as for numbered derivations.
    if key == "time":
        for filename_in_guide in ("PASSAGE.md", "CONTACT.md", "RELAY.md", "PAIRING.md", "RETURN.md", "CARRIER.md",
                                  "LINK_RECORDS.md", "PULSES.md", "VISIBILITY.md", "COPIES.md",
                                  "DECISION.md", "OUTSIDE.md", "PHASE_COST.md", "PATTERN.md", "BUDGET.md", "INSIDE.md", "SIX_INPUTS.md", "FILTERS.md", "AUDIT.md", "RENEW.md", "EVIDENCE.md", "ACCURACY.md", "MEMORIES.md", "SHARED.md"):
            study = frontier_reader.OUT / filename_in_guide
            text = study.read_text()
            sources = re.findall(r"#source/studies/formal/(\w+\.lean)\)", text)
            scripts = re.findall(r"#check/time/(\w+)\)", text)
            for name in sources + [stem + ".py" for stem in scripts]:
                files.pop(name)["scope"]["review"] = frontier_reader.REVIEWS[study]
    parts = []
    for n, title, body in numbered_notes(filename):
        article, sources = body.split("\n**Files** ")
        names = re.findall(r"\]\(([\w]+\.(?:py|lean))\)", sources)
        if not names:
            raise ValueError(f"Missing file links in section {n}")
        for name in names:
            files.pop(name)["scope"]["part"] = n
        parts.append(note(filename, n, title, article))
    if files:
        raise ValueError(f"Missing from {filename}: {list(files)}")
    return parts


def decoding():
    """Load only the certified group scores, without importing a search solver."""
    text = reference(ROOT / "studies/formal/check_clock_resolution.py")
    rows = {}
    for name, bits, groups, probability in re.findall(
            r"^(Short|Long) +(\d+) +(\d+) +(0\.\d{7})$", text, re.M):
        key = (name.lower(), int(bits))
        if key in rows or int(groups) != min(745, 2**key[1]) or not .5 <= float(probability) <= 1:
            raise ValueError("Invalid grouping in the time-resolution check")
        rows[key] = float(probability)
    if len(rows) != 22:
        raise ValueError("Expected two schedules with eleven resolutions each")
    return {name: [rows[name, k] for k in range(11)] for name in ("short", "long")}


def direction_filters():
    """The three certified real-linear filters, in ordered-pair notation."""
    pairs = ("01", "13", "30")
    with (ROOT / "studies/formal/clock_direction.tsv").open() as src:
        rows = list(csv.DictReader(src, delimiter="\t"))
    if [int(row["k"]) for row in rows] != list(range(14)):
        raise ValueError("Missing direction samples")
    integers = [[(int(row[f"{pair}_re"]), int(row[f"{pair}_im"])) for row in rows]
                for pair in pairs]
    proof = (ROOT / "studies/formal/ClockLampFilterTable.lean").read_text()
    matrix = proof.split("def weights :", 1)[1].split("def entry", 1)[0]
    checked = [tuple(map(int, xy)) for xy in re.findall(r"\((-?\d+),\s*(-?\d+)\)", matrix)]
    if checked != [z for row in integers for z in row]:
        raise ValueError("Clock direction coefficients differ from the Lean filter")
    return [[[x/10**12, y/10**12] for x, y in row] for row in integers]


def cut_curves():
    """Each row adds one time to the earlier group. Keep the integer clock grid exact."""
    curves = {name: [] for name in ("direct", "reverse", "short", "long", "balanced")}
    for filename in ("clock_cuts.tsv", "clock_balanced.tsv"):
        with (ROOT / "studies/formal" / filename).open() as src:
            for row in csv.DictReader(src, delimiter="\t"):
                t, p, b = (int(row[k]) for k in ("time_1e-8", "mass_1e-9", "bias_1e-9"))
                rows = curves[row.get("schedule", "balanced")]
                if (not 0 < p <= 10**9 or t >= 0 or abs(b) > min(p, 10**9-p)+10
                        or rows and (t <= int(rows[-1][0]) or p <= rows[-1][1])):
                    raise ValueError("Invalid cumulative clock cut")
                rows.append([str(t), p, b])
    for name, rows in curves.items():
        if len(rows) != (746 if name == "balanced" else 745) or rows[-1][1:] != [10**9, 0]:
            raise ValueError("Incomplete chronological schedule")
    return curves


def discrimination():
    """Read the checked false-positive and false-negative rates at each coherence."""
    text = reference(ROOT / "studies/formal/check_clock_mixed_reference.py")
    rows = {}
    pattern = (r"^p1 ([\d.]+) +D +(\d+) +c ([\d.]+) +"
               r"false yes ([\d.]+) +false no ([\d.]+) +risk ([\d.]+)$")
    for row in re.findall(pattern, text, re.M):
        p, d, c, fp, fn, risk = map(float, row)
        key = (p, d, c)
        if key in rows or abs((1-p)*fp+p*fn-risk) > 1e-8:
            raise ValueError(f"Inconsistent clock discrimination output for {key}")
        rows[key] = [fp, fn]
    if len(rows) != 20:
        raise ValueError("Expected 20 discrimination tests")
    return [dict(prior=p, rates={d: [rows[p, d, i/4] for i in range(5)] for d in (2, 19)})
            for p in sorted({p for p, _, _ in rows})]


def archive():
    # The reader links the study draft to its original check_clock_delay.py.
    programs = [p for p in checks() if DIRECTION not in p.parents]
    with (OUT / "src/figures.tsv").open() as f:
        descriptions = {(r["study"], r["figure"]): r["description"]
                        for r in csv.DictReader(f, delimiter="\t")}
    support = sorted(p for p in ROOT.glob("studies/*/*.py")
                     if p not in programs and p.stem in {"model", "figures", "chart", "check"})
    layouts = run_path(str(ROOT / "studies/formal/check_ring_six.py"))["reader_data"]()
    data = dict(
        layouts=layouts,
        clocks=run_path(str(ROOT / "studies/formal/check_clock_graph.py"))["reader_data"](),
        books={k: dict(path=v, pages=chapter(k, descriptions)) for k, v in BOOKS.items()},
        modules=modules(),
        checks=[dict(**entry, output=reference(p))
                for p, entry in mapped_files(programs, "checks.tsv", "program")],
        support=[file_entry(p) for p in support],
        explorers=[file_entry(p) for p in sorted(ROOT.glob("studies/*/*_Explorer.html"))],
        films=[dict(path=str(p.relative_to(OUT).with_suffix("")), captions=p.read_text())
               for p in sorted(OUT.rglob("*.srt"))],
    )
    if descriptions:
        raise ValueError(f"Unused figure descriptions: {list(descriptions)}")
    direction_index(data)
    for module in data["modules"] + data["checks"]:
        count = len(data["books"][module["book"]]["pages"])
        if not all(1 <= n <= count for n in module["scope"]["pages"]):
            raise ValueError(f"Invalid manuscript page for {module['path']}")
    data["clocks"]["discrimination"] = discrimination()
    data["clocks"]["decoding"] = decoding()
    data["clocks"]["cuts"] = cut_curves()
    data["clocks"]["direction"] = direction_filters()
    data["literature"] = literature()
    data["ring"] = derivation(data, "cost", "RING_COST.md")
    data["emergence"] = derivation(data, "time", "EMERGENCE.md")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify without writing")
    args = parser.parse_args()
    integrity()
    data = archive()
    frontier_reader.include(data)
    payload = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("</", r"<\/")
    src = OUT / "src"
    document = (src / "index.html.in").read_text()
    for token, name in [("STYLE", "style.css"), ("GUIDE", "guide.html"),
                        ("CLOCKLAB", "clock-lab.html"), ("CLOCKJS", "clock-lab.js"),
                        ("READER", "reader.js")]:
        document = document.replace("{{" + token + "}}", (src / name).read_text().rstrip())
    frontier_js = "\n".join((src/name).read_text().rstrip()
                            for name in ("frontiers.js", "intervention-labs.js", "overlap-labs.js"))
    document = document.replace("/* INSERT FRONTIERS */", frontier_js)
    declarations = [d for m in data["modules"] for d in m["declarations"]]
    counts = {
        "NOTES": len(data["notes"]),
        "SUPPLEMENT": sum("parent" in m for m in data["modules"]),
        "NEWNAMES": sum(len(m["declarations"]) for m in data["modules"] if "parent" in m),
        "CASES": sum(len(g["experiments"]) for g in data["frontiers"]),
        "RUNS": sum("parent" in c for c in data["checks"]),
        "REPLAYED": data["replayed"],
        "MANUSCRIPTS": len(data["books"]),
        "PAGES": sum(len(b["pages"]) for b in data["books"].values()),
        "MODULES": len(data["modules"]),
        "NAMED": len(declarations),
        "LINKS": sum(len(d[5]) for d in declarations),
        "CHECKS": len(data["checks"]),
        "RING": sum(len(m["declarations"]) for m in data["modules"] if m["book"] == "cost"),
        "PARTS": len(data["ring"]),
        "STEPS": len(data["emergence"]),
        "CLOCKS": sum(len(m["declarations"]) for m in data["modules"]
                      if m["book"] == "time" and m["path"].startswith("studies/formal/")),
        "ADDED": sum(len(m["declarations"]) for m in data["modules"]
                     if m["path"].startswith("studies/formal/")),
        "PURE": sum(d[3] == "-" for d in declarations),
        "PRIVATE": sum(len(re.findall(r"^\s*private (?:lemma|theorem)\s", m["source"], re.M))
                       for m in data["modules"]),
    }
    for token, count in counts.items():
        document = document.replace("{{" + token + "}}", f"{count:,}")
    document = document.replace("{{ARCHIVE}}", payload)
    path = OUT / "index.html"
    if args.check:
        if path.read_text() != document:
            raise SystemExit("The offline explainer is stale. Rebuild it with tools/build_explainer.py.")
    else:
        path.write_text(document)
    print(f'{len(BOOKS)} manuscripts, {sum(len(b["pages"]) for b in data["books"].values())} pages, '
          f'{len(data["modules"])} modules, {sum(len(m["declarations"]) for m in data["modules"])} proofs, '
          f'{len(data["checks"])} checks, {len(data["ring"])} ring proof sections, '
          f'{len(data["emergence"])} clock derivation sections, {len(data["literature"])} literature notes, '
          f'{len(data["explorers"])} explorers, {len(data["films"])} films')


if __name__ == "__main__":
    main()
