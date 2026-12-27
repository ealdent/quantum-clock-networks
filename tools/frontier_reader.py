"""Resolve each post-paper artifact to an experiment, a checked proof or a complete note."""
import csv
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import html
import json
from pathlib import Path
import re
import subprocess

from scan_proofs import inventory
from verify_frontiers import GROUPS, OUT, ROOT, SOURCES, digest, files, check_runs, location

LABELS = {"clock-emergence": "Order without dates", "internal-observer": "Choice and audit",
          "observer-arrow": "Records and return paths", "black-hole-time": "A first tick",
          "jt-clock-review": "The geometric clock", "jt-observer": "Detecting dephasing",
          "jt-autonomy": "Autonomous comparisons", "jt-memory": "Writing a memory",
          "jt-classical": "Keeping a record", "jt-capacity": "Limits on reading",
          "curve-information": "Information in signals",
          "clock-record-time": "What the reader selects", "path-capacity": "Optimal signal paths",
          "time-gauge": "Order and the choice of frame", "programmable-measurements": "Programming a detector",
          "signal-information": "Overlap and information"}


# Register each proof-bearing study once for the reader and the source checker.
INTERVENTIONS = (
    ("PASSAGE.md", "review/passage"), ("CONTACT.md", "review/contact"),
    ("RELAY.md", "review/relay"), ("PAIRING.md", "review/pairing"),
    ("RETURN.md", "review/return"), ("CARRIER.md", "review/carrier"),
    ("LINK_RECORDS.md", "review/links"), ("PULSES.md", "review/pulses"),
    ("VISIBILITY.md", "review/visibility"), ("COPIES.md", "review/copies"),
    ("DECISION.md", "review/decision"), ("OUTSIDE.md", "review/outside"),
    ("PHASE_COST.md", "review/register"), ("PATTERN.md", "review/pattern"),
    ("BUDGET.md", "review/budget"), ("INSIDE.md", "review/inside"),
    ("SIX_INPUTS.md", "review/sixinputs"), ("FILTERS.md", "review/filters"),
    ("AUDIT.md", "review/audit"), ("RENEW.md", "review/renew"),
    ("EVIDENCE.md", "review/evidence"), ("ACCURACY.md", "review/accuracy"),
    ("MEMORIES.md", "review/memories"), ("SHARED.md", "review/shared"),
    ("QUESTIONS.md", "review/questions"), ("NEAREST.md", "review/nearest"),
    ("FRONTIER.md", "review/frontier"), ("DESIGN.md", "review/design"),
)

REVIEWS = {OUT / filename: route for filename, route in (
    ("REVIEW.md", "review"), ("CLOCK_PRIORITY.md", "review/clocks"),
    ("SIGNAL_PRIORITY.md", "review/signals"), ("PROGRAMMING.md", "review/programming"),
    ("EARLIER_PROBLEMS.md", "review/problems"), ("FRAME_ORDER.md", "review/frames"),
    ("READERS.md", "review/readers"),
    ("BINARY.md", "review/binary"),
    ("PATHS.md", "review/paths"), ("QUBIT.md", "review/qubit"),
    ("ORBIT.md", "review/orbit"), ("STATIONARY_ORBIT.md", "review/stationary"),
    ("DATE_BIT.md", "review/datebit"), ("KEPT_READINGS.md", "review/kept"),
    ("MIXED.md", "review/mixed"), ("SIZE_TIME.md", "review/size"),
    *INTERVENTIONS,
)}


def route(key, runs):
    if key.endswith(".md"):
        return "note/" + key
    if key in runs:
        return "check/" + key.removesuffix(".py")
    return "source/" + location(key).relative_to(ROOT).as_posix()


def render_note(source, p, paths, runs):
    # Preserve the input verbatim alongside the reflow. Raw HTML and raw TeX
    # commands are disabled. Only local, validated targets and HTTPS links survive.
    text = re.sub(r"\{\\rm\s+([^{}]+)\}", r"{\\mathrm{\1}}", source)
    text = re.sub(r"\\tag\{([^{}]+)\}", r"\\qquad(\1)", text)
    result = subprocess.run(["pandoc", "--sandbox", "-f", "markdown-raw_html-raw_tex+tex_math_dollars",
                             "-t", "html5", "--math-method=mathml", "--wrap=none", "--syntax-highlighting=none"],
                            input=text, capture_output=True, text=True, check=True)
    if result.stderr:
        raise ValueError(f"{p}: {result.stderr[:500]}")
    body = re.sub(r"^<h1[^>]*>.*?</h1>\s*", "", result.stdout, count=1)
    body = re.sub(r' id="[^"]+"', '', body)
    def target(m):
        href = html.unescape(m[1])
        if href.startswith("https://"):
            return m[0]
        base, _, fragment = href.partition("#")
        dest = (p.parent / base).resolve() if base else p
        if not dest.is_relative_to(ROOT) or not dest.is_file():
            raise ValueError(f"Unresolved note link: {p} {href}")
        if dest in REVIEWS:
            new = "#" + REVIEWS[dest]
        elif dest == ROOT / "explainer/index.html" and fragment:
            new = "#" + fragment
        elif dest.is_relative_to(SOURCES) and dest.relative_to(SOURCES).as_posix() in paths:
            new = "#" + route(dest.relative_to(SOURCES).as_posix(), runs)
            if fragment:
                new += "?section=" + fragment
        else:
            new = "../" + dest.relative_to(ROOT).as_posix()
            if fragment:
                new += "#" + fragment
        return 'href="' + html.escape(new, quote=True) + '"'
    body = re.sub(r'href="([^"]+)"', target, body)
    if re.search(r'<(?:embed|script|object|img|iframe|form|style|h1)\b| (?:on\w+|src)=', body, re.I):
        raise ValueError(f"Unexpected markup in {p}")
    return body


def reviews(paths, runs):
    for path, key in REVIEWS.items():
        source = path.read_text()
        body = render_note(source, path, paths, runs)
        if key == "review":
            report = inventory()
            _, files, entries, names, *_ = report.splitlines()[-1].split("\t")
            body += (f'<details class="proof-scan"><summary>Scan totals · {int(names):,} distinct names, '
                     f'{int(entries):,} entries, {int(files):,} files</summary>'
                     '<p>Each name counts once in inventory order. Tags overlap and describe '
                     'name patterns only. The totals omit unindexed drafts.</p>'
                     f'<pre>{html.escape(report)}</pre></details>')
        yield dict(route=key, title=source.splitlines()[0].removeprefix("# "),
                   source=source, html=body,
                   path=path.relative_to(ROOT).as_posix())


def include(data):
    paths = files()
    sha = {k:h for h,k in (line.split("\t") for line in (OUT/"sources.tsv").read_text().splitlines())}
    if {k:digest(p) for k,p in paths.items()} != sha:
        raise ValueError("Supplement sources changed. Verify before rebuilding the guide.")
    runs = json.loads((OUT/"checks.json").read_text())
    check_runs(paths, runs)
    data["reviews"] = list(reviews(paths, runs))
    groups = {g["id"]:g for name in ("observers", "gravity", "signals", "readings", "frames")
              for g in json.loads((OUT/(name+".json")).read_text())}
    data["frontiers"] = [groups[k] for k in GROUPS]
    data["replayed"] = sum(json.loads((OUT/"replay.json").read_text())["logical"].values())
    mapped = {}
    for g in data["frontiers"]:
        key = g["id"]
        g["short"] = LABELS[key]
        g["route"] = key
        for n, study in enumerate(g["experiments"], 1):
            folder = Path(key) / study["dir"]
            study["route"] = f"case/{key}/{n}"
            names = study.pop("files", None)
            selected = [k for k in paths if Path(k).parent == folder and
                        (names is None or Path(k).name in names)]
            if names is not None and set(names) != {Path(k).name for k in selected}:
                raise ValueError((study["route"], names, selected))
            for extension in study.pop("extensions", []):
                k = f"{key}/extensions/{extension}"
                if k not in paths:
                    raise ValueError("Missing extension: " + k)
                selected.append(k)
            for k in selected:
                if k in mapped:
                    raise ValueError("Duplicate assignment: " + k)
                mapped[k] = study
            study["items"] = [route(k,runs) for k in selected]
        extra = [k for k in paths if k.startswith(key+"/") and k not in mapped]
        for k in extra:
            if Path(k).parent != Path(key) or Path(k).name not in {
                    "README.md", "verify.py", "lean-toolchain", "verification.txt"}:
                raise ValueError("Unmapped artifact: " + k)
        g["items"] = [route(k,runs) for k in extra]
        g["overview"] = route(key+"/README.md",runs)
    inv = defaultdict(list)
    with (OUT/"lean.tsv").open() as src:
        for r in csv.DictReader(src, delimiter="\t"):
            inv[r["source"]].append([r["declaration"],int(r["start"]),int(r["end"]),
                r["axioms"],r["signature"].replace("\\n","\n"),[] if r["uses"]=="-" else r["uses"].split(",")])
    data["notes"] = []
    names = {d[0] for ds in inv.values() for d in ds}
    for g in data["frontiers"]:
        for study in g["experiments"]:
            for name in re.findall(r"\b[A-Z]\w*(?:\.[\w']+)+", study["lean"]):
                if not name.endswith((".md", ".lean", ".py")) and name not in names:
                    raise ValueError(f"Missing Lean result in {study['route']}: {name}")
    for k,p in paths.items():
        book = k.split("/")[0]
        study = mapped.get(k,groups[book])
        src = p.read_text()
        entry = dict(book=book, path=p.relative_to(ROOT).as_posix(), source=src,
                     route=route(k,runs), parent=study["route"])
        scope = dict(pages=[], case=study["route"], title=study["title"])
        if p.suffix == ".lean":
            # This entry point contains only imports and #print commands.
            declarations = [] if k == "signal-information/Main.lean" else inv.pop(entry["path"])
            entry.update(scope=dict(scope,checked=study["lean"],outside=study["limits"]),
                         declarations=declarations)
            data["modules"].append(entry)
        elif k in runs:
            entry.update(scope=dict(scope,purpose=study["title"]), output=runs[k])
            data["checks"].append(entry)
        elif p.suffix == ".md":
            entry["title"] = src.splitlines()[0].removeprefix("# ")
            data["notes"].append(entry)
        else:
            data["support"].append(entry)
    if inv:
        raise ValueError("Unmapped Lean modules")
    def render(note):
        note["html"] = render_note(note["source"],ROOT/note["path"],paths,runs)
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(render,data["notes"]))
