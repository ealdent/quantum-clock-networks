"""Exercise the generated reader in a real browser, including local-file mode."""
import argparse
import cmath
import csv
import math
import re
from pathlib import Path
from urllib.parse import unquote, urlsplit

from playwright.sync_api import expect, sync_playwright

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / "explainer/index.html"


def scan_routes(page, supplements=False):
    """Render every text view and compare it to the embedded source."""
    for width in (1440, 390, 320):
        page.set_viewport_size({"width": width, "height": 910})
        report = page.evaluate(r"""async ([width, supplements]) => {
          const data = JSON.parse(document.getElementById("archive").textContent);
          const paths = new Map(["overview", "evidence", ...Object.keys(data.books)].map(k => [k, {}]));
          for (const p of data.reviews) {
            paths.set(p.route, {title:p.title, parts:{".tex pre":p.source}});
          }
          for (const p of data.literature) {
            paths.set(p.route, {title:p.title, parts:{".tex pre":p.tex}});
          }
          const code = ".file-bar + pre";
          for (const section of ["ring", "emergence"]) {
            for (const p of data[section]) {
              paths.set(section + "/" + p.n, {title:p.title, parts:{".tex pre":p.tex}});
            }
          }
          for (const [key, book] of Object.entries(data.books)) {
            book.pages.forEach((p, i) => paths.set(`page/${key}/${i+1}`,
              {title:p.title, parts:{".tex pre":p.tex}}));
          }
          paths.set("frontiers", {title:"Can a reading establish a history?"});
          for (const group of data.frontiers) {
            paths.set(group.route, {title:group.title});
            for (const e of group.experiments) paths.set(e.route, {title:e.title});
          }
          for (const n of data.notes) paths.set(n.route, {title:n.title, parts:{".tex pre":n.source}});
          const callers = new Map();
          for (const m of [...data.modules, ...data.support]) {
            const title = m.path.split("/").pop();
            paths.set("source/" + m.path, {title, parts:{[code]:m.source}});
            const lines = m.source.split("\n");
            for (const [name, start, end, , signature, uses] of m.declarations || []) {
              for (const dep of uses) {
                if (!callers.has(dep)) callers.set(dep, []);
                callers.get(dep).push(name);
              }
              paths.set("proof/" + name, {title:name, uses, parts:{
                [code]:lines.slice(start-1, end).join("\n"), ".signature pre":signature}});
            }
          }
          for (const c of data.checks) {
            const title = c.path.split("/").pop();
            paths.set(c.route || `check/${c.book}/${title.split(".")[0]}`, {title,
              parts:{"h2 + pre":c.output, "details pre":c.source}});
          }
          const main = document.querySelector("#content");
          const links = new Set();
          const collect = root => root.querySelectorAll("a").forEach(a => links.add(a.getAttribute("href")));
          collect(document);
          let math = 0, figures = 0, rendered = 0;
          const newViews = new Set(["overview","frontiers","evidence","literature/44","literature/45","literature/46","literature/47","literature/48",
            ...data.emergence.filter(e=>e.n>=743).map(e=>"emergence/"+e.n),
            ...data.modules.filter(m=>!m.parent && m.scope.part>=743).flatMap(m=>
              ["source/"+m.path,...m.declarations.map(d=>"proof/"+d[0])]),
            ...data.reviews.map(p=>p.route),
            ...data.modules.filter(m=>m.scope.review).flatMap(m=>
              ["source/"+m.path,...m.declarations.map(d=>"proof/"+d[0])]),
            ...data.checks.filter(c=>c.scope.review).map(c=>"check/"+c.book+"/"+c.path.split("/").pop().slice(0,-3)),
            ...data.frontiers.map(g=>g.route),
            ...data.modules.filter(m=>m.parent).flatMap(m=>m.declarations.map(d=>"proof/"+d[0]))]);
          for (const [path, check] of paths) {
            if (supplements && !newViews.has(path) && !/^(note|case|source\/processed)\//.test(path)
                && !path.startsWith("check/")) continue;
            if (width === 320 && /^(source|check|proof)\//.test(path)) continue;
            history.replaceState(null, "", "#" + path);
            dispatchEvent(new HashChangeEvent("hashchange"));
            const view = main.querySelector(":scope > :not([hidden])");
            const heading = view.querySelector("h1");
            if (!heading || !view.offsetWidth || view.id !== (check.title ? "detail" : path) ||
                (check.title && heading.textContent !== check.title)) throw Error("Missing view " + path);
            for (const [selector, expected] of Object.entries(check.parts || {})) {
              if (view.querySelector(selector)?.textContent !== expected) throw Error(path + " " + selector);
            }
            if (check.uses) {
              const checkLinks = (selector, names) => {
                const a = [...view.querySelectorAll(".proof-links " + selector + " a")];
                if (a.length !== names.length || a.some((el,i) => el.textContent !== names[i] ||
                    el.getAttribute("href") !== "#proof/" + names[i])) throw Error(path + " " + selector);
              };
              checkLinks(".uses", check.uses);
              checkLinks(".used-by", callers.get(check.title) || []);
            }
            if (document.documentElement.scrollWidth > innerWidth + 1) throw Error("Overflow " + path);
            if (/^(ring|emergence|page\/direction)\//.test(path) || path.startsWith("literature")) {
              for (const box of view.querySelectorAll(".formula, .table-wrap")) {
                if (box.scrollWidth > box.clientWidth + 1) throw Error("Wide equation " + path);
              }
            }
            collect(view);
            math += view.querySelectorAll("math").length;
            figures += view.querySelectorAll(".manuscript img").length;
            rendered++;
            // Let Chrome release discarded proof pages between batches. A
            // single uninterrupted task can retain an entire viewport sweep.
            if (rendered % 100 === 0) await new Promise(resolve => setTimeout(resolve, 0));
          }
          const targets = new Set([...paths.keys(), "library", "content", "demo/arrow", "demo/order",
                                   "film/original", "film/scout", "film/dobby"]);
          for (const l of links) {
            if (l.startsWith("#") && !targets.has(l.slice(1).split("?")[0])) throw Error("Unknown " + l);
          }
          return {math, figures, rendered, files:[...links].filter(l => l.startsWith("../"))};
        }""", [width, supplements])
        for link in report.pop("files"):
            assert (DOC.parent / unquote(urlsplit(link).path)).is_file(), f"Missing file {link}"
        print(f"PASS: {width}px, {report['rendered']} views, {report['math']} equations, "
              f"{report['figures']} figures, local links and source comparisons", flush=True)


def findings(page, goto):
    find = page.locator
    expect(find("#overview h1")).to_contain_text("Does time emerge")
    expect(find("#photoRate")).to_have_text("0% on")
    log = find(".snapshot").all_text_contents()
    for mode, rate, count in (("on", 100, 2), ("all", 50, 4), ("off", 0, 2)):
        find(f'[data-photos="{mode}"]').click()
        expect(find("#photoRate")).to_have_text(f"{rate}% on")
        expect(find(".snapshot.picked")).to_have_count(count)
        assert log == find(".snapshot").all_text_contents()
    find('.opening a[href="#review/passage"]').click()
    result = find("#passageRange")
    expect(result).to_have_text("0%")
    for rates, interval in (("100,25,0", "100%"), ("25,25,0", "0% to 100%"),
                            ("90,75,1", "19.48% to 25.76%")):
        find(f'[data-returns="{rates}"]').click()
        expect(result).to_have_text(interval)
    find("#return2").press("Home")
    expect(result).to_have_text("22.22% to 23.08%")
    find("#return1").press("End")
    expect(result).to_have_text("No fit")
    find('#detail a[href="#proof/ClockNetwork.PassageFlag.sharp"]').click()
    expect(find("#detail h1")).to_have_text("ClockNetwork.PassageFlag.sharp")
    find('.module-scope a[href="#review/passage"]').first.click()
    expect(result).to_have_text("0%")
    goto("library?q=selective+dephasing")
    find('a.hit[href="#review/passage"]').click()
    expect(find("#detail .manuscript mark").first).to_be_visible()
    goto("overview")
    find(".opening .primary").click()
    expect(find("#chapters a[aria-current]")).to_have_attribute("href", "#review")
    find('#detail .manuscript a[href="#proof/FourierTest.counterexample"]').click()
    expect(find("#detail h1")).to_have_text("FourierTest.counterexample")
    goto("library?q=Jozsa+Schlienz")
    find('a.hit[href="#review/signals"]').click()
    expect(find("#detail .manuscript mark").first).to_be_visible()
    find('#detail nav a[href="#review/programming"]').click()
    expect(find("#detail .manuscript math").first).to_be_visible()
    find('#detail .manuscript a[href="#proof/ClockNetwork.ProgramPacking.sharp"]').click()
    expect(find("#detail h1")).to_have_text("ClockNetwork.ProgramPacking.sharp")
    goto("overview")
    print("PASS: fixed photo selection, searchable assessments and linked Lean results", flush=True)


def intervention_tests(page, goto, capture):
    """Compare the visible decisions to finite counts and analytic boundary cases."""
    from itertools import product
    from fractions import Fraction
    find = page.locator

    def preset(lab, key):
        button = find(f'#{lab}Lab [data-mode="{key}"]')
        button.click()
        expect(button).to_have_attribute("aria-pressed", "true")

    def set_rate(i, value):
        find(f"#pair{i}").fill(str(value))

    def counts(size, enabled=(True, True), change=None):
        # Enumerate all ordered pairs independently of the three-loop JS shortcut.
        keys = [[j // 3 % size for j in range(10)] for _ in range(2)]
        if change:
            i, j = change
            keys[i][j] = (keys[i][j] + 1) % size
        eligible = [(a, b, c, d) for a, b, c, d in product(range(10), repeat=4)
                    if a+b == c+d+6]
        assert len(eligible) == 415
        count = sum((not enabled[0] or keys[0][a] == keys[0][c]) and
                    (not enabled[1] or keys[1][b] == keys[1][d]) for a,b,c,d in eligible)
        expect(find("#linkCount")).to_have_text(f"{count} of 415")
        expect(find("#linkVerdict strong")).to_contain_text(
            "A stationary source still fits" if count else "No stationary source fits")

    find('.opening a[href="#review/questions"]').click()
    for mode in ("bell","separate","shared"):
        preset("questions",mode)
        cells = find("#questionsLab .rate-grid [role=cell]")
        expect(cells).to_have_count(36)
        expected = []
        for i,j in product(range(6),repeat=2):
            # Diagonal tests pick one of four equally weighted local configurations.
            if i == j and i < 4:
                expected.append("62.5")
            elif {i,j} == {4,5} and mode != "separate":
                expected.append("75")
            else:
                expected.append("50")
        assert cells.all_text_contents() == expected, mode
        expect(find("#questionsLab .marked")).to_have_count(2)
    goto("overview")
    find('.link-lead a[href="#review/renew"]').click()
    for source in ("independent","planned","outside"):
        preset("renew",source)
        for timing in ("none","now","end"):
            find(f'#renewLab [data-timing="{timing}"]').click()
            assert find("#memoryControls").is_visible() == (timing!="none")
            for pointer in ("blank","classical","coherent"):
                if timing!="none":
                    find(f'#renewLab [data-pointer="{pointer}"]').click()
                changed = source=="planned" and timing!="none" and pointer!="coherent"
                high,low = (1,1) if changed else (3,0)
                expect(find("#renewHigh")).to_have_text(str(high))
                expect(find("#renewLow")).to_have_text(str(low))
                expect(find("#renewOther")).to_have_text(str(972-high-low))
                if timing=="none":
                    break
    goto("review/shared")
    for m in range(2,7):
        preset("shared",m)
        r = 2*m-1
        expect(find("#sharedOptions")).to_have_text(str(2*r))
        bars = find("#sharedCurve i").evaluate_all("a => a.map(v=>parseFloat(v.style.height))")
        probs = [abs(sum(cmath.exp(2j*math.pi*n*i/r) for i in range(m)))**2/m**4
                 for n in range(r)]
        assert len(bars)==r and max(abs(a-100*b/probs[0]) for a,b in zip(bars,probs))<.0002
        expect(find("#sharedVerdict p")).to_contain_text(f"1/{r*m**3}")
        find("#sharedCount").press("End")
        expect(find("#sharedVerdict strong")).to_contain_text(f"{r} shared values suffice")
        find("#sharedCount").press("Home")
        expect(find("#sharedVerdict strong")).to_contain_text("must differ")
    def number(selector):
        return int(find(selector).inner_text().replace(",", ""))

    goto("review/accuracy")
    for r in (4,10,100):
        preset("accuracy",r)
        for key in ("Home","ArrowRight","End"):
            find("#budgetIndex").press(key)
            budget = number("#budgetN")
            s = math.isqrt(budget//(8*r))
            assert budget>=32*r and s==number("#budgetS")
            assert number("#budgetUsed")==number("#budgetMeters")==8*r*s*s <= budget
            floor,cap = (float(v.rstrip("%"))/100 for v in find("#riskBars b").all_text_contents())
            assert math.isclose(floor,(1-1/r)/(4*math.sqrt(budget)),rel_tol=.005)
            assert math.isclose(cap,(2*s-1)/(s*s),rel_tol=.005)
    prefix = "ClockNetwork.Intervene.Visibility."
    for section, symbol in [("questions","Menu.internal_test"),("questions","Menu.forbidden"),
                            ("nearest","Menu.Bell.threshold"),("nearest","Menu.preselect"),
                            ("frontier","Frontier.Pointer.stored"),("frontier","Frontier.Pointer.self_inverse"),
                            ("design","Frontier.six_optimal"),("design","Frontier.asymptotic"),
                            ("renew","Decision.Internal.Renew.exactly_when"),
                            ("memories","Decision.Internal.Renew.arbitrary_writer"),
                            ("shared","Decision.Seed.minimum"),
                            ("accuracy","Decision.Evidence.three_quarters"),
                            ("evidence","Decision.Evidence.possible")]:
        goto("review/"+section)
        name = prefix + symbol
        find(f'#detail a[href="#proof/{name}"]').first.click()
        expect(find("#detail h1")).to_have_text(name)
        find(f'.module-scope a[href="#review/{section}"]').first.click()
        expect(find("#detail .manuscript")).to_be_visible()
    for query, key in [("six+buttons","questions"), ("shared+values","shared"),
                       ("unknown+classical+position","memories"),
                       ("different+design+tie","design")]:
        goto("library?q="+query)
        find(f'a.hit[href="#review/{key}"]').click()
        expect(find("#detail .manuscript mark").first).to_be_visible()
    goto("overview")
    find('.link-lead a[href="#review/filters"]').click()
    expect(find("#filterFail")).to_have_text("34,020")
    for case in ("ideal","fresh","joint","outside"):
        preset("filters",case)
        for timing in ("none","now","later"):
            click = find(f'[data-checktime="{timing}"]')
            click.click()
            expect(click).to_have_attribute("aria-pressed", "true")
            blocked = case == "joint" and timing != "none"
            fail = 34992*35//36 if blocked else 0
            a = (34992-fail)//(36*(27 if blocked or case=="fresh" else 9))
            b = a if blocked or case=="fresh" else 0
            expect(find("#filterFail")).to_have_text("No check" if timing=="none" else f"{fail:,}")
            expect(find("#filterHigh")).to_have_text(str(a))
            expect(find("#filterLow")).to_have_text(str(b))
            expect(find("#filterOther")).to_have_text(f"{34992-fail-a-b:,}")
    expect(find("#filterVerdict strong")).to_contain_text("survives")
    root = "ClockNetwork.Intervene.Visibility.Decision.Internal."
    for section, symbol in [("filters","Filter.deferred"), ("filters","Filter.exact_size"),
                            ("sixinputs","Correlation.six"), ("inside","equivalence"),
                            ("budget","")]:
        goto("review/"+section)
        name = root+symbol if symbol else "ClockNetwork.Intervene.Visibility.Decision.Pattern.Budget.optimal"
        find(f'#detail a[href="#proof/{name}"]').first.click()
        expect(find("#detail h1")).to_have_text(name)
        find(f'.module-scope a[href="#review/{section}"]').first.click()
        expect(find("#detail .manuscript")).to_be_visible()
    goto("library?q=two+local+checks")
    find('a.hit[href="#review/filters"]').click()
    expect(find("#filterFail")).to_have_text("34,020")
    goto("overview")
    find('.clock-findings a[href="#review/links"]').click()
    counts(4)
    expect(find("#linkNext")).to_be_disabled()
    key = find('#linksLab [data-site="0"][data-level="9"]')
    key.press("Space")
    expect(key).to_be_focused()
    expect(key).to_have_accessible_name("Lina, step 9, value 0, change value")
    counts(4, change=(0,9))
    for n in [2,3]:
        preset("links", n)
        counts(n)
    previous = find("#linkVerdict p").inner_text()
    find("#linkNext").click()
    assert previous != find("#linkVerdict p").inner_text()
    find("#mark0").uncheck()
    expect(key).to_be_disabled()
    counts(3, (False, True))
    find("#mark1").uncheck()
    counts(3, (False, False))
    find("#linkReset").click()
    counts(4)
    find('#detail a[href="#proof/ClockNetwork.Intervene.Carrier.monitored"]').first.click()
    expect(find("#detail h1")).to_have_text("ClockNetwork.Intervene.Carrier.monitored")
    find('.module-scope a[href="#review/links"]').first.click()
    counts(4)
    goto("library?q=two+internal+observers")
    find('a.hit[href="#review/links"]').click()
    expect(find("#detail .manuscript mark").first).to_be_visible()
    counts(4)
    goto("review/pulses")
    expect(find("#pulseVerdict")).to_contain_text("25 points")
    preset("pulses","small")
    expect(find("#pulseVerdict strong")).to_have_text("A stationary source fits.")
    expect(find("#pulseRates b")).to_have_text(["70%", "30%"])
    for c in range(26):
        find("#outsideCost").fill(str(c))
        find("#worstAllowed").fill(str(25-c))
        expect(find("#pulseVerdict strong")).to_have_text("A stationary source fits.")
        expect(find("#pulseRates b")).to_have_text([f"{50+c}%",f"{50-c}%"])
        expect(find("#pulseVerdict p")).to_contain_text(f"mean error is {(25-c)/2:g} points")
        if c < 25:
            find("#worstAllowed").press("ArrowLeft")
            expect(find("#pulseVerdict strong")).to_contain_text("exceeds")
    preset("pulses","hidden")
    expect(find("#pulseRates b")).to_have_text(["75%", "25%"])
    find('#detail a[href="#proof/ClockNetwork.Intervene.Carrier.Pulse.sharp"]').first.click()
    expect(find("#detail h1")).to_have_text("ClockNetwork.Intervene.Carrier.Pulse.sharp")
    find('.module-scope a[href="#review/pulses"]').first.click()
    expect(find("#pulsesLab")).to_be_visible()
    expect(find("#detail nav.resource-links [aria-current]")).to_have_text("Reversible switches")
    goto("overview")
    find('.clock-findings a[href="#review/pattern"]').click()
    expect(find("#peakRates")).to_have_text("11.1111% vs 8.8889%")
    expect(find("#restRates")).to_have_text("0% vs 2.2222%")
    for m in (2, 3, 4, 6, 10):
        preset("pattern", m)
        denominator = m*m*(1+(m-1)**2)
        expect(find("#patternVerdict strong")).to_contain_text(f"1/{denominator}.")
        expect(find("#patternChart b")).to_have_text([str(i) for i in range(2*m)])
        heights = find("#patternChart i").evaluate_all("els=>els.map(e=>parseFloat(e.style.height)/100)")
        for i in range(2*m):
            assert heights[2*i] == int(i % m == 0)
            assert abs(abs(heights[2*i] - heights[2*i+1])/m**2 - 1/denominator) < 1e-6
        for d in range(1, m):
            find("#hiddenBudget").fill(str(d))
            optimum = Fraction(m-d, m*m*(m-d+d*(m-1)))
            expect(find("#patternVerdict strong")).to_contain_text(str(optimum)+".")
        find("#hiddenBudget").press("End")
        expect(find("#patternVerdict strong")).to_contain_text("Every outcome")
        expect(find("#restRates")).to_have_text("0% vs 0%")
        find("#hiddenBudget").press("ArrowLeft")
    expect(find("#toneVerdict p")).to_contain_text("0, 2, 4")
    for x in (4, 1):
        find(f'[data-tone="{x}"]').click()
    expect(find("#toneVerdict strong")).to_contain_text("cannot match")
    for x in (3, 5):
        find(f'[data-tone="{x}"]').click()
    expect(find("#toneVerdict p")).to_contain_text("1, 3, 5")
    symbol = "ClockNetwork.Intervene.Visibility.Decision.Pattern.Approximation.sharp"
    find(f'#detail a[href="#proof/{symbol}"]').first.click()
    expect(find("#detail h1")).to_have_text(symbol)
    find('.module-scope a[href="#review/pattern"]').first.click()
    expect(find("#patternLab")).to_be_visible()
    goto("overview")
    find('.clock-findings a[href="#review/decision"]').click()
    expect(find("#decisionVerdict p")).to_contain_text("704 clock pairs")
    expect(find("#decisionRates b").last).to_have_text("23.44%")
    # Values from the independent four-outcome matrix calculation in check_clock_decision.
    for m,n in ((2,17),(4,43),(8,176),(16,765),(64,14530)):
        preset("decision", m)
        expect(find("#roundCount")).to_have_text(str(n))
        assert float(find("#decisionRates b").first.inner_text()[:-1]) >= 99
        expect(find("#decisionVerdict strong")).to_contain_text("separate")
        find("#trialPhases").fill(str(m-1))
        expect(find("#decisionVerdict strong")).to_contain_text("separate" if m <= 8 else "overlap")
        find("#trialRounds").press("End")
        expect(find("#decisionVerdict strong")).to_contain_text("separate")
        find("#trialPhases").press("End")
        expect(find("#decisionVerdict strong")).to_contain_text("match every answer")
        find("#decisionReset").click()
        expect(find("#phaseCount")).to_have_text("1")
        find("#trialRounds").press("Home")
        expect(find("#decisionVerdict strong")).to_contain_text("overlap")
    find('#detail a[href="#proof/ClockNetwork.Intervene.Visibility.Decision.decisive"]').first.click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Intervene.Visibility.Decision.decisive")
    find('.module-scope a[href="#review/decision"]').first.click()
    expect(find("#decisionLab")).to_be_visible()
    goto("review/copies")
    expect(find("#batchFirst")).to_have_text("3")
    expect(find("#sampleVerdict")).to_contain_text("still fits")
    preset("copies","three")
    expect(find("#sampleVerdict")).to_contain_text("12 units")
    preset("copies","irr")
    expect(find("#batchFirst")).to_have_text("Never")
    expect(find("#gapB")).to_be_disabled()
    preset("copies","reduce")
    expect(find("#gapB")).to_be_enabled()
    for i,j in product(range(1,9),repeat=2):
        find("#gapA").fill(str(i))
        find("#gapB").fill(str(j))
        # Exhaust all possible nonzero total energy matches in the displayed range.
        first = min(max(a,b) for a,b in product(range(1,9),repeat=2) if a*i == b*j)
        expect(find("#batchFirst")).to_have_text(str(first))
        find("#sampleN").fill(str(first))
        expect(find("#sampleVerdict")).to_contain_text("can exclude")
        if first > 1:
            find("#sampleN").press("ArrowLeft")
            expect(find("#sampleVerdict")).to_contain_text("still fits")
    goto("review/visibility")
    find('#detail a[href="#proof/ClockNetwork.Intervene.Visibility.Laws.classification"]').first.click()
    expect(find("#detail h1")).to_have_text("ClockNetwork.Intervene.Visibility.Laws.classification")
    find('.module-scope a[href="#review/visibility"]').first.click()
    find('#detail .manuscript a[href="#review/copies"]').first.click()
    expect(find("#batchFirst")).to_have_text("3")
    goto("review/carrier")
    expect(find("#carrierVerdict")).to_contain_text("2 of 3")
    find('#carrierLab [data-middle="4"]').click()
    expect(find("#carrierVerdict")).to_contain_text("3 of 3")
    expect(find("#energySums .energy-hit")).to_have_count(3)
    find("#middleEnergy").press("Home")
    expect(find("#carrierVerdict")).to_contain_text("2 of 3")
    goto("review/pairing")
    for key, verdicts in [("target", (1,1,0)), ("cross", (1,1,1)), ("shared", (1,1,0)),
                          ("mild", (1,1,0)), ("linked", (1,0,0)), ("rival", (1,1,1))]:
        preset("pairing",key)
        for i,yes in enumerate(verdicts):
            expect(find(f"#fit{i}")).to_have_text("Fits" if yes else "Excluded")
    preset("pairing","target")
    set_rate(4, 25)
    expect(find("#pairVerdict strong")).to_contain_text("fits within")
    find("#pair4").press("ArrowLeft")
    expect(find("#pairVerdict strong")).to_contain_text("excluded")
    for i,v in enumerate([100,100,100,0]):
        set_rate(i,v)
    expect(find("#fit0")).to_have_text("Excluded")
    goto("review/return")
    for key, last in [("halves","56.25%"), ("together","62.5%"),
                      ("both","50%"), ("none","75%"), ("fallback","75%")]:
        preset("return",key)
        expect(find("#againRates b").last).to_have_text(last)
    goto("review/contact")
    for key, verdict in [("test","85% success · stationarity excluded"),
                         ("fit","85% success · stationary fit"),
                         ("limit","88.49% success · stationary fit")]:
        preset("contact",key)
        expect(find("#contactVerdict strong")).to_have_text(verdict)
    goto("review/relay")
    for key, score in [("idle","50%"), ("ignore","50%"), ("use","85.36%"),
                       ("gate","85.36%"), ("two","100%"), ("excited","100%")]:
        preset("relay",key)
        expect(find("#relayBars b").last).to_have_text(score)
    for width in (390, 320):
        page.set_viewport_size({"width":width, "height":900})
        for lab in ("questions","renew","accuracy","shared","links","pulses","pattern","decision","filters",
                    "copies","carrier","return","relay","contact","pairing"):
            goto("review/"+lab)
            if lab == "pattern":
                preset(lab,10)
                assert find("#patternChart").evaluate("""chart=>{
                    const b=Array.from(chart.querySelectorAll("b"),n=>n.getBoundingClientRect());
                    return b.every((v,i)=>!i || v.left>b[i-1].right || v.top>b[i-1].bottom);
                }""")
            if lab == "links":
                preset(lab,3)
                counts(3)
                find("#linkCount").scroll_into_view_if_needed()
                capture(f"intervention-{width}")
            box = find(f"#{lab}Lab")
            assert box.evaluate("el => el.scrollWidth <= el.clientWidth+1"), (width,lab)
    page.set_viewport_size({"width":1440, "height":1000})
    goto("overview")
    print("PASS: fifteen internal intervention models, private controls, sharp thresholds, proof links and mobile layout", flush=True)


def energy_and_signal_labs(page):
    """Check the displays against amplitudes, enumerated flips and entropy."""
    find = page.locator
    url = page.url.split("#")[0]
    page.goto(url+"#case/time-gauge/26")
    expect(find("#sizeVerdict")).to_contain_text("1.07% to 36.43%")
    assert find(".size-wave div span").first.evaluate("e=>e.offsetHeight<=18"), "Wrapped chart ticks"
    for weight, angle in [(50, 0), (50, 180), (50, 360), (10, 212), (89, 550), (0, 0), (100, 720)]:
        find("#sizeWeight").fill(str(weight))
        find("#sizeStep").fill(str(angle))
        p = weight/100
        t = math.radians(angle)/(2*math.sqrt(2)-1-math.sqrt(3))
        assert abs(float(find("#sizeValue").inner_text())-(1+t)) <= 0.0051
        a, b, c = [math.sqrt(w)*cmath.exp(-1j*t*math.sqrt(j+1))
                   for j, w in enumerate([(1-p)/2, p, (1-p)/2])]
        exact = abs(a*c + b*b/math.sqrt(2))**2
        shown = float(find("#sizeProb").inner_text().rstrip("%"))
        assert abs(shown-100*exact) <= 0.0051, (weight, angle, shown, exact)
    expect(find("#sizeVerdict")).to_have_text("The signal disappears")
    find("#sizeReset").click()
    find("[data-size-step='90']").click()
    expect(find("#sizeProb")).to_have_text("18.75%")
    find(".reading-lab a[href='#case/time-gauge/30']").click()
    for value in [0, 25, 50, 77, 100]:
        find("#coinBias").fill(str(value))
        p = value/100
        def both(x, y):
            amplitude = (x+y)/8 + 0.5/math.sqrt(2)
            return amplitude**2 + ((x+y)/4)**2
        sides = [(1, 1-p), (-1, p)]
        expected = [sum(w*both(x, x) for x, w in sides),
                    sum(w*v*both(x, y) for x, w in sides for y, v in sides)]
        actual = find("#coinPlot .reading-bar span:last-child").all_inner_texts()
        assert len(actual)==2
        for a, e in zip(actual, expected):
            assert abs(float(a.split("%")[0])-100*e) <= 0.0051, (a, e)
    expect(find("#coinVerdict")).to_have_text("The two preparations coincide")
    find("[data-flip='50']").click()
    expect(find("#coinVerdict")).to_contain_text("15.625 points")
    find(".reading-lab a[href='#proof/SizeTest.separation']").click()
    expect(find("#detail h1")).to_have_text("SizeTest.separation")
    page.goto(url+"#case/signal-information/1")
    expect(find("#signalVerdict")).to_contain_text("0.06128 bits gained")
    for x in [-0.5, 0, 0.5, 0.625, 0.84, 1]:
        find("#signalInner").fill(str(x))
        spectrum = [(1+2*x)/3, (1-x)/3, (1-x)/3]
        h = -sum(p*math.log2(p) for p in spectrum if p)
        assert abs(float(find("#signalCapacity").inner_text().split()[0])-h)<0.000006
    find("[data-inner='0.5']").click()
    expect(find("#signalVerdict")).to_contain_text("Same pairwise similarity")
    find(".reading-lab a[href='#review/mixed']").click()
    expect(find("#detail .manuscript")).to_be_visible()
    print("PASS: size evolution, shared and independent flips, three-signal capacity", flush=True)


def kept_lab(page):
    """Check postselection from the physical failure matrix and the two endpoint probabilities."""
    find = page.locator
    url = page.url.split("#")[0]
    page.goto(url+"#case/path-capacity/23")
    find(".reading-lab a[href='#case/path-capacity/31']").click()
    expect(find("#keepPure")).to_have_text("78.8464%")
    expect(find("#keepMixed")).to_have_text("80.7131%")
    expect(find("#keepDecision")).to_contain_text("Only the mixed qubit")
    def physical(l,q,mixed):
        if l==0:
            return .5
        def trial(x):
            # The two candidate signals share the same diagonal at both dates.
            # Test the determinant of M - q*(rho_start+rho_end)/2 before
            # taking the two Born probabilities from the phase measurement.
            c = l/(2*x)
            p = .5 if mixed else 2*c*c/(1+math.sqrt(max(0,1-4*c*c)))
            a,b = c,c*cmath.exp(2j*x)
            residual = p*(1-p)*(1-q)**2 - (q*abs(a+b)/2)**2
            m = 1j*cmath.exp(-1j*x)
            yes = .5+(m*a).real
            no = .5-(m*b).real
            return residual,(yes+no)/2
        lo,hi = l,math.pi/2
        for _ in range(55):
            x = (lo+hi)/2
            if trial(x)[0]<0:
                lo=x
            else:
                hi=x
        det,score = trial(hi)
        assert det>=-1e-14
        if hi>l+1e-6:
            assert trial(hi-1e-6)[0]<0
        return score
    def check(l,q):
        assert abs(float(find("#keepQ").inner_text().rstrip("%"))-100*q)<.000051
        a,b = [physical(l,q,mixed) for mixed in (False,True)]
        for i,(name,val) in enumerate([("Pure",a),("Mixed",b)]):
            actual = float(find("#keep"+name).inner_text().rstrip("%"))
            assert abs(actual-100*val)<.000051,(l,q,name,actual,val)
            dot = find(".orbit-chart circle").nth(i)
            assert abs(float(dot.get_attribute("cx"))-(43+650*(q-.5)))<1e-6
            assert abs(float(dot.get_attribute("cy"))-(174-316*(val-.5)))<1e-6
        assert a<=b+1e-12
        label = "Both" if a>=.8-1e-12 else "Only the mixed qubit" if b>=.8-1e-12 else "Neither"
        expect(find("#keepDecision")).to_contain_text(label)
    for key,q in [("all",1),("four",.8),("two",2/3),("eight",8/11),("full",2-math.sqrt(2))]:
        find(f'[data-kept="{key}"]').click()
        check(math.pi/4,q)
    for l,q in [(0,.8),(.2,.51),(.54,.84),(.831,.81),(1.27,.95),(1.41,1),(math.pi/2,.5)]:
        find("#keepLength").fill(str(l))
        find("#keepFraction").fill(str(q))
        check(l,q)
    find('[data-kept="reset"]').click()
    check(math.pi/4,.8)
    find(".reading-lab details summary").click()
    for width in (320,390,820,990,1440):
        page.set_viewport_size({"width":width,"height":900})
        assert find(".reading-lab").evaluate("el=>el.scrollWidth<=el.clientWidth+1"),width
    find(".reading-lab a[href='#case/path-capacity/32']").click()
    expect(find("#detail h1")).to_contain_text("80%")
    page.go_back()
    find(".reading-lab a[href='#review/kept']").click()
    expect(find(".manuscript math").first).to_be_visible()
    for proof in ("MixedDate.pure_eighty","MixedDate.mixed_eighty"):
        find(f".manuscript a[href='#proof/{proof}']").first.click()
        expect(find("#detail h1")).to_have_text(proof)
        page.go_back()
    find(".manuscript a[href='#proof/ChosenDate.classification']").first.click()
    expect(find("#detail h1")).to_have_text("ChosenDate.classification")
    print("PASS: conditional guessing, two physical failure matrices, sender threshold and equality proof", flush=True)


def date_bit_lab(page):
    """Compute both probabilities directly from two kets and a two-outcome measurement."""
    find = page.locator
    url = page.url.split("#")[0]
    page.goto(url+"#overview")
    find(".opening a[href='#case/path-capacity/23']").first.click()
    expect(find("#bitFree")).to_have_text("85.3553%")
    expect(find("#bitPartner")).to_have_text("75%")
    expect(find("#bitDecision")).to_have_text("Only the sender can reach 80%")
    def check(l, target):
        def born(x,p):
            z = 1j*cmath.exp(-1j*x)
            return sum(abs(math.sqrt(1-p)+s*z.conjugate()*math.sqrt(p)*cmath.exp(-2j*t*x))**2
                       for t,s in [(0,1),(1,-1)])/4
        a = born(l,.5)
        b = born(math.pi/2,.5*(1-math.sqrt(max(0,1-4*(l/math.pi)**2))))
        for i,(name,val) in enumerate([("Free",a),("Partner",b)]):
            got = float(find("#bit"+name).inner_text().rstrip("%"))
            assert abs(got-100*val)<.000051,(l,name,got,val)
            dot = find(".orbit-chart circle").nth(i)
            assert abs(float(dot.get_attribute("cy"))-(174-316*(val-.5)))<1e-6
        decision = "Both" if target<=b+1e-12 else "Only the sender" if target<=a+1e-12 else "Neither"
        expect(find("#bitDecision")).to_contain_text(decision+" can reach")
    for key,l,q in [("above",math.pi/4,.9),("edge",math.pi/4,.75),
                    ("end",math.pi/2,1),("example",math.pi/4,.8)]:
        find(f'[data-prob="{key}"]').click()
        check(l,q)
    for l,q in [(0,50),(0,50.1),(.24,58),(1.1,89.4),(1.4,96),(1.54,100)]:
        find("#bitLength").fill(str(l))
        find("#bitTarget").fill(str(q))
        check(l,q/100)
    find('[data-prob="example"]').click()
    find(".reading-lab details summary").click()
    for width in (320,390,820,990,1440):
        page.set_viewport_size({"width":width,"height":900})
        assert find(".reading-lab").evaluate("el=>el.scrollWidth<=el.clientWidth+1"),width
    find(".reading-lab a[href='#review/datebit']").click()
    expect(find(".manuscript math").first).to_be_visible()
    find(".manuscript a[href='#proof/DateBit.Orbit.exact']").first.click()
    expect(find("#detail h1")).to_have_text("DateBit.Orbit.exact")
    print("PASS: one fair question, measurement probabilities, boundary decisions and endpoint proof", flush=True)


def stationary_lab(page):
    """Compare the optimum to two endpoint states and test the success boundary by minors."""
    find = page.locator
    url = page.url.split("#")[0]
    page.goto(url+"#overview")
    find(".opening a[href='#case/path-capacity/17']").click()
    expect(find("#pairLimit")).to_have_text("0.935475 bits")
    def check(l, invariant=False):
        def entropy(z):
            return -sum(p*math.log2(p) for p in (z,1-z) if p>0)
        def score(key):
            return float(find("#pair"+key).inner_text().split()[0])
        assert abs(score("L")-l)<1e-6
        # The dephased endpoint pair has determinant (L/π)². The sender's
        # endpoint Gram matrix has eigenvalues (1 ± cos L)/2.
        x = 2*(l/math.pi)**2/(1+math.sqrt(max(0,1-4*(l/math.pi)**2)))
        b = 0 if invariant else entropy(x)
        a = entropy((1-math.cos(l))/2)
        assert abs(score("Limit")-b)<1e-6 and abs(score("Free")-a)<1e-6
        assert a+1e-10>=b
        assert find(".orbit-chart circle").count()==2
        for i,val in enumerate((a,b)):
            dot = find(".orbit-chart circle").nth(i)
            assert abs(float(dot.get_attribute("cy"))-(174-158*val))<1e-6
    for key,l in [("half",math.pi/4),("one",1),("sample",1.5),("full",math.pi/2)]:
        find(f'[data-pair="{key}"]').click()
        check(l)
    expect(find("#pairVerdict")).to_contain_text("full bit")
    find("#pairRule").select_option("invariant")
    check(math.pi/2,True)
    expect(find("#pairVerdict")).to_contain_text("cannot supply")
    find("#pairRule").select_option("free")
    for l in (0,.247,1.171,1.5):
        find("#pairBudget").fill(str(l))
        check(l)
    def fits():
        for width in (320,390,820,990,1440):
            page.set_viewport_size({"width":width,"height":900})
            assert find(".reading-lab").evaluate("el=>el.scrollWidth<=el.clientWidth+1"),width
    fits()
    find(".reading-lab a[href='#review/stationary']").click()
    expect(find(".manuscript math").first).to_be_visible()
    find(".manuscript a[href='#proof/RemoteTime.maximum']").first.click()
    expect(find("#detail h1")).to_have_text("RemoteTime.maximum")
    page.goto(url+"#case/path-capacity/20")
    expect(find("#filterBest")).to_have_text("57.662949%")
    expect(find("#filterVerdict")).to_contain_text("impossible")
    find("#filterKeep").fill("57")
    expect(find("#filterVerdict")).to_have_text("Keeping 57% is possible")
    find("#filterKeep").fill("0")
    expect(find("#filterVerdict")).to_contain_text("Nothing")
    find("#filterKeep").fill("100")
    def check_limit(t,p):
        import cmath
        # Form the physical residual M - rate * average without rephasing.
        e = [-2.,0.,2.]
        v = [9/32,7/16,9/32]
        w = [(1-p)/2,p,(1-p)/2]
        avg = [[sum(m*math.sqrt(v[i]*v[j])*cmath.exp(-1j*(e[i]-e[j])*k*t/2)
                    for k,m in enumerate(w)) for j in range(3)] for i in range(3)]
        def psd(q):
            r = [[(v[i] if i==j else 0)-q*avg[i][j] for j in range(3)] for i in range(3)]
            minors = [r[i][i].real for i in range(3)]
            minors += [(r[i][i]*r[j][j]).real-abs(r[i][j])**2 for i in range(3) for j in range(i)]
            det = sum(r[0][i]*(r[1][(i+1)%3]*r[2][(i+2)%3]-r[1][(i+2)%3]*r[2][(i+1)%3])
                      for i in range(3))
            return min(*minors,det.real)>=-1e-14
        rate = float(find("#filterBest").inner_text().strip("%"))/100
        miss = float(find("#filterMiss").inner_text().strip("%"))/100
        assert abs(rate+miss-1)<1e-8
        assert psd(rate-1e-6) and not psd(rate+1e-6),(t,p,rate)
        assert ("impossible" in find("#filterVerdict").inner_text())==(rate<.9999999)
    for key,t,p in [("thirds",2*math.pi/3,1/3),("repeat",math.pi,1/3),
                    ("pair",1,0),("example",1,1/8)]:
        find(f'[data-trial="{key}"]').click()
        check_limit(t,p)
    for t,p in [(0,.4),(.75,.55),(2.841,.11),(1,1)]:
        find("#filterTime").fill(str(t))
        find("#filterPrior").fill(str(p))
        check_limit(t,p)
    find(".reading-lab details summary").click()
    fits()
    find(".reading-lab a[href='#proof/RemoteTime.Example.exact_rate']").click()
    expect(find("#detail h1")).to_have_text("RemoteTime.Example.exact_rate")
    print("PASS: stationary optimum, energy rule, phase cancellation, failure threshold and proof links", flush=True)


def orbit_lab(page):
    """Recompute the spectrum from the time-domain matrix independently of the JS roots."""
    find = page.locator
    url = page.url.split("#")[0]
    page.goto(url+"#case/path-capacity/11")
    expect(find("#dialVerdict")).to_contain_text("narrow win")
    find(".reading-lab details summary").click()
    def check(t, p):
        def number(key):
            return float(find("#dial"+key).inner_text().split()[0])
        assert abs(number("Length")-1.5*t) < 1e-6
        assert abs(number("T")-t) < 1e-5
        assert abs(float(find("#dialP").inner_text().strip("%"))-p*100) < 1e-3
        vals = [float(x) for x in find("#dialSpectrum").inner_text().split(",")]
        assert len(vals)==3 and all(0<=x<=1 for x in vals)
        assert abs(sum(vals)-1)<2e-9
        # Verify three spectral moments against the density matrix in the energy basis.
        e = [-2., 0., 2.]
        q = [9/32, 7/16, 9/32]
        import cmath
        weights = [(1-p)/2, p, (1-p)/2]
        rho = [[sum(w*math.sqrt(q[i]*q[j])*cmath.exp(-1j*(e[i]-e[j])*t*k/2)
                    for k,w in enumerate(weights)) for j in range(3)] for i in range(3)]
        m2 = sum(abs(x)**2 for row in rho for x in row)
        m3 = sum(rho[i][j]*rho[j][k]*rho[k][i]
                 for i in range(3) for j in range(3) for k in range(3))
        assert abs(sum(x*x for x in vals)-m2)<4e-9
        assert abs(sum(x**3 for x in vals)-m3)<5e-9
        entropy = lambda w: -sum(x*math.log2(x) for x in w if x>0)
        assert abs(entropy(vals)-number("Info"))<2e-7
        u = (1-math.cos(min(t*1.5,math.pi/2)))/2
        assert abs(entropy([u,1-u])-number("Cap")) < 1e-7
        assert find("#dialClocks svg").count()==3
    check(1,1/8)
    expect(find("#dialInfo")).to_have_text("1.0002998 bits")
    for key,t,p in [("pair",1,0), ("thirds",2*math.pi/3,1/3),
                    ("repeat",math.pi,1/3),("example",1,1/8)]:
        find(f'[data-dial="{key}"]').click()
        check(t,p)
        expect(find(f'[data-dial="{key}"]')).to_have_attribute("aria-pressed","true")
    for t,p in [(0,0.4), (2.51,0.059), (0.613,0.55),(1,1)]:
        find("#dialTime").fill(str(t))
        find("#dialPrior").fill(str(p))
        check(t,p)
    find('[data-dial="example"]').click()
    for width in (320,390,820,1440):
        page.set_viewport_size({"width":width,"height":920})
        assert find(".reading-lab").evaluate("el=>el.scrollWidth<=el.clientWidth+1"),width
    find(".reading-lab a[href='#review/orbit']").click()
    expect(find(".manuscript math").first).to_be_visible()
    find(".manuscript a[href='#proof/PathClock.Dial.interval']").first.click()
    expect(find("#detail h1")).to_have_text("PathClock.Dial.interval")
    print("PASS: fixed three-level orbit, density matrix moments, full cycle and proof links", flush=True)


def qubit_path_lab(page):
    """Reconstruct the two Holevo quantities from the plotted Bloch vectors."""
    find = page.locator
    url = page.url.split("#")[0]
    page.goto(url+"#case/path-capacity/5")

    def entropy(z):
        p = (1-min(abs(z), 1))/2
        return -p*math.log2(p)-(1-p)*math.log2(1-p) if p else 0

    def shown(selector):
        return float(find(selector).inner_text().split()[0])

    def check(degrees, bits, middle):
        find("#qAngle").fill(str(degrees))
        find("#qBits").fill(str(bits))
        find("#qMiddle").fill(str(middle))
        (a,z), (b,u), (c,m) = find("#qDots circle").evaluate_all(
            "es=>es.map(e=>[e.cx.baseVal.value/100,-e.cy.baseVal.value/100])")
        assert abs(z-u)+abs(a+b)+abs(c)<1e-6
        radius = math.hypot(a,z)
        assert abs(entropy(radius)-bits)<1e-5
        w = math.sqrt(max(0,1-radius**2))
        assert abs(abs(a)-min(radius,math.sin(math.radians(min(90,degrees)))))<1e-6
        assert abs(z*m+w*math.sqrt(max(0,1-m*m))-math.sqrt(max(0,1-a*a)))<0.0008
        t = middle/100
        expected = entropy((1-t)*z+t*m)-(1-t)*bits-t*entropy(m)
        assert abs(shown("#qTrial")-expected)<1.5e-5,(degrees, bits, middle, expected)
        assert abs(shown("#qBest")-(entropy(z)-bits))<1.5e-5
        assert shown("#qTrial")<=shown("#qBest")

    for entry in [(0,0,100), (60,0,33), (90,0,33), (22.5,0.4,37), (120,0.4,25),
                  (0,0.4,80), (119,0.99,1), (90,1,75)]:
        check(*entry)
    expect(find("#qVerdict")).to_contain_text("fully mixed")
    find("[data-qubit='90,0,0']").click()
    expect(find("#qBest")).to_have_text("1 bit")
    expect(find("#qTrial")).to_have_text("1 bit")
    find("[data-qubit='90,0.4,25']").click()
    expect(find("#qTrial")).to_have_text("0.45 bits")
    page.goto(url+"#case/path-capacity/6")
    expect(find("#qNoise")).to_have_text("0.4 bits")
    for width in (320,390,820,1440):
        page.set_viewport_size({"width":width,"height":920})
        assert find(".reading-lab").evaluate("el=>el.scrollWidth<=el.clientWidth+1"),width
        scales = find(".qubit-display .reading-bar > div").evaluate_all(
            "es => es.map(e=>[e.getBoundingClientRect().left,e.clientWidth])")
        assert len(scales)==2 and scales[0]==scales[1] and scales[0][1]>50, (width,scales)
    find(".reading-lab a[href='#review/qubit']").click()
    expect(find(".manuscript math").first).to_be_visible()
    find(".manuscript a[href='#proof/PathQubit.needs_three']").first.click()
    expect(find("#detail h1")).to_have_text("PathQubit.needs_three")
    print("PASS: qubit path and noise limits from the displayed states, endpoints and proof links", flush=True)


def reading_studies(page):
    """Every overview must render even when a related item is a review, not a book."""
    find = page.locator
    url = page.url.split("#")[0]
    groups = page.evaluate("""() => JSON.parse(document.getElementById('archive').textContent)
                           .frontiers.map(g => [g.id,g.title])""")
    for group, title in groups:
        page.goto(url+"#"+group)
        expect(find("#detail h1")).to_have_text(title)
        expect(find(f"#detail a[href='#case/{group}/1']").first).to_be_visible()
    page.goto(url+"#overview")
    find(".opening a[href='#case/time-gauge/1']").click()
    expect(find("#zzVerdict")).to_have_text("C must be in the middle")
    expect(find("#zzExplain")).to_contain_text("28.125")
    find("#zzTie").click()
    expect(find("#zzVerdict")).to_contain_text("any label")
    expect(find("#zzExplain")).to_contain_text("65.625%")
    for s in (1, 19.5, 37.5, 50):
        bound = (3*s - 4*s*s/100)/2
        find("#zzStep").fill(str(s))
        find("#zzTie").click()
        assert abs(float(find("#zzError").input_value()) - bound) < 1e-8
        expect(find("#zzVerdict")).to_contain_text("any label")
        find("#zzError").fill(str(round(bound-0.005, 3)))
        expect(find("#zzVerdict")).to_contain_text("C must")
    find("#zzBest").click()
    expect(find("#zzStep")).to_have_value("37.5")
    find(".reading-lab a[href='#proof/ReadingOrder.zz_tolerance']").click()
    expect(find("#detail h1")).to_have_text("ReadingOrder.zz_tolerance")
    page.goto(url+"#review/frames")
    expect(find(".manuscript math").first).to_be_visible()
    page.goto(url+"#case/clock-record-time/1")
    expect(find("#archiveNeed")).to_have_text("92.6777%")
    expect(find("#archiveBest")).to_have_text("92.6777%")
    find("[data-arc='90']").click()
    expect(find("#archiveNeed")).to_have_text("100%")
    expect(find("#archiveBest")).to_have_text("75%")
    find("[data-arc='0']").click()
    expect(find("#archiveNeed")).to_have_text("75%")
    expect(find("#archiveBest")).to_have_text("100%")
    find(".reading-lab a[href='#review/readers']").click()
    expect(find("#detail h1")).to_contain_text("both readers")
    page.goto(url+"#case/clock-record-time/2")
    expect(find("#sectorNeed")).to_have_text("100%")
    expect(find("#sectorKeep")).to_have_text("25%")
    find("[data-pair='list']").click()
    expect(find("#sectorNeed")).to_have_text("92.6777%")
    expect(find("#sectorVerdict")).to_contain_text("48.7786%")
    find("[data-pair='25']").click()
    expect(find("#sectorKeep")).to_have_text("100%")
    find("#sectorScore").fill("75")
    expect(find("#sectorKeep")).to_have_text("75%")
    find(".reading-lab a[href='#proof/PairedTest.each_setting']").click()
    expect(find("#detail h1")).to_have_text("PairedTest.each_setting")
    page.goto(url+"#case/clock-record-time/3")
    expect(find("#bitLoss")).to_contain_text("17.5%")
    find("[data-bit='100']").click()
    expect(find("#bitLoss")).to_contain_text("43.75%")
    expect(find("#bitKeep")).to_have_text("56.25%")
    find("[data-bit='50']").click()
    expect(find("#bitKeep")).to_have_text("100%")
    find("#bitReport").fill("99")
    expect(find("#bitLoss")).to_contain_text("35.0439%")
    find(".reading-lab a[href='#proof/BinaryRecord.sharp']").click()
    expect(find("#detail h1")).to_have_text("BinaryRecord.sharp")
    page.goto(url+"#case/path-capacity/2")
    expect(find("#codeVerdict")).to_contain_text("triple carries more")
    assert abs(float(find("#codeGap").inner_text()) - 0.002224125866355009) < 5e-8
    find("[data-code='1.43']").click()
    expect(find("#codeVerdict")).to_contain_text("pair beats")
    find("[data-code='exact']").click()
    expect(find("#codeLength")).to_have_text("1.44036603428")
    expect(find("#codeGap")).to_have_text("> 0.0000000000003")
    find("#codeBudget").fill("1.55")
    expect(find("#codeVerdict")).to_contain_text("triple carries more")
    find(".reading-lab a[href='#proof/PathFlow.from_integral']").click()
    expect(find("#detail h1")).to_have_text("PathFlow.from_integral")
    page.goto(url+"#case/programmable-measurements/5")
    for d,m in [(6,2),(2,9),(6,6),(5,2),(16,1),(9,5),(16,12),(2,2)]:
        find("#programSize").fill(str(d))
        find("#programLabels").fill(str(m))
        ranks = list(map(int,find("#programGroups > span").all_inner_texts()))
        assert len(ranks)==m and sum(ranks)==d and max(ranks)-min(ranks)<=1
        e=sum(x*y for j,x in enumerate(ranks) for y in ranks[:j])
        expect(find("#programRate")).to_have_text(f"Growth exponent {e}" if e else "One program level is enough")
    find("[data-program='6,3']").click()
    expect(find("#programRate")).to_have_text("Growth exponent 12")
    find(".reading-lab a[href='#case/programmable-measurements/6']").click()
    for angle,lamp in [(0,"A"),(60,"C"),(120,"B")]:
        find(f"[data-trine='{angle}']").click()
        expect(find("#trineResult")).to_contain_text(f"lights {lamp} on 4.466%")
        expect(find("#trinePlot .reading-bar.longest")).to_contain_text("0% vs 4.466%")
    find("#trineInput").fill("15")
    expect(find("#trineError")).to_have_text("3.868%")
    expect(find("#trineResult")).to_contain_text("allows all three")
    find(".reading-lab a[href='#proof/ProgMenu.Trine.closest']").click()
    expect(find("#detail h1")).to_have_text("ProgMenu.Trine.closest")
    energy_and_signal_labs(page)
    qubit_path_lab(page)
    orbit_lab(page)
    stationary_lab(page)
    date_bit_lab(page)
    kept_lab(page)
    page.goto(url+"#note/signal-information/README.md")
    expect(find("#detail .module-scope")).to_contain_text("three states")
    print(f"PASS: {len(groups)} study pages, three-reading thresholds and source correction", flush=True)


def frontier_studies(page):
    """Check an independent set-inclusion oracle and paths from findings to evidence."""
    reading_studies(page)
    find = page.locator
    url = page.url.split("#")[0]
    page.goto(url+"#overview")
    expect(find("#maskResult")).to_have_text("A → B → C")
    find("#maskDial").click()
    expect(find("#maskCount")).to_have_text("6 of 6 orders")
    find("#maskDial").click()
    find("#maskInvert").click()
    expect(find("#maskResult")).to_have_text("C → B → A")
    find("#maskCross").click()
    expect(find("#maskResult")).to_have_text("No order fits")
    # For a chain the ambiguity is exactly permutations inside ties.
    counts = page.evaluate("""() => {
      const cells = Array.from(document.querySelectorAll("#maskGrid button"));
      let unique = 0, distinct = 0;
      for (let bits=0; bits<512; ++bits) {
        cells.forEach((b,i) => {
          if ((b.getAttribute("aria-pressed")==="true") !== Boolean(bits & (1<<i))) b.click();
        });
        const s = [bits&7,(bits>>3)&7,(bits>>6)&7];
        const nested = s.every(a=>s.every(b=>(a&b)===a || (a&b)===b));
        const groups = new Set(s).size;
        const n = nested ? [0,6,2,1][groups] : 0;
        if (parseInt(document.querySelector("#maskCount").textContent) !== n) throw Error("mask "+bits);
        distinct += groups===3;
        unique += n===1;
      }
      document.querySelector("#maskReset").click();
      return [distinct,unique];
    }""")
    assert counts == [336,108], counts
    find("a[href='#frontiers'].primary").click()
    find("#detail a[href='#library?book=frontiers&type=lean']").click()
    with (ROOT / "studies/frontiers/lean.tsv").open() as f:
        count = sum(1 for _ in csv.DictReader(f, delimiter="\t"))
    expect(find("#resultCount")).to_have_text(f"{count:,} results")
    page.goto(url+"#library?book=time-gauge&type=lean&q=Example.%CE%B5_injective")
    find('a.hit[href="#proof/Example.ε_injective"]').click()
    expect(find("#detail h1")).to_have_text("Example.ε_injective")
    page.goto(url+"#proof/Table.sum_%CE%B4'")
    expect(find("#detail h1")).to_have_text("Table.sum_δ'")
    page.reload()
    expect(find("#detail h1")).to_have_text("Table.sum_δ'")
    page.goto(url+"#proof/%E0%A4")
    expect(find("#overview")).to_be_visible()
    page.goto(url+"#overview")
    find("a[href='#case/clock-emergence/1']").first.click()
    find("#detail a[href='#proof/StaticCells.existence']").first.click()
    expect(find("#detail h1")).to_have_text("StaticCells.existence")
    page.goto(url+"#library?book=clock-emergence&type=note&q=stationary+universe")
    find('a.hit[href="#note/clock-emergence/Joint-test.md"]').click()
    expect(find(".manuscript math").first).to_be_visible()
    page.goto(url+"#note/clock-emergence/activation/witness/README.md")
    find('.manuscript a[href*="?section="]').first.click()
    expect(find(".manuscript h2").filter(has_text="Removing conservation")).to_be_in_viewport()
    page.goto(url+"#check/curve-information/graph_solver")
    expect(find("#detail h2 + pre")).to_contain_text("41 graph comparisons")
    page.goto(url+"#library?book=jt-capacity&type=lean&q=OldReader.ceiling")
    find('a.hit[href="#proof/OldReader.ceiling"]').click()
    find('.module-scope a[href="#case/jt-capacity/1"]').click()
    expect(find("#detail .summary")).to_contain_text("Γ")
    expect(find("#readerScore")).to_have_text("80.0% success")
    find("#readerPhase").fill("30")
    expect(find("#readerScore")).to_have_text("65.0% success")
    find("#readerSpectrum").select_option("0.5,0.5")
    expect(find("#readerScore")).to_have_text("50.0% success")
    find("#readerSpectrum").select_option("0.6,0.3,0.1")
    find("#readerPhase").fill("180")
    expect(find("#readerScore")).to_have_text("75.0% success")
    find("#readerSpectrum").select_option("1,0")
    expect(find("#readerScore")).to_have_text("100.0% success")
    find("#readerPhase").fill("0")
    expect(find("#readerScore")).to_have_text("50.0% success")
    page.goto(url+"#overview")
    print("PASS: 512 masks, binary reader, filtered search, proof, source note and solver output", flush=True)


def order_echo(page, goto, capture):
    find = page.locator
    goto("overview")
    find('.clock-findings a[href="#emergence/743"]').click()
    score = find("#echoScore")
    arm = find("#echoArm")
    loss = find("#echoLoss")
    expect(score).to_have_text("1.85355")
    expect(find("#echoLate")).to_have_text("1 1")
    expect(find("#echoLeft")).to_have_text("0 0")
    find(".echo").scroll_into_view_if_needed()
    capture("order-echo")
    for setting, pair in (("keep", "1 1"), ("partial", "0 1")):
        arm.select_option(setting)
        expect(find("#echoLeft")).to_have_text(pair)
        expect(score).to_have_text("1.67678")
        expect(loss).to_be_disabled()
    find("#echoTick").select_option("0")
    expect(score).to_have_text("1.85355")
    expect(find("#echoLate")).to_have_text("0 0")
    find("#echoTick").select_option("1")
    arm.select_option("undo")
    loss.fill("100")
    expect(score).to_have_text("1.67678")
    expect(find("#echoVerdict")).to_contain_text("random phase")
    loss.fill("75")
    expect(score).to_have_text("1.72097")
    loss.press("Tab")
    expect(find("#echoTune")).to_be_focused()
    page.keyboard.press("Space")
    expect(score).to_have_text("1.75769")
    expect(find("#echoVerdict")).to_contain_text("rules out")
    arm.select_option("bypass")
    expect(find("#echoEarly")).to_have_text("—")
    expect(score).to_have_text("1.85355")
    for width in (390, 320):
        page.set_viewport_size({"width": width, "height": 910})
        find("#echoReset").click()
        expect(loss).to_have_value("0")
        expect(find("#echoTune")).not_to_be_checked()
        loss.fill("75")
        find(".echo").scroll_into_view_if_needed()
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth + 1")
        capture(f"order-echo-{width}")
    page.set_viewport_size({"width": 1440, "height": 1000})
    find('.echo a[href="#emergence/744"]').click()
    find('.derivation a[href="#proof/ClockNetwork.OrderBound.definite_order"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.OrderBound.definite_order")
    goto("emergence/743")
    find('.derivation a[href="#check/time/check_clock_order_echo"]').click()
    expect(find("#detail h2 + pre")).to_contain_text("all 256 entries")
    print("PASS: order records, missed tick, weak interference, keyboard, phone and proof links", flush=True)


def local_clock(page, goto, capture):
    find = page.locator
    goto("overview")
    find('.opening a[href="#emergence/748"]').click()
    choice, trace = find("#localChoice"), find("#localTrace")
    for width in (1440, 390, 320):
        page.set_viewport_size({"width": width, "height": 910})
        find("#localReset").click()
        expect(trace).to_have_value("none")
        expect(choice).to_have_value("0")
        for label, rate, score in (("none", None, None), ("write", 74, "1.69"), ("route", 50, "1.57")):
            trace.select_option(label)
            for cmd, agreement, result in (("0", 74, "1.69"), ("0.5", 86, "1.75"), ("1", 98, "1.81")):
                choice.select_option(cmd)
                expect(find("#localRate")).to_have_text(f"{rate or agreement}%")
                expect(find("#localScore")).to_have_text(score or result)
                if cmd == "0.5":
                    expect(find("#localCoin")).to_be_visible()
                    expect(find("#localCoin")).to_contain_text("62%" if label == "none" else "50%")
                else:
                    expect(find("#localCoin")).to_be_hidden()
                for i in "01":
                    for j in "01":
                        value = (rate or agreement)//2
                        expect(find(f"#pair{i}{j}")).to_have_text(f"{value if i==j else 50-value}%")
                assert page.evaluate("document.documentElement.scrollWidth <= innerWidth + 1")
            if label == "none":
                expect(find("#localVerdict")).to_contain_text("stationary history")
                find(".local-clock").scroll_into_view_if_needed()
                capture(f"local-clock-{width}")
    page.set_viewport_size({"width": 1440, "height": 1000})
    choice.focus()
    choice.press("Tab")
    expect(trace).to_be_focused()
    find('.local-clock a[href="#emergence/752"]').click()
    find('.derivation a[href="#proof/ClockNetwork.LocalHistory.preparation_gap"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.LocalHistory.preparation_gap")
    goto("emergence/748")
    find('.derivation a[href="#check/time/check_clock_local"]').click()
    expect(find("#detail h2 + pre")).to_contain_text("Agreement 98.00%")
    print("PASS: local commands, joint records, leakage, stationary proof and simulation", flush=True)


def still_clock(page, goto, capture):
    """Vary the two independent mechanisms and follow the result into Lean."""
    find = page.locator
    goto("overview")
    find('.clock-findings a[href="#emergence/753"]').click()
    tag, classical = find("#stillTag"), find("#stillClassical")
    for width in (1440, 390, 320):
        page.set_viewport_size({"width": width, "height": 910})
        find("#stillReset").click()
        expect(tag).not_to_be_checked()
        expect(classical).not_to_be_checked()
        for hidden, read in ((False, False), (False, True), (True, True), (True, False)):
            tag.set_checked(hidden)
            classical.set_checked(read)
            for result, bar, value in (("Wins", "Bet", "50%" if hidden else "62%"),
                                       ("Pass", "Sign", "50%" if read else "100%")):
                expect(find("#still" + result)).to_have_text(value)
                assert find(f"#still{bar}Bar").evaluate("el => el.style.width") == value
            expect(find("#stillBet")).to_contain_text("no advantage" if hidden else "98%")
            expect(find("#stillSign")).to_contain_text("lost" if read else "always")
            assert page.evaluate("document.documentElement.scrollWidth <= innerWidth + 1")
            if not hidden and not read:
                find(".still-clock").scroll_into_view_if_needed()
                capture(f"still-clock-{width}")
    page.set_viewport_size({"width": 1440, "height": 1000})
    tag.focus()
    tag.press("Tab")
    expect(classical).to_be_focused()
    find('.still-clock a[href="#emergence/755"]').click()
    find('.derivation a[href="#proof/ClockNetwork.StillTests.signatures"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.StillTests.signatures")
    goto("emergence/756")
    find('.derivation a[href="#proof/ClockNetwork.StillTests.no_copy"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.StillTests.no_copy")
    goto("emergence/753")
    find('.derivation a[href="#check/time/check_clock_still"]').click()
    expect(find("#detail h2 + pre")).to_contain_text("unconditional win 0.62")
    print("PASS: stationary prediction, complementary measurement, proof and numerical check", flush=True)


def resident_observer(page, goto, capture):
    """One fixed report under opposite histories, then the incompatible detector."""
    find = page.locator
    goto("overview")
    find('.clock-findings a[href="#emergence/758"]').click()
    mask, prior = find("#memoryMask"), find("#memoryPrior")
    expect(mask).to_have_value("111000")
    masks = mask.locator("option").evaluate_all("nodes=>nodes.map(x=>x.value)")
    assert len(masks) == len(set(masks)) == 12
    for width in (1440, 390, 320):
        page.set_viewport_size({"width": width, "height": 940})
        for a in masks:
            mask.select_option(a)
            erased = 0 if a == "000000" else 2 if a == "111111" else 1
            expect(find(".memory-less")).to_have_count(erased)
            expect(find(".memory-more")).to_have_count(2*(2-erased))
            expect(find(".memory-now td")).to_have_text(
                [x if flag == "1" else "?" for flag, x in zip(a, "011010")])
            rows = find("#memoryRows").inner_text()
            options = prior.locator("option").evaluate_all("nodes=>nodes.map(x=>x.value)")
            assert set(options) == {"", a, *(b for b in masks if sum(i != j for i, j in zip(a, b)) == 1)}
            for b in options:
                prior.select_option(b)
                claim = ("No earlier" if not b else "No answer" if a == b else
                         "was learned" if a.count("1") > b.count("1") else "was lost")
                expect(find("#memoryClaim")).to_contain_text(claim)
                assert find("#memoryRows").inner_text() == rows
                assert page.evaluate("document.documentElement.scrollWidth <= innerWidth + 1")
        find("#memoryReset").click()
        expect(prior).to_have_value("")
        expect(find(".memory-less td")).to_have_text(list("01????"))
        for i in (0, 1):
            expect(find(".memory-more").nth(i).locator("td")).to_have_text(list(f"011{i}??"))
        prior.select_option("111100")
        expect(find("#memoryClaim")).to_contain_text("Answer 4 was lost")
        find(".resident-note").scroll_into_view_if_needed()
        capture(f"resident-notebook-{width}")
    mask.focus()
    mask.press("Tab")
    expect(prior).to_be_focused()
    page.reload()
    expect(find("#memoryPrior")).to_have_value("")
    find('.resident-note a[href="#emergence/764"]').click()
    size, guess = find("#witnessCells"), find("#witnessGuess")
    for width in (1440, 390, 320):
        page.set_viewport_size({"width": width, "height": 940})
        for n in (4, 6, 8, 12, 20, 100):
            size.select_option(str(n))
            for v in (50, 80, 100):
                guess.fill(str(v))
                expect(find("#witnessValue")).to_have_text(f"{v}%")
                for i, d in enumerate((1, (n+1)/(2*n), 0)):
                    p = 50 + d*math.sqrt(v*(100-v)/2)
                    expect(find(f"#witnessRate{i}")).to_have_text(f"{p:.3f}%")
                assert page.evaluate("document.documentElement.scrollWidth <= innerWidth + 1")
        find("#witnessReset").click()
        expect(find("#witnessRate1")).to_have_text("70.624%")
        find(".resident-test").scroll_into_view_if_needed()
        capture(f"resident-test-{width}")
    size.focus()
    size.press("Tab")
    expect(guess).to_be_focused()
    guess.press("ArrowRight")
    expect(find("#witnessValue")).to_have_text("51%")
    guess.press("End")
    expect(find("#witnessRate0")).to_have_text("50.000%")
    page.set_viewport_size({"width": 1440, "height": 1000})
    find('.resident-test a[href="#emergence/771"]').click()
    expect(find("#firstPlus0")).to_have_text("70.624%")
    for width in (1440, 390, 320):
        page.set_viewport_size({"width": width, "height": 1000})
        for n in (4, 6, 8, 12, 20, 100):
            size.select_option(str(n))
            for v in (50, 80, 100):
                guess.fill(str(v))
                visible = math.sqrt(v*(100-v))/50
                low = (n+1)/(2*n)*visible
                bad = (n-1)/(2*n)*visible
                first = 50 + 50*low/math.sqrt(2)
                second = 50 + 50*bad/math.sqrt(2)
                for i in (0, 1):
                    expect(find(f"#firstPlus{i}")).to_have_text(f"{first:.3f}%")
                expect(find("#jointPlus0")).to_have_text("50.000%")
                expect(find("#jointPlus1")).to_have_text(f"{second:.3f}%")
                expect(find("#rangeText0")).to_have_text(f"{100*low:.2f}% to 100.00%")
                bound = "(one value)" if v == 50 else f"to {100*(1-bad):.2f}%"
                expect(find("#rangeText1")).to_have_text(f"{100*low:.2f}% {bound}")
                assert page.evaluate("document.documentElement.scrollWidth <= innerWidth + 1")
        find("#witnessReset").click()
        expect(find("#jointPlus1")).to_have_text("64.731%")
        find(".resident-test").scroll_into_view_if_needed()
        capture(f"resident-comparison-{width}")
    find('.resident-test a[href="#emergence/772"]').click()
    find('.derivation a[href="#proof/ClockNetwork.Resident.Ring.Side.joint"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Resident.Ring.Side.joint")
    page.set_viewport_size({"width": 1440, "height": 1000})
    goto("emergence/771")
    find('.resident-test a[href="#emergence/770"]').click()
    find('.derivation a[href="#check/time/check_clock_resident"]').click()
    expect(find("#detail h2 + pre")).to_contain_text("substitution 0.706239478")
    goto("emergence/766")
    find('.derivation a[href="#proof/ClockNetwork.Resident.Ring.equal_odds"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Resident.Ring.equal_odds")
    goto("overview")
    find('.clock-findings a[href="#emergence/773"]').click()
    cells, error = find("#neighbourCells"), find("#neighbourError")
    expect(find("#neighbourRate")).to_have_text("61.785%")
    for width in (1440, 390, 320):
        page.set_viewport_size({"width": width, "height": 1000})
        for n in (3, 4, 5, 6, 8, 12, 20, 100):
            cells.select_option(str(n))
            point = 50 + 100/(n*math.sqrt(2))
            for v in (0, .1, 1, 1.4, 1.5, 50):
                error.fill(str(v))
                spread = math.sqrt(v*(100-v))
                expect(find("#neighbourValue")).to_have_text(f"{v:.1f}%")
                expect(find("#neighbourRate")).to_have_text(f"{point:.3f}%")
                bounds = f"{50-spread:.3f}% to {50+spread:.3f}%" if v else "50.000%"
                expect(find("#neighbourInterval")).to_have_text(bounds)
                expect(find("#neighbourVerdict")).to_contain_text(
                    "outside" if point > 50 + spread else "inside")
                assert page.evaluate("document.documentElement.scrollWidth <= innerWidth + 1")
        find("#neighbourReset").click()
        expect(cells).to_have_value("6")
        expect(error).to_have_value("0")
        cells.focus()
        cells.press("Tab")
        expect(error).to_be_focused()
        error.press("ArrowRight")
        expect(find("#neighbourValue")).to_have_text("0.1%")
        error.fill("1")
        expect(find("#neighbourInterval")).to_have_text("40.050% to 59.950%")
        expect(find("#neighbourWhy")).to_contain_text("1.409%")
        find(".neighbour-test").scroll_into_view_if_needed()
        capture(f"resident-neighbour-{width}")
    page.reload()
    expect(find("#neighbourInterval")).to_have_text("50.000%")
    find('.neighbour-test a[href="#emergence/774"]').click()
    find('.derivation a[href="#proof/ClockNetwork.Resident.Ring.Cell.tradeoff"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Resident.Ring.Cell.tradeoff")
    goto("emergence/758")
    find('.resident-note a[href="#emergence/773"]').click()
    find('.neighbour-test a[href="#emergence/775"]').click()
    find('.derivation a[href="#check/time/check_clock_neighbour"]').click()
    expect(find("#detail h2 + pre")).to_contain_text("109 of 194")
    page.set_viewport_size({"width": 1440, "height": 1000})
    goto("emergence/773")
    find('.neighbour-test a[href="#emergence/777"]').click()
    expect(find("#labelPick")).to_have_text("111000")
    expect(find("#labelOdds")).to_contain_text("20 of 33")
    bits = find(".label-bits button")
    find("#labelTask").focus()
    page.keyboard.press("Tab")
    expect(bits.first).to_be_focused()
    bits.first.press("Space")
    expect(bits.first).to_have_attribute("aria-pressed", "true")
    # Use the bond test independently of the reader's pattern generator.
    valid = [a for a in range(64) if sum(((a >> j) ^ (a >> ((j+1)%6)) ^
                                        (j == 5)) & 1 for j in range(6)) == 1]
    for width in (1440, 390, 320):
        page.set_viewport_size({"width": width, "height": 1000})
        for task, target in (("exact", 364), ("either", 449), ("poorer", 364)):
            find("#labelTask").select_option(task)
            outcomes = page.evaluate("""() => {
              const buttons = [...document.querySelectorAll(".label-bits button")];
              const text = id => document.getElementById(id).textContent;
              return Array.from({length:64}, (_,s) => {
                const value = s.toString(2).padStart(6,"0");
                buttons.forEach((b,i)=>{
                  if ((b.getAttribute("aria-pressed")==="true") !== (value[i]==="1")) b.click();
                });
                const list = document.getElementById("labelOptions");
                if (document.documentElement.scrollWidth > innerWidth + 1 ||
                    [...list.children].some(r=>r.scrollWidth > r.clientWidth + 1)) throw Error("Guess grid overflows");
                return [text("labelPick"),text("labelOdds"),text("labelTotal"),
                  [...list.children].map(r=>[r.querySelector("span").textContent.slice(-6),
                    +r.querySelector("b").textContent,r.classList.contains("wins")])];
              });
            }""")
            correct = 0
            for s, (choice, detail, total, rows) in enumerate(outcomes):
                counts = {a: sum(a & t == s for t in range(64)) for a in valid}
                counts = {a: v for a, v in counts.items() if v}

                def wins(a, b):
                    adjacent = (a ^ b).bit_count() == 1
                    return a == b if task == "exact" else (
                        adjacent and (task == "either" or b.bit_count() < a.bit_count()))

                scores = {b: sum(v for a, v in counts.items() if wins(a, b)) for b in valid}
                pick = int(choice, 2)
                best = max(scores.values())
                assert scores[pick] == best
                assert f"{s:06b}" in detail and f"{best} of {sum(counts.values())}." in detail
                assert f"{target} of 768" in total
                assert {int(k, 2): (v, w) for k, v, w in rows} == {
                    a: (v, wins(a, pick)) for a, v in counts.items()}
                correct += best
            assert correct == target
        find("#labelReset").click()
        expect(find("#labelPick")).to_have_text("111000")
        expect(find("#labelOdds")).to_contain_text("20 of 33")
        find(".guess-test").scroll_into_view_if_needed()
        capture(f"resident-guess-{width}")
    find('.guess-test a[href="#emergence/778"]').click()
    find('.derivation a[href="#proof/ClockNetwork.Resident.Ring.Label.six"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Resident.Ring.Label.six")
    goto("emergence/777")
    find('.guess-test a[href="#check/time/check_clock_labels"]').click()
    expect(find("#detail h2 + pre")).to_contain_text("364 449 364")
    page.set_viewport_size({"width": 1440, "height": 1000})
    print("PASS: all notebook histories, detector bounds, 64 sign strings, 3 tasks, Lean and counts", flush=True)


def overlap_records(page, goto, capture):
    """Test all six-cell pairs, the cut, both phase conventions and spatial stacks."""
    find = page.locator

    def fit():
        assert page.evaluate("""() => document.documentElement.scrollWidth <= innerWidth+1 &&
          [...document.querySelectorAll(".overlap-lab, .overlap-pane, .overlap-lab .table-wrap")]
            .every(el => el.scrollWidth <= el.clientWidth+1)"""), page.url

    def picture(selector, name):
        find(selector).evaluate("el => el.scrollIntoView({block:'center'})")
        fit()
        capture(f"overlap-{name}-{width}")

    def knowledge(word, parity):
        a, b = word.split("/")
        union = [i for i in range(6) if a[i] == "1" or b[i] == "1"]
        known = set(range(6)) if parity and len(union) == 5 else set(union)
        return known, 2 ** max(0, 6 - len(union) - int(parity))

    goto("overview")
    find('.clock-findings a[href="#emergence/780"]').click()
    chosen, prior = find("#matchPair"), find("#matchPrior")
    expect(chosen).to_have_value("111000/110000")
    expect(prior).to_have_value("110000/100000")
    keys = chosen.locator("option").evaluate_all("nodes=>nodes.map(o=>o.value)")
    assert len(set(keys)) == len(keys) == 24
    for parity in (True, False):
        find("#matchParity").set_checked(parity)
        for key in keys:
            chosen.select_option(key)
            a, b = key.split("/")
            k, = [i for i in range(6) if a[i] != b[i]]
            side = "A" if (a[k] == a[k-1]) == (k == 0) else "B"
            view, total = knowledge(key, parity)
            expect(find("#matchHere .overlap-total")).to_contain_text(f"{total} possible")
            knows_a = a[k] == "1" or (parity and a.count("1") == 5)
            knows_b = b[k] == "1" or (parity and b.count("1") == 5)
            gain = "Both banks" if knows_a and knows_b else "Only A" if knows_a else "Only B"
            expect(find("#pairGain")).to_contain_text(gain)
            expect(find("#matchHere .overlap-read")).to_contain_text(f"Break in {side} at cell {k+1}")
            expect(find("#matchHere tbody tr:last-child td")).to_have_text(
                [digit if i in view else "?" for i, digit in enumerate("011010")])
            observed = find("#matchHere").text_content()
            neighbours = prior.locator("option").evaluate_all("nodes=>nodes.map(o=>o.value)")
            assert len(set(neighbours)) == 3 and "" in neighbours
            for other in neighbours:
                prior.select_option(other)
                assert observed == find("#matchHere").text_content()
                if not other:
                    expect(find("#matchClaim")).to_contain_text("no acquisition")
                    continue
                assert other in keys
                u, v = other.split("/")
                i, = [x for x in range(6) if a[x] != u[x]]
                j, = [x for x in range(6) if b[x] != v[x]]
                assert (i-j) % 6 in (1, 5) and k in (i, j)
                old, count = knowledge(other, parity)
                expect(find("#matchThere .overlap-total")).to_contain_text(f"{count} possible")
                expect(find("#matchThere .overlap-read")).to_contain_text(f"Break in {side}")
                verdict = "Yes, if" if old < view else "already gives" if k in old else "replaces"
                expect(find("#matchClaim")).to_contain_text(verdict)
    for width in (1440, 390, 320):
        page.set_viewport_size({"width": width, "height": 1040})
        find("#pairReset").click()
        expect(find("#matchHere .overlap-total")).to_contain_text("4 possible")
        expect(find("#matchThere .overlap-total")).to_contain_text("8 possible")
        picture("#overlapRecords", "records")
        chosen.focus()
        chosen.press("Tab")
        expect(prior).to_be_focused()
        prior.select_option("111100/111000")
        expect(prior).to_have_value("111100/111000")
        expect(find("#matchThere .overlap-total")).to_contain_text("2 possible")
        expect(find("#matchClaim")).to_contain_text("already gives answer 3")
        find("#matchSwap").click()
        expect(chosen).to_have_value("110000/111000")
        expect(prior).to_have_value("111000/111100")
        expect(find("#matchHere .overlap-read")).to_contain_text("Break in A")
        find("#overlapRecords summary").click()
        expect(find("#matchSources code")).to_have_count(6)
        find("#matchParity").uncheck()
        expect(find("#matchSources code")).to_have_count(12)
        fit()
        find("#overlapRecords summary").click()
    page.reload()
    expect(prior).to_have_value("110000/100000")
    find('#overlapRecords a[href="#emergence/783"]').click()
    for width in (1440, 390, 320):
        page.set_viewport_size({"width": width, "height": 1000})
        find("#wireReset").click()
        expect(find("#wireAnswer")).to_contain_text("Only 1 fits")
        expect(find("#relay0 .relay-meta")).to_contain_text("ends disagree")
        expect(find(".wire-fault.failed")).to_have_count(1)
        flag = find('button[aria-label="Flag 5"]')
        flag.focus()
        flag.press("Space")
        expect(flag).to_have_attribute("aria-pressed", "true")
        expect(find(".wire-fault.failed")).to_have_count(3)
        expect(find("#wireAnswer")).to_contain_text("Only 1 fits")
        picture("#overlapWiring", "wiring")
        find('button[aria-label="Lamp 5"]').click()
        expect(find("#wireAnswer")).to_contain_text("Only 0 fits")
        expect(find("#relay0 .relay-title span")).to_have_text("2 solutions")
        expect(find("#relay1 .relay-title span")).to_have_text("0 solutions")
        find("#wireOpen").check()
        expect(find("#wireAnswer")).to_have_text("Both readings fit.")
        expect(find("#overlapWiring .relay-fit")).to_have_count(2)
        fit()
    goto("emergence/792")
    bias = find("#phaseBias")
    for width in (1440, 390, 320):
        page.set_viewport_size({"width": width, "height": 940})
        find("#phaseReset").click()
        expect(find("#orderLeft")).to_have_text("80%")
        expect(find("#orderRight")).to_have_text("20%")
        expect(find("#tieLeft")).to_have_text("68%")
        expect(find("#tieRight")).to_have_text("68%")
        expect(find("#signalLeft")).to_have_text("+0.4800")
        expect(find("#signalRight")).to_have_text("−0.4800")
        picture("#overlapPhase", "phase")
        find("#phaseSign").select_option("opposite")
        expect(find("#signalRight")).to_have_text("+0.4800")
        expect(find("#phaseClaim")).to_contain_text("anonymous copy test agrees")
        find("#phaseSign").select_option("same")
        bias.press("Home")
        expect(find("#signalRight")).to_have_text("0.0000")
        expect(find("#phaseClaim")).to_contain_text("anonymous copy test agrees")
        bias.fill("50")
        expect(find("#phaseClaim")).to_contain_text("coincide")
        bias.press("End")
        expect(find("#tieLeft")).to_have_text("100%")
        expect(find("#phaseClaim")).to_contain_text("anonymous copy test agrees")
        fit()
    find('#overlapPhase a[href="#check/time/check_clock_pair_phase"]').click()
    expect(find("h2 + pre").first).to_contain_text("two zero modes")
    goto("emergence/796")
    size, anchor = find("#stackSize"), find("#stackAnchor")
    straight, parity = find("#stackStraight"), find("#stackParity")
    summary = find("#stackSummary")
    counts = find("#stackCounts td")
    expect(anchor.locator("option")).to_have_count(12)
    for width in (1440, 390, 320):
        page.set_viewport_size({"width": width, "height": 1060})
        find("#stackReset").click()
        expect(size).to_have_value("6")
        expect(anchor).to_have_value("000000")
        expect(counts).to_have_text(["5", "5", "1", "1"])
        picture("#overlapStack", "stack")
        straight.focus()
        straight.press("Space")
        expect(summary).to_contain_text("32 layouts")
        expect(counts).to_have_text(["5", "1", "1", "16"])
        size.select_option("13")
        expect(summary).to_contain_text("4096 layouts")
        fit()
        straight.check()
        for m in (2, 5, 6, 7, 8, 13):
            size.select_option(str(m))
            expect(summary).to_contain_text(f"2 layouts fit. The two shown differ at {m-(m+5)//6} bank")
            rows = find("#stackRows td").all_text_contents()
            assert len(rows) == 2*m
            assert [j for j in range(m) if rows[2*j] == rows[2*j+1]] == list(range(0, m, 6))
            for layout in (rows[::2], rows[1::2]):
                for j in range(1, m):
                    assert layout[j-1]+"/"+layout[j] in keys
                    if j > 1:
                        assert layout[j] != layout[j-2]
            for read in (False, True):
                parity.set_checked(read)
                direct = min(m-1, 6)
                n = 2 ** max(0, 6-direct-int(read))
                expect(counts).to_have_text([str(direct)]*2 + [str(n)]*2)
        size.select_option("2")
        anchor.select_option("111111")
        expect(counts).to_have_text(["6", "6", "1", "1"])
        fit()
    find('#overlapStack a[href="#check/time/check_clock_stacks"]').click()
    expect(find("h2 + pre").first).to_contain_text("0.0100   0.1000   0.0100")
    goto("emergence/802")
    probes = find("#diagGates button")
    pair = find("#diagPair")
    verdict = find("#diagVerdict")
    # Check the entire decision table without thousands of browser round trips.
    # Independently group pairs by the disagreement in each connected column.
    outcomes = page.evaluate("""() => {
      const buttons = [...document.querySelectorAll("#diagGates button")];
      const pair = document.querySelector("#diagPair");
      return Array.from({length:64}, (_,m) => {
        buttons.forEach((b,i) => {
          if ((b.getAttribute("aria-pressed")==="true") !== Boolean(m & 1<<i)) b.click();
        });
        return [...pair.options].map(o => {
          pair.value = o.value;
          pair.dispatchEvent(new Event("change"));
          return [o.value,buttons.map(b=>b.querySelector("b").textContent).join(""),
            document.querySelector("#diagVerdict").textContent,
            document.querySelector("#diagOptions").hidden];
        });
      });
    }""")
    for m, table in enumerate(outcomes):
        assert len(table) == 24 and {x[0] for x in table} == set(keys)
        covers = all(m & 1 << i or m & 1 << ((i+1) % 6) for i in range(6))
        for key, reading, call, complete in table:
            a, b = key.split("/")
            k, = [i for i in range(6) if a[i] != b[i]]
            reverse = (b[k] == b[k-1]) == (k == 0)
            assert reading == "".join("–" if not m & 1 << i else
                                      "≠" if reverse and i in (k, (k+1) % 6) else "="
                                      for i in range(6))
            assert complete == covers
            expected = ("Reverse" if "≠" in reading else "Forward" if covers else "Both")
            assert call.startswith(expected)
    for width in (1440, 390, 320):
        page.set_viewport_size({"width": width, "height": 1000})
        find("#diagReset").click()
        expect(verdict).to_have_text("Reverse alignment.")
        expect(find("#diagCover")).to_contain_text("3 probes decide every legal pair")
        picture("#overlapProbes", "probes")
        probes.nth(2).focus()
        probes.nth(2).press("Space")
        expect(find("#diagSet")).to_have_value("custom")
        expect(verdict).to_have_text("Both alignments fit.")
        expect(find("#diagOther")).to_be_visible()
        reading = probes.locator("b").all_text_contents()
        find("#diagOther").click()
        expect(pair).to_have_value("111000/111100")
        assert reading == probes.locator("b").all_text_contents()
        find("#diagSet").select_option("010101")
        expect(verdict).to_have_text("Forward alignment.")
        find("#diagSet").select_option("111111")
        probes.nth(0).click()
        probes.nth(1).click()
        find("#diagBlind").click()
        expect(verdict).to_have_text("Both alignments fit.")
        expect(find("#diagOther")).to_be_visible()
        fit()
    find('#overlapProbes a[href="#emergence/803"]').click()
    find('.derivation a[href="#proof/ClockNetwork.Overlap.Network.Six.counterexample"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Overlap.Network.Six.counterexample")
    goto("emergence/801")
    find('.derivation a[href="#proof/ClockNetwork.Overlap.Network.Six.distinction"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Overlap.Network.Six.distinction")
    goto("emergence/780")
    find('.derivation a[href="#proof/ClockNetwork.Overlap.RingPair.no_test"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Overlap.RingPair.no_test")
    page.set_viewport_size({"width": 1440, "height": 1000})
    print("PASS: 24 pairs, both parity settings, both neighbours and no occupation, wiring, coherent copies, stacks and 64 probe sets", flush=True)


def direction_paper(page, goto, capture):
    """Exercise the paper, exact-vs-achievable labels and cross-links without network access."""
    find = page.locator
    goto("direction")
    expect(find("#direction .resource-links").first).to_contain_text("64 linked proofs")
    expect(find("#direction .resource-links").first).to_contain_text("1 check")
    expect(find("#direction .direction-index a")).to_have_count(64)
    expect(find("#direction [download]")).to_have_count(2)
    find('#direction a[href="#direction?lab=delay"]').click()
    expect(find("#delayLab")).to_be_in_viewport()
    for field, expected in (("Three", "0.5608924112"), ("Four", "0.5608924112"),
                            ("Copies", "0.5745776683"), ("Five", "0.5625838671")):
        expect(find("#delay" + field)).to_have_text(expected)
    expect(find("#delayStatus")).to_contain_text("0, 5, 10")
    capture("direction-six")
    find("#delayCut").press("ArrowLeft")
    expect(find("#delayStatus")).to_contain_text("through date 9")
    expect(find("#delayCopies")).to_have_text("0.5000000000")
    expect(find("#delayFive")).to_have_text("Needs date 10")
    page.reload()
    expect(find("#delayCut")).to_have_value("9")
    find("#delayCut").press("End")
    find('[data-delay="flip"]').click()
    expect(find("#delaySignal")).to_have_text("−0.1054688")
    expect(find("#delayThree")).to_have_text("0.5608924112")
    find('[data-delay="real"]').click()
    expect(find("#delaySignal")).to_have_text("0")
    expect(find("#delayStatus")).to_contain_text("Hidden forever")
    find('[data-delay="twist"]').click()
    expect(find("#delaySignal")).to_have_text("−0.0625000")
    find("#delayChance").press("Home")
    expect(find("#delayStatus")).to_contain_text("Hidden forever")
    find("#delayChance").press("End")
    expect(find("#delaySignal")).to_have_text("0")

    for d in range(2, 17):
        find("#delayDimension").fill(str(d))
        find('[data-delay="max"]').click()
        s = 2/(d+2)*(d/(d+2))**(d/2)
        expect(find("#delayEnd")).to_have_text(str(2*d-2))
        for field, value in (("Three", s/math.sqrt(3)), ("Copies", s/math.sqrt(2))):
            assert abs(float(find("#delay" + field).inner_text()) - (0.5+value)) < 6e-11
        if d == 2:
            expect(find("#delayFour")).to_have_text("Needs 4 dates")
            expect(find("#delayFive")).to_have_text("Doesn’t fit")
        else:
            assert abs(float(find("#delayFive").inner_text()) - (0.5+(1+2/(d+2)/9)*s/math.sqrt(3))) < 6e-11

    goto("library?book=direction&type=lean")
    expect(find("#resultCount")).to_have_text("64 results")
    goto("library?book=direction&type=lean&q=lastsignal+universal")
    find('a.hit[href="#proof/ClockNetwork.LastSignal.universal"]').click()
    expect(find(".direction-back")).to_contain_text("Theorem 3")
    find('.direction-back a[href="#page/direction/13"]').click()
    expect(find(".manuscript")).to_contain_text("Proof of Theorem 3")
    find('.paper-proofs a[href="#proof/ClockNetwork.LastForm.extremizers"]').click()
    expect(find(".direction-back")).to_contain_text("two optimal classes")
    goto("page/direction/3")
    expect(find(".manuscript img")).to_have_count(1)
    find('#detail a[href="#check/time/check_clock_delay"]').click()
    expect(find("#detail h2 + pre")).to_contain_text("0.5745776683")
    expect(find("#detail h2 + pre")).to_contain_text("Five ports at d = 6 give 0.5667659649")
    find('.direction-back a[href="#page/direction/22"]').click()
    expect(find(".manuscript")).to_contain_text("252 blocks")
    find('#detail a[href="#check/time/check_clock_delay"]').click()
    find('.direction-back a[href="#page/direction/3"]').click()
    expect(find(".manuscript table")).to_contain_text("0.5625838671")
    goto("page/direction/4")
    find('.manuscript a[href="#page/direction/24?cite=12"]').click()
    expect(find(".cited")).to_contain_text("Pullagurla")
    expect(find(".cited")).to_be_in_viewport()
    expect(find(".cited a")).to_have_attribute("href", "https://doi.org/10.5281/zenodo.24914421")
    goto("page/direction/19")
    expect(find(".manuscript")).to_contain_text("AI tools are not authors")
    for width in (390, 320):
        page.set_viewport_size({"width": width, "height": 910})
        goto("direction?lab=delay&d=16&last=29")
        expect(find("#delayStatus")).to_contain_text("through date 29")
        assert find("#delayTrack b").last.bounding_box()["height"] < 20
        goto("page/direction/21")
        expect(find('.manuscript mover mo[stretchy="true"]').first).to_have_text("‾")
        assert page.evaluate("""() => [...document.querySelectorAll(".manuscript .formula")].every(
          el => el.scrollWidth <= el.clientWidth+1)""")
        capture(f"paper-proof-{width}")
    page.set_viewport_size({"width": 1440, "height": 1000})
    print("PASS: clock direction scores, date limits, linked proofs, citations and mobile paper", flush=True)


def check_entry_points(page, capture):
    """Both local index files must open the styled, searchable reader."""
    shortcut = (DOC.parent / "src/index.html").as_uri()
    for start, width in ((shortcut, 1440), (shortcut, 390), (DOC.as_uri(), 1440)):
        page.set_viewport_size({"width": width, "height": 900})
        page.goto(start)
        expect(page.locator("#overview h1")).to_be_visible()
        expect(page).to_have_url(DOC.as_uri())
        expect(page.locator(".layout")).to_have_css("display", "grid" if width == 1440 else "block")
        expect(page.locator("#maskResult")).to_have_text("A → B → C")
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth + 1")
        capture(("shortcut" if start == shortcut else "reader") + f"-{width}")
    suffix = "?view=offline#library?book=frontiers&type=note"
    page.goto(shortcut + suffix)
    expect(page).to_have_url(DOC.as_uri() + suffix)
    expect(page.locator("#bookFilter")).to_have_value("frontiers")
    expect(page.locator("#types [data-type=note]")).to_have_attribute("aria-pressed", "true")
    page.set_viewport_size({"width": 1440, "height": 1000})
    print("PASS: both offline entry points, embedded styles and saved search links", flush=True)


def run(browser, url, screenshots, all_routes):
    page = browser.new_page(viewport={"width": 1440, "height": 1000})
    errors = []
    canceled_media = []
    external = set()
    page.on("pageerror", lambda error: errors.append(str(error)))
    page.on("console", lambda m: errors.append(m.text) if m.type == "error" else None)
    def failed(request):
        # Chrome cancels speculative media reads on seeking or leaving a film.
        # Verify decoded frames, advancement and captions for each player below.
        if request.resource_type == "media" and request.failure == "net::ERR_ABORTED":
            canceled_media.append((Path(urlsplit(request.url).path).name,
                                   request.headers.get("range", "no range")))
        else:
            errors.append((request.url[:120], request.failure))

    page.on("requestfailed", failed)
    page.on("response", lambda r: errors.append((r.url[:120], r.status)) if r.status >= 400 else None)

    def local_requests(route):
        target = urlsplit(route.request.url)
        if target.scheme in ("http", "https") and target.netloc != urlsplit(url).netloc:
            external.add(target.netloc)
            route.abort()
        else:
            route.continue_()

    page.route("**/*", local_requests)
    find = page.locator

    def capture(name):
        if screenshots:
            screenshots.mkdir(exist_ok=True, parents=True)
            page.screenshot(path=screenshots / f"{name}.png")

    def fit():
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth + 1"), page.url

    def goto(anchor):
        page.goto(url + "#" + anchor)
        root = anchor.split("?")[0]
        expect(find("#" + ("detail" if "/" in root or root == "literature" else root))).to_be_visible()
        expect(find("h1:visible")).to_have_count(1)
        fit()

    print(browser.version, url, flush=True)
    if url == DOC.as_uri():
        check_entry_points(page, capture)
    page.goto(url)
    expect(find(".summary-link")).to_have_count(14)
    expect(find("#networkScore")).to_have_text("0.603553")
    capture("overview")
    findings(page, goto)
    intervention_tests(page, goto, capture)
    frontier_studies(page)
    order_echo(page, goto, capture)
    local_clock(page, goto, capture)
    still_clock(page, goto, capture)
    resident_observer(page, goto, capture)
    overlap_records(page, goto, capture)
    direction_paper(page, goto, capture)
    goto("overview")
    find(".new-work a").last.click()
    expect(find("#bookFilter")).to_have_value("new")
    with (ROOT / "studies/lean-audit.tsv").open() as f:
        added = [r["declaration"] for r in csv.DictReader(f, delimiter="\t")
                 if r["source"].startswith("studies/formal/")]
    expect(find("#resultCount")).to_have_text(f"{len(added):,} results")
    find("#more").click()
    expect(find(".hit")).to_have_count(60)
    late = find(f'a.hit[href="#proof/{added[53]}"]')
    late.click()
    expect(find("#detail .symbol")).to_have_text(added[53])
    page.go_back()
    expect(late).to_be_focused()
    expect(late).to_be_in_viewport()
    expect(find(".hit")).to_have_count(60)
    goto("overview")
    find('[data-shape="chain"]').click()
    expect(find("#networkScore")).to_have_text("0.250000")
    expect(find("#routeLabel")).to_contain_text("One route")
    find('[data-shape="triangle"]').click()
    page.get_by_text("Start with the proof").click()
    expect(find("#phase")).to_be_visible()
    find("#chapters a[href='#readout']").click()
    expect(find("#stations")).to_be_visible()
    find("#stations").fill("3")
    expect(find("#newRange")).to_have_text("1")
    find("#stations").press("ArrowRight")
    expect(find("#oldRange")).to_have_text("1–2")
    expect(find("#newRange")).to_have_text("2")
    find("#stations").fill("6")
    expect(find("#newRange")).to_have_text("4")
    find("#stations").press("ArrowRight")
    expect(find("#newRange")).to_have_text("4–5")
    for _ in range(3):
        find("#stations").press("ArrowRight")
    expect(find("#tolerance")).to_contain_text("within 0.001")
    goto("cost")
    expect(find("#proofIndex li")).to_have_count(21)
    capture("ring-cost")

    def center(selector):
        find(selector).evaluate("el => el.scrollIntoView({block:'center'})")

    expect(find("#sixShape")).to_have_text("Alternating triangle")
    center("#sixLab")
    capture("six-layout")
    find('[data-links="02 03 04"]').click()
    expect(find("#sixShape")).to_have_text("Three-link star")
    find("#sixC").select_option("24")
    expect(find("#sixShape")).to_have_text("Bent path")
    assert page.url.endswith("#cost?layout=02+03+24")
    page.reload()
    expect(find("#sixShape")).to_have_text("Bent path")
    find("#sixArgument").click()
    expect(find("#detail h1")).to_contain_text("02 03 24")
    goto("library?q=52+30+20")
    expect(find("#results a").first).to_have_attribute("href", "#cost?layout=02+03+25")
    find("#results a").first.click()
    expect(find("#sixShape")).to_have_text("Crossed path")
    find("#sixProof").click()
    expect(find("#detail .symbol")).to_have_text("RingSix.row_2_03")
    goto("cost")
    totals = page.evaluate("""() => {
      const data = JSON.parse(document.getElementById("archive").textContent);
      const names = new Set(data.modules.flatMap(m => m.declarations.map(d => d[0])));
      const menus = [...document.querySelectorAll(".six-selects select")];
      const totals = {};
      for (const [key, layout] of Object.entries(data.layouts)) {
        history.replaceState(null, "", "#cost?layout=" + key.replaceAll(" ", "+"));
        dispatchEvent(new HashChangeEvent("hashchange"));
        const ref = document.querySelector("#sixProof").hash.slice(7);
        if (menus.map(m => m.value).join(" ") !== key ||
            document.querySelectorAll("#sixRing path").length !== 3 ||
            !document.querySelector("#sixDesc").textContent.includes(key) ||
            !document.querySelector("#sixWitness").textContent.includes(layout.normal) ||
            !document.querySelector("#sixReason").textContent ||
            !names.has(ref) || ref !== "RingSix." + layout.row) throw Error("Bad layout " + key);
        totals[layout.kind] = (totals[layout.kind] || 0) + 1;
      }
      return totals;
    }""")
    assert totals.pop("single") + totals.pop("double") == 144
    assert totals == dict(miss=504, star=6, straight=6, crossed=6, chain=12, alternating=2)
    print("PASS: all 680 placements, permuted search, controls, reload and Lean table links", flush=True)
    goto("cost")
    for mode in ("one", "two"):
        find(f'button[data-mode="{mode}"]').click()
        expect(find("#swapRing .aux")).to_have_count(1 if mode == "one" else 2)
        for freeze in ("no", "yes"):
            find(f'button[data-freeze="{freeze}"]').click()
            for z in range(16):
                find(f'[data-cell="{z}"]').click()
                mismatch = ((z ^ 5).bit_count() if mode == "one"
                            else (z >> 2).bit_count() + 2*(z & 1))
                if freeze == "no":
                    mismatch = 0
                expect(find("#swapRing .split")).to_have_count(mismatch)
                expect(find("#swapRing .wrong")).to_have_count(2*mismatch)
                if mode == "two" and z == 0 and freeze == "yes":
                    expect(find("#swapWhy")).to_contain_text("Only the internal bit")
                if z == 15 and freeze == "yes":
                    center("#cellGrid")
                    capture("square" if mode == "one" else "pentagon")
    find('[data-cell="15"]').press("ArrowUp")
    expect(find('[data-cell="11"]')).to_be_focused()
    expect(find('[data-cell="11"]')).to_have_attribute("aria-pressed", "true")
    center("#retryLab")
    capture("tail-bound")
    optimum = .5 + (math.sqrt(2)-1)/8
    for n in range(21):
        find("#attempts").fill(str(n))
        left = (2/3)**n
        expect(find("#cutScore")).to_have_text(f"{(1-left)*optimum:.6f}")
        expect(find("#cutDelta")).to_have_text(f"{left*optimum:.6f}")
        expect(find("#cutBound")).to_have_text(f"{left:.6f}")
    for n in range(9):
        find("#offsetBits").fill(str(n))
        a = math.pi / 4
        k = 2**n
        midpoints = [a * ((2*i + 1) / k - 1) for i in range(k)]
        scale = sum(map(math.cos, midpoints)) / k if n else 0.5
        expect(find("#guessedScore")).to_have_text(f"{optimum*scale:.6f}")
        expect(find("#fullScore")).to_have_text(f"{optimum*math.sin(a)/a:.6f}")
        expect(find("#phaseArc .tip")).to_have_count(k)
        if n in (0, 2):
            center("#recordLab")
            capture(f"record-{n}")
    find('#proofIndex a[href="#ring/3"]').click()
    expect(find("#detail h1")).to_contain_text("physical protocol")
    expect(find(".derivation math")).not_to_have_count(0)
    capture("physical-reduction")
    find(".page-picker select").select_option("9")
    expect(find("#detail h1")).to_contain_text("uniform loss")
    find('.derivation a[href="#proof/RingGap.uniform_gap"]').click()
    expect(find("#detail .symbol")).to_have_text("RingGap.uniform_gap")
    find('.module-scope a[href="#ring/9"]').click()
    expect(find(".derivation")).to_contain_text("The order matters")
    find(".step-nav a").last.click()
    expect(find("#detail h1")).to_contain_text("large jump")
    goto("page/cost/8")
    find("#detail .revision a").click()
    expect(find("#detail h1")).to_contain_text("unfinished runs")
    find('.derivation a[href="#proof/RingResult.fixed_allocation"]').click()
    expect(find("#detail .symbol")).to_have_text("RingResult.fixed_allocation")
    goto("ring/2")
    find('.derivation a[href="#proof/RingJointInput.bound"]').click()
    expect(find("#detail .symbol")).to_have_text("RingJointInput.bound")
    goto("library?type=guide&book=cost&q=principal+angle")
    expect(find("#results a").first).to_have_attribute("href", "#ring/14")
    find("#results a").first.click()
    expect(find(".derivation mark").first).to_be_visible()
    find(".derivation .formula").last.evaluate("el => el.scrollIntoView({block:'center'})")
    capture("transcript")
    find('.derivation a[href="#proof/RingResult.transcript"]').click()
    expect(find("#detail .symbol")).to_have_text("RingResult.transcript")
    goto("library?type=guide&book=cost&q=convex+cone")
    expect(find("#results a").first).to_have_attribute("href", "#ring/4")
    find("#results a").first.click()
    expect(find(".derivation mark").first).to_be_visible()
    goto("proof/RingResult.interval")
    find(".signature summary").click()
    expect(find(".signature pre")).to_contain_text("finiteCost")
    capture("cost-interval")
    find('.uses a[href="#proof/RingResult.bounds"]').click()
    expect(find("#detail .symbol")).to_have_text("RingResult.bounds")
    find('.used-by a[href="#proof/RingResult.interval"]').click()
    expect(find("#detail .symbol")).to_have_text("RingResult.interval")
    goto("proof/RingResult.physical_gap")
    center(".proof-links")
    capture("proof-links")
    find('.uses a[href="#proof/RingResult.occupation"]').click()
    find('.uses a[href="#proof/RingPairs.equivalent"]').click()
    expect(find("#detail .symbol")).to_have_text("RingPairs.equivalent")
    goto("proof/RingResult.greatest")
    find('.uses a[href="#proof/RingBenchmark.from_family"]').click()
    expect(find("#detail .symbol")).to_have_text("RingBenchmark.from_family")
    print("PASS: ring derivation, 64 input cases, 21 cutoffs, 9 record depths, search and Lean links", flush=True)
    goto("time?lab=records")
    expect(find("#recordRoots")).to_contain_text("0, 1")
    expect(find("#recordRing .lab-number")).to_have_text("3 / 4")
    center("#clockLab")
    capture("clocks")
    find("#recordHide").check()
    expect(find("#recordRing .lab-number")).to_have_text("0 / 4")
    expect(find("#recordRoots")).to_contain_text("5, 0, 1, 2, 3")
    find("#recordHide").uncheck()
    find('[data-bits="101010"]').click()
    expect(find("#recordRate")).to_contain_text("96/96")
    find("#recordSetup summary").click()
    find("#recordSize").select_option("0")
    expect(find("#recordArm")).to_be_disabled()
    expect(find("#recordRoots")).to_have_text("All six origins fit")
    # Exercise the actual controls. Compare to the exact fractions from the independent
    # program that groups words with identical visible data in check_clock_wall.py.
    if all_routes:
        census = page.evaluate(r"""() => {
          const el = id => document.getElementById(id);
          const change = (id,v) => { el(id).value = v; el(id).dispatchEvent(new Event('change')); };
          const bits = [...el('recordBits').children];
          let count = 0, total = 0, complete = 0, probes = 0;
          for (let p = 0; p < 64; p++) {
            bits.forEach((b,i) => { if (+b.querySelector('b').textContent !== ((p >> i) & 1)) b.click(); });
            let sum = 0, ok = 0;
            for (let t = 0; t < 6; t++) {
              change("recordOrigin",t);
              for (let k = 0; k <= 5; k++) {
                change("recordSize",k);
                for (let a = 0; a < Math.max(k,1); a++) {
                  change("recordArm",a);
                  const [c,w] = document.querySelector('#recordRing .lab-number').textContent.split(" / ").map(Number);
                  if (w !== Math.max(0,k-1) || c > w || (k && !el("recordRoots").textContent.includes(String(t))))
                    throw Error([p,t,k,a,c,w]);
                  count++;
                  sum += c;
                  ok += Number(c === w);
                }
              }
            }
            if (!el("recordRate").textContent.includes("Complete in " + ok + "/96")) throw Error("Mean " + p);
            total += sum;
            complete += ok;
            probes += Number(ok === 96);
          }
          return [count,total,complete,probes];
        }""")
        assert census == [6144, 479*24, 329*12, 5], census
        print("PASS: all 6,144 six-clock records, 5 universal binary assignments", flush=True)
    find("#recordSetup summary").click()
    find('[data-lab="flips"]').click()
    expect(find("#writeStat")).to_contain_text("2 / 6 occupied")
    find("#writeSites button").first.click()
    expect(find("#writeNote")).to_contain_text("Cannot erase 0")
    find("#writeSites button").nth(1).click()
    find("#writeSites button").first.click()
    expect(find("#writeStat")).to_contain_text("0 / 6 occupied")
    expect(find("#writeWall")).to_contain_text("6.25%")
    find('[data-word="122220"]').click()
    expect(find("#writeWall")).to_contain_text("1.04%")
    find('[data-word="222222"]').click()
    expect(find("#writeRing .lab-number")).to_have_text("0%")
    expect(find("#writeWall")).to_contain_text("0%")
    find("#wallColors").select_option("2")
    expect(find("#writeWall")).to_contain_text("33.33%")
    center("#clockLab")
    capture("clock-control")
    find('[data-lab="range"]').click()
    expect(find("#routeMass")).to_have_text("8 of 96 histories · 8.33%")
    expect(find("#routeNote")).to_contain_text("4.17%")
    expect(find("#routeGap")).to_contain_text("0.66%")
    find("#clockLarge").click()
    expect(find("#clockSteps")).to_have_text("160")
    expect(find("#routeGap")).to_contain_text("2.47%")
    find("#clockD").fill("319")
    expect(find("#routeNote")).to_contain_text("Clockwise lane · 0%")
    find("#clockFar").click()
    center("#clockLab")
    capture("clock-range")
    find('[data-lab="hands"]').click()
    expect(find("#handStat")).to_contain_text("2/16")
    expect(find("#handNote")).to_contain_text("0.250")
    find("#spinState").select_option("0.5")
    expect(find("#handNote")).to_contain_text("0.125")
    find("#axisReset").check()
    expect(find("#handNote")).to_contain_text("0.500")
    find("#axisReset").uncheck()
    find("#spinState").select_option("1")
    find("#spinStep").select_option("quarter")
    find("#handD").fill("-1")
    expect(find("#handNote")).to_contain_text("-90°")
    center("#clockLab")
    capture("clock-lag")
    page.reload()
    expect(find('[data-pane="hands"]')).to_be_visible()
    find('[data-lab="hidden"]').click()
    expect(find("#hiddenRead")).to_contain_text("1/24")
    expect(find("#hiddenState")).to_contain_text("0%. Excess energy · 0.016747")
    expect(find("#slideNote")).to_contain_text("Two cycles of length 12")
    find("#hiddenStep").fill("11")
    expect(find("#slideNote")).to_contain_text("(5, 3) → (0, 0)")
    for q in (4, 5, 7):
        find("#hiddenCount").select_option(str(q))
        period = math.lcm(6, q)
        expect(find("#phaseGrid rect")).to_have_count(6*q)
        expect(find("#hiddenStep")).to_have_attribute("max", str(period-1))
        for prep, hits, overlap, cost in (
                ("flat", 24, "100.00", 0),
                ("tilt", 304, "71.05", 3/152),
                ("winding", 24, "0", 4*math.sin(math.pi/period)**2/16)):
            find("#hiddenMode").select_option(prep)
            expect(find("#hiddenRead")).to_contain_text(f"1/{hits}")
            expect(find("#hiddenState")).to_contain_text(f"{overlap}%. Excess energy · {cost:.6f}")
    center("#clockLab")
    capture("clock-hidden")
    find('#clockLab a[href="#emergence/30"]').click()
    find('.derivation a[href="#proof/ClockNetwork.Wall.coherent"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Wall.coherent")
    goto("time?lab=hidden")
    expect(find('[data-pane="hidden"]')).to_be_visible()
    print("PASS: hidden phases, wraparound, three preparations at each of 4, 5 and 7 colors", flush=True)
    find('[data-lab="bell"]').click()
    expect(find("#bellRead")).to_have_text("Score 2.12132 · Above 2")
    center("#clockLab")
    capture("clock-bell")
    page.reload()
    expect(find('[data-pane="bell"]')).to_be_visible()
    find('[data-keep="0"]').click()
    expect(find("#bellRead")).to_contain_text("1.23744")
    find('[data-keep="80"]').click()
    expect(find("#bellRead")).to_contain_text("Below 2")
    find("#bellAxis").select_option("tuned")
    expect(find("#bellRead")).to_contain_text("Above 2")
    expect(find("#bellThreshold")).to_contain_text(f"{100*math.sqrt(3/5):.2f}%")
    find('[data-bell="payload"]').click()
    find('[data-keep="0"]').click()
    expect(find("#bellRead")).to_contain_text("2.04918")
    expect(find("#bellThreshold")).to_contain_text("every arrow")
    find("#bellCopy").select_option("full")
    expect(find("#bellThreshold")).to_contain_text("83.33%")
    find("#bellAxis").select_option("fixed")
    expect(find("#bellRead")).to_contain_text("1.74768")
    expect(find("#bellThreshold")).to_contain_text("83.69%")
    for n in (4, 6, 12, 100):
        B = 1+math.comb(n, 2)
        z, x = (B-2)/B, math.comb(n-1, 2)/B
        p, r = math.comb(n, 3)/(n*B), math.comb(n-1, 3)/(n*B)
        find("#bellSize").fill(str(n))
        for channel in ("full", "arrows"):
            find("#bellCopy").select_option(channel)
            for axes in ("tuned", "fixed"):
                find("#bellAxis").select_option(axes)
                for frac in (0, 17, 94, 100):
                    find("#bellKeep").fill(str(frac))
                    keep = frac/100
                    find('[data-bell="order"]').click()
                    tilt = math.atan2(keep*x, z) if axes == "tuned" else math.pi/4
                    score = 2*(z*math.cos(tilt)+keep*x*math.sin(tilt))
                    expect(find("#bellRead")).to_contain_text(f"{score:.5f}")
                    find('[data-bell="payload"]').click()
                    b = keep if channel == "full" else 1
                    tilt = math.atan2(p, b*r if axes == "tuned" else r)
                    score = 2*(1-p-(1-b)*(p-r)+math.cos(tilt)*b*r+math.sin(tilt)*p)
                    expect(find("#bellRead")).to_contain_text(f"{score:.5f}")
    find('#clockLab a[href="#emergence/44"]').click()
    find('.derivation a[href="#proof/ClockNetwork.OrderBell.six_threshold"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.OrderBell.six_threshold")
    goto("time?lab=bell")
    print("PASS: order and payload Bell scores at four sizes, both channels and both axes", flush=True)
    goto("time?lab=bell&test=neighbors")
    expect(find('[data-bell="neighbors"]')).to_have_attribute("aria-pressed", "true")
    expect(find("#bellRead")).to_have_text("Score 2.02604 · Above 2")
    expect(find("#bellThreshold")).to_contain_text("71.43%")
    center('[data-pane="bell"]')
    capture("clock-neighbors")
    find('[data-keep="0"]').click()
    expect(find("#bellRead")).to_contain_text("1.93490")
    find("#bellAxis").select_option("tuned")
    expect(find("#bellThreshold")).to_contain_text("44.30%")
    find("#bellKeep").fill("44")
    expect(find("#bellRead")).to_contain_text("At 2")
    find("#bellKeep").fill("45")
    expect(find("#bellRead")).to_contain_text("Above 2")
    page.reload()
    expect(find('[data-bell="neighbors"]')).to_have_attribute("aria-pressed", "true")
    for n in (3, 4, 5, 6, 7, 12, 51, 100):
        find("#bellSize").fill(str(n))
        B = 1+math.comb(n, 2)
        k = n-2
        if n == 4:
            a, d, c, s = 24/25, -7/25, 4/5, 3/5
        else:
            a, d, c = 1, 0, min(1, n/(2*k))
            s = math.sqrt(1-c*c)
        for pct in (0, 44, 72, 100):
            b = pct/100
            find("#bellKeep").fill(str(pct))
            pair = a*a+2*a*c-c*c+b*(s*s-d*d-2*d*s)
            value = 2+((n-1)*(4*(c-1)+k*(pair-2))+4*math.comb(n-1, 3)*(a-1))/(n*B)
            expect(find("#bellRead")).to_contain_text(f"{value:.5f}")
        find("#bellAxis").select_option("tuned")
        r = (k+5)/3
        for pct in (0, 1, 25, 50, 80, 100):
            b = pct/100
            find("#bellKeep").fill(str(pct))
            disc = (k*b-2)*(b+r)+k*b*b
            expect(find("#bellRead")).to_contain_text("Above 2" if disc > 1e-13 else "At 2")
        find("#bellAxis").select_option("fixed")
    find("#bellSize").fill("5")
    find('[data-bell="trial"]').click()
    expect(find("#bellN")).to_have_text("6 sites")
    expect(find("#bellRead")).to_contain_text("2.44938")
    expect(find("#bellSettings")).to_be_hidden()
    center('[data-pane="bell"]')
    capture("clock-trial")
    for n in (4, 6, 14, 50, 100):
        H = [0., 1.]
        for j in range(1, n-1):
            H.append(H[-1]+1/j)
        B = 1+math.comb(n, 2)
        J = sum(j*v*v for j, v in enumerate(H))
        energy = (2*H[-1]-1)/J
        tv = sum(max(1, j)*abs(v*v/J-1/B) for j, v in enumerate(H))/2
        find("#bellSize").fill(str(n))
        for pct in (0, 17, 80, 100):
            find("#bellKeep").fill(str(pct))
            expect(find("#trialEnergy")).to_have_text(f"{energy:.6f}")
            expect(find("#trialTV")).to_have_text(f"{100*tv:.2f}%")
            score = math.sqrt(2)*(1+pct/100*sum((j-1)*v*v for j, v in enumerate(H))/J)
            expect(find("#bellRead")).to_contain_text(f"{score:.5f}")
    find('#clockLab a[href="#emergence/55"]').click()
    find('.derivation a[href="#proof/ClockNetwork.EdgeBell.physical_cutoff"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.EdgeBell.physical_cutoff")
    goto("time?lab=bell&test=trial")
    expect(find("#trialEnergy")).to_have_text("0.048109")
    print("PASS: two neighbors, constructive cutoffs, odd sizes and equal-energy trials", flush=True)
    goto("time?lab=memory")
    expect(find('[data-lab="memory"]')).to_have_attribute("aria-pressed", "true")
    expect(find("#memoryRead")).to_contain_text("2.005832")
    center("#clockLab")
    capture("clock-memory")
    # Matrix elements from the independent partial trace at n=6, q=4.
    cells = find("#answerCells td")
    means = {"00": (-13/48, 13/48, 11/24), "01": (-13/48, -229/384, 229/384),
             "10": (229/384, 13/48, 229/384), "11": (229/384, -229/384, -3/8)}
    for questions, (x, y, c) in means.items():
        find(f'[data-ask="{questions}"]').click()
        for completion in (0, 374, 990, 994, 995, 1000):
            find("#memoryEta").fill(str(completion))
            eta = completion/1000
            expect(find("#memoryRead")).to_contain_text(f"{eta*eta*389/192:.6f}")
            expect(find("#memoryStat")).to_contain_text("Above" if eta >= .994 else "Within")
            values = cells.evaluate_all("els => els.map(t => Number(t.dataset.p))")
            assert len(values) == 9 and abs(sum(values)-1) < 1e-12
            for i, a in enumerate((0, 1, -1)):
                for j, b in enumerate((0, 1, -1)):
                    mass = (eta/2 if a else 1-eta)*(eta/2 if b else 1-eta)
                    assert abs(values[3*i+j]-mass*(1+a*x+b*y+a*b*c)) < 1e-12
        for switch, energy, pair in [("a", "0.5", "50%"), ("b", "0.5", "50%"),
                                     ("both", "1", "100%"), ("read", "0", "25%")]:
            find(f'[data-force="{switch}"]').click()
            expect(find("#memoryEnergy")).to_have_text(energy)
            expect(find("#memoryPair")).to_have_text(pair)
            assert cells.evaluate_all("els => els.map(t => Number(t.dataset.p))") == values
    find('[data-eta="995"]').click()
    find("#memoryBudget summary").click()
    expect(find("#biasCost")).to_contain_text("0.00000")
    find("#biasA").fill("36")
    find("#biasB").fill("0")
    expect(find("#biasCost")).to_contain_text("0.52000")
    find("#biasShared").check()
    expect(find("#biasA")).to_be_disabled()
    expect(find("#biasCost")).to_contain_text("1.00000")
    center("#memoryBudget")
    capture("clock-bias")
    find("#memoryBudget summary").click()
    find('#clockLab a[href="#emergence/64"]').click()
    find('.derivation a[href="#proof/ClockNetwork.Notebook.switches"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Notebook.switches")
    goto("time?lab=memory")
    print("PASS: memory tables, supported settings, all-trial statistics and switch costs", flush=True)

    goto("time?lab=twins")
    expect(find('[data-lab="twins"]')).to_have_attribute("aria-pressed", "true")
    expect(find("#twinN")).to_have_value("6")
    expect(find("#twinA")).to_have_value("1")
    expect(find("#twinWhy")).to_contain_text("0.213")
    expect(find("#twinPass")).to_have_text("No common orbit")
    expect(find("#twinVisibility")).to_have_text("96.88%")
    expect(find("#twinCurrent")).to_have_text("0")
    expect(find("#twinAgree")).to_have_text("32.813%")
    expect(find("#twinMax")).to_have_text("25.000%.")
    expect(find("#twinCompare")).to_contain_text("too often")
    find("#twinP").fill("99")
    expect(find("#twinCompare")).to_contain_text("inconclusive")
    expect(find("#twinPass")).to_have_text("No common orbit")
    find("#twinP").fill("50")
    center("#twinChart")
    capture("clock-twins")

    def answers():
        return page.eval_on_selector_all("#twinChart [data-answer]",
                                         "items => items.map(x => +x.dataset.prob)")

    origin = answers()
    for percent in (0, 41, 100):
        find("#twinP").fill(str(percent))
        assert origin == answers()
        expect(find("#twinPass")).to_contain_text(
            {0: "reverse", 41: "No common", 100: "forward"}[percent])
    expect(find("#twinCurrent")).to_have_text("0.0079661")
    expect(find("#twinStep")).to_have_text("42.9877")
    find("#twinEnergy summary").click()
    expect(find("#twinW")).to_have_text("0.9842667")
    expect(find("#twinFloor")).to_have_text("0.01198856")
    expect(find("#twinCopy")).to_have_text("3.299149")
    find('[data-forward="0"]').click()
    expect(find("#twinWitness")).to_contain_text("blind")
    find("#twinEnergy summary").click()
    find('[data-forward="50"]').click()
    find('[data-meter="balanced"]').click()
    expect(find("#twinPass")).to_contain_text("One orbit")
    expect(find("#twinAgree")).to_have_text("25.000%")
    assert abs(sum(answers())-1) < 1e-12
    center("#twinChart")
    capture("clock-twins-balanced")
    goto("time?lab=twins&test=matched")
    expect(find('[data-meter="matched"]')).to_have_attribute("aria-pressed", "true")
    for percent in (0, 10, 49, 50, 72, 90, 100):
        find("#twinP").fill(str(percent))
        expect(find("#twinWhy")).to_contain_text("reverse" if percent < 50 else "forward")
        expect(find("#twinCompare")).to_contain_text("attains")
        gain = max(percent, 100-percent)/100
        assert abs(answers()[1] - (1+gain)/6) < 1e-12
        expect(find("#twinMax")).to_have_text(f"{100*(1+gain)/6:.3f}%.")
    find("#twinP").fill("50")
    # Values from the independent physical matrix calculation.
    points = [(3, .2087121525, .842792202, .000836171252),
              (4, .08503130474, .913712100, 9.49777594e-05),
              (5, .04280187368, .949585128, 1.6675043e-05),
              (6, .02436039595, .968780894, 3.89687151e-06)]
    for n, delta, visibility, weak in points:
        find("#twinN").select_option(str(n))
        for name, fringe in (("wall", visibility), ("local", weak), ("balanced", .5), ("matched", .5)):
            find(f'[data-meter="{name}"]').click()
            for t in range(n):
                find("#twinA").select_option(str(t))
                probs = answers()
                assert len(probs) == n and abs(sum(probs)-1) < 1e-12
                for j, value in enumerate(probs):
                    expected = (1+fringe*math.cos(2*math.pi*(t-j)/n))/n
                    assert abs(value-expected) < 2e-10
                assert probs.index(max(probs)) == t
            assert abs(float(find("#twinDelta").text_content())-delta) < 1e-7
    goto("time?lab=twins&test=local")
    expect(find("#twinVisibility")).to_have_text("3.897 ppm")
    find("#twinN").select_option("12")
    find("#twinA").select_option("11")
    assert len(answers()) == 12 and abs(sum(answers())-1) < 1e-12
    find("#twinN").select_option("6")
    expect(find("#twinA")).to_have_value("5")
    find("#twinA").select_option("1")
    goto("emergence/84")
    find('.derivation a[href="#proof/ClockNetwork.Resonance.six_separation"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Resonance.six_separation")
    goto("proof/ClockNetwork.Resonance.nearby_clock")
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Resonance.nearby_clock")
    goto("time?lab=twins")
    print("PASS: two stationary rings, orbit test, guessing ceiling and all four readouts", flush=True)
    goto("time?lab=register")
    expect(find("#bankD")).to_have_value("6")
    expect(find("#bankA")).to_have_value("1")
    expect(find("#bankLag")).to_have_value("0")
    expect(find("#bankSize")).to_have_text("5")
    expect(find("#bankStep")).to_have_text("42.9877")
    expect(find("#bankHit")).to_have_text("100.00%")
    expect(find("#bankTest")).to_have_text("100.00%")
    center("#bankTable")
    capture("clock-register")

    def register_table(d, lag, intact):
        cells = page.eval_on_selector_all("#bankTable [data-cell]", "xs => xs.map(x => +x.dataset.prob)")
        assert len(cells) == d*d
        for t in range(d):
            assert abs(sum(cells[d*t:d*(t+1)])-1) < 1e-12
            for j in range(d):
                mass = intact if (t-j) % d == lag else 0
                assert abs(cells[d*t+j] - (mass+(1-intact)/d)) < 1e-12
        return cells

    perfect = register_table(6, 0, 1)
    find('[data-bank="time"]').click()
    assert perfect == register_table(6, 0, 1)
    expect(find("#bankHit")).to_have_text("100.00%")
    expect(find("#bankTest")).to_have_text("16.67%")
    goto("time?lab=register&test=energy")
    expect(find("#bankHit")).to_have_text("16.67%")
    expect(find("#bankTest")).to_have_text("16.67%")
    register_table(6, 0, 0)
    find("#bankB").fill("70")
    expect(find("#bankHit")).to_have_text("75.00%")
    expect(find("#bankTest")).to_have_text("75.00%")
    for d in range(2, 13):
        find("#bankD").select_option(str(d))
        find("#bankA").select_option(str(d-1))
        expect(find("#bankSize")).to_have_text(str(d-1))
        expect(find("#bankPairs circle")).to_have_count(2*d*(d-1))
        for lag in range(d):
            find("#bankLag").select_option(str(lag))
            register_table(d, lag, .7)
            expect(find("#bankCaption")).to_contain_text(f"B reads {d-1-lag} with")
    goto("time?lab=register&test=time")
    expect(find("#bankTest")).to_have_text("8.33%")
    register_table(12, 11, 1)
    find("#bankD").select_option("6")
    expect(find("#bankA")).to_have_value("5")
    expect(find("#bankLag")).to_have_value("5")
    find("#bankLag").select_option("0")
    find("#bankA").select_option("1")
    find('[data-bank="shared"]').click()
    find('[data-pane="register"] summary').click()
    center("#bankPairs")
    capture("clock-levels")
    find('[data-pane="register"] summary').click()
    goto("emergence/89")
    find('.derivation a[href="#proof/ClockNetwork.Register.five_needed"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Register.five_needed")
    goto("time?lab=register")
    print("PASS: clock banks with two to twelve labels, every offset and both kinds of copy", flush=True)
    goto("time?lab=selection")
    expect(find("#selectionTicks")).to_have_text("6")
    expect(find("#selectionGap")).to_have_text("0.5359")
    expect(find("#selectionPass")).to_have_text("81.33%")
    expect(find("#selectionCertificate")).to_contain_text("certifies entanglement")
    center("#selectionChart")
    capture("clock-selection")
    for ticks in range(2, 13):
        find("#selectionD").fill(str(ticks))
        rate = 4*math.sin(math.pi/(2*ticks))**2
        for ratio in (50, 100, 105, 200, 350):
            find("#selectionA").fill(str(ratio))
            gap = min(ratio/100-1, ratio/100*rate)
            expect(find("#selectionGap")).to_have_text("—" if ratio < 100 else f"{gap:.4f}")
            expect(find("#selectionWave")).to_have_text(f"{ratio/100*rate:.4f}")
            if ratio <= 100:
                expect(find("#selectionPass")).to_have_text("—")
            else:
                for error in (0, 10, 100):
                    find("#selectionE").fill(str(error))
                    lower = max(0, 1-error/100/gap)
                    got = float(find("#selectionPass").text_content().strip("%"))/100
                    assert -1e-10 <= lower-got <= .0001001
    find("#selectionD").fill("6")
    find("#selectionA").fill("200")
    find("#selectionE").fill("10")
    goto("emergence/94")
    find('.derivation a[href="#proof/ClockNetwork.Selection.twice_spacing"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Selection.twice_spacing")
    goto("time?lab=selection")
    print("PASS: selection threshold, competing errors and mixed-state bound for 2–12 ticks", flush=True)

    goto("time?lab=memory-copy")
    expect(find("#copyTicks")).to_have_text("6")
    expect(find("#copyFull")).to_have_text("0.058836")
    expect(find("#copyScale")).to_contain_text("2.52922")
    center("#copyChart")
    capture("clock-memory-copy")
    for d in range(2, 13):
        find("#copyD").fill(str(d))
        costs = [q*(d-q) for q in range(d)]
        variance = sum(costs)/d
        limit = math.sqrt(variance)*0.02436039595
        expect(find("#copyFull")).to_have_text(f"{limit:.6f}")
        previous = 0
        for percent in (0, 1, 10, 50, 90, 99, 100):
            find("#copyBudget").fill(str(percent))
            target = variance*(percent/100)**2
            lo, hi = 0., 1e6
            for _ in range(80):
                multiplier = (lo+hi)/2
                weights = [1/(1+multiplier*c) for c in costs]
                energy = sum(c*w*w for c, w in zip(costs, weights))/sum(w*w for w in weights)
                if energy < target:
                    hi = multiplier
                else:
                    lo = multiplier
            score = sum(weights)**2/(d*sum(w*w for w in weights)) if percent else 1/d
            actual = float(find("#copyBest").text_content().strip("%"))/100
            assert abs(actual-score) < 0.00005001 and actual >= previous
            previous = actual
            expect(find("#copyNorm")).to_have_text(f"{limit*percent/100:.6f}")
            expect(find("#copyBlind")).to_have_text(f"{100/d:.2f}%")
            if percent in (0, 100):
                expect(find("#copyAnswer")).to_have_text("No information" if not percent else "A perfect record")
    find("#copyD").fill("6")
    find("#copyBudget").fill("50")
    goto("emergence/101")
    find('.derivation a[href="#proof/ClockNetwork.Witness.attainable"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Witness.attainable")
    goto("time?lab=memory-copy")
    print("PASS: exact record threshold and best observer prediction for 2–12 ticks", flush=True)

    goto("time?lab=triple")
    expect(find("#tripleReq")).to_have_text("99.0%")
    expect(find("#tripleBest")).to_have_text("30.95%")
    expect(find("#tripleBound")).to_have_text("94.00%")
    expect(find("#tripleStory")).to_contain_text("30.946712%")
    center("#tripleChart")
    capture("clock-triple")
    find('[data-pair="750"]').click()
    find("#tripleGrid summary").click()
    expect(find("#tripleCells")).to_contain_text("27 ways to put 7 excitations in 15 rings")
    expect(find("#tripleAgree")).to_have_text("78.40%")
    center("#tripleMap")
    capture("clock-triple-map")
    for d in range(2, 13):
        find("#tripleD").fill(str(d))
        sizes = [sum(0 <= (d-1)//2+i-k < d for i in range(d)) for k in range(d)]
        floor0 = sum(c*c for c in sizes)/(d*sum(sizes))
        previous = 1
        for need in (750, 780, 800, 900, 980, 990, 999, 1000):
            find("#tripleFloor").fill(str(need))
            # Minimize the affine upper bound directly, independently of
            # inversion of the constructed agreement in the browser.
            def bound(a):
                mean = sum(k/(d+(d-k)*a) for k in sizes)/d
                return mean*(1+a*(1-need/1000))

            left, right = 0, 1e5
            for _ in range(100):
                x = (2*left+right)/3
                y = (left+2*right)/3
                if bound(x) < bound(y):
                    right = y
                else:
                    left = x
            best = 1/d if need == 1000 else min(bound(0), bound((left+right)/2))
            actual = float(find("#tripleBest").text_content().strip("%"))/100
            pair = float(find("#tripleAgree").text_content().strip("%"))/100
            assert abs(actual-best) < .00005001 and previous >= actual
            assert abs(pair-max(floor0, need/1000)) < .00005001
            assert find("#tripleMap g text").count() == (d if need == 1000 else sum(sizes))
            previous = actual
    find("#tripleD").fill("6")
    find('[data-pair="1000"]').click()
    expect(find("#tripleBest")).to_have_text("16.67%")
    expect(find("#tripleOverlap")).to_have_text("100.00%")
    find('[data-pair="990"]').click()
    find("#tripleGrid summary").click()
    goto("emergence/107")
    find('.derivation a[href="#proof/ClockNetwork.Witness.six_certificates"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Witness.six_certificates")
    goto("time?lab=triple")
    print("PASS: three clocks, independent bounds and excitation grids for 2–12 ticks", flush=True)

    goto("time?lab=offset")
    expect(find("#offsetX")).to_have_value("4")
    expect(find("#offsetY")).to_have_value("1")
    expect(find("#offsetTV")).to_have_text("20.00%")
    expect(find("#offsetReason")).to_contain_text("from 3 to 4")
    center("#offsetChart")
    capture("clock-offset")
    find('[data-bias="0"]').click()
    expect(find("#offsetTV")).to_have_text("0%")
    expect(find("#offsetReason")).to_contain_text("3.33%")
    find("#offsetRead").check()
    expect(find("#offsetTV")).to_have_text("20.00%")
    expect(find("#offsetGiven")).to_have_text("100.00%")
    find('[data-bias="50"]').click()
    find("#offsetRead").uncheck()
    center("#offsetChart")
    capture("clock-offset-half")
    find("#offsetDetails summary").click()
    for d in range(2, 13):
        find("#offsetD").fill(str(d))
        find("#offsetX").select_option(str(d-1))
        find("#offsetY").select_option(str(d//2))
        for t, read in [(0, False), (36, False), (97, True), (100, False)]:
            find("#offsetRead").set_checked(read)
            find("#offsetB").fill(str(t))
            diff = 1 if read else t/100
            tv = float(find("#offsetTV").text_content().strip("%"))
            assert abs(tv-20*diff) < 1e-8
            data = find("#offsetTable tr").evaluate_all(
                "rows=>rows.map(r=>Array.from(r.querySelectorAll('td'),c=>parseFloat(c.textContent)))")
            assert len(data) == d+1 and data[0] == [80, 80]
            for col, force in enumerate((d-1, 0)):
                for m in range(d):
                    peak = force if read else (force-d//2) % d
                    expected = 20*((1-diff)/d+(m == peak)*diff)
                    assert abs(data[m+1][col]-expected) < .005001
    find("#offsetD").fill("6")
    find("#offsetX").select_option("4")
    find("#offsetY").select_option("1")
    find("#offsetDetails summary").click()
    goto("emergence/116")
    find('.derivation a[href="#proof/ClockNetwork.Offset.hidden_distance"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Offset.hidden_distance")
    goto("time?lab=offset")
    print("PASS: forced settings, readout distributions and total variation for 2–12 ticks", flush=True)

    goto("time?lab=coupling")
    expect(find("#couplingWinner")).to_have_text("The clock wins")
    expect(find("#couplingReason")).to_contain_text("0.0119998")
    expect(find("#couplingLimit")).to_have_text("6")
    expect(find("#couplingNorm")).to_have_text("5.91729")
    center("#couplingChart")
    capture("clock-coupling")
    find("#couplingNext").click()
    expect(find("#couplingD")).to_have_value("7")
    expect(find("#couplingWinner")).to_have_text("The resting banks win")
    expect(find("#couplingReason")).to_contain_text("0.0123606")
    center("#couplingChart")
    capture("clock-coupling-seven")
    find('#couplingD').select_option("6")
    find('[data-strength="tie"]').click()
    expect(find("#couplingValue")).to_have_text("0.91032")
    expect(find("#couplingWinner")).to_have_text("Two states tie")
    expect(find("#couplingLimit")).to_have_text("5")
    find('[data-strength="raw"]').click()
    expect(find("#couplingNorm")).to_have_text("1.00000")
    expect(find("#couplingFit")).to_be_disabled()
    find('[data-strength="center"]').click()
    expect(find("#couplingHalf")).to_have_text("1.00000")
    find("#couplingFit").click()
    expect(find("#couplingD")).to_have_value("2")
    expect(find("#couplingWinner")).to_have_text("The clock wins")
    find('[data-strength="unit"]').click()
    source = (ROOT / "studies/formal/check_clock_coupling.txt").read_text()
    for row in source.splitlines():
        if not row.startswith("ring "):
            continue
        _, n, delta, cap, step = row.split()
        find("#couplingN").select_option(n)
        if int(cap) < 2:
            expect(find("#couplingLimit")).to_have_text("None")
            expect(find("#couplingFit")).to_be_disabled()
            continue
        expect(find("#couplingLimit")).to_have_text(cap)
        find("#couplingFit").click()
        expect(find("#couplingD")).to_have_value(cap)
        expect(find("#couplingWinner")).to_have_text("The clock wins")
        gap = float(find("#couplingStep").text_content())
        assert abs(gap-float(step)) < .000051
        assert abs(float(delta)-2*math.pi/(gap*int(cap))) < 2e-7
        find("#couplingNext").click()
        expect(find("#couplingWinner")).to_have_text("The resting banks win")
    find("#couplingD").select_option("6")
    find("#couplingN").select_option("6")
    find("#couplingA").fill("0")
    expect(find("#couplingLimit")).to_have_text("None")
    find("#couplingA").fill("1")
    expect(find("#couplingWinner")).to_have_text("The clock wins")
    goto("emergence/120")
    find('.derivation a[href="#proof/ClockNetwork.Offset.six_cutoff"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Offset.six_cutoff")
    goto("time?lab=coupling")
    print("PASS: free energy, strict ties, norm budgets and computed ceilings from 3 to 24 sites", flush=True)

    goto("time?lab=flag")
    expect(find("#flagBest")).to_have_text("42.48%")
    expect(find("#flagFirst")).to_have_text("33.33%")
    expect(find("#flagWinner")).to_contain_text("9.14 percentage points")
    center("#flagChart")
    capture("clock-flag")
    find("#flagFull").check()
    expect(find("#flagBest")).to_have_text("16.67%")
    expect(find("#flagWinner")).to_contain_text("No local signal")
    find('[data-goal="change"]').click()
    expect(find("#flagBest")).to_have_text("0%")
    expect(find("#flagJoint")).to_have_text("34.64%")
    find("#flagFull").uncheck()
    expect(find("#flagStory")).to_contain_text("67.32%")
    center("#flagChart")
    capture("clock-flag-change")
    for d in range(2, 13):
        find("#flagD").fill(str(d))
        for value, bias in [(100, 0), (0, 100), (73, 59), (100, 100)]:
            find("#flagVisibility").fill(str(value))
            find("#flagBias").fill(str(bias))
            eta, b = value/100, bias/100
            for game in ("guess", "change"):
                find(f'[data-goal="{game}"]').click()
                best = float(find("#flagBest").text_content().strip("%"))
                if game == "guess":
                    first = 1/d+b*(d-1)/(5*d)
                    gain = 2*b*(d-1)*(math.sqrt(1+d*eta**2)-1)/(5*d*d)
                else:
                    first = b/5
                    gain = b*(math.sqrt(1+2*eta**2)-1)/5
                assert abs(best-100*(first+gain)) <= .005001
                assert abs(float(find("#flagFirst").text_content().strip("%"))-100*first) <= .005001
    find('[data-goal="guess"]').click()
    find("#flagD").fill("6")
    goto("emergence/130")
    find('.derivation a[href="#proof/ClockNetwork.Flag.scalar_iff"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Flag.scalar_iff")
    goto("time?lab=flag")
    print("PASS: joint detection, flag collapse, binary separation and full invariance", flush=True)

    goto("time?lab=apparatus")
    expect(find("#apparatusMax")).to_have_text("42.3875%")
    expect(find("#apparatusFloor")).to_have_text("8.82796")
    expect(find("#apparatusStatus")).to_contain_text("ruled out")
    center("#apparatusChart")
    capture("clock-apparatus")
    find("#apparatusZoom").check()
    expect(find("#apparatusLegend")).to_have_text("● Gap bound")
    expect(find("#apparatusTitle")).to_contain_text("Gap bound")
    center("#apparatusChart")
    capture("clock-apparatus-gap")
    find("#apparatusZoom").uncheck()
    find('[data-spread="300"]').click()
    expect(find("#apparatusStatus")).to_contain_text("open")
    find('[data-reference="change"]').click()
    expect(find("#apparatusFloor")).to_have_text("27.58707")
    expect(find("#apparatusStatus")).to_contain_text("ruled out")
    find('[data-spread="10"]').click()
    expect(find("#apparatusMax")).to_have_text("1.2000%")
    find('[data-spread="0"]').click()
    expect(find("#apparatusMax")).to_have_text("0.0000%")
    expect(find("#apparatusWhy")).to_contain_text("no timing signal")
    center("#apparatusChart")
    capture("clock-apparatus-zero")
    for task in ("change", "guess"):
        find(f'[data-reference="{task}"]').click()
        for v in (0, 35, 100):
            find("#apparatusVisibility").fill(str(v))
            e = v/100
            F, R = math.sqrt(1+2*e**2), math.sqrt(1+6*e**2)
            if task == "change":
                base, slope, best, C = 0, 2/5, F/5, 2*e**4/(5*F**3)
            else:
                base, slope = 1/6, 1/5
                best = ((4-e**2)/6+(5+R)**2/36)/5
                C = (5+R)*e**4/(18*R**4)
            slope *= math.sqrt(1+2*(1+e)**2)
            c = 5.917285993093533**2/4
            for pos, sigma in ((0,0), (10,.01), (100,.1), (150,math.sqrt(.1)), (200,1), (300,10), (400,100)):
                find("#apparatusSpread").fill(str(pos))
                score = min(base+slope*sigma,best-C/(c+sigma**2))
                assert abs(float(find("#apparatusMax").text_content().strip("%"))-100*score) < .00005001
            for eps in ("0.05","0.01","0.001","0.0001","0.00001"):
                find("#apparatusTolerance").select_option(eps)
                reported = float(find("#apparatusFloor").text_content())
                true = max((best-float(eps)-base)/slope, math.sqrt(max(0,C/float(eps)-c)))
                assert -1e-11 <= true-reported < .00001001
    find("#apparatusTolerance").select_option("0.0001")
    find('[data-spread="200"]').click()
    goto("emergence/141")
    find('.derivation a[href="#proof/ClockNetwork.Apparatus.six_guess"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Apparatus.six_guess")
    goto("time?lab=apparatus")
    print("PASS: energy spread, two detector bounds and five accuracy targets", flush=True)

    goto("time?lab=universal")
    expect(find("#universalClasses")).to_have_text("6")
    expect(find("#universalScore")).to_have_text("16.67%")
    expect(find("#universalLaws")).to_have_text("12")
    expect(find("#universalSize")).to_have_text("20")
    expect(find("#universalStatus")).to_contain_text("Input 3·2 → guess 0·0")
    center("#universalChart")
    capture("clock-universal")
    find('[data-series="base"]').click()
    expect(find("#universalScore")).to_have_text("100.00%")
    expect(find("#universalLaws")).to_have_text("11")
    expect(find("#universalStatus")).to_contain_text("identified exactly")
    expect(find("#universalA button").first).to_be_disabled()
    find("#universalBlind").check()
    expect(find("#universalClasses")).to_have_text("1")
    expect(find("#universalScore")).to_have_text("2.78%")
    expect(find("#universalWhy")).to_contain_text("pointer")
    find("#universalBlind").uncheck()
    find('[data-series="chain"]').click()
    expect(find("#universalEdit")).to_be_hidden()
    expect(find("#universalChain")).to_be_visible()
    expect(find("#universalLaws")).to_have_text("16")
    expect(find("#universalScore")).to_have_text("2.78%")
    find('[data-series="dense"]').click()
    expect(find("#universalLaws")).to_have_text("12")
    expect(find("#universalSize")).to_have_text("36")
    for side in ("A", "B"):
        for i in (0, 3, 5):
            find(f"#universal{side} button").nth(i).click()
    expect(find("#universalClasses")).to_have_text("16")
    expect(find("#universalScore")).to_have_text("44.44%")
    find("#universalX").select_option("4")
    find("#universalY").select_option("2")
    expect(find("#universalSize")).to_have_text("9")
    expect(find("#universalTitle")).to_contain_text("guess 1·1")
    center("#universalChart")
    capture("clock-universal-group")
    find("#universalY").select_option("5")
    expect(find("#universalSize")).to_have_text("3")
    expect(find("#universalStatus")).to_contain_text("guess 1·5")
    find("#universalX").select_option("5")
    expect(find("#universalSize")).to_have_text("1")
    expect(find("#universalStatus")).to_contain_text("identified exactly")
    find('[data-series="subset"]').click()
    find("#universalX").select_option("3")
    find("#universalY").select_option("2")
    goto("emergence/150")
    find('.derivation a[href="#proof/ClockNetwork.Universal.best"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Universal.best")
    goto("time?lab=universal")
    print("PASS: common detector, sharp laws, linked settings, distinct groups and pair guesses", flush=True)

    goto("time?lab=tolerance")
    expect(find("#toleranceD")).to_have_text("6")
    expect(find("#toleranceHit")).to_have_text("24.93%")
    expect(find("#toleranceNear")).to_have_text("75.07%")
    expect(find("#toleranceFar")).to_have_text("0%")
    expect(find("#toleranceRule")).to_contain_text("10 guesses")
    center("#toleranceChart")
    capture("clock-tolerance")
    find('[data-allowance="zero"]').click()
    expect(find("#toleranceStatus")).to_contain_text("blindly")
    expect(find("#toleranceHit")).to_have_text("2.78%")
    expect(find("#toleranceFar")).to_have_text("69.44%")
    find('[data-allowance="small"]').click()
    expect(find("#toleranceHit")).to_have_text("2.80%")
    expect(find("#toleranceFar")).to_have_text("69.35%")
    find('[data-allowance="turn"]').click()
    expect(find("#toleranceE")).to_have_text("0.073126")
    expect(find("#toleranceHit")).to_have_text("19.35%")
    expect(find("#toleranceFar")).to_have_text("0%")
    for d in range(2, 13):
        ticks = find("#toleranceTicks")
        ticks.fill(str(d))
        m = d-1
        g = math.sqrt(2*m)/d
        s = m/(m+2+(2*m+1)*m)
        expect(find("#toleranceHit")).to_have_text(f"{100*(1-2*m*s):.2f}%")
        expect(find("#toleranceFar")).to_have_text("0%")
        find('[data-allowance="perfect"]').click()
        expect(find("#toleranceHit")).to_have_text("100.00%")
        expect(find("#toleranceE")).to_have_text(f"{g:.6f}")
        find("#toleranceError").fill("0.01")
        first = (1 + m*math.hypot(m+2, m)*0.01/g)/d**2
        expect(find("#toleranceHit")).to_have_text(f"{100*first:.2f}%")
        expect(find("#toleranceStatus")).to_contain_text("Both labels")
        find('[data-allowance="turn"]').click()
    find("#toleranceTicks").fill("6")
    find("#toleranceError").fill("0.05")
    expect(find("#toleranceTitle")).to_contain_text("14.11% correct")
    center("#toleranceChart")
    capture("clock-tolerance-low")
    find("#toleranceError").fill("1")
    expect(find("#toleranceNear")).to_have_text("0%")
    expect(find("#toleranceStatus")).to_contain_text("Every pair")
    find("#toleranceError").fill("0.1")
    goto("emergence/153")
    find('.derivation a[href="#proof/ClockNetwork.Tolerance.best"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Tolerance.best")
    goto("time?lab=tolerance")
    print("PASS: per-answer tolerance, both regimes and perfect reading from two through twelve ticks", flush=True)

    goto("time?lab=event")
    expect(find("#eventD")).to_have_text("6")
    expect(find("#eventK")).to_have_text("3")
    expect(find("#eventMix")).to_have_text("10.00%")
    expect(find("#eventScore")).to_have_text("25.00%")
    expect(find("#eventCost")).to_have_text("1.000000")
    center("#eventChart")
    capture("clock-event")
    find('[data-group-test="single"]').click()
    expect(find("#eventK")).to_have_text("1")
    expect(find("#eventScore")).to_have_text("27.85%")
    expect(find("#eventCost")).to_have_text("0.745356")
    find('[data-group-error="0.75"]').click()
    expect(find("#eventScore")).to_have_text("100.00%")
    find('[data-group-test="all"]').click()
    expect(find("#eventScore")).to_have_text("79.17%")
    find('[data-group-error="0"]').click()
    expect(find("#eventScore")).to_have_text("16.67%")
    expect(find("#eventWhy")).to_contain_text("uniform guess")
    find('[data-group-error="0.1"]').click()
    for d in (2, 5, 6, 7, 12):
        find("#eventTicks").fill(str(d))
        expect(find("#eventK")).to_have_text(str(d//2))
        for k in range(1, d):
            find("#eventCount").fill(str(k))
            cost = 2*math.sqrt(k*(d-k))/d
            expect(find("#eventCost")).to_have_text(f"{cost:.6f}")
            expect(find("#eventScore")).to_have_text(f"{100*(1+(d-1)*.1/cost)/d:.2f}%")
            expect(find("#eventTitle")).to_contain_text(f"{k} per row and column")
            expect(find('#eventChart rect[fill="var(--sea)"]')).to_have_count(d*k)
        find('[data-group-test="all"]').click()
    center("#eventChart")
    capture("clock-event-twelve")
    find("#eventTicks").fill("6")
    find("#eventError").fill("0.05")
    expect(find("#eventScore")).to_have_text("20.83%")
    find('[data-group-error="0.1"]').click()
    goto("emergence/161")
    find('.derivation a[href="#proof/ClockNetwork.Event.best"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Event.best")
    goto("time?lab=event")
    print("PASS: binary group counts, rounding, complements and exact offset scores", flush=True)

    goto("time?lab=monitor")
    expect(find("#monitorD")).to_have_text("6")
    expect(find("#monitorPointer")).to_have_text("18.33%")
    expect(find("#monitorLamp")).to_have_text("18.67%")
    expect(find("#monitorGain")).to_have_text("0.333")
    expect(find("#monitorCap")).to_have_text("33.33%")
    center("#monitorChart")
    capture("clock-monitor")
    find('[data-monitor-mode="binary"]').click()
    expect(find("#monitorPointer")).to_have_text("2.00%")
    expect(find("#monitorLamp")).to_have_text("4.00%")
    expect(find("#monitorWhy")).to_contain_text("52.00%")
    find('[data-monitor-budget="peak"]').click()
    expect(find("#monitorGain")).to_have_text("10.000")
    expect(find("#monitorTitle")).to_contain_text("Change in yes probability")
    center("#monitorChart")
    capture("clock-monitor-peak")
    find("#monitorTicks").fill("12")
    expect(find("#monitorGain")).to_have_text("10.000")
    find('[data-monitor-mode="offset"]').click()
    for d in (12, 7, 2, 6):
        find("#monitorTicks").fill(str(d))
        expect(find("#monitorE")).to_have_text(f"{1-1/d:.6f}")
        expect(find("#monitorGain")).to_have_text(f"{20*(d-1)/(d*d):.3f}")
        expect(find("#monitorLamp")).to_have_text(f"{20+80/d:.2f}%")
    find("#monitorError").fill("0.9")
    expect(find("#monitorPointer")).to_have_text("31.67%")
    expect(find("#monitorGain")).to_have_text("1.667")
    for bound, val in (("0", "16.67%"), ("1", "33.33%")):
        find(f'[data-monitor-budget="{bound}"]').click()
        expect(find("#monitorPointer")).to_have_text(val)
        expect(find("#monitorLamp")).to_have_text(val)
    find('[data-monitor-budget="0.1"]').click()
    goto("emergence/173")
    find('.derivation a[href="#proof/ClockNetwork.Monitor.best"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Monitor.best")
    goto("time?lab=monitor")
    print("PASS: local pointer, completion bit and binary readout extrema", flush=True)

    goto("time?lab=reservoir")
    expect(find("#reservoirN")).to_have_text("393")
    expect(find("#reservoirGap")).to_have_text("0.00009972")
    expect(find("#reservoirV")).to_have_text("5544.14")
    center("#reservoirChart")
    capture("clock-reservoir")
    for game, first, ideal, base, m in (
        ("guess", 393, (.5 + ((5 + 7**.5)/6)**2)/5, 1/6, 6),
        ("binary", 263, 3**.5/5, 0, 2),
    ):
        find(f'[data-reference-game="{game}"]').click()
        for key,n in (("1",1),("pass",first),("miss",first-1),("800",800),("",103)):
            if key:
                find(f'[data-levels="{key}"]').click()
            else:
                find("#reservoirSteps").fill(str(n))
            h = 1-5/((n+1)**2+1)
            p = m*(1-h*h)/(h*h+m*(1-h*h))
            gap = p*(ideal-base)
            expect(find("#reservoirN")).to_have_text(str(n))
            expect(find("#reservoirGap")).to_have_text(f"{gap:.8f}")
            expect(find("#reservoirScore")).to_have_text(f"{100*(ideal-gap):.4f}%")
            expect(find("#reservoirMix")).to_have_text(f"{100*p:.5f}%")
            expect(find("#reservoirTitle")).to_contain_text(f"First pass at {first}")
            expect(find("#reservoirStatus")).to_contain_text("Within" if n>=first else "Outside")
            if game=="binary" and n==first-1:
                center("#reservoirChart")
                capture("clock-reservoir-miss")
    find('[data-levels="pass"]').click()
    goto("emergence/176")
    find('.derivation a[href="#proof/ClockNetwork.Reservoir.guess_order"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Reservoir.guess_order")
    goto("time?lab=reservoir")
    print("PASS: finite reference design, cutoff, variance factor and both games", flush=True)

    goto("time?lab=spectrum")
    expect(find("#spectrumEnergy")).to_have_text("0.133802")
    expect(find("#spectrumCount")).to_have_text("26")
    expect(find("#spectrumDim")).to_have_text("1,944")
    expect(find("#spectrumStatus")).to_have_text("Row 001")
    expect(find("#spectrumChart circle")).to_have_count(40)
    center("#spectrumChart")
    capture("clock-spectrum")
    find('[data-energy-rank="8"]').click()
    expect(find("#spectrumCount")).to_have_text("215")
    expect(find("#spectrumWhy")).to_contain_text("189")
    center("#spectrumChart")
    capture("clock-spectrum-shared")
    for d,spare in [(2,0),(3,0),(6,1),(12,1)]:
        find("#spectrumTicks").fill(str(d))
        find(f'[data-bank-extra="{spare}"]').click()
        vals = find("#spectrumRank").evaluate("""rank => Array.from({length:28},(_,i)=>{
          rank.value=i+1;
          rank.dispatchEvent(new Event('input'));
          const val=id=>Number(document.getElementById(id).textContent.replaceAll(',',''));
          return [val('spectrumEnergy'),val('spectrumCount')];
        })""")
        energies, counts = zip(*vals)
        m = d*(d+spare)**2
        assert len(set(energies))==28 and sorted(energies)==list(energies)
        assert abs(sum(energies)-70)<.00002
        assert abs(sum((x-2.5)**2 for x in energies)-89)<.0001
        assert min(counts)==counts[0]==1 and sum(counts)==8*m*d*d
        assert counts[1]==m-1 and counts[-1]==(d-1)**2*(m-1)
        assert counts[7]==m-1+(3+2*(d-1))*m
        expect(find("#spectrumSize")).to_have_text("28")
        expect(find("#spectrumDim")).to_have_text(f"{8*m*d*d:,}")
    find('[data-energy-rank="1"]').click()
    expect(find("#spectrumWhy")).to_contain_text("ground state is unique")
    find('[data-energy-rank="28"]').click()
    expect(find("#spectrumEnergy")).to_have_text("5.917286")
    goto("emergence/184")
    find('.derivation a[href="#proof/ClockNetwork.Spectrum.count"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Spectrum.count")
    goto("time?lab=spectrum")
    print("PASS: 28 distinct energies, moments and all multiplicities summed", flush=True)

    goto("time?lab=storage")
    expect(find("#storageCount")).to_have_text("8")
    expect(find("#storageMoved")).to_have_text("20.33%")
    expect(find("#storageError")).to_have_text("3.05%")
    expect(find("#storageAmplitude")).to_have_text("93.90%")
    center("#storageChart")
    capture("clock-storage")
    find('[data-gap-length="1"]').click()
    expect(find("#storageCommon")).to_have_text("0%")
    expect(find("#storageError")).to_have_text("50.00%")
    expect(find("#storageWhy")).to_contain_text("fair coin")
    find('[data-gap-profile="flat"]').click()
    for n in (4, 8, 13, 32):
        find("#storageN").fill(str(n))
        expect(find("#storageChart rect")).to_have_count(n+1)
        expect(find("#storageChart circle")).to_have_count(n+1)
        assert abs(float(find("#storageMoved").inner_text().strip("%"))-100/n) <= .00501
        assert abs(float(find("#storageError").inner_text().strip("%"))-50/n) <= .00501
    find('[data-gap-profile="curved"]').click()
    expect(find("#storageError")).to_have_text("0.23%")
    goto("emergence/201")
    find('.derivation a[href="#proof/ClockNetwork.Storage.no_perfect"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Storage.no_perfect")
    goto("time?lab=storage")
    print("PASS: shifted distributions, one level and two reference profiles", flush=True)

    goto("time?lab=arithmetic")
    expect(find("#arithmeticPrime")).to_have_text("7")
    expect(find("#arithmeticPower")).to_have_text("4")
    expect(find("#arithmeticFixed")).to_have_text("5 / 5")
    expect(find("#arithmeticDet")).to_have_text("5")
    find("#arithmeticK").fill("2")
    expect(find("#arithmeticDet")).not_to_have_text("0")
    expect(find("#arithmeticFixed")).to_have_text("2 / 5")
    expect(find("#arithmeticWhy")).to_contain_text("Still moving")
    for idx, (target, prime, power, det, degree) in enumerate((
        (0, 7, 4, 5, 3), (3, 11, 6, 7, 5), (5, 11, 2, 9, 3),
        (1, 19, 10, 18, 3), (2, 19, 2, 13, 5), (4, 7, 1, 1, 4),
    )):
        find(f'[data-gap-family="{target}"]').click()
        expect(find("#arithmeticPrime")).to_have_text(str(prime))
        expect(find("#arithmeticPower")).to_have_text(str(power))
        expect(find("#arithmeticDet")).to_have_text(str(det))
        expect(find("#arithmeticChart rect")).to_have_count(degree**2)
        expect(find("#arithmeticStatus")).to_contain_text("passes")
        if idx==1:
            center("#arithmeticChart")
            capture("clock-arithmetic")
        find('[data-gap-step="zero"]').click()
        expect(find("#arithmeticDet")).to_have_text("0")
        expect(find("#arithmeticStatus")).to_contain_text("cannot")
        if power>1:
            find('[data-gap-step="short"]').click()
            expect(find("#arithmeticStatus")).to_contain_text("cannot")
        else:
            expect(find('[data-gap-step="short"]')).to_be_disabled()
            find("#arithmeticK").fill("2")
            expect(find("#arithmeticWhy")).to_contain_text("target moves")
        find('[data-gap-step="chosen"]').click()
        expect(find("#arithmeticDet")).to_have_text(str(det))
    goto("emergence/208")
    find('.derivation a[href="#proof/ClockNetwork.Arithmetic.independent"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Arithmetic.independent")
    goto("time?lab=arithmetic")
    print("PASS: six prime calculations, wrong powers and a singular moving target", flush=True)

    goto("time?lab=challenge")
    expect(find("#challengeSize")).to_have_text("15")
    expect(find("#challengeBound")).to_have_text("15")
    expect(find("#challengeChart circle")).to_have_count(30)
    expect(find("#challengePrice")).to_contain_text("50 qubits")
    center("#challengeChart")
    capture("clock-challenge")
    find('[data-shifts="one"]').click()
    expect(find("#challengeHeight")).to_be_disabled()
    find("#challengeWidth").fill("7")
    expect(find("#challengeSize")).to_have_text("7")
    expect(find("#challengeBound")).to_have_text("49")
    expect(find("#challengeWhy")).to_contain_text("Independence fails")
    find('[data-shifts="two"]').click()
    expect(find("#challengeHeight")).to_be_enabled()
    for x,y in ((1,1),(3,7),(12,8),(5,3)):
        find("#challengeWidth").fill(str(x))
        find("#challengeHeight").fill(str(y))
        expect(find("#challengeSize")).to_have_text(str(x*y))
        expect(find("#challengeBound")).to_have_text(str(x*y))
        expect(find('#challengeChart circle[fill="white"]')).to_have_count(x+y)
    for m,label in ((10,"below one"), (11,"5 qubits"), (32,"194 qubits"), (16,"50 qubits")):
        find("#challengePower").fill(str(m))
        expect(find("#challengePrice")).to_contain_text(label)
    goto("emergence/220")
    find('.derivation a[href="#proof/ClockNetwork.Challenge.finite_test"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Challenge.finite_test")
    goto("time?lab=challenge")
    print("PASS: independent and repeated shifts, finite test and fixed qubit bound", flush=True)

    goto("time?lab=stationary")
    expect(find("#stationaryJoint")).to_have_text("1.57%")
    expect(find("#stationaryLost")).to_have_text("40.26%")
    expect(find("#stationaryChart polyline")).to_have_count(1)
    center("#stationaryChart")
    capture("clock-stationary")
    for block, lost, five, eight in (
            ("000", "48.54%", "31.59%", "48.07%"),
            ("001", "43.67%", "7.03%", "68.37%"),
            ("010", "40.26%", "1.57%", "63.48%"),
            ("011", "41.84%", "6.32%", "74.46%"),
            ("110", "48.96%", "46.97%", "85.44%"),
            ("111", "51.17%", "56.21%", "51.25%")):
        find("#stationaryBlock").select_option(block)
        find('[data-at-time="0"]').click()
        expect(find("#stationaryJoint")).to_have_text("100.00%")
        find("#stationaryTime").fill("5")
        expect(find("#stationaryJoint")).to_have_text(five)
        find('[data-at-time="8"]').click()
        expect(find("#stationaryJoint")).to_have_text(eight)
        expect(find("#stationaryLost")).to_have_text(lost)
    find("#stationaryBlock").select_option("010")
    find('[data-at-time="5"]').click()
    goto("emergence/231")
    find('.derivation a[href="#proof/ClockNetwork.Stationary.twenty_eight"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Stationary.twenty_eight")
    goto("time?lab=stationary")
    print("PASS: stationary readings, six conditional curves and the exact marker minimum", flush=True)

    goto("time?lab=conceal")
    expect(find("#concealJoint")).to_have_text("0%")
    expect(find("#concealLost")).to_have_text("40.26%")
    expect(find("#concealChart circle")).to_have_count(2)
    center("#concealChart")
    capture("clock-conceal")
    find('[data-turn-bit="0"]').click()
    expect(find("#concealJoint")).to_have_text("100.00%")
    find("#concealTurn").fill("50")
    expect(find("#concealJoint")).to_have_text("48.89%")
    expect(find("#concealLost")).to_have_text("40.26%")
    find('[data-turn-bit="100"]').click()
    goto("emergence/239")
    find('.derivation a[href="#proof/ClockNetwork.HiddenBit.exchange"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.HiddenBit.exchange")
    goto("time?lab=conceal")
    print("PASS: phase triangle and hidden bit with equal marginals", flush=True)

    goto("time?lab=sampling")
    expect(find("#samplingBright")).to_have_text("100.00%")
    expect(find("#samplingDark")).to_have_text("0%")
    expect(find("#samplingMass")).to_have_text("10.72%")
    expect(find("#samplingChart circle")).to_have_count(42)
    expect(find("#samplingNote")).to_contain_text("60.72%")
    expect(find("#samplingNote")).to_contain_text("74.10%")
    center("#samplingChart")
    capture("clock-sampling")
    find('[data-sample-row="11"]').click()
    expect(find("#samplingTime")).to_have_text("7.0840")
    expect(find("#samplingBright")).to_have_text("67.50%")
    find("#samplingRow").fill("21")
    expect(find("#samplingBright")).to_have_text("0.78%")
    expect(find("#samplingDark")).to_have_text("91.99%")
    expect(find("#samplingStatus")).to_contain_text("dark word")
    find('[data-sample-row="1"]').click()
    goto("emergence/247")
    find('.derivation a[href="#proof/ClockNetwork.FiniteDial.one_test"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.FiniteDial.one_test")
    goto("time?lab=sampling")
    print("PASS: one clock measurement, 42 joint outcomes and both decoding scores", flush=True)

    goto("time?lab=window")
    expect(find("#windowLow")).to_have_text("1078.66688")
    expect(find("#windowHigh")).to_have_text("1078.66689")
    expect(find("#windowCount")).to_have_text("88")
    expect(find("#windowMass")).to_have_text("17.24%")
    expect(find("#windowChart rect")).to_have_count(25)
    center("#windowChart")
    capture("clock-window")
    find('[data-window-bin="16"]').click()
    expect(find("#windowCount")).to_have_text("0")
    expect(find("#windowMass")).to_have_text("0%")
    find("#windowStrength").fill("2")
    expect(find("#windowLow")).to_have_text("539.33344")
    expect(find("#windowHigh")).to_have_text("539.333445")
    find("#windowBand").fill("1")
    expect(find("#windowCount")).to_have_text("7")
    find("#windowStrength").fill("1")
    find('[data-window-bin="7"]').click()
    goto("emergence/256")
    find('.derivation a[href="#proof/ClockNetwork.WindowCert.result"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.WindowCert.result")
    goto("time?lab=window")
    print("PASS: certified clock span, 24 bands, scaling and proof boundary", flush=True)

    goto("time?lab=recurrence")
    expect(find("#recurrenceTime")).to_have_text("24.815")
    expect(find("#recurrenceLit")).to_have_text("10.00%")
    expect(find("#recurrenceWeight")).to_have_text("0.714%")
    expect(find("#recurrenceAll")).to_have_text("40.26%")
    expect(find("#recurrenceChart circle")).to_have_count(321)
    spots = find("#recurrenceChart g").first.inner_html()
    center("#recurrenceChart")
    capture("clock-recurrence")
    for group, values in enumerate(((10, 30, 50, 70, 90), (90, 70, 50, 30, 10),
                                    (50, 90, 10, 70, 30))):
        find(f'[data-trend="{group}"]').click()
        expect(find("#recurrenceStatus")).to_have_text(" → ".join(f"{x}%" for x in values))
        t = 0
        for pos, value in enumerate(values, 1):
            find("#recurrencePick").fill(str(pos))
            expect(find("#recurrenceLit")).to_have_text(f"{value}.00%")
            expect(find("#recurrenceNote")).to_contain_text("3.57%")
            expect(find("#recurrenceAll")).to_have_text("40.26%")
            assert find("#recurrenceChart g").first.inner_html() == spots
            now = float(find("#recurrenceTime").text_content())
            assert now > t
            t = now
    goto("emergence/257")
    find('.derivation a[href="#proof/ClockNetwork.Density.pattern"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Density.pattern")
    goto("time?lab=recurrence")
    print("PASS: 15 readings, three selections of the same 315 times and one proof", flush=True)

    goto("time?lab=band")
    expect(find('[data-pane="band"] h3')).to_be_in_viewport()
    expect(find("#bandTimeCount")).to_have_text("2")
    expect(find("#bandFullCount")).to_have_text("4")
    expect(find("#bandRight")).to_have_text("74.01%")
    expect(find("#bandWrong")).to_have_text("0%")
    center("#bandChart")
    capture("clock-band")
    find('[data-bend="173"]').click()
    expect(find("#bandWrong")).to_have_text("16.92%")
    center("#bandChart")
    capture("clock-band-bent")
    # Check all six independently evaluated pairs of effects before display rounding.
    sample = (ROOT / "studies/formal/check_clock_detune.txt").read_text()
    examples = re.findall(r"d=\s*(\d+), r=\s*(\d+), right=([.\d]+), silent=([.\d]+), wrong=([.\d]+)", sample)
    assert len(examples) == 6
    find("#bandSize").select_option("number")
    for d, r, right, silent, wrong in examples:
        find("#bandRank").fill(r)
        find("#bandCustom").fill(d)
        find("#bandCustom").press("Tab")
        expect(find("#bandLevels")).to_have_text(d)
        expect(find("#bandFullCount")).to_have_text(str(int(r)+1))
        bars = find("#bandChart rect").evaluate_all("rs=>rs.slice(-2).map(r=>+r.getAttribute('width')/316)")
        for actual, expected in zip((bars[0], 1-sum(bars), bars[1]), (right, silent, wrong)):
            assert math.isclose(actual, float(expected), abs_tol=6e-10), (d, r, actual, expected)
    find('[data-bend="0"]').click()
    find('[data-band="100"]').click()
    expect(find("#bandFullCount")).to_have_text("101")
    expect(find("#bandLevels")).to_have_text("100,000")
    expect(find("#bandRight")).to_have_text("99.57%")
    find('[data-band="1"]').click()
    expect(find("#bandFullCount")).to_have_text("2")
    expect(find("#bandRight")).to_have_text("25.00%")
    find("#bandReset").click()
    find("#bandTolerance summary").click()
    expect(find("#bandDelta")).to_have_text("0.02157")
    expect(find("#bandFloor")).to_have_text("72.100%")
    expect(find("#bandCeiling")).to_have_text("0.047%")
    find('[data-bend="173"]').click()
    expect(find("#bandFloor")).to_have_text("72.100%")
    find("#bandEnergy").fill("0")
    expect(find("#bandReach")).to_have_text("2")
    expect(find("#bandCeiling")).to_have_text("0.000%")
    find("#bandEnergy").fill("50")
    find("#bandHorizon").fill("100")
    expect(find("#bandReach")).to_have_text("4")
    expect(find("#bandCeiling")).to_have_text("100.000%")
    expect(find("#bandGuarantee")).to_contain_text("exceeds")
    find("#bandReset").click()
    center("#bandEnergy")
    capture("clock-band-window")
    find("#bandTolerance summary").click()
    find('[data-pane="band"] a[href="#emergence/475"]').click()
    expect(find("#detail h1")).to_contain_text("quadratic phase")
    print("PASS: quadratic phases, six direct amplitude checks and bounded detuning", flush=True)

    goto("time?lab=horizon")
    expect(find('[data-pane="horizon"] h3')).to_be_in_viewport()
    expect(find("#hzErr")).to_contain_text("0.305279 ppm")
    expect(find("#hzBound")).to_contain_text("0.837749 ppm")
    expect(find("#hzWrong")).to_have_text("<0.00001%")
    expect(find("#hzClaim")).to_contain_text("86.52%")
    center("#hzDates")
    capture("clock-horizon")
    find("#hzLabel").fill("7")
    expect(find("#hzErr")).to_contain_text("0.001357 ppm")
    find("#hzLabel").fill("0")
    find("#hzLate").click()
    expect(find("#hzTime")).to_have_text("95,496")
    expect(find("#hzScore")).to_have_text("50.3189%")
    center("#hzSigns")
    capture("clock-late")
    calendars = re.findall(
        r"dates eps=([\d.]+) max_ppm=([\d.]+) mean_ppm=([\d.]+) inverse_ppm=[\d.]+ "
        r"exchange=([\d.]+)\n  ppm by label ([\d. ]+)", sample)
    assert len(calendars) == 4
    for level, worst, average, exchange, by_label in calendars:
        find(f'[data-shift="{float(level):g}"]').click()
        label_errors = find("#hzDates").evaluate("el=>JSON.parse(el.dataset.errors).map(x=>x*1e6)")
        assert len(label_errors) == len(by_label.split()) == 16
        for got, ref in zip(label_errors, map(float, by_label.split())):
            assert abs(got - ref) < 5.1e-7, (level, got, ref)
        assert abs(sum(label_errors)/16 - float(average)) < 5.1e-7
        assert abs(max(label_errors) - float(worst)) < 5.1e-7
        actual = find("#hzSigns").evaluate("el=>JSON.parse(el.dataset.probabilities)[4]")
        assert abs(actual - float(exchange)) < 6e-13
        if not float(level):
            expect(find("#hzLate")).to_be_disabled()
            expect(find("#hzNear")).to_have_attribute("aria-pressed", "true")
            expect(find("#hzWrong")).to_have_text("0%")
            expect(find("#hzSummary")).to_contain_text("arbitrary shared phase")
        else:
            expect(find("#hzLate")).to_be_enabled()
            expect(find("#hzSummary")).to_contain_text("full period")
    origins = re.findall(r"origin eps=([\d.]+) (near|late) ([+-]\d+) ([\d. ]+)", sample)
    assert len(origins) == 21
    for level, when, shift, answers in origins:
        find(f'[data-shift="{float(level):g}"]').click()
        find("#hzNear" if when == "near" else "#hzLate").click()
        find("#hzOffset").fill(str(int(shift)))
        for sign, first in ((1, 0), (-1, 2)):
            find(f'[data-hz-sign="{sign}"]').click()
            prob = find("#hzSigns").evaluate("el=>JSON.parse(el.dataset.probabilities)")
            right, wrong = map(float, answers.split()[first:first+2])
            for got, ref in zip(prob, [right, wrong, 1-right-wrong, (1+right-wrong)/2]):
                assert abs(got - ref) < 1.1e-11, (level, when, shift, sign, got, ref)
            if when == "near":
                assert prob[3] + 1e-13 >= prob[-1]
    find('[data-shift="0.001"]').click()
    find('[data-hz-sign="1"]').click()
    find("#hzNear").click()
    find('[data-pane="horizon"] a[href="#emergence/548"]').click()
    expect(find("#detail h1")).to_contain_text("Sixteen ticks")
    print("PASS: 64 calibrated dates and two signs at 21 origins against direct matrices", flush=True)

    goto("time?lab=frame")
    expect(find('[data-pane="frame"] h3')).to_be_in_viewport()
    expect(find("#axesScore")).to_contain_text("64.4338%")
    expect(find("#axesHeight")).to_have_text("1/√3")
    center("#axesBall")
    capture("clock-axes")
    find("#axesMirror").click()
    expect(find("#axesHeight")).to_have_text("−1/√3")
    expect(find("#axesRead")).to_contain_text("A positive step favors Q(ω).")
    find("#axesEquator").click()
    expect(find("#axesScore")).to_contain_text("50.0000%")
    expect(find("#axesRead")).to_contain_text("identical")
    find('[data-axes="half"]').click()
    expect(find("#axesScore")).to_contain_text("53.6084%")
    find('[data-axes="full"]').click()
    expect(find("#axesPairs")).to_contain_text("No unequal pairs")
    find("#axesD").select_option("2")
    expect(find("#axesR")).to_have_value("2")
    find('[data-axes="pure"]').click()
    find("#axesStep").fill("0")
    expect(find("#axesScore")).to_contain_text("50.0000%")
    find("#axesPeak").click()
    find("#axesNoise").fill("100")
    expect(find("#axesScore")).to_contain_text("50.0000%")
    # Independent output from the physical two-member matrices, including
    # the two signs and the order of the conjugate sectors.
    rows = (ROOT / "studies/formal/check_clock_axes.txt").read_text().splitlines()[1:13]
    assert len(rows) == 12
    for row in rows:
        setting, sectors, targets = row.split(" | ")
        d, r, fraction, height, step_size = setting.split()
        find("#axesD").select_option(d)
        find("#axesR").select_option(r)
        find("#axesNoise").fill(str(round(100*float(fraction))))
        find("#axesZ").fill(height)
        find("#axesStep").fill(step_size)
        first, second, val, limit = find("#axesBars").evaluate(
            "e=>[...JSON.parse(e.dataset.rows),Number(e.dataset.score),Number(e.dataset.ceiling)]")
        p0, p1, p2 = map(float, sectors.split())
        measured = first + second + [val, limit]
        expected = [p0, p1, p2, p0, p2, p1] + list(map(float, targets.split()))
        assert len(measured) == len(expected)
        for x, y in zip(measured, expected):
            assert abs(x-y) < 3e-11, (setting, measured, expected)
    find('[data-axes="pure"]').click()
    center("#axesBars")
    capture("clock-sectors")
    find('[data-pane="frame"] a[href="#emergence/578"]').click()
    expect(find("#detail h1")).to_contain_text("stationary laboratory")
    print("PASS: stationary pairs, 12 spectra and angles, both signs and three cycle outcomes", flush=True)

    goto("time?lab=lag")
    expect(find('[data-pane="lag"] h3')).to_be_in_viewport()
    expect(find("#lagKnown")).to_have_text("9 ports")
    expect(find("#lagHidden")).to_have_text("15 ports")
    center("#lagGrid")
    capture("clock-populations")
    find('[data-flip-lag="B"]').click()
    expect(find("#lagKnown")).to_have_text("5 ports")
    expect(find("#lagHidden")).to_have_text("7 ports")
    find('[data-lag="10,80,20,60"]').click()
    expect(find("#lagDetail")).to_contain_text("mirrors")
    expect(find("#lagKnown")).to_have_text("No advantage")
    find("#lagB").fill("50")
    expect(find("#lagDetail")).to_contain_text("Equal populations")
    find("#lagA").fill("0")
    expect(find("#lagDetail")).to_contain_text("single occupied level")
    find('[data-lag="10,20,30,40"]').click()
    expect(find("#lagKnown")).to_have_text("3 ports")
    expect(find("#lagHidden")).to_have_text("3 ports")
    for endpoint in ("0","180"):
        find("#lagAngle").fill(endpoint)
        expect(find("#lagHidden")).to_have_text("No advantage")
        expect(find("#lagNote")).to_contain_text("identical inputs")
    rows = (ROOT / "studies/formal/check_clock_calibration.txt").read_text().splitlines()
    assert len(rows[1:8]) == 7
    for row in rows[1:8]:
        values, angle, changes, gains = map(str.strip, row.split("|"))
        for key, x in zip("ABCD", values.split(), strict=True):
            find("#lag"+key).fill(x)
        find("#lagAngle").fill(angle)
        expect(find("#lagKnown")).to_have_text(f"{3+2*int(changes)} ports")
        expect(find("#lagHidden")).to_have_text(f"{3+4*int(changes)} ports")
        observed = find("#lagCost").evaluate("e=>JSON.parse(e.dataset.bias)")
        assert all(math.isclose(x,float(y),rel_tol=1e-9,abs_tol=0)
                   for x,y in zip(observed, gains.split(), strict=True))
    expect(find("#lagOff")).to_contain_text("10⁻³⁷")
    find('[data-pane="lag"] summary').click()
    expect(find('[data-pane="lag"] details p').first).to_be_visible()
    find('[data-pane="lag"] summary').click()
    degrees = (ROOT / "studies/formal/check_clock_degrees.txt").read_text().splitlines()
    assert len(degrees) == 9
    for row, profile in zip(rows[9:16], degrees[1:8], strict=True):
        size, cap, _ = map(str.strip, row.split("|"))
        find("#lagCount").fill(size)
        expect(find("#lagCap")).to_have_text(cap+" ports required")
        m, minimum, low, high, threshold = map(int, profile.split("|"))
        assert (m, minimum) == (int(size), int(cap))
        for seventh in (1, 35, 90):
            find("#lagScale").fill(str(seventh))
            expect(find("#lagScaleDeg")).to_have_text(f"{seventh}°")
            angles = find("#lagSteps").text_content().split(", ")
            assert len(angles) == m
            for j, angle in enumerate(angles):
                deficit = (1-math.cos(math.radians(seventh))) * 2**(j-6)
                actual = math.degrees(math.acos(1-deficit))
                assert abs(float(angle.removesuffix("°"))-actual) <= 0.0051
        for budget in range(9, 16):
            find("#lagBudget").fill(str(budget))
            expect(find("#lagAvailable")).to_have_text(str(budget))
            power = high if budget >= threshold else low
            result = "No strict advantage" if budget < minimum else f"Optimal power {power}"
            expect(find("#lagPower")).to_have_text(result)
    find("#lagCount").fill("6")
    find("#lagBudget").fill("13")
    expect(find("#lagExplain")).to_contain_text("power falls to 15")
    find('[data-lag="10,80,30,60"]').click()
    find("#lagAngle").fill("90")
    center("#lagCurve")
    capture("clock-calibration")
    find('[data-pane="lag"] a[href="#emergence/658"]').click()
    expect(find("#detail h1")).to_contain_text("full cost curve")
    print("PASS: calibrated and hidden steps, 49 budgets and powers, 21 scaled lists, mirrors and near-zero gains", flush=True)

    goto("time?lab=relative")
    expect(find('[data-pane="relative"] h3')).to_be_in_viewport()
    expect(find("#relScore")).to_have_text("Guaranteed · 54.17%")
    expect(find("#relMarkA")).to_have_text("+0.2500")
    center("#relDials")
    capture("clock-relative")
    find("#relMirror").click()
    expect(find("#relMarkA")).to_have_text("−0.2500")
    expect(find("#relMarkB")).to_have_text("−0.2500")
    expect(find("#relScore")).to_have_text("Guaranteed · 54.17%")
    find("#relReverse").check()
    expect(find("#relMarkB")).to_have_text("+0.2500")
    expect(find("#relTruth")).to_contain_text("45.83%")
    find('[data-rel-cap="10"]').click()
    expect(find("#relScore")).to_have_text("Guaranteed · 53.33%")
    expect(find("#relPolicy")).to_contain_text("80%")
    center("#relPlot")
    capture("clock-wiring")
    find('[data-rel-cap="50"]').click()
    expect(find("#relPolicy")).to_contain_text("fair swap")
    expect(find("#relScore")).to_have_text("Guaranteed · 50.00%")
    find("#relPeak").click()
    expect(find("#relReverse")).not_to_be_checked()
    find("#relBalance").click()
    expect(find("#relProduct")).to_contain_text("Equal populations")
    rows = (ROOT / "studies/formal/check_clock_comparison.txt").read_text().splitlines()
    assert len(rows[1:12]) == 11
    for row in rows[1:12]:
        setting, result = row.split("|")
        pop, angle, bound = setting.split()
        mark, matched, score = map(float, result.split())
        find("#relP").fill(pop)
        find("#relStep").fill(angle)
        find("#relCap").fill(str(round(100*float(bound))))
        expect(find("#relScore")).to_have_text(f"Guaranteed · {score:.2%}")
        expect(find("#relMatched")).to_have_text(f"Matched wiring · {matched:.2%}")
        expected = f"{mark:+.4f}".replace("-", "−") if mark else "0"
        expect(find("#relMarkA")).to_have_text(expected)
    find("#relPeak").click()
    find("#relStep").fill("1")
    expect(find("#relScore")).to_contain_text("50% +")
    find("#relPeak").click()
    find('[data-pane="relative"] a[href="#emergence/690"]').click()
    expect(find("#detail h1")).to_contain_text("Agreement without")
    print("PASS: mirror ambiguity, reversing one clock, wiring threshold and 11 six-input optima", flush=True)

    goto("time?lab=rank")
    expect(find("#rankD")).to_have_text("63")
    expect(find("#rankRaw")).to_have_text("243")
    expect(find("#rankError")).to_have_text("33.41%")
    center("#rankChart")
    capture("clock-rank")
    find('[data-rank="0"]').click()
    expect(find("#rankLength")).to_be_disabled()
    expect(find("#rankError")).to_have_text("0%")
    expect(find("#rankChart circle")).to_have_count(1)
    for r in (1, 2, 3):
        find(f'[data-rank="{r}"]').click()
        expect(find("#rankLength")).to_be_enabled()
        for n in range(2, 6):
            find("#rankLength").fill(str(n))
            count = (3*n-2)*n**(r-1)
            expect(find("#rankD")).to_have_text(str(count))
            expect(find("#rankChart circle")).to_have_count(count)
            expect(find("#rankFull")).to_have_text(str(r+1))
            expect(find("#rankRaw")).to_have_text(str(n**(r+2)))
            val = (1-5/((n+1)**2+1))**2
            expect(find("#rankError")).to_have_text(f"{100*(1-val)/(2-val):.2f}%")
    goto("emergence/265")
    find('.derivation a[href="#proof/ClockNetwork.RankCost.half"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.RankCost.half")
    goto("time?lab=rank")
    print("PASS: 13 visible rank configurations and the half-rank theorem", flush=True)

    goto("time?lab=states")
    expect(find("#statesCost")).to_have_text("2.00")
    expect(find("#statesRisk")).to_have_text("12.88%")
    center("#statesChart")
    capture("clock-states")
    for law, scores in enumerate(((.139001752, .128751134, .132444234),
                                   (.167003483, .151364797, .158793740))):
        find(f'[data-prior-law="{law}"]').click()
        for k, size in enumerate((1, 2, 19)):
            find(f'[data-ref-size="{k}"]').click()
            for prob in ((0, 25, 50, 100) if k else (0,)):
                if k:
                    find("#statesChance").fill(str(prob))
                else:
                    expect(find("#statesChance")).to_be_disabled()
                risk = prob*scores[k]+(100-prob)*scores[0]
                expect(find("#statesRisk")).to_have_text(f"{risk:.2f}%")
                expect(find("#statesCost")).to_have_text(f"{1+(size-1)*prob/100:.2f}")
                assert abs(float(find("#statesChart rect").last.get_attribute("width"))
                           - 306*(1-risk/100)) < .00001
    goto("emergence/278")
    find('.derivation a[href="#proof/ClockNetwork.BinaryStates.clock"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.BinaryStates.clock")
    goto("time?lab=states")
    print("PASS: two priors, three reference choices, lotteries and the two-state theorem", flush=True)

    goto("emergence/282")
    find('.derivation a[href="#proof/ClockNetwork.BinaryPurity.clock"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.BinaryPurity.clock")
    goto("time?lab=states")
    print("PASS: strict mixedness for the clock pair", flush=True)

    goto("time?lab=states")
    find('[data-ref-size="0"]').click()
    expect(find("#statesCoherence")).to_be_disabled()
    for law, scores in enumerate((
            ((13.90, 13.82, 13.59, 13.26, 12.88), (13.90, 13.82, 13.66, 13.46, 13.24)),
            ((16.70, 16.57, 16.21, 15.72, 15.14), (16.70, 16.66, 16.55, 16.27, 15.88)))):
        find(f'[data-prior-law="{law}"]').click()
        for k, size in enumerate((2, 19)):
            find(f'[data-ref-size="{k+1}"]').click()
            find("#statesChance").fill("100")
            for j, risk in enumerate(scores[k]):
                find("#statesCoherence").fill(str(25*j))
                expect(find("#statesFraction")).to_have_text(f"{25*j}%")
                expect(find("#statesRisk")).to_have_text(f"{risk:.2f}%")
                expect(find("#statesCost")).to_have_text(f"{size:.2f}")
    find('[data-prior-law="0"]').click()
    find('[data-ref-size="1"]').click()
    find("#statesCoherence").fill("50")
    find("#statesChance").fill("50")
    expect(find("#statesRisk")).to_have_text("13.74%")
    expect(find("#statesCost")).to_have_text("1.50")
    center("#statesChart")
    capture("clock-mixed")
    find('[data-pane="states"] a[href="#emergence/289"]').click()
    find('.derivation a[href="#proof/ClockNetwork.MixedReference.clock"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.MixedReference.clock")
    goto("time?lab=states")
    print("PASS: both priors at all 20 dephasing settings and mixed-reference lottery", flush=True)

    goto("time?lab=resolution")
    expect(find("#resolutionGroups")).to_have_text("4")
    center("#resolutionChart")
    capture("clock-resolution")
    measured = (ROOT / "studies/formal/check_clock_resolution.txt").read_text().splitlines()
    rows = {(name, int(k)): (int(count), float(p)) for name, k, count, p
            in (line.split() for line in measured[1:-1])}
    assert len(rows) == 22
    for k in range(11):
        if k in (0, 2, 10):
            find(f'[data-resolution="{k}"]').click()
            expect(find(f'[data-resolution="{k}"]')).to_have_attribute("aria-pressed", "true")
        else:
            find("#resolutionBits").fill(str(k))
        n, short = rows["Short", k]
        m, long = rows["Long", k]
        assert m == n == min(745, 2**k)
        expect(find("#resolutionGroups")).to_have_text(str(n))
        expect(find("#resolutionCost")).to_have_text(str(k))
        for name, actual in (("Short", short), ("Long", long)):
            shown = float(find("#resolution"+name).text_content().strip("%"))
            assert abs(shown-actual*100) < .0051
        winner = "Shorter" if k >= 2 else "Longer"
        expect(find("#resolutionStatus")).to_contain_text(winner+" wins")
        bar = find(f'#resolutionChart [data-bin="{k}"]')
        assert abs(float(bar.get_attribute("height"))-abs(short-long)*3400) < 1e-6
        assert abs(float(bar.get_attribute("y"))-min(169., 169.-(short-long)*3400)) < 1e-6
    find('[data-resolution="2"]').click()
    find('[data-pane="resolution"] a[href="#emergence/326"]').click()
    find('.derivation a[href="#proof/ClockNetwork.LampDecision.lamp"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.LampDecision.lamp")
    print("PASS: 22 bounded decoding rates, all earlier group refinements and the reversal", flush=True)

    goto("time?lab=direction")
    expect(find('[data-pane="direction"] h3')).to_be_in_viewport()
    expect(find("#dirScore")).to_have_text("+1.295")
    expect(find("#dirSafe")).to_have_text("Yes")
    center("#dirChart")
    capture("clock-direction")
    for direction, answer, score in ((-1, "Reversed", "−1.295"), (1, "Forward", "+1.295")):
        find(f'[data-direction="{direction}"]').click()
        for origin in (-50, -12.3, 0, 1.9, 50, 3):
            find("#dirOrigin").fill(str(origin))
            find('[data-direction-error="0"]').click()
            expect(find("#dirScore")).to_have_text(score)
            find('[data-direction-error="45"]').click()
            expect(find("#dirGuess")).to_have_text(answer)
            expect(find("#dirSafe")).to_have_text("Yes")
    expect(find("#dirScore")).to_have_text("+0.369")
    plotted = find("#dirChart g title")
    observations = plotted.all_text_contents()
    assert len(observations) == 14
    find("#dirReflect").click()
    expect(find("#dirMirror")).to_be_checked()
    expect(find("#dirSafe")).to_have_text("No")
    expect(find("#dirActual")).to_have_text("Reversed")
    expect(find("#dirGuess")).to_have_text("Forward")
    expect(find("#dirOrigin")).to_have_value("-3")
    assert plotted.all_text_contents() == observations
    find("#dirFail").click()
    expect(find("#dirGuess")).to_have_text("Reversed")
    expect(find("#dirActual")).to_have_text("Forward")
    expect(find("#dirSafe")).to_have_text("No")
    expect(find("#dirScore")).to_have_text("−0.251")
    find("#dirReset").click()
    expect(find("#dirScore")).to_have_text("+1.295")
    find("#dirBudget summary").click()
    expect(find("#dirTotal")).to_have_text("109,760")
    expect(find("#dirBound")).to_have_text("99.000%")
    center("#dirShots")
    capture("clock-trials")
    for n, rate in ((1, "0.000"), (2000, "51.217"), (3919, "98.998"), (6000, "99.985")):
        if n == 1:
            find("#dirShots").fill("1")
        else:
            find(f'[data-shots="{n}"]').click()
        expect(find("#dirBound")).to_have_text(rate + "%")
        expect(find("#dirTotal")).to_have_text(f"{n*28:,}")
    find("#dirReset").click()
    expect(find("#dirShots")).to_have_value("3920")
    find('#dirBudget a[href="#emergence/381"]').click()
    find('#detail a[href="#proof/ClockNetwork.LampTrials.stated_count"]').first.click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.LampTrials.stated_count")
    goto("time?lab=direction")
    find("#dirBudget").evaluate("x => x.open = false")
    find('[data-pane="direction"] a[href="#emergence/365"]').click()
    find('#detail a[href="#proof/ClockNetwork.LampDirection.stationary"]').first.click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.LampDirection.stationary")
    print("PASS: phase orientation, 14 mirrored contrasts, bound and noisy miss", flush=True)

    goto("time?lab=order")
    expect(find('[data-pane="order"] h3')).to_be_in_viewport()
    expect(find("#cutSelected")).to_have_text("90.022%")
    expect(find("#cutBoundary")).to_contain_text("−550 million")
    center("#cutChart")
    capture("clock-order")
    with (ROOT / "studies/formal/clock_cuts.tsv").open() as f:
        data = list(csv.DictReader(f, delimiter="\t"))
    with (ROOT / "studies/formal/clock_balanced.tsv").open() as f:
        data.extend(dict(r, schedule="balanced") for r in csv.DictReader(f, delimiter="\t"))
    for name in ("direct", "reverse", "short", "long", "balanced"):
        find("#cutSchedule").select_option(name)
        rows = [r for r in data if r["schedule"] == name]
        bias = [0] + [int(r["bias_1e-9"])/1e9 for r in rows]
        mass = [0] + [int(r["mass_1e-9"])/1e9 for r in rows]
        peak = max(range(len(bias)), key=lambda k: abs(bias[k]))
        expect(find("#cutIndex")).to_have_attribute("max", str(len(rows)))
        if name == "balanced":
            assert peak == 182 and bias[182] == -bias[556]
            find("#cutBest").click()
            expect(find("#cutBoundary")).to_contain_text("−830 million")
            expect(find("#cutSelected")).to_have_text("70.011%")
            capture("clock-order-balanced")
            find('[data-cut-policy="reverse"]').click()
            expect(find("#cutSelected")).to_have_text("29.989%")
            find("#cutFixed").click()
            expect(find("#cutIndex")).to_have_value("556")
            expect(find("#cutBoundary")).to_contain_text("−225 million")
            expect(find("#cutSelected")).to_have_text("70.011%")
            expect(find("#cutMass")).to_have_text("74.697%")
            find("#cutBest").click()
        expect(find("#cutIndex")).to_have_value(str(peak))
        if name == "reverse":
            # Changing the schedule retains the original direct convention.
            expect(find("#cutSelected")).to_have_text("9.978%")
            capture("clock-order-reversed")
        if name == "long":
            capture("clock-order-interleaved")
        find('[data-cut-policy="direct"]').click()
        values = page.evaluate("""() => {
            const input = document.getElementById("cutIndex");
            const metric = key => parseFloat(document.getElementById("cut" + key).textContent)/100;
            return Array.from({length:Number(input.max)+1}, (_, i) => {
                input.value = i;
                input.dispatchEvent(new Event("input"));
                return ["Selected","Opposite","Mass"].map(metric);
            });
        }""")
        assert len(values) == len(bias)
        for k, (correct, flipped, prob) in enumerate(values):
            assert abs(correct - (.5+bias[k])) < 5.01e-6
            assert abs(flipped - (.5-bias[k])) < 5.01e-6
            assert abs(prob-mass[k]) < 5.01e-6
        find("#cutFixed").click()
        cutoff = -225 if name == "balanced" else -550
        fixed = sum(int(r["time_1e-8"]) < cutoff*10**14 for r in rows)
        expect(find("#cutIndex")).to_have_value(str(fixed))
        find("#cutBest").click()
        expect(find("#cutIndex")).to_have_value(str(peak))
        policy = "direct" if bias[peak] > 0 else "reverse"
        expect(find(f'[data-cut-policy="{policy}"]')).to_have_attribute("aria-pressed", "true")
        shown = float(find("#cutSelected").text_content().strip("%"))
        assert abs(shown-100*(.5+abs(bias[peak]))) < .000501
        full = .5+sum(abs(x-y) for x, y in zip(bias, bias[1:]))/2
        assert abs(float(find("#cutFull").text_content().strip("%"))-100*full) < .000501
    find('[data-pane="order"] a[href="#emergence/359"]').click()
    find('.derivation a[href="#proof/ClockNetwork.LampPath.common"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.LampPath.common")
    goto("time?lab=order")
    find("#cutSchedule").select_option("direct")
    expect(find("#cutIndex")).to_have_attribute("max", "745")
    expect(find("#cutFixed")).to_have_text("Cut at −550 million")
    find("#cutBest").click()
    find('[data-pane="order"] a[href="#emergence/348"]').click()
    find('.derivation a[href="#proof/ClockNetwork.LampCut.stationary"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.LampCut.stationary")
    print("PASS: all 3731 chronological cuts, both parities, fixed cutoffs and equal peaks", flush=True)

    goto("time?lab=onset")
    expect(find("#onsetConditional")).to_have_text("100.00%")
    expect(find("#onsetFraction")).to_have_text("1 in 64")
    center("#onsetChart")
    capture("clock-onset")
    for bit in range(1, 14):
        find("#onsetRarity").fill(str(bit))
        probability = 2**-bit
        expect(find("#onsetFraction")).to_have_text(f"1 in {2**bit}")
        expect(find("#onsetNote")).to_contain_text(f"takes {2**bit} trials")
        for tick in (0, 200, 400, 307):
            if tick == 307:
                find("#onsetTime").fill(str(tick))
            else:
                find(f'[data-onset="{tick}"]').click()
                expect(find(f'[data-onset="{tick}"]')).to_have_attribute("aria-pressed", "true")
            keep = probability + (1-math.cos((tick/400-1)*math.pi))/4
            for field, expected in (("Keep", keep), ("Conditional", probability/keep),
                                    ("Joint", probability), ("Earlier", probability/(probability+.25))):
                value = find("#onset"+field).text_content()
                assert abs(float(value.rstrip("%")) - expected*100) <= .0050001
        # Check every chart sample against the probability law.
        for field in ("Kept", "Yes"):
            points = find("#onset"+field+"Curve").evaluate(
                "line => Array.from(line.points, p => [p.x, p.y])")
            assert len(points) == 401
            for tick, (x, y) in enumerate(points):
                keep = probability + (1-math.cos((tick/400-1)*math.pi))/4
                target = keep if field == "Kept" else probability/keep
                assert abs(x-(48+270*tick/400)) < .0051
                assert abs(y-(196-163*target)) < .0006
    find("#onsetRarity").fill("6")
    find('[data-onset="400"]').click()
    print("PASS: 13 retention rates, 52 readings and both 401-point curves", flush=True)

    goto("literature")
    expect(find("#chapters a[aria-current]")).to_have_attribute("href", "#literature")
    expect(find(".paper-tabs a")).to_have_count(47)
    capture("literature")
    refs = set()
    for n in range(2, 49):
        find(f'.paper-tabs a[href="#literature/{n}"]').click()
        expect(find(f".paper-tabs [aria-current]:nth-child({n})")).to_be_visible()
        expect(find('.paper-note a[href^="https://"]').first).to_be_visible()
        papers = find(".papers-cited a").evaluate_all("nodes => nodes.map(a=>a.href)")
        assert papers and set(papers) == set(find(".paper-note p a[title], .paper-note li a[title]")
                                             .evaluate_all("nodes => nodes.map(a=>a.href)"))
        refs.update(x.replace("arxiv.org/pdf/", "arxiv.org/abs/") for x in papers)
    assert len(refs) == 146, len(refs)
    for term, n in (("Navascues", 2), ("Barycentric programming", 3),
                    ("2302.14066", 4), ("Svozil", 5), ("Fiurasek", 6), ("0407103", 6),
                    ("0412201", 6), ("Hegerfeldt", 8), ("Girard", 9), ("0810.1970", 9),
                    ("Hoeffding", 10), ("Hinich", 10), ("Burgisser", 11),
                    ("1608.04722", 11), ("Dencker", 12), ("9712042", 12),
                    ("Rijavec", 13), ("1806.09669", 13), ("1805.00079", 13),
                    ("Garttner", 14), ("0310009", 14), ("0203016", 14),
                    ("Soubusta", 15), ("0308111", 15), ("Chefles", 16), ("0611122", 16),
                    ("1003.5145", 16), ("0610030", 17), ("1312.0680", 17),
                    ("Balogh", 18), ("Sidon", 18), ("Farrelly", 19), ("Acin", 19),
                    ("Kuypers", 20), ("1912.00033", 20), ("Cohn", 21),
                    ("Borodachov", 21), ("0607446", 21), ("Korzekwa", 22),
                    ("1812.09083", 22), ("2609.28440", 23), ("Nagaoka", 23),
                    ("Escobar", 23), ("0907.2094", 24), ("Sakai", 24),
                    ("0905.0510", 25), ("0005132", 25), ("Eggeling", 26),
                    ("2109.10006", 26), ("Massey", 27), ("2106.09092", 27),
                    ("Waldron", 28), ("0905.3174", 28), ("Mayer", 28), ("1805.04491", 28),
                    ("2612.22054", 29), ("Bezerra", 30), ("2205.09780", 30),
                    ("Yahyavi", 31), ("1006.4447", 31), ("1407.0381", 32),
                    ("Chebyshev", 32), ("2011.04645", 33), ("Hirche", 33),
                    ("0401067", 34), ("Montanaro", 34), ("0309222", 35), ("1509.06183", 35),
                    ("2602.06193", 35), ("2512.10810", 35), ("1803.09030", 36), ("0007046", 37), ("1605.02431", 38), ("Iglói", 38),
                    ("Jaques", 39), ("Pullagurla", 40), ("24914421", 40), ("1707.03378", 41), ("Rankin", 41), ("Hessenberg", 41), ("1712.08628", 42), ("Fernandes", 42), ("Lachaume", 43), ("0207051", 43),
                    ("Vilasini", 44), ("1609.08571", 44), ("0806.1972", 45), ("1211.5554", 46),
                    ("2007.00513", 47), ("Wolpert", 47),
                    ("Moudgalya", 48), ("1712.10163", 48),
                    ("2611.14695", 7)):
        goto("library?type=guide&q=" + term.replace(" ", "+"))
        if term == "Acin":
            # The author should outrank paper notes containing only fragments like "tracing".
            expect(find('#results a[href^="#literature/"]').first).to_have_attribute("href", "#literature/19")
        find(f'#results a[href="#literature/{n}"]').click()
        expect(find(f".paper-tabs [aria-current]:nth-child({n})")).to_be_visible()
        expect(find(".paper-note mark").first).to_be_visible()
    find('.paper-note a[href="#proof/RingResult.six_gap"]').click()
    expect(find("#detail .symbol")).to_have_text("RingResult.six_gap")
    goto("literature/4")
    expect(find(".paper-note h3").first).to_be_visible()
    print("PASS: 48 literature guides, 146 sources, title and author search, ring proof", flush=True)

    goto("time?lab=reservoir")
    find('[data-reservoir-kind="grouped"]').click()
    find('[data-reference-game="guess"]').click()
    find('[data-levels="pass"]').click()
    expect(find("#reservoirPrice")).to_contain_text("4.395 × 10⁷²")
    expect(find("#reservoirPrice")).to_contain_text("702.44481")
    expect(find("#reservoirRule")).to_contain_text("8.82796")
    center("#reservoirPrice")
    capture("clock-grouped")
    find('[data-reservoir-kind="basis"]').click()
    expect(find("#reservoirPrice")).to_contain_text("393ᴰ")
    expect(find("#reservoirGap")).to_have_text("0.00009972")
    find('[data-reference-game="binary"]').click()
    find('[data-reservoir-kind="grouped"]').click()
    expect(find("#reservoirPrice")).to_contain_text("5.738 × 10⁶⁷")
    expect(find("#reservoirPrice")).to_contain_text("470.67368")
    expect(find("#reservoirRule")).to_contain_text("27.58707")
    find('[data-levels="1"]').click()
    expect(find("#reservoirPrice")).to_contain_text("dimension 1 · energy spread 0.00000")
    find('[data-levels="pass"]').click()
    goto("emergence/195")
    find('.derivation a[href="#proof/ClockNetwork.Grouped.guess_interval"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Grouped.guess_interval")
    goto("time?lab=reservoir")
    print("PASS: grouped energy cost, accuracy unchanged and both spread brackets", flush=True)

    goto("time?lab=reservoir")
    find('[data-reservoir-kind="reduced"]').click()
    find('[data-reference-game="guess"]').click()
    for game, slots, spread, digits, bits in (
        ("guess", 393, "702.44481", "1.963 × 10⁵¹", 171),
        ("binary", 263, "470.67368", "1.406 × 10⁴⁸", 160),
    ):
        find(f'[data-reference-game="{game}"]').click()
        find('[data-levels="pass"]').click()
        expect(find("#reservoirN")).to_have_text(str(slots))
        expect(find("#reservoirPrice")).to_contain_text(digits)
        expect(find("#reservoirPrice")).to_contain_text(spread)
        expect(find("#reservoirRule")).to_contain_text(f"{bits} qubits")
        if game == "guess":
            center("#reservoirPrice")
            capture("clock-compressed")
    find('[data-levels="1"]').click()
    expect(find("#reservoirRule")).to_contain_text("one state")
    find("#reservoirSteps").fill("2")
    expect(find("#reservoirRule")).to_contain_text("72,318,071")
    find('[data-levels="pass"]').click()
    goto("emergence/200")
    find('.derivation a[href="#proof/ClockNetwork.Compressed.simultaneous"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Compressed.simultaneous")
    goto("time?lab=reservoir")
    print("PASS: compressed state count, one slot, two slots and both six-tick thresholds", flush=True)

    goto("time?lab=reservoir")
    find('[data-reservoir-kind="reduced"]').click()
    find('[data-reference-game="guess"]').click()
    find('[data-levels="pass"]').click()
    find("#capacityDetails summary").click()
    for n, d, bits in (
        (393, 1963358906549983334527748040334350296047138671397153, 171),
        (263, 1405683107673021919362381188951716355836913055833, 160),
        (2, 72318071, 27),
        (1, 1, 0),
    ):
        find("#reservoirSteps").fill(str(n))
        expect(find("#capacityExact")).to_have_text(f"{d:,}")
        expect(find("#capacityBits")).to_have_text(f"{bits}")
        expect(find("#capacityRatio")).to_have_text(f"{d/n**18:,.2f}")
        if n==393:
            center("#capacityDetails")
            capture("clock-capacity")
    find('[data-reservoir-kind="grouped"]').click()
    expect(find("#capacityDetails")).to_be_hidden()
    find('[data-reservoir-kind="reduced"]').click()
    find('[data-levels="pass"]').click()
    find("#capacityDetails summary").click()
    goto("emergence/219")
    find('.derivation a[href="#proof/ClockNetwork.Capacity.optimal"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Capacity.optimal")
    goto("time?lab=reservoir")
    print("PASS: exact energy counts and minimum storage for faithful copies", flush=True)
    find('#clockIndex a[href="#emergence/27"]').click()
    find('.derivation a[href="#proof/ClockNetwork.Records.universal_iff"]').click()
    expect(find("#detail .symbol")).to_have_text("ClockNetwork.Records.universal_iff")
    find('.module-scope a[href="#emergence/27"]').click()
    find(".page-picker select").select_option("25")
    expect(find("#detail h1")).to_contain_text("hiding the clocks")
    goto("library?q=two+hands+without&book=time&type=guide")
    expect(find(".hit").first).to_have_attribute("href", "#emergence/17")
    goto("emergence/23")
    find('#detail .related a[href="#check/time/check_clock_wall"]').click()
    expect(find("#detail h1")).to_contain_text("check_clock_wall")
    print("PASS: local clock labs, setup controls, intervention limits and derivation links", flush=True)
    goto("arrow")
    expect(find("#overall")).to_have_text("56.4%")
    find("#field").fill("1")
    expect(find("#overall")).to_have_text("50%")
    expect(find("#conditional")).to_have_text("No signs")
    goto("order")
    expect(find("#routeBad")).to_have_text("1")
    expect(find("#routeCount")).to_have_text("7")
    find("#routeSize").fill("3")
    expect(find("#routeLoss")).to_have_text("0%")
    print("PASS: network toggle and three analytic controls", flush=True)

    goto("internal")
    expect(find("#internal .resource-links").first).to_contain_text("29 pages")
    expect(find("#internal .resource-links").first).to_contain_text("7 checks")
    goto("internal?lab=force")
    expect(find("#force0")).to_have_text("50%")
    expect(find("#force1")).to_have_text("50%")
    center(".switch-bars")
    capture("switch-force")
    for angle, p, q in ((0,0,100), (60,25,75), (90,50,50), (180,100,0)):
        find("#forceAngle").fill(str(angle))
        expect(find("#force0")).to_have_text(f"{p}%")
        expect(find("#force1")).to_have_text(f"{q}%")
        assert find(".switch-bars strong").all_text_contents()[:2] == ["0%", "100%"]
    find("#forceAngle").fill("90")
    find('[data-switch="force"] a').click()
    expect(find("#detail .symbol")).to_have_text("Coherence.same_natural_opposite_predictions")
    goto("internal?lab=loop")
    for size, prior in ((6,100), (20,100), (2,50), (17,0), (30,1)):
        find("#loopSites").fill(str(size))
        find("#loopShare").fill(str(prior))
        d = prior * 2**(-size) / 100
        assert math.isclose(float(find("#loopMillion").text_content()), d*1e6, rel_tol=5e-5)
        assert math.isclose(float(find("#loopExcess").text_content()), d, rel_tol=5e-4)
    find("#loopSites").fill("20")
    find("#loopShare").fill("100")
    expect(find("#loopStory")).to_contain_text("could miss it")
    center("#loopShare")
    capture("switch-loop")
    goto("internal?lab=control")
    for eta in (0, .001, .02, .2, 1, 5):
        find("#controlEta").fill(str(eta))
        expect(find("#controlField")).to_have_text(f"{.73*.83/(.73+eta):.4f}")
        for sel, e in (("Read",eta), ("Clamp",0)):
            actual = float(find("#control"+sel).text_content().rstrip("%"))
            assert abs(actual - 50*(1+.83/math.hypot(.73+e,.83))) <= .0051
        if eta == 0:
            expect(find("#controlStory")).to_contain_text("no longer unique")
    find("#controlEta").fill("0.2")
    goto("library?book=internal&type=page&q=transverse+term")
    find('a.hit[href="#page/internal/27"]').click()
    expect(find("#detail h1")).to_contain_text("price of an internal choice")
    goto("page/internal/21")
    expect(find(".manuscript img")).to_have_count(1)
    goto("check/internal/autonomous")
    expect(find("#detail h2 + pre")).to_contain_text("max_projector_error")
    goto("proof/Certification.certified")
    expect(find("#detail .symbol")).to_have_text("Certification.certified")
    print("PASS: reading vs forcing, loop odds, controller calibration, intervention proofs and figures", flush=True)

    page.keyboard.press("/")
    query = find("#query")
    expect(query).to_be_focused()
    query.fill("transverse")
    expect(find("#library")).to_be_visible()
    expect(find("#bookFilter")).to_have_value("internal")
    find("#reset").click()
    expect(find("#bookFilter")).to_have_value("")
    query.fill("QuantumMatching.density_matching")
    hit = find("#results a").first
    expect(hit).to_have_attribute("href", "#proof/QuantumMatching.density_matching")
    find('#types button[data-type="lean"]').click()
    expect(find("#resultCount")).to_contain_text("1 result ")
    hit.click()
    expect(find("#detail .symbol")).to_have_text("QuantumMatching.density_matching")
    find(".signature summary").click()
    expect(find(".signature pre")).to_contain_text("PosSemidef")
    expect(find(".deps")).to_contain_text("Quot.sound")
    page.evaluate("scrollTo(0, 0)")
    capture("proof")
    find("#wrap").click()
    expect(find(".file-bar + pre")).to_have_class("wrap")
    page.go_back()
    expect(query).to_have_value("QuantumMatching.density_matching")
    expect(find("#library")).to_be_visible()
    find("#reset").click()
    find("#bookFilter").select_option("choice")
    find('#types button[data-type="page"]').click()
    expect(find("#results a")).to_have_count(10)
    query.fill("matching inequality")
    expect(find('a.hit[href="#page/choice/4"]')).to_be_visible()
    find('a.hit[href="#page/choice/4"]').click()
    expect(find(".manuscript")).to_contain_text("Matching inequality")
    assert find(".manuscript math").count() > 10
    capture("manuscript")
    find("#detail details summary").first.click()
    expect(find("#detail details pre")).to_contain_text(r"\pi_{ij}")
    find(".page-picker select").select_option("5")
    expect(find("#detail h1")).to_contain_text("sharp descriptions")
    goto("library?type=page&book=arrow&q=Scaled+signal")
    find('a.hit[href="#page/arrow/11"]').click()
    expect(find(".figure-text[open] p").last).to_contain_text("Scaled signal")
    assert find(".manuscript img").evaluate("img => img.complete && img.naturalWidth > 1000")
    goto("library?type=check&book=loops&q=complex+density")
    expect(hit).to_have_attribute("href", "#check/loops/check_swap")
    hit.click()
    expect(find("#detail pre").first).to_contain_text("4.16e-16")
    goto("library?type=lean")
    expect(find(".hit")).to_have_count(30)
    find("#more").click()
    expect(find(".hit")).to_have_count(60)
    query.fill("no-such-name-xyz012340987")
    expect(find(".empty")).to_be_visible()
    find("#reset").click()
    expect(find(".hit").first).to_have_attribute("href", "#phase")
    print("PASS: search, filters, proof assumptions, back, source, MathML and reference output", flush=True)

    goto("demo/arrow")
    frame = page.frame_locator("iframe")
    expect(frame.locator("#prob")).to_contain_text("56.4")
    frame.locator("#single").click()
    expect(frame.locator("#prob")).to_contain_text("50")
    goto("demo/order")
    expect(frame.locator("#best")).to_have_text("1 / 7")
    frame.locator("#shape").select_option("line")
    expect(frame.locator("#best")).to_have_text("0")
    print("PASS: both original sandboxed explorers responded", flush=True)
    goto("library?type=media&q=compare+their+clocks")
    find('a.hit[href="#film/dobby"]').click()
    for film in ("dobby", "scout", "original"):
        if film != "dobby":
            goto("film/" + film)
        video = find("video")
        expect(video).to_be_visible()
        video.evaluate("v => { v.muted = true; v.textTracks[0].mode = 'showing'; }")
        find("[data-cue='2']").click()
        page.wait_for_function("""() => {
            const v = document.querySelector('video');
            const track = v.textTracks[0];
            return !v.paused && !v.error && v.readyState >= 3 && v.videoWidth > 0 &&
                track.cues?.length > 10 && v.currentTime > track.cues[2].startTime + .2 &&
                track.activeCues?.length > 0;
        }""", timeout=10000)
        video.evaluate("v => v.pause()")
        print("PASS:", film, "seek and captioned playback", flush=True)

    page.set_viewport_size({"width": 390, "height": 844})
    goto("overview")
    capture("mobile")
    find('[data-photos="all"]').click()
    expect(find("#photoRate")).to_have_text("50% on")
    goto("review/clocks")
    expect(find("#detail .manuscript")).to_be_visible()
    goto("overview")
    find(".menu").click()
    expect(find("#content")).to_have_attribute("inert", "")
    page.keyboard.press("Escape")
    expect(find(".menu")).to_be_focused()
    find(".menu").click()
    find("#chapters a[href='#choice']").click()
    expect(find("#choice")).to_be_visible()
    assert not find("#content").evaluate("main => main.inert")
    expect(find("#chapters")).to_be_hidden()
    fit()
    goto("cost")
    find('[data-links="01 01 01"]').click()
    expect(find("#sixShape")).to_have_text("No connected cover")
    expect(find("#sixRing path")).to_have_count(3)
    center("#sixPresets")
    capture("mobile-six")
    fit()
    find('button[data-mode="two"]').click()
    find('button[data-freeze="yes"]').click()
    find('[data-cell="15"]').click()
    expect(find("#swapRing .split")).to_have_count(4)
    center(".swap-figures")
    capture("mobile-grid")
    find("#offsetBits").fill("1")
    expect(find("#phaseArc .tip")).to_have_count(2)
    center(".prediction")
    capture("mobile-record")
    for name in ("records", "flips", "range", "hands", "hidden", "bell", "memory", "twins", "register", "selection", "memory-copy", "triple", "offset", "coupling", "flag", "apparatus", "universal", "tolerance", "event", "monitor", "reservoir", "spectrum", "storage", "arithmetic", "challenge", "stationary", "conceal", "sampling", "window", "recurrence", "onset", "resolution", "order", "direction", "band", "horizon", "frame", "lag", "relative", "rank", "states"):
        goto(f"time?lab={name}")
        expect(find(f'[data-pane="{name}"]')).to_be_visible()
        expect(find(f'[data-pane="{name}"] h3')).to_be_in_viewport()
        if name == "register":
            center("#bankTable")
        if name == "selection":
            center("#selectionChart")
        if name == "memory-copy":
            center("#copyChart")
        if name == "triple":
            center("#tripleChart")
        if name == "offset":
            center("#offsetChart")
        if name == "coupling":
            center("#couplingChart")
        if name == "flag":
            center("#flagChart")
        if name == "apparatus":
            center("#apparatusChart")
        if name == "universal":
            center("#universalChart")
        if name == "tolerance":
            center("#toleranceChart")
        if name == "event":
            center("#eventChart")
        if name == "monitor":
            center("#monitorChart")
        if name == "reservoir":
            center("#reservoirChart")
        if name == "spectrum":
            center("#spectrumChart")
        if name == "storage":
            center("#storageChart")
        if name == "arithmetic":
            center("#arithmeticChart")
        if name == "challenge":
            center("#challengeChart")
        if name == "stationary":
            center("#stationaryChart")
        if name == "conceal":
            center("#concealChart")
        if name == "sampling":
            center("#samplingChart")
        if name == "window":
            center("#windowChart")
        if name == "recurrence":
            center("#recurrenceChart")
        if name == "onset":
            center("#onsetChart")
        if name == "resolution":
            center("#resolutionChart")
        if name == "order":
            center("#cutChart")
        if name == "direction":
            find("#dirBudget summary").click()
            center("#dirShots")
            fit()
            capture("mobile-clock-trials")
            find("#dirBudget summary").click()
            center("#dirChart")
        if name == "band":
            find('[data-bend="173"]').click()
            center("#bandChart")
        if name == "horizon":
            center("#hzSigns")
        if name == "frame":
            center("#axesBall")
        if name == "lag":
            center("#lagGrid")
        if name == "relative":
            center("#relDials")
        if name == "rank":
            center("#rankChart")
        if name == "states":
            center("#statesChart")
        fit()
        capture("mobile-clock-" + name)
    for mode in ("neighbors", "trial"):
        goto(f"time?lab=bell&test={mode}")
        center("#bellChart")
        capture(f"mobile-clock-{mode}")
        fit()
    page.set_viewport_size({"width": 320, "height": 910})
    for lab in ("force", "loop", "control"):
        goto(f"internal?lab={lab}")
        expect(find(f'[data-switch="{lab}"]')).to_be_in_viewport()
        capture("mobile-switch-" + lab)
        fit()
    goto("time")
    for name in ("records", "flips", "range", "hands", "hidden", "bell", "memory", "twins", "register", "selection", "memory-copy", "triple", "offset", "coupling", "flag", "apparatus", "universal", "tolerance", "event", "monitor", "reservoir", "spectrum", "storage", "arithmetic", "challenge", "stationary", "conceal", "sampling", "window", "recurrence", "onset", "resolution", "order", "direction", "band", "horizon", "frame", "lag", "relative", "rank", "states"):
        find(f'[data-lab="{name}"]').click()
        if name == "register":
            find('[data-pane="register"] summary').click()
            for source in ("shared", "time", "energy"):
                find(f'[data-bank="{source}"]').click()
                fit()
            find('[data-pane="register"] summary').click()
        if name == "twins":
            for meter in ("wall", "balanced", "matched", "local"):
                find(f'[data-meter="{meter}"]').click()
                find("#twinEnergy summary").click()
                fit()
                find("#twinEnergy summary").click()
        if name == "memory":
            find("#memoryBudget summary").click()
            fit()
            find("#memoryBudget summary").click()
        if name == "records":
            find("#recordSetup summary").click()
            fit()
            find("#recordSetup summary").click()
        fit()
    find('[data-lab="bell"]').click()
    for mode in ("neighbors", "trial"):
        find(f'[data-bell="{mode}"]').click()
        fit()
    page.set_viewport_size({"width": 390, "height": 844})
    goto("proof/RingResult.operational_iff")
    center(".proof-links")
    expect(find('.uses a[href="#proof/RingResult.greatest"]')).to_be_visible()
    capture("mobile-relations")
    goto("ring/10")
    capture("mobile-barrier")
    for route in ["page/choice/5", "page/feedback/38", "page/feedback/60",
                  "proof/RingCorners.two_leaf", "source/studies/formal/QuantumMatching.lean"]:
        goto(route)
        expect(find("#detail")).to_be_visible()
        fit()
    goto("library?type=lean&q=ring")
    expect(hit).to_contain_text("Ring")
    capture("mobile-search")
    fit()
    if all_routes:
        goto("overview")
        scan_routes(page)
    else:
        goto("overview")
        scan_routes(page, supplements=True)
    if canceled_media:
        print("Aborted media reads during seeking or page changes:", canceled_media)
    assert not errors, errors
    assert not external, external
    print("PASS: mobile navigation, long equations, no console errors, unexpected failures or external requests")
    page.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--url", default=DOC.as_uri())
    parser.add_argument("--channel", help="Use an installed Chromium channel, e.g. chrome")
    parser.add_argument("--screenshots", type=Path)
    parser.add_argument("--all", action="store_true", help="Check every text view and local link")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    with sync_playwright() as playwright:
        instance = playwright.chromium.launch(channel=args.channel)
        try:
            run(instance, args.url, args.screenshots, args.all)
        finally:
            instance.close()
