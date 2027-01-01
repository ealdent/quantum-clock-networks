"""Exercise the program index from a local checkout, offline in Chromium."""
import argparse
from pathlib import Path
import re

from playwright.sync_api import expect, sync_playwright

ROOT = Path(__file__).resolve().parents[1]


def check(browser, width, screenshots):
    page = browser.new_page(viewport={"width": width, "height": 900}, offline=True)
    errors = []
    page.on("pageerror", lambda error: errors.append(str(error)))
    page.on("console", lambda msg: errors.append(msg.text) if msg.type == "error" else None)
    page.on("requestfailed", lambda request: errors.append((request.url[:100], request.failure)))
    page.on("request", lambda request: errors.append(request.url) if request.url.startswith("http") else None)
    page.set_default_timeout(15000)
    page.goto((ROOT / "explainer/index.html").as_uri())
    page.locator("#overview a[href='program.html']").click()
    expect(page.locator("#program h1")).to_be_visible()

    def layout(name):
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth"), (width, name)
        if screenshots:
            screenshots.mkdir(parents=True, exist_ok=True)
            page.screenshot(path=screenshots/f"program-{width}-{name}.png")

    layout("overview")
    page.locator('nav a[href="#papers"]').click()
    expect(page.locator("#papers")).to_be_visible()
    expect(page.locator('#papers a[href$=".pdf"]')).to_have_count(20)
    expect(page.locator('#papers a[href*="/releases/tag/"]')).to_have_count(3)
    layout("papers")
    page.locator('#papers a[href^="#review/"]').click()
    expect(page.locator("#paper-iv-and-a-priority-correction")).to_be_in_viewport()
    layout("comparison")
    for link in page.locator('#review a[href^="#review/"]').all():
        target = link.get_attribute("href").split("/")[1]
        expect(page.locator(f"#review [id='{target}']")).to_have_count(1)
    page.locator('nav a[href="#program"]').click()
    page.locator('#program a[href*="studies%2Ftime-gauge"]').click()
    expect(page.locator("#count")).to_contain_text("85 matches")
    expect(page.locator('#results a[href^="../studies/time-gauge/"]')).to_have_count(25)
    layout("time-gauge")
    # Follow a saved search from before the move.
    page.goto(page.url.replace("studies%2Ftime-gauge", "pending%2Ftime-gauge"))
    expect(page).to_have_url(re.compile(r"[?&]query=studies%2Ftime-gauge(?:&|$)"))
    expect(page.locator("#query")).to_have_value("studies/time-gauge")
    expect(page.locator("#count")).to_contain_text("85 matches")
    page.locator('nav a[href="#inventory"]').click()
    expect(page.locator("#query")).to_be_visible()
    page.locator("#type").select_option("Lean")
    for query, source in (("normal_no_limit", "time-gauge/gravity/SplitThreeWitness.lean"),
                          ("Nearby.nonneg", "time-gauge/polarized/Nearby.lean"),
                          ("scale_volume_gradient", "time-gauge/gravity/LatticeReducedScale.lean"),
                          ("Lattice.sandwich", "emergence-research/ModularTime/FiniteLimit.lean")):
        page.locator("#query").fill(query)
        expect(page.locator(f'#results a[href="../studies/{source}"]')).to_be_visible()
    page.locator("#area").select_option("Emergence and inference")
    page.reload()
    expect(page.locator("#query")).to_have_value("Lattice.sandwich")
    expect(page.locator("#type")).to_have_value("Lean")
    expect(page.locator("#area")).to_have_value("Emergence and inference")
    page.locator("#results summary").first.focus()
    page.keyboard.press("Enter")
    expect(page.locator("#results code").first).to_contain_text("Lattice.sandwich")
    layout("filter")
    page.locator("#query").fill("no_such_result_qcn")
    expect(page.locator("#count")).to_contain_text("No matches")
    page.locator("#clear").click()
    expect(page.locator("#results li")).to_have_count(25)
    page.locator('#inventory a[href*="Recorded"]').click()
    expect(page.locator("#count")).to_contain_text("285 matches")
    page.locator("#query").fill("clock_curves.py")
    page.locator("#results summary").first.click()
    expect(page.locator("#results code").first).to_contain_text("PASS both scaled cost curves")
    layout("output")
    page.locator("#clear").click()
    expect(page.locator("#query")).to_have_value("")
    page.locator("#type").select_option("Experiment")
    expect(page.locator("#count")).to_contain_text("148 matches")
    page.locator("#more").click()
    expect(page.locator("#results li")).to_have_count(50)
    page.locator("#results a").first.click()
    expect(page).to_have_url((ROOT / "explainer/index.html").as_uri()+"#case/clock-emergence/1")
    expect(page.locator("main")).to_contain_text("Four tests agree")
    assert not errors, errors[:5]
    print(f"PASS: offline {width}px, navigation, papers, filters, reload, keyboard and reader links. No console or request errors.")
    page.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--channel", default="chrome")
    parser.add_argument("--screenshots", type=Path)
    args = parser.parse_args()
    with sync_playwright() as p:
        browser = p.chromium.launch(channel=args.channel)
        try:
            for width in (1440, 390, 320):
                check(browser, width, args.screenshots)
        finally:
            browser.close()
