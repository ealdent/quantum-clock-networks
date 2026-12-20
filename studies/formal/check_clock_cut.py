"""Check every chronological cut of four 745-reading measurements.

The new supports have a common usable threshold with opposite
conventions for which side uses the lamp directly.
All scores include every trial. The two candidate supports in clock_cuts.tsv are
data, in units of 1e-8 before zero. Search is outside this certificate.
"""
import csv
from pathlib import Path

from check_clock_deficit import GRID, LONGER, SHORTER, inside, loss, rotations, rule
from check_clock_frame import Rect, example, overlap
from check_clock_resolution import Bounds, ONE, TWO, ZERO
from check_clock_window import S, isolated_roots

if not __debug__:
    raise RuntimeError("The certificate requires assertions")


CUT = 550_000_000 * GRID
MARGIN = 50_000_000 * GRID


def contrasts(times):
    """Difference of lamp-on probabilities at each negative time."""
    u, v, _, _ = example()
    roots = isolated_roots()
    x, y, e = rotations([roots[i] for i in (2, 8, 13, 18, 24)], times)

    def entry(t):
        return Bounds(t-e, t+e)

    for re, im in zip(x.T, y.T, strict=True):
        # overlap conjugates its second argument.
        z = [Rect(entry(r), -entry(i)) for r, i in zip(re, im, strict=True)]
        yield overlap(u, z).squared()-overlap(v, z).squared()


def evaluate(times):
    weights = rule(times)
    gap, optimum, _ = loss(times, weights)
    delta = list(contrasts(times))
    assert all(abs(d).lo > 0 for d in delta)
    values = [w*d for w, d in zip(weights, delta, strict=True)]
    assert sum(values, ZERO).includes(0)
    # Full labels use the better sign at each time.
    check = (ONE+sum(map(abs, values), ZERO))/TWO
    assert max(optimum.lo, check.lo) <= min(optimum.hi, check.hi)
    # Oldest first. Point k groups the first k readings together
    # and reverses the decision on the remaining readings.
    shifts = [ZERO]
    masses = [ZERO]
    for w, d in zip(reversed(weights), reversed(values), strict=True):
        shifts.append(shifts[-1]+d)
        masses.append(masses[-1]+w)
    k = max(range(len(shifts)), key=lambda j: abs(shifts[j]).lo)
    assert all(abs(v).hi < abs(shifts[k]).lo for j, v in enumerate(shifts) if j != k)
    return delta, gap, optimum, k, masses, shifts

def check_curve(rows, masses, shifts):
    """Check the rounded cumulative data to within five parts per billion."""
    for row, mass, bias in zip(rows, masses[1:], shifts[1:], strict=True):
        for key, box in (("mass_1e-9", mass), ("bias_1e-9", bias)):
            entry = int(row[key])
            assert (entry-5)*S < box.lo*10**9 <= box.hi*10**9 < (entry+5)*S


def main():
    table = {name: [] for name in ("short", "long", "direct", "reverse")}
    with Path(__file__).with_name("clock_cuts.tsv").open() as src:
        for record in csv.DictReader(src, delimiter="\t"):
            table[record["schedule"]].append(record)
    for name, rows in table.items():
        times = [-int(row["time_1e-8"]) for row in reversed(rows)]
        delta, gap, optimum, k, masses, shifts = evaluate(times)
        check_curve(rows, masses, shifts)
        score = ONE/TWO+abs(shifts[k])
        if name == "short":
            assert times == SHORTER and k == 290 and shifts[k].hi < 0
            inside(score, "0.535435843", "0.535435845")
            print("Short: best of all 746 cuts is after 290, 0.535435843 < success < 0.535435845")
        elif name == "long":
            assert times == LONGER and k == 188 and shifts[k].lo > 0
            inside(score, "0.526852299", "0.526852300")
            print("Long: best of all 746 cuts is after 188, 0.526852299 < success < 0.526852300")
        else:
            direct = name == "direct"
            assert sum(t > CUT for t in times) == k == (372 if direct else 373)
            assert all(abs(t-CUT) > MARGIN and t < 1_100_000_000*GRID for t in times)
            # Both classes have strictly uniform signs. Parity therefore
            # attains the unrestricted decoder score on this same rule.
            for t, d in zip(times, delta, strict=True):
                assert (d.lo > 0) == ((t > CUT) == direct)
            assert max(optimum.lo, score.lo) <= min(optimum.hi, score.hi)
            inside(optimum, "0.900222613183", "0.900222613184")
            inside(masses[k], "0.4999997", "0.5")
            if direct:
                inside(gap, "2.73181e-12", "2.73183e-12")
                print("Direct: 372 early, 373 late, 2.73181e-12 < deficit < 2.73183e-12")
            else:
                inside(gap, "2.99027e-12", "2.99029e-12")
                print("Reverse: 373 early, 372 late, 2.99027e-12 < deficit < 2.99029e-12")
    print("Cut -550000000 with margin above 50000000. Both parity scores in (0.900222613183, 0.900222613184)")
    print("PASS: 4 exact rules, 2984 cuts including empty groups, all cumulative data within 5e-9")


if __name__ == "__main__":
    main()
