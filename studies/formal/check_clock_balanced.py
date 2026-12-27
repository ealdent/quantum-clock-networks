"""One clock, two opposite cuts with exactly equal scores.

The table fixes the times. Reconstruct a positive solution to the 745
moment equations and a 746th equation balancing the signed contrasts
in the end blocks. Rounded masses and biases are display data only.
"""
import csv
from pathlib import Path

import numpy as np

from check_clock_cut import check_curve, contrasts
from check_clock_deficit import GRID, inside, loss, rotations
from check_clock_phase_code import enclose
from check_clock_resolution import ONE, TWO, ZERO, ball
from check_clock_window import S, isolate

if not __debug__:
    raise RuntimeError("The certificate requires assertions")


EARLY, LATE, MARGIN = (x*GRID for x in (830_000_000, 225_000_000, 20_000_000))


def evaluate(times):
    # Times are distances before zero, increasing from the youngest.
    assert len(times) == 746 and times == sorted(set(times))
    assert all(type(t) is int and 1000*GRID < t < 1_100_000_000*GRID and
               min(abs(t-EARLY), abs(t-LATE)) > MARGIN for t in times)
    k, j = sum(t > EARLY for t in times), sum(t > LATE for t in times)
    assert (k, j-k, len(times)-j) == (182, 374, 190)

    delta = list(contrasts(times))
    balance = []
    for t, v in zip(times, delta, strict=True):
        if LATE < t < EARLY:
            assert v.hi < 0
            balance.append(ZERO)
        else:
            assert v.lo > 0
            balance.append(v if t > EARLY else -v)
    x, y, err = rotations(isolate(), times)
    # Use the lower endpoint as the center of the proposed extra row.
    # Its interval width bounds the entry error in units of 1/S.
    M = np.vstack([np.full(746, S, dtype=object), x, y,
                   np.array([v.lo for v in balance], dtype=object)])
    target = np.array([1]+[0]*745, dtype=object)
    p, radius = enclose(M, max(err, max(v.hi-v.lo for v in balance)), target, 1)
    weights = [ball(w, radius) for w in p]
    assert sum(weights, ZERO).includes(1) and min(w.lo for w in weights) > S//20_000
    gap, full, _ = loss(times, weights)
    # The exact equation and the sign pattern imply equal scores
    # (LampPath.balanced). Cross-check the two cumulative sums.
    masses, shifts = [ZERO], [ZERO]
    for w, d in zip(reversed(weights), reversed(delta), strict=True):
        masses.append(masses[-1]+w)
        shifts.append(shifts[-1]+w*d)
    assert shifts[-1].includes(0)
    score = (ONE/TWO+full)/TWO
    checks = [score, ONE/TWO+shifts[k], ONE/TWO-shifts[j]]
    assert max(v.lo for v in checks) <= min(v.hi for v in checks)
    return gap, full, score, masses, shifts


def main():
    with Path(__file__).with_name("clock_balanced.tsv").open() as src:
        rows = list(csv.DictReader(src, delimiter="\t"))
    times = [-int(r["time_1e-8"]) for r in reversed(rows)]
    gap, full, score, masses, shifts = evaluate(times)
    check_curve(rows, masses, shifts)
    inside(gap/TWO, "1.57766e-12", "1.57767e-12")
    inside(full, "0.90022261318310492564", "0.90022261318310492565")
    inside(score, "0.70011130659155246282", "0.70011130659155246283")
    print("746 positive weights above 0.00005, 745 moments and one exact balance equation")
    print("182 positive, 374 negative, 190 positive. Both cut margins exceed 20000000")
    print("Direct at -830000000 and reverse at -225000000 have equal accuracy")
    print("0.70011130659155246282 < each < 0.70011130659155246283")
    print("0.90022261318310492564 < full < 0.90022261318310492565")
    print("PASS: 1.57766e-12 < each shortfall < 1.57767e-12, cumulative data within 5e-9")


if __name__ == "__main__":
    main()
