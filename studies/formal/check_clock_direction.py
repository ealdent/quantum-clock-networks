"""A certified direction decoder for the stationary pair at 14 settings.

Use the three relevant rows of the inverse Vandermonde matrix. All
enclosures are outward-rounded integer intervals. Verify operator
bounds for *real* data errors on the vertices of the input cube.
The exact rows are also compared with their tabulated decimal versions.
"""
import csv
from fractions import Fraction
from itertools import product
from pathlib import Path

from check_clock_frame import Rect, UNIT, example
from check_clock_resolution import Bounds, ZERO
from check_clock_window import S, isolated_roots, sampled

if not __debug__:
    raise RuntimeError("The certificate requires assertions")


EDGES = [(i, j) for i, j in product(range(5), repeat=2) if i != j and min(i, j) < 2]
TRIANGLE = [(0, 1), (1, 3), (3, 0)]
SCALE = 10**12


def nodes():
    # Root isolation gives the gaps with error at most 2/S,
    # including negative differences.
    roots = isolated_roots()
    levels = [roots[i] for i in (2, 8, 13, 18, 24)]
    freq = [levels[j]-levels[i] for i, j in EDGES]
    assert len(freq) == 14 and max(map(abs, freq)) < 5*S
    # Use eight shorter steps to keep Taylor arguments below 7.
    phases = sampled(freq, Fraction(108, 125), 9, [8], both=True)
    def entry(i):
        x = phases[i, 0]
        return Bounds(x-90, x+90)
    return [Rect(entry(i), entry(i+14)) for i in range(14)]


def row(z, j):
    """Coefficients of the degree-13 Lagrange polynomial for node j."""
    zero = Rect(ZERO)
    poly = [UNIT]
    denominator = UNIT
    for i, w in enumerate(z):
        if i == j:
            continue
        denominator = denominator*(z[j]-w)
        poly = [p-w*q for p, q in zip([zero, *poly], [*poly, zero], strict=True)]
    result = [c/denominator for c in poly]
    for i, w in enumerate(z):
        value = zero
        for x in reversed(result):
            value = value*w+x
        assert value.x.includes(int(i == j)) and value.y.includes(0)
    return result


def cube(weights):
    """Visit all corners up to global sign, by successive sums/differences."""
    assert len(weights) == 14
    values = [weights[0]]
    for w in weights[1:]:
        values = [v+b for v in values for b in (w, -w)]
    assert len(values) == 8192
    return max(v.squared().hi for v in values)


def filters():
    u, v, _, _ = example()
    z = nodes()
    loop, rows = UNIT, []
    for (i, j), bound, ratio in zip(TRIANGLE, (16, 55, 70), (323, 1185, 1540), strict=True):
        c = u[i]*u[j].bar()-v[i]*v[j].bar()
        loop = loop*c
        magnitude = c.squared().root()
        weights = row(z, EDGES.index((i, j)))
        rows.append(weights)
        err = cube(weights)
        # err/S bounds the squared absolute noise amplification.
        # ratio/100 bounds the noise gain relative to the true line.
        assert magnitude.lo > S//20
        assert err*S*100**2 < (magnitude.lo*ratio)**2
        # Allow 56e-12 extra absolute line error for using the table.
        assert Fraction(45, 1000)*ratio/100 + Fraction(56*20, SCALE) < Fraction(bound, 100)
        print(f"Line {i}{j}: relative gain < {ratio/100:.2f}, relative error < {bound}%")
    assert loop.x.includes(0)
    assert 12946237074*S < loop.y.lo*10**13 <= loop.y.hi*10**13 < 12946237075*S
    return rows


def main():
    rows = filters()
    with Path(__file__).with_name("clock_direction.tsv").open() as src:
        data = list(csv.DictReader(src, delimiter="\t"))
    assert len(data) == 14
    for k, sample in enumerate(data):
        assert int(sample["k"]) == k
        for (i, j), w in zip(TRIANGLE, rows, strict=True):
            for part, x in (("re", w[k].x), ("im", w[k].y)):
                n = int(sample[f"{i}{j}_{part}"])
                assert (n-1)*S < x.lo*SCALE <= x.hi*SCALE < (n+1)*S
    # Each complex weight changes by < 2/SCALE. The supplied contrasts
    # have magnitude at most 1.045 < 2, hence < 56/SCALE per row.
    print("14 signed frequencies, 3 filters, 8192 corners per filter up to global sign")
    print("0.0012946237074 < forward imaginary part < 0.0012946237075")
    print("PASS: scaled step 6.912, contrast error <= 0.045, table components within 1e-12")


if __name__ == "__main__":
    main()
