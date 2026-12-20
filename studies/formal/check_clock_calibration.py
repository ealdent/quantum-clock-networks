"""How much does an unknown step cost on a two-level clock?

Check the integer obstructions, synthesize the finite lotteries with exact
arithmetic and evaluate two simple readers on actual stationary pair states.
The matrices for disjoint tests factor, so no 4**15 array is needed.
"""
from fractions import Fraction as F
from math import pi, prod, sin, sqrt
from pathlib import Path
import re

import numpy as np

from check_clock_axes import apparatus, close, laboratory, permute


QUARTET = (10, 80, 30, 60)
STEPS = tuple(F(2**j, 64) for j in range(7))  # cosine deficits


def population(percent):
    return F(percent, 100)


def overlap(p):
    return p*(1-p)


def thresholds(levels):
    """Order by overlap and cut only between different majority levels."""
    xs = sorted({population(p) for p in levels}, key=overlap)
    assert xs and all(0 < p < 1 and 1-p not in xs for p in xs)
    cuts = [(overlap(p)+overlap(q))/2 for p, q in zip(xs, xs[1:])
            if (p < F(1, 2)) != (q < F(1, 2))]
    return xs, 1 if xs[-1] < F(1, 2) else -1, cuts


def weights(source, name, m):
    text = Path(__file__).with_name(source+".lean").read_text()
    block = text.split("def "+name+" :", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0]
    table = [int(x) for x in re.findall(r"\d+", block)]
    assert len(table) == 4*m and min(table) > 0
    return [table[i:i+m] for i in range(0, len(table), m)]


def cancellations():
    radii = [100*overlap(population(p)) for p in QUARTET]
    assert radii == [9, 16, 21, 24]
    count = 0
    for m, cap, source, name in [(3, 10, "ClockLotListWeights", "three"),
                                 (5, 12, "ClockLotListWeights", "five"),
                                 (7, 14, "ClockSevenStepsWeights", "weight")]:
        rows = weights(source, name, m)
        for a in range((cap-3)//2+1):
            for e in range(a, 2*a+1):
                assert sum((-1)**i*w*radii[i]**a*2**(j*e)
                           for i, row in enumerate(rows) for j, w in enumerate(row)) == 0
                count += 1
    assert count == 46


def times_root(poly, root):
    return [x-root*y for x, y in zip([0]+poly, poly+[0])]


def interpolate(nodes, power):
    """Coefficients in ascending order by direct Lagrange interpolation."""
    result = [F(0)]*len(nodes)
    for x in nodes:
        term = [x**power]
        for y in nodes:
            if y != x:
                term = times_root([a/(x-y) for a in term], y)
        result = [a+b for a, b in zip(result, term)]
    return result


def lottery(m):
    """Synthesize physical tickets for a prefix of the geometric list.

    A key (a,j) requests a fresh comparisons, j of them at double lag.
    Choose with probability proportional to the absolute coefficient,
    flip the triple report for negative coefficients, and use a fair
    coin unless every requested antisymmetric outcome occurs.
    """
    from math import comb
    nodes = STEPS[:m]
    d = (m-1)//2
    xs, sign, cuts = thresholds(QUARTET)
    poly = [F(sign)]
    for cut in cuts:
        poly = times_root(poly, cut)
    coefficients = {}
    for a, c in enumerate(poly, d):
        q = ([F(0)]*(2*d-a)+[F(1)] if a <= 2*d else interpolate(nodes, 2*d-a))
        assert len(q) <= a+1
        # r^a u^(a+b) = near^(a-b) (2 near - far/2)^b
        for b, coef in enumerate(q):
            for j in range(b+1):
                key = (a, j)
                value = c*coef*comb(b, j)*2**(b-j)*F(-1, 2)**j
                coefficients[key] = coefficients.get(key, F(0))+value
    cap = max(3+2*a for (a, _), c in coefficients.items() if c)
    assert cap == 9+2*d
    norm = sum(map(abs, coefficients.values()))
    assert sum(abs(x)/norm for x in coefficients.values()) == 1
    for p in xs:
        r = overlap(p)
        for u in nodes:
            near, far = r*u, 2*r*u*(2-u)
            measured = sum(w*near**(a-j)*far**j for (a, j), w in coefficients.items())/norm
            target = sign*r**d*u**(2*d)*prod(r-x for x in cuts)/norm
            assert measured == target and 0 < (1-2*p)*measured <= 1
    return cap, norm


def antisymmetric(a, b, energy):
    swap = permute(len(a), (1, 0))
    q = (np.eye(len(swap))-swap)/2
    e = (energy[:, None]+energy).ravel()
    close(q @ q, q)
    close(q, q.conj().T)
    close(q*e, e[:, None]*q)
    v = np.trace(q @ np.kron(a, b))
    close(v.imag, 0)
    return v.real


def scores(levels, angle, rng):
    xs, sign, cuts = thresholds(levels)
    cuts = list(map(float, cuts))
    t = angle*pi/180
    u = 2*sin(t/2)**2
    result = []
    for p in map(float, xs):
        r = overlap(p)
        read, _, energy = apparatus(np.array([1, 0]), 1-2*p, rng)
        start = rng.uniform(-20, 20)
        states = [[read(start+s*i*t) for i in range(3)] for s in (1, -1)]
        rows = laboratory(states, energy)
        close(rows.sum(axis=1), 1)
        triple = sign*2*sin(t)*u*r*(1-2*p)/sqrt(3)
        known = triple*prod(u*(r-z) for z in cuts)
        hidden = triple*prod(r*u*u*(r-z)/(1+2.5*z) for z in cuts)
        for s, row, (x, y, z) in zip((1, -1), rows, states):
            a = antisymmetric(x, y, energy)
            b = antisymmetric(x, z, energy)
            c = antisymmetric(z, y, energy)
            close([a, b, c], [r*u, 2*r*u*(2-u), r*u])
            # Signed success above chance from the actual cycle projections.
            cue = s*sign*(row[2]-row[1])/2
            def factor(cut):
                # Mix three tests on labels 0,1,2,1 with signed outputs.
                weights = np.array([1, 2*cut, cut/2])/(1+2.5*cut)
                close(weights.sum(), 1)
                return weights @ np.array([a*c, -a, b])
            local = cue*prod(a-u*x0 for x0 in cuts)
            blind = cue*prod(factor(x0) for x0 in cuts)
            # Compare the excess itself, even below machine precision at 1/2.
            # At one degree, subtracting the swap rates loses several digits.
            np.testing.assert_allclose([local, blind], [known, hidden],
                                       rtol=2e-6 if angle == 1 else 2e-8, atol=0)
        assert 0 < known <= .5 and 0 < hidden <= .5
        result.append((known, hidden))
    return len(cuts), np.min(result, axis=0)


def main():
    cancellations()
    print("Population percentages | step (deg) | changes | worst excess over 1/2 (known hidden)")
    rng = np.random.default_rng(658)
    for levels, angle in [(QUARTET, 90), (QUARTET, 10), ((10, 20, 30, 40), 120),
                          ((10, 20, 70, 60), 57), ((90, 20, 30, 60), 38),
                          ((80, 80, 80, 80), 174), ((60, 30, 80, 10), 1)]:
        cuts, (a, b) = scores(levels, angle, rng)
        print(*levels, "|", angle, "|", cuts, "|", f"{a:.10e} {b:.10e}")
    for _ in range(32):
        values = rng.choice(np.arange(1, 50), size=4, replace=False)
        levels = np.where(rng.integers(2, size=4), values, 100-values)
        scores(tuple(map(int, levels)), int(rng.integers(4, 177)), rng)
    print("Prefix length | physical cap | normalization")
    for m in range(1, 8):
        cap, norm = lottery(m)
        print(m, "|", cap, "|", f"{float(norm):.10e}")
    print("All 46 moment cancellations and 112 population-step settings checked exactly.")
    print("Tested both directions in 39 matrix examples, including 32 random lists.")


if __name__ == "__main__":
    main()
