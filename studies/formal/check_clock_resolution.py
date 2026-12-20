"""What does one gain by keeping the earlier time labels separate?

Use integer intervals with outward rounding. Rebuild the exact-weight
enclosures for both measurement schedules, enclose the hidden-bit
amplitudes and bound the optimal error for each grouping.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt

from check_clock_phase_code import LONG, SHORT, certificate
from check_clock_window import F, S, isolated_roots, sampled

if not __debug__:
    raise RuntimeError("The certificate requires assertions")


@dataclass(frozen=True)
class Bounds:
    """Closed interval [lo/S, hi/S]. All intermediate integers are unbounded."""
    lo: int
    hi: int

    def __post_init__(self):
        assert type(self.lo) is type(self.hi) is int and self.lo <= self.hi

    def __add__(self, b):
        return Bounds(self.lo+b.lo, self.hi+b.hi)

    def __neg__(self):
        return Bounds(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        ends = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return Bounds(min(ends)//S, -(-max(ends)//S))

    def __truediv__(self, b):
        assert b.lo > 0 or b.hi < 0
        return self * Bounds(S*S//b.hi, -(-S*S//b.lo))

    def __abs__(self):
        return Bounds(max(self.lo, -self.hi, 0), max(abs(self.lo), abs(self.hi)))

    def root(self):
        assert self.lo >= 0
        return Bounds(isqrt(self.lo*S), isqrt(self.hi*S)+1)

    def includes(self, v):
        return self.lo <= S*v <= self.hi


def rational(x):
    return Bounds(int(x*S//1), -int(-x*S//1))


def ball(x, err):
    return Bounds(rational(x-err).lo, rational(x+err).hi)


ZERO, ONE, TWO = map(rational, [0, 1, 2])


def polynomial(coefficients, x):
    value = ZERO
    for c in coefficients:
        value = value*x + rational(c)
    return value


def words():
    roots = isolated_roots()
    energies = [roots[k] for k in (2, 8, 13, 18, 24)]
    P = F[7]
    derivative = [c*(5-k) for k, c in enumerate(P[:-1])]
    minor = [1, -11, 41, -59, 24]
    weights = []
    for e in energies:
        t = Bounds(e, e+1)
        assert polynomial(P, t).includes(0)
        w = polynomial(minor, t)/polynomial(derivative, t)
        assert w.lo > 0
        weights.append(w)
    assert sum(weights, ZERO).includes(1)
    x, y, *rest = weights
    z = ONE-x-y
    # The two dark amplitudes are the two sides of the triangle in section 237.
    a = (y*y-x*x-z*z)/(TWO*z)
    b = (x*x-a*a).root()
    bright = [(w, ZERO) for w in weights]
    dark = [(a, b), (-z-a, -b)] + [(w, ZERO) for w in rest]
    return energies, bright, dark


def lamp(word, phases):
    re = sum((x*c-y*s for (x, y), (c, s) in zip(word, phases, strict=True)), ZERO)
    im = sum((x*s+y*c for (x, y), (c, s) in zip(word, phases, strict=True)), ZERO)
    return re*re + im*im


def reading(indices, h, name):
    p, weights, error = certificate(indices, h)
    target = rational(p)
    energies, bright, dark = words()
    count = 1+indices[-1]
    # The arguments are positive because flow has a minus sign and
    # the earlier clock labels are negative.
    V = sampled(energies, Fraction(1, 10**6), count, indices, both=True)
    contrasts = []
    for w, column in zip(weights, V.T, strict=True):
        values = [Bounds(x-18*count, x+18*count) for x in column]
        phases = list(zip(values[:5], values[5:], strict=True))
        diff = lamp(bright, phases) - lamp(dark, phases)
        contrasts.append(ball(w, error)*diff)
    assert (sum(contrasts, ZERO)+target).includes(0)
    results = []
    # Each additional bit splits every earlier bin. The zero label stays separate.
    for bits in range(11):
        groups = {}
        for j, contrast in enumerate(contrasts):
            k = j*(2**bits)//len(indices)
            groups[k] = groups.get(k, ZERO) + contrast
        assert len(groups) == min(len(indices), 2**bits)
        accuracy = (ONE + target + sum(map(abs, groups.values()), ZERO))/TWO
        if not bits:
            assert accuracy.includes(Fraction(1, 2)+p)
        # Truncate the upper bound and verify the entire enclosure around it.
        center = accuracy.hi*10**7//S
        assert (center-1)*S < accuracy.lo*10**7 <= accuracy.hi*10**7 < (center+1)*S
        print(f"{name}  {bits:2d}  {len(groups):3d}  0.{center:07d}")
        results.append(accuracy)
    return results


def main():
    print("Schedule   bits   earlier groups   correct (absolute error below 10^-7)")
    short = reading(SHORT, 10, "Short")
    long = reading(LONG, 10**6, "Long ")
    assert short[0].hi < long[0].lo
    assert short[-1].lo > long[-1].hi
    assert (short[-1]-long[-1]).lo > S//200
    print("PASS: the ordering reverses, with a full-label advantage over half a percentage point")


if __name__ == "__main__":
    main()
