"""An explicit 16-row phase pattern for the two stationary lamp inputs.

Use the same outward-rounded integer intervals as the time-label
experiment. No time coordinates are claimed in this calculation.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from check_clock_resolution import Bounds, ONE, TWO, ZERO, words
from check_clock_window import S


@dataclass(frozen=True)
class Rect:
    """Complex rectangle on the integer grid."""
    x: Bounds
    y: Bounds = ZERO

    def __add__(self, b):
        return Rect(self.x+b.x, self.y+b.y)

    def __neg__(self):
        return Rect(-self.x, -self.y)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        return Rect(self.x*b.x-self.y*b.y, self.x*b.y+self.y*b.x)

    def __truediv__(self, b):
        r = self*b.bar()
        d = b.squared()
        assert d.lo > 0
        return Rect(r.x/d, r.y/d)

    def bar(self):
        return Rect(self.x, -self.y)

    def squared(self):
        return self.x*self.x + self.y*self.y

    def check(self, value):
        close(self.x, value)
        close(self.y, 0)


def close(x, value):
    """Require inclusion and a narrow enclosure, not just overlap."""
    assert x.includes(value) and x.hi-x.lo < S//10**19


UNIT, IM = Rect(ONE), Rect(ZERO, ONE)


def overlap(u, v):
    return sum((x*y.bar() for x, y in zip(u, v, strict=True)), Rect(ZERO))


def core(u, v, mu):
    """For one sign, factor I + conj(uu* - vv*)/mu and solve the chord."""
    def entry(i, j):
        d = u[i]*u[j].bar()-v[i]*v[j].bar()
        return d.bar()/Rect(mu)

    x, y, a = entry(1, 0), entry(2, 0), entry(1, 2)
    l = Rect((ONE-x.squared()).root())
    k = (a-x*y.bar()).bar()/l
    close(k.squared()+y.squared(), 1)
    d = x/l-y/k
    direction = IM*d/Rect(d.squared().root())
    b = (y/k*direction.bar()).x
    close((x/l*direction.bar()).x-b, 0)
    h = (ONE+b*b).root()
    for r in [h, -h]:
        s = Rect(r-b)
        prob = (r+b)/(TWO*r)
        yield prob, (UNIT, x+s*direction*l, y+s*direction*k)


def fork(z, x, y):
    """Refine a phase into two with the same weighted sum."""
    c = Rect((x*x+y*y).root())
    for d in [IM, -IM]:
        yield z*(Rect(x)+d*Rect(y))/c, z*(Rect(y)-d*Rect(x))/c


def rows(u, v, mu):
    r, s, t = (w.x for w in u[2:])
    last = (s*s+t*t).root()
    tail = Rect((r*r+last*last).root())
    for sign in (1, -1):
        for prob, (a, b, c) in core([*u[:2], tail], [*v[:2], tail], mu if sign > 0 else -mu):
            for d, e in fork(c, r, last):
                for f, g in fork(e, s, t):
                    yield prob/(TWO*TWO*TWO), (a, b, d, f, g), sign


def example():
    _, bright, dark = words()
    u = [Rect(*pair) for pair in bright]
    v = [Rect(*pair) for pair in dark]
    w = overlap(u, u).x
    close(w-overlap(v, v).x, 0)
    mu = (w*w-overlap(u, v).squared()).root()
    pattern = list(rows(u, v, mu))
    return u, v, mu, pattern


def main():
    u, v, mu, pattern = example()
    assert len(pattern) == 16
    close(sum((p for p, _, _ in pattern), ZERO), 1)
    for i, j in product(range(5), repeat=2):
        total = sum((Rect(p)*z[i]*z[j].bar() for p, z, _ in pattern), Rect(ZERO))
        total.check(int(i == j))

    def intensity(word, z):
        return overlap(word, [x.bar() for x in z]).squared()

    advantage = ZERO
    for p, z, sign in pattern:
        assert p.lo > 0
        for a in z:
            close(a.squared(), 1)
        contrast = intensity(u, z)-intensity(v, z)
        assert (contrast.lo > 0 if sign > 0 else contrast.hi < 0)
        advantage += p*abs(contrast)/TWO
    close(advantage-mu, 0)
    score = ONE/TWO+advantage
    assert score.lo > S*Fraction(900222613186, 10**12)
    assert score.hi < S*Fraction(900222613187, 10**12)
    print("16 ideal rows, 80 unit phases, 25 second moments and 16 strict decision signs")
    print("Overlap bound and score differ by less than 10^-19 in the interval calculation")
    print("Fair success strictly between 0.900222613186 and 0.900222613187")
    print("No real time coordinates imposed")


if __name__ == "__main__":
    main()
