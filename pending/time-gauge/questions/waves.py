"""Exact checks of the facts about waves that LIGHT.md takes from textbooks, with polynomials and fractions."""
from fractions import Fraction as F
from itertools import product
from random import Random

RNG = Random(7)
N = 3  # the variables t, x, y


class P:
    """A polynomial in t, x and y."""

    def __init__(self, c=None):
        self.c = {k: v for k, v in (c or {}).items() if v}

    def __add__(self, o):
        o = lift(o)
        return P({k: self.c.get(k, 0) + o.c.get(k, 0) for k in self.c.keys() | o.c.keys()})

    __radd__ = __add__

    def __neg__(self):
        return P({k: -v for k, v in self.c.items()})

    def __sub__(self, o):
        return self + -lift(o)

    def __mul__(self, o):
        r = {}
        for (k, v), (l, w) in product(self.c.items(), lift(o).c.items()):
            m = tuple(i + j for i, j in zip(k, l))
            r[m] = r.get(m, 0) + v * w
        return P(r)

    __rmul__ = __mul__

    def d(self, i):
        return P({k[:i] + (k[i] - 1,) + k[i + 1:]: v * k[i] for k, v in self.c.items() if k[i]})

    def on(self, T):
        """The value on the moment t = T(x, y)."""
        r = P()
        for (i, j, l), v in self.c.items():
            q = P({(0, j, l): v})
            for _ in range(i):
                q = q * T
            r = r + q
        return r


def lift(o):
    return o if isinstance(o, P) else P({(0, 0, 0): F(o)})


def some(deg, time=False):
    return P({(i, j, l): F(RNG.randint(-4, 4), RNG.randint(1, 3)) for i in range(deg + 1 if time else 1) for j in range(deg + 1) for l in range(deg + 1) if i + j + l <= deg})


def wave(m2, order):
    """A solution of the wave equation with the squared mass m2, exact up to the given order in t."""
    a = [some(4), some(4)]
    for n in range(order):
        a.append((a[n].d(1).d(1) + a[n].d(2).d(2) - m2 * a[n]) * F(1, (n + 1) * (n + 2)))
    t, r, q = P({(1, 0, 0): F(1)}), P(), lift(1)
    for c in a:
        r, q = r + c * q, q * t
    return r


def main():
    # Massless waves with polynomial starts are exact, as the series ends. The identity is checked for them,
    # and for a field with mass at first order in the equation, by putting the second rate in from the equation.
    for m2 in (F(0), F(3, 2)):
        for _ in range(4):
            f, g = wave(m2, 6 if m2 == 0 else 0), wave(m2, 6 if m2 == 0 else 0)
            T, n = some(2) * F(1, 9), some(2)
            sl = (T.d(1), T.d(2))
            on = lambda h: h.on(T)
            mom = lambda h: on(h.d(0)) + sum((sl[i] * on(h.d(i + 1)) for i in range(2)), P())
            tt = lambda h: h.d(1).d(1) + h.d(2).d(2) - m2 * h
            # The rate of f * momentum(g) - momentum(f) * g, if the data of f stay and the moment goes on by n.
            rate_mom = n * on(tt(g)) + sum((n.d(i + 1) * on(g.d(i + 1)) + n * sl[i] * on(g.d(0).d(i + 1)) for i in range(2)), P())
            left = on(f) * rate_mom - mom(f) * n * on(g.d(0))
            energy = sum((on(f).d(i + 1) * on(g.d(i + 1)) for i in range(2)), P()) + mom(f) * on(g.d(0)) + m2 * on(f) * on(g)
            edge = sum(((on(f) * n * on(g.d(i + 1))).d(i + 1) for i in range(2)), P())
            assert not (left + n * energy - edge).c
            # The energy is a sum of squares, with the weight 1 - slope ** 2 on the rate.
            steep = lift(1) - sl[0] * sl[0] - sl[1] * sl[1]
            squares = sum((on(f).d(i + 1) * on(g).d(i + 1) for i in range(2)), P()) + steep * on(f.d(0)) * on(g.d(0)) + m2 * on(f) * on(g)
            assert not (energy - squares).c
    print("The rate of the disturbance is the energy that a wave carries through the moment, and this is a sum of squares: exact, 8 cases.")
    # A field without mass on a sphere that stays as it is swings with the whole numbers 1, 2, 3, ..., so it returns after a turn.
    print("On the sphere the rates of the waves are k + 1 with k (k + 2) + 1 = (k + 1) ** 2:", all(k * (k + 2) + 1 == (k + 1) ** 2 for k in range(1000)))


if __name__ == "__main__":
    main()
