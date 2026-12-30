"""Raw Gowdy pulse reconstruction with Bessel functions and local interpolation.

No sampled observations are provided. The synthetic data are ensemble means.
Python 3 with mpmath. No differential equation is integrated by the inverse.
"""
from functools import lru_cache
import mpmath as m


class Jet:
    """Taylor coefficients at one mark in ascending order."""
    def __init__(self, a):
        self.a = tuple(a)
        self.val = self.a[0]

    def __add__(self, b):
        if isinstance(b, Jet):
            return Jet(x+y for x, y in zip(self.a, b.a))
        return Jet((self.val+b, *self.a[1:]))

    __radd__ = __add__

    def __neg__(self):
        return Jet(-x for x in self.a)

    def __sub__(self, b):
        return self+(-b)

    def __mul__(self, b):
        if not isinstance(b, Jet):
            return Jet(x*b for x in self.a)
        return Jet(m.fdot(self.a[:j+1], b.a[j::-1]) for j in range(min(len(self.a), len(b.a))))

    __rmul__ = __mul__

    def __truediv__(self, b):
        if not isinstance(b, Jet):
            return self*(m.mpf(1)/b)
        c = []
        for j in range(min(len(self.a), len(b.a))):
            c.append((self.a[j]-m.fdot(c, b.a[j:0:-1]))/b.val)
        return Jet(c)

    def d(self):
        return Jet(i*x for i, x in enumerate(self.a) if i)

    def rate(self):
        return self.d()/(2*self)

    def bend(self):
        return self.d().d()/(2*self)-self.rate()*self.rate()

    def curvature(self):
        r = self.rate()
        turn = r.d()/r
        return turn.d()/2-(turn*turn+r*r)/4


def one(f, g, k):
    a = (f.bend()-g.bend())/(f.rate()-g.rate())
    b = a*f.rate()-f.bend()
    r = (b.rate()-a).val
    date = m.sqrt(b.val)/(k*abs(r))
    return date, date*r


def two(f, g, k, l):
    y = f.curvature()
    s = (y-g.curvature())/(k*k-l*l)
    n = s.rate()
    expansion2 = 4*(y-k*k*s)-2*n.d()+n*n
    date2 = s/expansion2
    date = m.sqrt(date2.val)
    return date, date*date2.rate().val


def scan(f, diagonal, k):
    a = diagonal.rate()
    s = (f.curvature()-a.d()/2+a*a/4)/(k*k)
    r = (s.rate()-a).val
    date = m.sqrt(s.val)/abs(r)
    return date, date*r


@lru_cache(None)
def wave(k, x):
    return m.besselj(0, k*x), m.bessely(0, k*x)


def propagator(k, a, t):
    j, y = wave(k, t)
    f, g = wave(k, a)
    A = k*a*(m.besselj(1, k*a)*y-m.bessely(1, k*a)*j)*m.pi/2
    B = (f*y-g*j)*m.pi/2
    return A, B


def triplet(k, a, t, pulse, P, C, gain):
    # Pure Gaussian at the anchor in each of the two real modes.
    A, B = propagator(k, a, t)

    def power(L):
        x = A+L*B
        return gain*(x*x*P+2*x*B*C+B*B*(C*C+m.mpf('0.25'))/P)
    return power(pulse)+power(-pulse)-2*power(0)


def generate(u, h, sign):
    def time(z):
        return m.mpf('1.4')+sign*m.mpf('0.75')*z+z*z/5+z**3/30

    def gain(z):
        return m.exp(z/4+z*z/12)

    def anchor(k, z, i):
        a, P, C, L = [('0.48', '0.6', '0.1', '1.2'),
                      ('0.88', '0.9', '-0.2', '0.5')][i]
        return triplet(k, m.mpf(a), time(z), m.mpf(L), m.mpf(P), m.mpf(C), 1)

    d = h**5
    f, g = anchor(1, u, 0), anchor(1, u, 1)
    p, q = anchor(2, u, 0), anchor(2, u, 1)
    # Deliberately vary preparation with the mark. The same raw kick
    # strength is used for each moving anchor, independently of f,g.
    P = m.exp(2*u)/3
    z = u+d
    B = gain(u)*P
    T = triplet(1, time(u), time(z), m.mpf('0.77'), P, 1+u, gain(z))
    diag = gain(u)*f*T/(2*B*gain(z)*anchor(1, z, 0)*d*d)
    return f, g, gain(u)*f, gain(u)*g, gain(u)**2*p, gain(u)**2*q, diag


def trial(h, sign):
    nodes = [i*h for i in range(-4, 5)]
    data = m.matrix([list(generate(z, h, sign)) for z in nodes])
    fit = m.inverse(m.matrix([[z**i for i in range(9)] for z in nodes]))*data
    f, g, a, b, c, d, q = [Jet(fit[:, i]) for i in range(fit.cols)]
    truth = (m.mpf('1.4'), sign*m.mpf('0.75'))

    def error(prediction):
        return max(abs(x-y) for x, y in zip(prediction, truth))

    return [error(prediction) for prediction in
            [one(f, g, 1), one(a, b, 1), two(a/b, c/d, 1, 2), scan(a/b, q, 1)]]


def ambiguity():
    k = 1

    def chart(t):
        a, b = wave(k, t)
        return b/a

    def shift(t):
        return m.findroot(lambda z: chart(z)-chart(t)-m.mpf('0.12'), t)

    points = [m.mpf(i)/10 for i in range(6, 16)]
    other = [shift(t) for t in points]
    assert all(v > t for t, v in zip(points, other))
    assert all(a < b for a, b in zip(other, other[1:]))
    error = 0
    for i, (s, v) in enumerate(zip(points, other)):
        for t, w in zip(points[i+1:], other[i+1:]):
            normal = wave(k, s)[0]*wave(k, t)[0]/(wave(k, v)[0]*wave(k, w)[0])
            error = max(error, abs(propagator(k, s, t)[1]**2-
                                   (normal*propagator(k, v, w)[1])**2))
    print("Shifted final area", m.nstr(other[-1], 9), "from 1.5, 45 pairs, max gap", m.nstr(error, 4))
    assert error < m.mpf('1e-65')


if __name__ == "__main__":
    m.mp.dps = 80
    print("direction, spacing, max absolute errors in (area, velocity)")
    print("constant gain | ignoring drift | two frequencies | moving anchor")
    for sign in (1, -1):
        for exponent in (0, 1, 2, 3):
            h = m.mpf('0.025')/2**exponent
            errors = trial(h, sign)
            print(sign, m.nstr(h, 5), *(m.nstr(e, 6) for e in errors))
        assert max(errors[0], *errors[2:]) < m.mpf('1e-5')
        assert errors[1] > m.mpf('0.01')
    ambiguity()
