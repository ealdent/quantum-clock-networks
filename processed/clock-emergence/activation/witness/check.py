"""Exact tests for the one-edge ring model and the binary readout tradeoff."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product


@dataclass(frozen=True)
class Number:
    """(a + b sqrt(3)) + i (c + d sqrt(3))."""

    a: F = F()
    b: F = F()
    c: F = F()
    d: F = F()

    def __add__(self, other):
        return Number(self.a+other.a, self.b+other.b, self.c+other.c, self.d+other.d)

    def __neg__(self):
        return Number(-self.a, -self.b, -self.c, -self.d)

    def __mul__(self, other):
        a,b,c,d = self.a, self.b, self.c, self.d
        e,f,g,h = other.a, other.b, other.c, other.d
        return Number(a*e+3*b*f-c*g-3*d*h, a*f+b*e-c*h-d*g,
                      a*g+3*b*h+c*e+3*d*f, a*h+b*g+c*f+d*e)

    def conj(self):
        return Number(self.a, self.b, -self.c, -self.d)

    def __pow__(self, k):
        if k < 0:
            return self.conj()**(-k)  # only for unit phases
        return ONE if k == 0 else self*self**(k-1)


ZERO, ONE = Number(), Number(F(1))
phase = Number(b=F(1, 2), c=F(1, 2))  # exp(i pi/6)
vertices = range(3)


def triangle(sign, branch):
    """Ground sign in {-1,0,1}, chosen current in {-1,0,1} times 1/3."""
    diagonal = phase**branch + phase**(-branch)
    out = [[ZERO for _ in vertices] for _ in vertices]
    for v in vertices:
        w = (v+1) % 3
        out[v][v] = diagonal
        out[v][w] = -phase**(branch+(v-w)*sign)
        out[w][v] = out[v][w].conj()
    return out


def check_laws():
    count = 0
    assert phase**3 == Number(c=F(1)) and phase**12 == ONE
    for sign in (-1, 0, 1):
        spectra = {}
        for branch in {sign, -sign, 0}:
            h = triangle(sign, branch)
            if branch == sign:
                assert h[0][1] == h[1][2] == -ONE
                assert h[2][0] == -phase**(3*sign)
            waves = [[phase**((sign+4*k)*v) for v in vertices] for k in vertices]
            energies = []
            for k, psi in enumerate(waves):
                for j, other in enumerate(waves):
                    assert sum((psi[v].conj()*other[v] for v in vertices), ZERO) == Number(3*(j == k))
                response = [sum((h[v][w]*psi[w] for w in vertices), ZERO) for v in vertices]
                lam = response[0]
                assert response == [lam*t for t in psi]
                if not k:
                    assert lam == ZERO
                    for v in vertices:
                        w = (v+1) % 3
                        amplitude = -psi[v].conj()*h[v][w]*psi[w]
                        assert amplitude.d == 0 and 2*amplitude.c/3 == F(branch, 3)
                else:
                    assert lam.c == lam.d == 0 and lam.a >= 0 and lam.b >= 0
                    assert lam.a + lam.b > 0
                energies.append(lam)
                count += 1
            spectra[branch] = energies
        assert spectra[sign][1:] == list(reversed(spectra[-sign][1:]))
    overlap = sum((phase**(2*j) for j in vertices), ZERO) * Number(F(1, 3))
    assert overlap*overlap.conj() == Number(F(4, 9))
    return count


def check_activation():
    """Two microscopic crossings of one clock edge. cos θ=12/13, sin θ=5/13."""
    step = Number(a=F(12,13), c=F(5,13))
    assert step * step.conj() == ONE
    for sign in (-1, 1):
        h = [[ZERO for _ in range(6)] for _ in range(6)]
        for v in range(6):
            w = (v+1) % 6
            h[v][v] = Number(F(24,13))
            h[v][w] = -ONE if v != 5 else -step**(6*sign)
            h[w][v] = h[v][w].conj()
        for k in range(6):
            psi = [step**(sign*v)*phase**(2*k*v) for v in range(6)]
            response = [sum((h[v][w]*psi[w] for w in range(6)), ZERO) for v in range(6)]
            lam = response[0]
            assert response == [lam*t for t in psi]
            if k:
                assert lam.c == lam.d == 0 and lam.a > 0 and lam.a**2 > 3*lam.b**2
                continue
            assert lam == ZERO
            delta = F()
            for v in range(6):
                w = (v+1) % 6
                q_change = w//3 - v//3
                amplitude = -psi[v].conj()*h[v][w]*psi[w]
                assert amplitude.d == 0 and amplitude.c/3 == F(5*sign,39)
                delta += q_change*amplitude.c/3
            assert delta == 0
            # The two clipped ground components pass with probability 1/2 each.
            for half in (range(3),range(3,6)):
                overlap = sum((psi[v].conj()*psi[v] for v in half), ZERO)
                assert overlap*overlap.conj()*Number(F(1,18)) == Number(F(1,2))
    for i in range(41):
        u = F(i,100)
        a, b = (1-u*u)/(1+u*u), 2*u/(1+u*u)
        advantage, ground = a*a-b*b, (a+b)**2/2
        assert advantage >= 0 and advantage**2 + (2*ground-1)**2 == 1


def check_rewrite():
    """Rational Gram feasibility including the low-information and singular cases."""
    points = []
    for j in range(33):
        u = F(j,32)
        points.append(((1-u*u)/(1+u*u), 2*u/(1+u*u)))
    for (x,a),(y,b) in product(points,repeat=2):
        r = max(F(0), x*y-a*b)
        assert (r == 0) == (x*x+y*y <= 1)
        assert (r-x*y)**2 <= (1-x*x)*(1-y*y)
        if r == 1:
            assert x == y == 1
            continue
        # Coefficients of the projection of t onto the span of Bw,Mw.
        c,d = (x-r*y)/(1-r*r), (y-r*x)/(1-r*r)
        assert c+r*d == x and d+r*c == y
        norm = c*c+2*r*c*d+d*d
        assert 0 <= norm <= 1
        assert r == 0 or norm == 1
        if x == 1:
            assert r == y
        if y == 1:
            assert r == x
    return len(points)**2


def terms(a,b,c,d,z):
    x, y = a*a+c*c, b*b+d*d
    j, k = a*b+c*d, a*d-b*c
    assert j*j+k*k == x*y
    A, B = (1+z)/2, (1-z)/2
    s2 = 1-z*z
    S, T = A*x+B*y, A*x-B*y
    f = (A*a+B*d)**2 + A*B*(b+c)**2
    q = z*(2*A*a*c+2*B*b*d)-s2*(a*b-c*d)
    assert (2*f-S)**2 + q*q + s2*(T-z*k)**2 == S*S
    return j, k, 2*f-S, q


def check_readout():
    n = m = 0
    for z in (F(1,5), F(2,3), F(3,4), F(4,5)):
        for a,b,c,d in product(range(-2,3), repeat=4):
            terms(a,b,c,d,z)
            n += 1
        for i in range(33):
            u = F(i,32)
            eta, t = 2*u/(1+u*u), (1-u*u)/(1+u*u)
            h, k, e, q = terms(1,eta,0,t,z)
            assert terms(1,-eta,0,t,z) == (-h,k,e,-q)
            assert h == eta and k == t and h*h+k*k == 1
            assert e*e+q*q == 1-z*z*(1-z*z)*(1-t)**2
            m += 1
    return n,m


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions required.")
    check_activation()
    grid = check_rewrite()
    waves = check_laws()
    identities, pairs = check_readout()
    print(f"PASS: {waves} exact triangle eigenmodes, same-code currents and spectra, 12 activation eigenmodes, 41 pointer pairs, {grid} bit-error geometries, "
          f"{identities} real-matrix identities, {pairs} balanced readout pairs.")
