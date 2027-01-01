"""Count the joint solutions of several equations without time, by their Taylor coefficients at one point.

Each equation reads   sum_ij a_ij d_i d_j Psi  =  V(q) Psi   (K is put into a and V).
Unknowns: the Taylor coefficients c_beta of Psi at the point q0, for |beta| <= n.
Equations: all slopes of order <= n-2 of each equation at q0. They are linear in the c_beta.

free(n, k) = dimension of the k-jets at q0 that can be continued to an n-jet obeying all these equations.
It is an upper bound for the dimension of the k-jets of joint solutions with n continuous slopes.
If free(n, 0) = 0, every such joint solution is zero at q0. The rank is largest at generic points, so the
solution is then zero on an open dense set, hence everywhere.

The point is one where the exponentials are 1, so all numbers are rational. Arithmetic is exact: rationals up to
order 8, and the same count modulo two primes. Standard library only.

    python3 jointstates.py          (about 10 s)

Result: two places with a size a_x and a field f_x each, and the energy exp(4 a_x) (f_1 - f_2)^2 that relativity
gives to the difference of the fields, have no joint state other than zero. Without the factor exp(4 a_x) there are
infinitely many. Three places in a chain have none even without the factor.
"""
import sys, itertools, time
from fractions import Fraction
from math import comb, factorial

P1 = (1 << 61) - 1
P2 = (1 << 31) - 1


def indices(D, n):
    out = []
    def rec(prefix, left, pos):
        if pos == D - 1:
            for k in range(left + 1):
                out.append(tuple(prefix + [k]))
            return
        for k in range(left + 1):
            rec(prefix + [k], left - k, pos + 1)
    rec([], n, 0)
    return out


class Poly:
    """Polynomial in D variables with rational coefficients, as {exponents: coefficient}."""
    def __init__(self, D, terms=None):
        self.D = D
        self.t = {k: Fraction(v) for k, v in (terms or {}).items() if v != 0}

    @staticmethod
    def var(D, i):
        e = [0] * D; e[i] = 1
        return Poly(D, {tuple(e): 1})

    @staticmethod
    def const(D, c):
        return Poly(D, {tuple([0] * D): c})

    def __add__(self, o):
        if not isinstance(o, Poly): o = Poly.const(self.D, o)
        t = dict(self.t)
        for k, v in o.t.items():
            t[k] = t.get(k, 0) + v
        return Poly(self.D, t)
    __radd__ = __add__

    def __neg__(self):
        return Poly(self.D, {k: -v for k, v in self.t.items()})

    def __sub__(self, o):
        if not isinstance(o, Poly): o = Poly.const(self.D, o)
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if not isinstance(o, Poly): o = Poly.const(self.D, o)
        t = {}
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                t[k] = t.get(k, 0) + v1 * v2
        return Poly(self.D, t)
    __rmul__ = __mul__

    def __pow__(self, n):
        r = Poly.const(self.D, 1)
        for _ in range(n): r = r * self
        return r

    def slope_at(self, delta, q0):
        """The slope d^delta of the polynomial at q0."""
        s = Fraction(0)
        for k, v in self.t.items():
            if any(a < b for a, b in zip(k, delta)): continue
            term = v
            for a, b, x in zip(k, delta, q0):
                term *= Fraction(factorial(a), factorial(a - b)) * (Fraction(x) ** (a - b))
            s += term
        return s


class Expo:
    """exp(sum_i r_i q_i) times a polynomial. Use only at points q0 where sum_i r_i q0_i = 0."""
    def __init__(self, rates, poly):
        self.r = rates; self.p = poly

    def slope_at(self, delta, q0):
        assert sum(Fraction(r) * Fraction(x) for r, x in zip(self.r, q0)) == 0
        s = Fraction(0)
        D = len(delta)
        for eps in itertools.product(*[range(d + 1) for d in delta]):
            c = Fraction(1)
            for d, e, r in zip(delta, eps, self.r):
                c *= comb(d, e) * Fraction(r) ** e
            if c == 0: continue
            rest = tuple(d - e for d, e in zip(delta, eps))
            s += c * self.p.slope_at(rest, q0)
        return s


class Sum:
    def __init__(self, parts): self.parts = parts
    def slope_at(self, delta, q0): return sum(p.slope_at(delta, q0) for p in self.parts)


def rows(D, n, eqs, q0):
    """eqs: list of (a, V) with a = {(i, j): coefficient} and V with slope_at. Yields sparse rows {beta: value}."""
    cache = {}
    for (a, V) in eqs:
        for gamma in indices(D, n - 2):
            row = {}
            for (i, j), coef in a.items():
                b = list(gamma); b[i] += 1; b[j] += 1
                b = tuple(b)
                row[b] = row.get(b, 0) + Fraction(coef)
            for delta in itertools.product(*[range(g + 1) for g in gamma]):
                key = (id(V), delta)
                if key not in cache: cache[key] = V.slope_at(delta, q0)
                dv = cache[key]
                if dv == 0: continue
                c = 1
                for g, d in zip(gamma, delta): c *= comb(g, d)
                b = tuple(g - d for g, d in zip(gamma, delta))
                row[b] = row.get(b, 0) - c * dv
            yield {k: v for k, v in row.items() if v != 0}


def free(D, n, eqs, q0, prime=P1, exact=False):
    """Returns the list free(n, k) for k = 0..n."""
    idx = indices(D, n)
    idx.sort(key=lambda b: (-sum(b), b))          # highest order first
    col = {b: i for i, b in enumerate(idx)}
    order = [sum(b) for b in idx]
    piv = {}
    for r in rows(D, n, eqs, q0):
        if exact:
            row = {col[b]: v for b, v in r.items()}
        else:
            row = {}
            for b, v in r.items():
                x = (v.numerator * pow(v.denominator, -1, prime)) % prime
                if x: row[col[b]] = x
        while row:
            c = min(row)
            if c not in piv:
                piv[c] = row
                break
            p = piv[c]
            if exact:
                f = row[c] / p[c]
                for k, v in p.items():
                    x = row.get(k, 0) - f * v
                    if x == 0: row.pop(k, None)
                    else: row[k] = x
            else:
                f = row[c] * pow(p[c], -1, prime) % prime
                for k, v in p.items():
                    x = (row.get(k, 0) - f * v) % prime
                    if x == 0: row.pop(k, None)
                    else: row[k] = x
    out = []
    for k in range(n + 1):
        cols = sum(1 for o in order if o <= k)
        pivs = sum(1 for c in piv if order[c] <= k)
        out.append(cols - pivs)
    return out


def count(name, D, eqs, q0, n, want):
    """free(n, k) by rationals and by two primes; want says what free(n, 0) has to be."""
    a = free(D, n, eqs, q0, exact=True); b = free(D, n, eqs, q0, P1); c = free(D, n, eqs, q0, P2)
    assert a == b == c, (name, a, b, c)
    print(f"{name:88s} n = {n}:  {a[:6]}")
    assert (a[0] > 0) == want, (name, a)
    return a


def main():
    t0 = time.time(); K = Fraction(3)
    print("the number of free Taylor coefficients up to order 0, 1, 2, ... of a state that obeys the equations of all places")
    D = 2; u, v = Poly.var(D, 0), Poly.var(D, 1); q0 = (Fraction(1, 2), Fraction(1, 3))
    k1 = {(0, 0): 1 / K**2}; k2 = {(1, 1): 1 / K**2}
    count("two places, one variable each: V1 = -v^2, V2 = -u^2; states exp(+-i K u v)", D, [(k1, -(v*v)), (k2, -(u*u))], q0, 8, True)
    count("two oscillators and a spring: V1 = u^2 + (u-v)^2, V2 = v^2 + (u-v)^2", D, [(k1, u*u + (u - v)**2), (k2, v*v + (u - v)**2)], q0, 8, False)

    D = 4; x = [Poly.var(D, i) for i in range(4)]                # a1, f1, a2, f2
    q0 = (Fraction(0), Fraction(1, 3), Fraction(0), Fraction(-1, 5)); d2 = (x[1] - x[3])**2
    for K in (Fraction(3), Fraction(7)):
        g1 = {(0, 0): -1 / K**2, (1, 1): 1 / K**2}; g2 = {(2, 2): -1 / K**2, (3, 3): 1 / K**2}
        e1, e2 = Poly.const(D, 2 / K), Poly.const(D, 4 / K)        # energies 1 and 2 of the content
        V1, V2 = Expo((4, 0, 0, 0), d2), Expo((0, 0, 4, 0), d2)
        count(f"K = {K}: size and field at two places, V_x = exp(4 a_x) (f1 - f2)^2", D, [(g1, V1), (g2, V2)], q0, 8, False)
        count(f"K = {K}: the same with energies 1 and 2 of the content", D, [(g1, Sum([V1, e1])), (g2, Sum([V2, e2]))], q0, 8, False)
        a = count(f"K = {K}: the same without the factor, V_x = (f1 - f2)^2", D, [(g1, d2 + 2 / K), (g2, d2 + 4 / K)], q0, 8, True)
        assert a[1:5] == [4, 8, 12, 16]                            # four new coefficients at each order: infinitely many states
        V = Expo((2, 0, 2, 0), d2)
        count(f"K = {K}: one common factor, V_x = exp(2 a1 + 2 a2) (f1 - f2)^2", D, [(g1, V), (g2, V)], q0, 8, True)
        count(f"K = {K}: the same with energies 1 and 2 of the content", D, [(g1, Sum([V, e1])), (g2, Sum([V, e2]))], q0, 8, False)

    D = 3; K = Fraction(3); f = [Poly.var(D, i) for i in range(3)]; q0 = (Fraction(1, 2), Fraction(-1, 3), Fraction(1, 5))
    k = [{(i, i): 1 / K**2} for i in range(3)]; p, r = (f[0] - f[1])**2, (f[1] - f[2])**2
    count("three places in a chain, one field each, V_x = the squares of the differences", D, [(k[0], p), (k[1], p + r), (k[2], r)], q0, 8, False)
    print(f"all checks passed  ({time.time() - t0:.0f} s)")


if __name__ == "__main__":
    main()
