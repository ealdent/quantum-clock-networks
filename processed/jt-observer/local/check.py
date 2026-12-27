"""Exact finite translation identities. No continuum discretization claim."""
from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(152458)


def probe(states, perm, v):
    return sum(v[t] * v[perm(t)] for t in states)


def parity_model():
    # basis (field cell, first memory bit, second memory bit).
    # Arbitrarily correlated pure amplitudes suffice for algebra checks.
    checks = 0
    for n in range(1, 7):
        size = 8 * n
        states = list(product(range(size), range(2), range(2)))

        def C(t):
            x, i, j = t
            return x, 1-i, 1-j

        def U(t):
            x, i, j = t
            return (x+i*n) % size, i, j

        def Ustar(t):
            x, i, j = t
            return (x-i*n) % size, i, j

        def D(t):
            return Ustar(C(U(t)))

        def step(t):
            x, i, j = t
            return (x+n) % size, i, j

        def stripe(t):
            return (t[0] // n) % 2

        for t in states:
            assert D(D(t)) == C(C(t)) == t
            assert Ustar(U(t)) == t
            assert stripe(t) != stripe(D(t))
            # A smooth binary instrument multiplies the D matrix element
            # by cos(pi*delta/(2*n)), where delta is an odd number of widths.
            assert (D(t)[0]-t[0]) % (2*n) == n
        for _ in range(48):
            v = {t: rng.randint(-5, 5) for t in states}
            norm = sum(r*r for r in v.values())
            c = probe(states, C, v)
            d = probe(states, D, v)
            m = probe(states, step, v)
            assert 2*m == probe(states, lambda t: C(D(t)), v) + probe(
                states, lambda t: D(C(t)), v)
            assert (d-c)**2 <= 2*norm*(norm-m)
            assert sum(v[t]*v[D(t)] for t in states if stripe(t) == stripe(D(t))) == 0
            # One-cell translation, projected onto the two stripe values,
            # has exactly the open-chain overlap within each width.
            def unit(t):
                x, i, j = t
                return (x+1) % size, i, j
            proj = sum(v[t]*v[unit(t)] for t in states if stripe(t) == stripe(unit(t)))
            chain = sum(v[(k*n+a, i, j)]*v[(k*n+a+1, i, j)]
                        for k, a, i, j in product(range(8), range(n-1), range(2), range(2)))
            assert proj == chain
            checks += 1
    print(checks, "joint parity, compressed-translation and pinching cases.")


def smooth_channel():
    # k is the positive shift in B under the two equiprobable kicks.
    count = 0
    for x, j in product(range(-32, 33), range(1, 9)):
        b, k = Q(x, 7), Q(j, 4)
        assert ((b+k)**2+(b-k)**2)/2 == b*b + k*k
        e = Q(j, 10)
        assert (1-e)*((1+e)*k*k) + e*(e*k*k) == k*k
        count += 1
    assert (1+Q(3, 4)-Q(1, 4)+1)/4 == Q(5, 8)
    print(count, "exact kick-variance and threshold mixture checks.")


def finite_shear():
    # In a p-eigenbasis take discrete steps p=2pi*j/N and Z as an
    # Nth root. Check phases by integer exponents, including two kicks
    # offset by +/-pi/2. This checks the bounded Weyl identity only.
    count = 0
    for n in (4, 8, 12, 16):
        for j, q, r in product(range(n), repeat=3):
            shear = (q+j) % n
            assert (shear-r) % n == ((q-r)+j) % n
            plus, minus = (j+n//4) % n, (j-n//4) % n
            assert ((q+plus-r)-(q+minus-r)) % n == n//2
            assert ((q+j) % n - (r+j) % n) % n == (q-r) % n
            count += 1
    print(count, "exact finite relative-phase shear checks.")


if __name__ == "__main__":
    parity_model()
    smooth_channel()
    finite_shear()
