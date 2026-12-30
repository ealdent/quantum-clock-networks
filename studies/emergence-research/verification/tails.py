"""Independently evaluate high-energy alternatives in TAILS and LEVELS.

The acquisition dates below are fixed before testing any alternative.
They have five deliberately close returns. Nothing in the test assumes
that they belong to the full-measure set in the inverse theorems.
"""
from itertools import combinations, product
from mpmath import mp
import numpy as np

mp.dps = 230
B = 101
frequencies = [mp.mpf(0), mp.sqrt(2), mp.sqrt(7)]
probabilities = [mp.mpf(j)/10 for j in (5, 3, 2)]


def dates():
    base = (3, 8, 16, 23, 29, 39, 52, 61, 72, 77, 91, 99)
    primes = (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    result = [mp.mpf(0), mp.mpf(1)]
    for j, (m, prime) in enumerate(zip(base, primes)):
        x = mp.mpf(m)/B
        for row, power in enumerate((2, 4, 8, 16)):
            x += mp.mpf((19*j+7*row+3) % 13 - 6) / B**power
        result.append(x + mp.sqrt(prime) / B**32)
    return result


def phase(x):
    return mp.expjpi(2*x)


def read(f, p, t):
    # Direct pure-state transition probabilities, with the actual large
    # phases. This does not substitute the small-error expansion.
    return [abs(mp.fsum(q*phase(a*(t[j]-t[i])) for a, q in zip(f, p)))**2
            for i, j in combinations(range(len(t)), 2)]


def variance(f, p):
    center = mp.fdot(f, p)
    return mp.fsum(q*(a-center)**2 for q, a in zip(p, f))


def alternative(f, p, t, k, h, keep):
    defects = [k*x - mp.nint(k*x) for x in t]
    s = [x - h*r for x, r in zip(t, defects)]
    assert s[:2] == t[:2]
    g, q = list(f), list(p)
    for i in keep:
        y = p[i]*h*f[i]/(1-k*h)
        q[i] -= y
        q.append(y)
        g.append(f[i]+k)
    assert min(q) > 0 and abs(mp.fsum(q)-1) < mp.mpf("1e-130")
    assert len(set(g)) == len(g)
    return g, q, s, max(map(abs, defects))


def trials():
    f, p, t = frequencies, probabilities, dates()
    real = read(f, p, t)
    old = variance(f, p)
    def fmt(x):
        return mp.nstr(x, 5, min_fixed=0, max_fixed=3)

    print("k, r_k, time, error, time/error, 4-level ratio, excess variance, fifth population")
    for exponent in (2, 3):
        print(f"h=0.05/k^{exponent}")
        ratios = []
        for a in (1, 2, 4, 8, 16):
            k = B**a
            h = mp.mpf("0.05")/k**exponent
            g, q, s, r = alternative(f, p, t, k, h, (1, 2))
            error = max(abs(i-j) for i, j in zip(real, read(g, q, s)))
            change = max(abs(i-j) for i, j in zip(s, t))
            assert abs(change/(h*r)-1) < mp.mpf("1e-50")
            assert 0 < error <= 16*mp.pi**2*max(f)*h*r*r
            dv = variance(g, q) - old
            assert 0 < 2*dv <= 4*h*max(f)*(max(f)+k)**2
            fifth = min(q)
            # A control keeps only one of the two required shifted levels.
            controls = []
            for j in (1, 2):
                g4, q4, s4, _ = alternative(f, p, t, k, h, (j,))
                err4 = max(abs(i-j) for i, j in zip(real, read(g4, q4, s4)))
                controls.append(change/err4)
            assert max(controls) < 5
            ratios.append(change/error)
            assert change <= 10*(error+mp.sqrt(error*fifth))
            print(", ".join([str(k)] + [fmt(x) for x in
                  (r, change, error, change/error, max(controls), dv, fifth)]))
        assert ratios[-1] > mp.mpf("1e28")
        assert ratios[-1] > ratios[-2]*mp.mpf("1e10")
        if exponent == 3:
            assert dv < mp.mpf("1e-30")


def geometry():
    t, f = np.array(dates(), float), np.array(frequencies, float)
    gaps = np.unique((f[:, None]-f).ravel())
    z = np.exp(2j*np.pi*np.outer(t, gaps))
    Q, R = np.linalg.qr(z)
    assert len(gaps) == 7 and np.linalg.matrix_rank(R) == 7
    orth = np.eye(len(t))-Q@Q.conj().T
    print(f"column condition number {np.linalg.cond(z):.7g}")
    for k, w in enumerate(gaps):
        tangent = orth @ np.diag(1j*z[:, k])
        # Real tangent, with the first port fixed.
        mat = np.vstack((tangent.real, tangent.imag))[:, 1:]
        rank = np.linalg.matrix_rank(mat, tol=1e-10)
        assert rank == (len(t)-1 if w else len(t)-len(gaps))
        assert np.linalg.norm(tangent@t) > 1e-4
    direction = np.cos(2*np.pi*f[1]*t)-1
    assert np.linalg.norm(orth@direction) < 1e-13
    assert np.linalg.norm(orth@(direction**2)) > 1e-3
    for w in (0, f[2]):
        def resid(x):
            return np.linalg.norm(orth@np.exp(1j*(2*np.pi*w*t+x*direction)))
        slope = np.log2(resid(2e-4)/resid(1e-4))
        assert abs(slope-(1 if w else 2)) < 1e-3
        print(f"residual power near {w:.4f} turns: {slope:.6f}")


def counting():
    # Check the root criterion and the singleton claim in small dimensions.
    for d in range(3, 9):
        eye = np.eye(d, dtype=int)
        roots = {(i, j): eye[i]-eye[j] for i, j in product(range(d), repeat=2) if i != j}
        allowed = set(tuple(v) for v in roots.values())
        for ((i, j), x), ((a, b), y) in combinations(roots.items(), 2):
            assert (tuple(x-y) in allowed) == (i == a or j == b)
        # Every group already has a representative. A second member in a
        # group consumes at least one extra slot.
        for extras in product((0, 1), repeat=d):
            if sum(extras) <= d-2:
                assert extras.count(0) >= 2
    print("root and group counts checked for 3 through 8 levels")


if __name__ == "__main__":
    trials()
    geometry()
    counting()
