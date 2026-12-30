"""Independent examples for UNDATED and WINDINGS. No numerical optimality claims."""
from fractions import Fraction
from math import pi, sqrt
import mpmath as mp
import numpy as np

K = 3*sqrt(3)/8
I = np.eye(3)


def eight(G):
    return (G[0, 3]+G[2, 3]-G[1, 3]+G[0, 4]+G[1, 4]+G[2, 5]+G[1, 5]-K*G[0, 2])


def nine(G):
    return sum(4-2*G[i, j]-2*sqrt(2)*(G[i, h]-G[j, h])
               for i, j, h in [(0, 1, 3), (0, 2, 4), (1, 2, 5)])


def static(X, p):
    # Evaluate the two orders using projectors, without a correlation formula.
    n, d = X.shape
    g = np.eye(d+1)[0]
    V = np.column_stack((np.full(n, sqrt(p)), sqrt(1-p)*X))
    assert np.allclose(np.linalg.norm(V, axis=1), 1)
    yes = V[:, :, None]*V[:, None, :].conj()
    no = np.eye(d+1)-yes
    G = np.empty((n, n))
    for i in range(n):
        for j in range(n):
            D = (np.linalg.norm(no[j] @ yes[i] @ g)**2 +
                 np.linalg.norm(yes[j] @ no[i] @ g)**2)
            G[i, j] = 1-D/(2*p*(1-p))
    assert np.max(abs(G-(X @ X.conj().T).real)) < 3e-13
    return G


def scores():
    x = np.array([sqrt(19)/6, sqrt(17)/6, 0])
    z = x*[1, -1, 1]
    y = np.array([10*sqrt(19)/171, 0, sqrt(1439/1539)])
    V = np.array([x, y, z, K*(x+z-y), K*(x+y), K*(z+y)])
    U = np.concatenate((I, np.array([I[0]-I[1], I[0]-I[2], I[1]-I[2]])/sqrt(2)))
    for p in [.013, .5, .89]:
        assert abs(eight(static(V, p))-127*sqrt(3)/48) < 1e-12
        assert abs(nine(static(U, p))) < 1e-12
    rng = np.random.default_rng(7144)
    for _ in range(500):
        a = rng.uniform(-4, 4, 6)
        freq = rng.uniform(-10, 30, rng.integers(1, 13))
        P = rng.dirichlet(np.ones(len(freq)))
        M = np.exp(2j*pi*a[:, None]*freq)*np.sqrt(P)
        G = (M @ M.conj().T).real
        assert eight(G) <= 7*K and nine(G) >= 15-6*sqrt(6)
    for angles, score, target in [
        ([0, 2, 0, -1, 1, 1], eight, 7*K),
        ([0, 4, -4, -1, 1, 3], nine, 15-6*sqrt(6)),
    ]:
        A = np.exp(1j*np.array(angles)[:, None]*pi/6)
        assert abs(score(static(A, .5))-target) < 1e-12


def trial(alpha, B, q, r):
    # Frequencies in turns. No large-angle calculations in double precision.
    M = int(B // (2*q))
    F = 4*M*q+1
    t = alpha/4
    u, v, d = mp.mpf(1)/4, (M*r+t)/F, mp.mpf(1)/(8*q)
    frequencies = F-4*q, F, F+4*q
    assert 0 < frequencies[0] and max(frequencies)*max(u, v, d) <= B
    assert 0 <= v <= u and 0 < d <= u
    def value(x):
        return sum(p*mp.expjpi(2*f*x) for f, p in zip(frequencies, [.25, .5, .25]))
    ideal = mp.expjpi(2*t)
    vals = [value(x) for x in (u, v, v-u, d, d-u, v-d)]
    defects = [abs(a-b) for a, b in zip(vals, [1j, ideal, -1j*ideal, 0, 0, 0])]
    E = mp.sinpi((r-q*alpha)/F)**2
    assert abs(max(defects)-E) < mp.mpf('1e-51')
    assert max(defects[0], defects[3], defects[4]) < mp.mpf('1e-51')
    return E


def scan():
    mp.mp.dps = 75
    for frac in (Fraction(1, 2), Fraction(4, 9), Fraction(173, 299)):
        r, q = frac.numerator, frac.denominator
        assert trial(mp.mpf(r)/q, 4*q, q, r) < mp.mpf('1e-65')
    alpha = mp.sqrt(2)-1
    # The least residual up to floor(B/4) supplies q. Each q may use several windings.
    for B in (8, 32, 128, 512, 2048, 8192):
        rho, q = min((abs(k*alpha-mp.nint(k*alpha)), k) for k in range(1, B//4+1))
        r = int(mp.nint(q*alpha))
        E = trial(alpha, B, q, r)
        assert E <= mp.pi**2*rho**2/B**2 <= 16*mp.pi**2/B**4
        assert E > (mp.sinpi(alpha)/2/163840)**2/96/B**4
        print(f"B={B:5d}  q={q:4d}  error={float(E):.10g}  B^4 error={float(E*B**4):.5g}")


if __name__ == '__main__':
    scores()
    scan()
    print("Eight and nine measured pairs, 500 mixtures, 3 rational fits and 6 finite budgets passed.")

