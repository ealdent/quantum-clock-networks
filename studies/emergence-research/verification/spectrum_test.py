"""Directly simulate two invasive projective answers, randomized lags and longer trials."""
from math import pi, ceil, log
from itertools import product
import numpy as np

C = 2/pi
nodes, weights = np.polynomial.legendre.leggauss(64)
T = (1+nodes)/2
law = weights*(1-T)
assert abs(law.sum()-1) < 1e-14
pair = np.outer(law, law).ravel()
lags = np.r_[T, (T[:, None]+T).ravel(), np.abs(T[:, None]-T).ravel()]


def sine(x):
    x = np.asarray(x)
    d = np.zeros_like(x, dtype=float)
    ok = x != 0
    d[ok] = 2*(x[ok]-np.sin(x[ok]))/x[ok]**2
    return d


def qutrit(freq=pi):
    u = np.array([2**(-.5), .5, .5])
    return np.array([0., freq, -freq]), np.outer(u, u)


def outcomes(energies, P, lag):
    """Rotate the post-measurement vector to the frame of the second test."""
    H = np.asarray(energies)
    g = np.eye(len(H))[0]
    phases = np.exp(1j*np.asarray(lag).reshape(-1, 1)*H)
    v = P@g
    values = []
    for x in [v, g-v]:
        y = x*phases
        z = y@P.T
        values.extend((np.sum(np.abs(r)**2, axis=1) for r in [z, y-z]))
    data = np.array(values)
    assert np.allclose(data.sum(axis=0), 1.)
    return data


def test(H, P):
    assert H[0] == 0 and np.allclose(P, P.conj().T) and np.allclose(P@P, P)
    pp, pn, np_, nn = outcomes(H, P, lags)
    mismatch = pn+np_
    n = len(law)
    K = pair @ (mismatch[n:n+n*n]-mismatch[n+n*n:])/(4*C**2)
    a = (1+np.cos(pi*T))/2
    R = law @ ((1-a)**2*pp[:n] - a*(1-a)*pn[:n] + a*np_[:n])
    v = P[:, 0]
    p = np.vdot(v, v).real
    assert np.max(np.abs(pp+pn-p)) < 1e-12
    q = np.abs(v)**2
    L = float((sine(H)/C)**2 @ q)
    projected = (v*np.exp(1j*T[:, None]*H)) @ P.T
    val = np.sum(abs(projected-a[:, None]*v)**2, axis=1)
    assert abs(L-K) < 2e-11 and abs(law@val-R) < 2e-11
    S = K-R/C**2
    lo = max(0., (K-np.sqrt(max(0., p*R))/C)/2)
    assert S <= .25+1e-11 and lo <= min(sum(q[H < 0]), sum(q[H > 0]))+2e-11
    if np.all(H >= 0) or np.all(H <= 0):
        assert S <= 4/27+1e-10
    return np.array([K, R, S, lo])


def prediction(rng):
    H, P = qutrit()
    count = 0
    for n in range(1, 11):
        delays = rng.uniform(-4., 4., n)
        mass = 0.
        for ys in product([False, True], repeat=n):
            x = np.eye(3, dtype=complex)[0]
            z = np.eye(3)[0]
            for lag, yes in zip(delays, ys):
                y = x*np.exp(1j*lag*H)
                x = P@y if yes else y-P@y
                g, a, b = z
                c, s = np.cos(pi*lag), np.sin(pi*lag)
                w = np.array([g, a*c-b*s, a*s+b*c])
                m = (w[0]+w[1])/2
                pos = np.array([m, m, 0])
                z = pos if yes else w-pos
            probability = np.vdot(x, x).real
            assert abs(z@z-probability) < 1e-12
            mass += probability
            count += 1
        assert abs(mass-1) < 1e-12
    return count


def detuning():
    for n in (40, 80, 160, 320, 640, 1280):
        eps = pi/n
        H, P = qutrit(pi+eps)
        v = test(H, P)
        def mismatch(H, P):
            values = outcomes(H, P, [.5, n])
            return values[1]+values[2]
        near, far = abs(mismatch(*qutrit())-mismatch(H, P))
        assert .05 < (.25-v[2])/eps**2 < .3
        assert abs(near/eps-.25) < .001 and abs(far-1) < 1e-10
    return (.25-v[2])/eps**2, near/eps, far


def main():
    rng = np.random.default_rng(83724)
    target = test(*qutrit())
    assert np.allclose(target, [.25, 0, .25, .125])
    print("ideal K R S lower-weight", target)
    count = 0
    for dim in (2, 3, 4, 5, 7):
        for _ in range(3):
            U = np.linalg.qr(rng.normal(size=(dim, dim))+1j*rng.normal(size=(dim, dim)))[0]
            for rank in range(dim+1):
                P = U[:, :rank]@U[:, :rank].conj().T
                E = np.r_[0., rng.uniform(-25, 25, dim-1)]
                for H in [E, abs(E), -abs(E), E*(np.arange(dim) % 3 != 1)]:
                    test(H, P)
                    count += 1
    print("independent matrix checks", count, "longer words", prediction(rng))
    print("detuning ratios and late gap", detuning())
    frame = np.exp(1j*T[:, None]*np.array([0., pi, -pi]))*qutrit()[1][:, 0]
    assert np.linalg.eigvalsh(frame.conj().T@(law[:, None]*frame))[0] > 0.
    gap = .25-4/27
    n = ceil(27/(16*C**4)*log(20)/(2*(gap/2)**2))
    assert n == 5934
    print("independent trials per type for 5% one-sided tails", n)
    print("PASS")


if __name__ == "__main__":
    main()

