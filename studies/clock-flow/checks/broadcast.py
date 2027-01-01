"""Direct singlet tests, two orientations of the message cost, and boost prices."""
import itertools

import numpy as np
from numpy.linalg import eigvalsh, norm


def singlets(d, k):
    n = d**(k+1)
    # Basis vectors of the reference followed by the k outputs.
    phi = np.eye(d).ravel()/np.sqrt(d)
    one = np.kron(np.outer(phi, phi), np.eye(d**(k-1)))
    tests = []
    for j in range(k):
        v = np.arange(n).reshape((d,)*(k+1)).swapaxes(1, 1+j).ravel()
        tests.append(one[np.ix_(v, v)])
    for P, Q in itertools.combinations(tests, 2):
        assert norm(P@Q@P-P/d**2) < 1.e-12
    assert abs(eigvalsh(sum(tests))[-1]-(1+(k-1)/d)) < 1.e-12


def binary(a, b):
    return a*np.log(a/b)+(1-a)*np.log((1-a)/(1-b))


def messages():
    rng = np.random.default_rng(10607)
    for n in [2, 3, 7, 33]:
        for _ in range(15):
            prior = rng.dirichlet(np.ones(n))
            vacuum = rng.dirichlet(np.ones(n))
            P = .18*rng.dirichlet(np.ones(n), size=n)+.82*np.eye(n)
            out = prior@P
            def kl(p, q):
                return (p*np.log(p/q)).sum(axis=-1)
            assert abs(prior@kl(P, out)+kl(out, vacuum)-prior@kl(P, vacuum)) < 1.e-12
            j = np.argmin(vacuum)
            s = P.diagonal().min()
            assert kl(P[j], vacuum) >= binary(s, 1/n)-1.e-12
            assert kl(vacuum, P[j]) >= binary(1/n, s)-1.e-12


def boost():
    # A unitary local matrix has a thermal modular law on the doubled space.
    rng = np.random.default_rng(1116)
    for d in [2, 6, 30]:
        p = np.exp(rng.uniform(-35, 0, d))
        p /= p.sum()
        U, _ = np.linalg.qr(rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)))
        prob = abs(U)**2*p
        energy = np.log(p[None, :]/p[:, None])
        drift = (prob*energy).sum()
        assert abs((prob*np.exp(-energy)).sum()-1) < 2.e-14
        for s in np.geomspace(1.e-9, 20, 100):
            price = 2*s*(1+s/(2*np.pi))*drift/(2*np.pi)
            motion = (prob*abs(np.expm1(1j*s*energy/(2*np.pi)))**2).sum()
            assert motion <= price
    for _ in range(100):
        R, w = rng.uniform(.01, 10, 2)
        T = R+w*rng.uniform(2, 20000)
        k = rng.integers(2, 18)
        for origin in [-R, R]:
            x, y = T-origin, T+origin
            r = max(np.log((x+w)/(x-w)), np.log((y+w)/(y-w)))
            assert r <= 4*w/(T-R)
            s = (np.arange(k)-(k-1)/2)*r
            assert np.all(np.exp(s[:-1])*(x+w) <= np.exp(s[1:])*(x-w)*(1+1.e-14))
            assert np.all(np.exp(-s[:-1])*(y-w) >= np.exp(-s[1:])*(y+w)*(1-1.e-14))


if __name__ == "__main__":
    for dim, copies in [(2, 2), (2, 5), (3, 3), (4, 2)]:
        singlets(dim, copies)
    messages()
    boost()
    print("4 singlet spectra, 60 word ensembles, 300 modular drifts and 200 spacelike packings")
