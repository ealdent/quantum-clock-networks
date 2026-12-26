"""Finite controls, exact sampled records, witness energies and steering costs."""
from itertools import combinations
from math import comb, pi, sqrt
import numpy as np
from scipy.special import polygamma
from scipy.integrate import quad

rng = np.random.default_rng(52043)


def unit(n):
    x = rng.normal(size=n)+1j*rng.normal(size=n)
    return x/np.linalg.norm(x)


def verify_writer():
    size = 13
    # A finite circular approximation. It must reset at the wrap.
    j = np.arange(size)
    e = 2*pi*j/size
    F = np.exp(1j*np.outer(j, e))/np.sqrt(size)
    K = (F*e) @ F.conj().T
    W = np.zeros((16*size, 16*size))
    for i, t in enumerate(j-5):
        for bits in range(16):
            a, b, c, d = map(int, f"{bits:04b}")
            if t >= 1:
                b ^= a
            if t >= 2:
                c ^= b
            if t >= 3:
                d ^= c
            W[16*i+8*a+4*b+2*c+d, 16*i+bits] = 1
    H = W @ np.kron(K, np.eye(16)) @ W.T
    vals, basis = np.linalg.eigh(H)
    assert vals.min() > -1e-10
    # Entangled input amplitudes, with an untouched reference index.
    init = np.zeros((16*size, 3), dtype=complex)
    init[[16*5, 16*5+8], :] = unit(6).reshape(2, 3)
    for t in range(-5, 9):
        output = basis @ (np.exp(-1j*t*vals)[:, None]*(basis.conj().T @ init))
        wanted = np.roll(init, 16*t, axis=0)
        assert np.linalg.norm(output-W@wanted) < 2e-12
    assert abs(np.linalg.norm(output[8])-np.linalg.norm(init[16*5+8])) < 1e-12
    assert abs(np.vdot(init, H@init)-pi*(size-1)/size) < 2e-12


def checks():
    verify_writer()
    for t in np.linspace(-26, 0, 261):
        bad = np.sin(pi*t)**2/pi**2 * polygamma(1, 1-t)
        for m in (1, 3, 11, 27):
            vote = sum(comb(m, j)*bad**j*(1-bad)**(m-j)
                       for j in range((m+1)//2, m+1))
            assert vote <= (3/4)**m
    for n in range(1, 40):
        delta = 1/(2*n)
        k = np.arange(1, n+1)
        t = np.arange(512)/512
        rho = 1+2*delta*np.sum(np.sin(2*pi*np.outer(t, k)), axis=1)
        assert min(rho) >= -1e-14 and abs(rho.mean()-1) < 1e-13
        assert max(abs(np.fft.fft(rho)[1:]/len(t))) <= delta+1e-14
        mean = quad(lambda x: x*(1+2*delta*np.sin(2*pi*x*k).sum()),
                    0, 1, limit=200)[0]
        assert abs(mean-(0.5-delta/pi*np.sum(1/k))) < 1e-11

    count = sharp = 0
    for n in range(2, 11):
        for m in range(1, n+1):
            for S in combinations(range(n), m):
                dates = np.exp(2j*pi*np.outer(S, np.arange(n))/n)/sqrt(m)
                overlaps = abs(dates[:, 0].conj() @ dates[:, 1:])**2
                eps = max(overlaps)
                q = 1/m
                cap = (1+(n-1)*eps)/n
                assert q <= cap+1e-12
                mult = [sum((s+i) % n in S for s in S) for i in range(1, n)]
                tight = len(set(mult)) == 1
                assert (abs(q-cap) < 1e-12) == tight
                count += 1
                sharp += int(tight)
    for _ in range(200):
        a = unit(18)
        b = unit(18)
        # Independent test of the exact square identity, split after the origin.
        x, y = a[10:], a[:10]
        u, v = np.roll(a, 1)[10:], np.roll(a, 1)[:10]
        p = abs(a[9])**2-abs(a[-1])**2  # subtract the circular reset
        f = np.vdot(a, np.roll(a, 1)).real
        r = abs(b[0])
        loss = np.linalg.norm(x-r*u)**2+np.linalg.norm(v-r*y)**2
        assert abs(loss-(1-p+r*r*(1+p)-2*r*f)) < 2e-14
    for q in np.linspace(.02, .99, 74):
        r = sqrt((1-q)/(1+q))
        x = sqrt(q)*r**abs(np.arange(-2500, 2501))
        assert abs(x@x-1) < 2e-13
        assert abs(x[:-1]@x[1:]-sqrt(1-q*q)) < 2e-13
    print("13-position coherent write, two copies, use and compulsory reset")
    print("1044 vote bounds, 39 spectral witnesses")
    print(f"{count} cyclic subsets, {sharp} exact archive optima")
    print("200 cut identities and 74 two-sided overlap saturations")


if __name__ == "__main__":
    checks()
