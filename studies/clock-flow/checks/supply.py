"""Finite versions of unambiguous timing extraction and the returned supply."""
import math
import numpy as np


def fourier_test(n, weights):
    k = np.arange(n)
    F = np.exp(2j*np.pi*np.outer(k, k)/n)/np.sqrt(n)
    orbit = F * np.sqrt(n*weights[:, None])
    q = n*weights.min()
    gram = orbit.conj().T @ orbit
    assert abs(np.linalg.eigvalsh(gram).min()-q) < 1e-11
    K = np.diag(np.sqrt(q/(n*weights)))
    assert np.linalg.norm(K @ orbit - np.sqrt(q)*F) < 1e-11
    assert np.linalg.norm(K, ord=2) <= 1+1e-12
    assert weights @ (2*np.pi*k/n) >= q*np.pi*(n-1)/n - 1e-12


def finite_bank(N, q):
    # Direct sum of strings of zero to N charge bits. Total energy is the
    # number of 1s. Output 2 is the idle level, 0 and 1 the active levels.
    bank = (1 << (N+1))-1
    mapping = np.arange(3*bank)
    energy = np.array([i.bit_count()-1+b%2 for i in range(1, bank+1)
                       for b in range(3)])
    for i in range(2, bank+1):
        old = 3*(i-1)+2
        new = 3*((i >> 1)-1)+(i & 1)
        mapping[old], mapping[new] = new, old
    assert np.array_equal(mapping[mapping], np.arange(3*bank))
    assert np.array_equal(energy, energy[mapping])
    amp = np.array([math.sqrt((1-q)*(q/2)**(i.bit_length()-1))
                    for i in range(1, bank+1)])
    amp /= np.linalg.norm(amp)
    x = np.zeros((bank, 3))
    x[:, 2] = amp
    y = x.ravel()[mapping].reshape(bank, 3)
    live = y[:, :2]
    hit = np.linalg.norm(live)**2
    assert abs(hit-q*(1-q**N)/(1-q**(N+1))) < 1e-12
    ret = amp.copy()
    ret[(1 << N)-1:] = 0
    ret /= np.linalg.norm(ret)
    assert np.linalg.norm(live/np.sqrt(hit)-ret[:, None]/np.sqrt(2)) < 1e-12
    assert abs(amp @ ret - math.sqrt(hit/q)) < 1e-12


rng = np.random.default_rng(704)
for n in range(2, 32):
    for q in (0.05, 0.3, 0.9, 1.):
        fourier_test(n, q/n+(1-q)*rng.dirichlet(np.ones(n)))
        fourier_test(n, q/n+(1-q)*np.eye(n)[0])
for N in range(1, 12):
    for q in (.01, .2, .5, .8, .99):
        finite_bank(N, q)
print("240 phase-orbit bounds and contractions")
print("55 energy-conserving finite bank swaps, including cutoff and return errors")
