"""Stress tests for the joint-input proof in the balanced meter experiment.

Each retained state |n,n> is translation invariant in its own real
doublet. The numerical generator is a compression, so the spectral
checks concern that matrix. The last two checks use untruncated moments.
"""
from __future__ import annotations

import itertools
import math

import numpy as np


def generator(dim, chi):
    """D + chi in the circular basis |n_+,n_-> with n_+=n_-=n."""
    n = np.arange(dim)
    raise_part = np.diag((1j-chi)*n[1:], k=-1)
    return raise_part+raise_part.conj().T+np.diag(-2*chi*n)


def act(matrix, state, axis):
    return np.moveaxis(np.tensordot(matrix, state, axes=(1, axis)), 0, axis)


def sq(v):
    return float(np.real(np.vdot(v, v)))


def matrices(rng):
    # Include two preparations and two harmonics on one of them. All
    # three doublets can be mutually entangled. Signed alpha matters.
    trials = 0
    for dim in (5, 12, 31):
        grid = 2*np.indices((dim,)*3)
        for _ in range(12):
            chi = rng.uniform(-1, 1, 3)
            alpha = rng.normal(size=3)
            a = abs(alpha)*(abs(chi)+2*np.hypot(1, chi))
            k = (a[:, None, None, None]*grid).sum(axis=0)
            Z, B, T = [], [], []
            for j in range(3):
                z = alpha[j]*generator(dim, chi[j])
                b = np.zeros_like(z)
                b[:, 0] = z[:, 0]
                b[0] = z[0]
                q = z-b
                assert np.allclose(q, q.conj().T)
                assert np.all(np.sum(abs(q), axis=1) <= a[j]*2*np.arange(dim)+1.e-12)
                assert np.linalg.norm(b, 2) <= a[j]
                Z.append(z)
                B.append(b)
                T.append(q)
            for tail in (0.001, 0.35, 1.0):
                size = k.shape
                psi = rng.normal(size=size)+1j*rng.normal(size=size)
                psi[0, 0, 0] = 0
                psi *= math.sqrt(tail/sq(psi))
                psi[0, 0, 0] = math.sqrt(1-tail)
                assert np.linalg.matrix_rank(psi.reshape(dim, -1)) > 1
                e = 2*(abs(psi)**2*grid).sum(axis=(1, 2, 3))
                assert np.isclose((k*abs(psi)**2).sum(), a@e/2)

                # Spectral law of the signed sum by independent local bases.
                spectral = psi
                total = 0.
                for j, z in enumerate(Z):
                    vals, U = np.linalg.eigh(z)
                    shape = [1, 1, 1]
                    shape[j] = dim
                    spectral = act(U.conj().T, spectral, j)
                    total = total + vals.reshape(shape)
                assert np.isclose(sq(spectral), 1.)
                assert np.isclose(sq(sum(act(z, psi, j) for j, z in enumerate(Z))),
                                  sq(total*spectral))
                for J in (0.4, 1.1*max(a), k.max()/3, 2*k.max()):
                    lo = psi*(k <= J)
                    hi = psi-lo
                    assert J*sq(hi) <= a@e/2+1.e-10
                    tt = sum(act(t, lo, j) for j, t in enumerate(T))
                    bb = sum(act(b, lo, j) for j, b in enumerate(B))
                    defect = a@np.sqrt(np.minimum(1., e))
                    assert sq(tt) <= 1.5*J*(a@e)+1.e-10
                    assert sq(bb) <= 2*(a@a)+4*defect**2+1.e-10
                    risk = sq(spectral*np.minimum(abs(total), J))
                    assert risk <= 8*(a@a)+16*defect**2+7*J*(a@e)+1.e-10
                    trials += 1
    print(f"PASS {trials} clipped spectral tests on entangled radial oscillator states")


def concentrated():
    # One fixed harmonic, inverse area one, raw momentum, e averaged
    # over copies is 1. A single |m/4,m/4> doublet carries all of it.
    r = math.sqrt(1.25)
    ground_load = r+(r*r+0.5)/r
    for m in (4, 64, 4096, 1_000_000):
        power = 1/(1.5*ground_load)
        ground = power*ground_load
        hot = ground*(1+m/2)
        average = (hot+(m-1)*ground)/m
        assert np.isclose(average, 1)
        assert hot >= m/3
    print(f"PASS one hot copy at m={m}, fixed-address heating {hot:.3f}, rotated {average:.3f}")


def tails():
    # A single fixed normal state with P(n)=const/n^3 on n>=1 has
    # finite excitation and infinite second dilation moment. Track
    # dyadic partial sums without needing a large dense matrix.
    chi = 0.37
    rate = 0.125
    energy = second = 0.
    for k in range(19):
        n = np.arange(2**k, 2**(k+1), dtype=float)
        prob = rate/n**3
        energy += np.sum(4*n*prob)
        # Exact squared norm including the top outgoing raising entry.
        var = (1+chi**2)*(n**2+(n+1)**2)+(2*chi*n)**2
        contribution = prob@var
        assert contribution >= rate
        second += contribution
    assert energy < 4*rate*math.pi**2/6
    print(f"PASS fixed heavy tail, e < {4*rate*math.pi**2/6:.6f},"
          f" each dyadic band adds at least {rate} to the second moment")


def schedules():
    # Exhaust the schedule law in a small instance including duplicate
    # addresses, null slots and a strongly nonuniform panel of excesses.
    m, b = 3, 2
    j = np.array([1., 5.])
    n = np.array([1.5, 2.5])
    p, E, D = 1., 2., 0.02
    e = np.array([[3., 0.], [0., 0.6], [0., 0.]])
    assert np.isclose(np.sum(e*j**p), m*E)
    h, d, c = 1+j/D, E*j**(-p), 1/j
    q = c/(h+d*n)
    J = n@(c*q)
    law = np.r_[n/(m*b), 1-n.sum()/(m*b)]
    mean, second, mass = 0., 0., 0.
    for draw in itertools.product(range(3), repeat=m*b):
        prob = math.prod(law[k] for k in draw)
        counts = np.zeros((m, 3))
        for idx, label in enumerate(draw):
            counts[idx//b, label] += 1
        coeff = counts[:, :2]*q
        mean += prob*np.sum(coeff*e)
        second += prob*np.sum(coeff*np.sqrt(np.minimum(e, 1)))**2
        mass += prob*np.sum(h*coeff**2)
    assert mean <= 1 and second <= J and mass <= 2*J
    print("PASS all 729 assignments of six slots to two labels and a null reading")


if __name__ == "__main__":
    matrices(np.random.default_rng(816201))
    concentrated()
    tails()
    schedules()
