"""Hide the preparation ticket, vary the priors, and test the pair.

Use the same six legal flag blocks and 18 links as check_clock_challenge.
Work in their joint energy basis. A direct sum keeps the block as a
physical system degree of freedom. No ticket register goes to the reader.
"""
from math import prod

import numpy as np
from scipy.linalg import block_diag

from check_clock_offset import ALLOWED
from check_clock_spectrum import F, flag_block


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=0., atol=3e-11)


def pair():
    groups = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1)]
    energies, blocks, shifts, tickets, prices = [], [], [], [], []
    for j, costs in enumerate(groups):
        h = flag_block(*costs)[np.ix_(ALLOWED, ALLOWED)]
        levels, V = np.linalg.eigh(h)
        P = np.outer(V[-1], V[-1])
        energies.extend(levels)
        blocks.append(P)
        active = [abs(levels-x).argmin() for x in np.sort(np.roots(F[5+j]))]
        anchor = 0 if j == 0 else active.pop()
        for i in active:
            shifts.append(levels[anchor]-levels[i])
            prices.append(abs(P[i, anchor])/2)
            for k in (i, anchor):
                u = np.eye(5)[k]
                for b, v in enumerate((u-P@u, P@u)):
                    mass = v@v
                    assert mass > 1e-12
                    psi = np.zeros(30)
                    psi[5*j:5*j+5] = v/np.sqrt(mass)
                    tickets.append((mass/36, b, psi))
    assert len(tickets) == 72 and len(shifts) == 18
    H = np.array(energies)
    P = block_diag(*blocks)
    close(P@P, P)
    p = np.zeros(2)
    rho = np.zeros((2, 30, 30))
    for w, b, psi in tickets:
        close(psi@psi, 1)
        close(P@psi, b*psi)
        p[b] += w
        rho[b] += w*np.outer(psi, psi)
    assert min(p) > 0
    close(p.sum(), 1)
    rho /= p[:, None, None]
    for b, R in enumerate(rho):
        close(R.T, R)
        close(np.trace(R), 1)
        close(P@R, b*R)
        assert np.linalg.eigvalsh(R).min() > -1e-12
        rank = np.linalg.matrix_rank(R, tol=1e-9)
        assert rank > 1 and np.linalg.norm(H*R - H[:, None]*R) > .01
        print(f"Class {b}   prior {p[b]:.9f}   rank {rank:2}   purity {np.trace(R@R):.9f}")
    close(rho[0]@rho[1], 0)
    return H, P, np.array(shifts), tickets, p, rho, prod(prices)


def best(H, rho, w, ref):
    """Optimal binary effect given one particular coherent reference.

    Diagonalize the weighted difference on each whole joint energy space.
    Coalesce energies only within the numerical tolerance checked below.
    """
    d = len(ref)
    a = np.exp(1j*np.arange(d)**2)/np.sqrt(d)
    A = np.kron(np.eye(len(H)), a[:, None])
    J = np.add.outer(H, ref).ravel()
    group = abs(J[:, None]-J) < 1e-10
    assert np.min(abs(J[:, None]-J)[~group]) > 1e-7
    T = np.zeros(group.shape, complex)
    delta = w[1]*rho[1]-w[0]*rho[0]
    value = 0.
    count = np.zeros(len(T))
    for i in np.argsort(J):
        if count[i]:
            continue
        idx = np.flatnonzero(group[i])
        assert group[np.ix_(idx, idx)].all()
        count[idx] += 1
        B = A[idx]
        eig, U = np.linalg.eigh(B@delta@B.conj().T)
        basis = U[:, eig > 1e-12]
        T[np.ix_(idx, idx)] = basis@basis.conj().T
        value += np.maximum(eig, 0).sum()
    close(count, 1)
    close(T*J, J[:, None]*T)
    close(T, T.conj().T)
    close(T@T, T)
    E = A.conj().T@T@A
    close(w[0]+value, w[0]+np.trace(E@delta))
    return E, 1-w[0]-value


def errors(E, rho, p, tickets):
    yes = np.trace(E@rho, axis1=1, axis2=2)
    close(yes.imag, 0)
    wrong = np.array([yes[0].real, 1-yes[1].real])
    actual = np.zeros(2)
    for u, b, psi in tickets:
        v = (psi@E@psi).real
        actual[b] += u*(1-v if b else v)
    close(p*wrong, actual)
    close(p@wrong, actual.sum())
    return wrong


def trials():
    H, P, shifts, tickets, p, rho, c = pair()
    close(errors(P, rho, p, tickets), 0)
    refs = [np.zeros(1), np.r_[0., shifts[:1]], np.r_[0., shifts]]
    dim = np.array([len(x) for x in refs])
    for w in (p, np.array([.5, .5])):
        effects, outcomes = [], []
        for ref in refs:
            E, opt = best(H, rho, w, ref)
            wrong = errors(E, rho, p, tickets)
            close(w@wrong, opt)
            assert 0 < opt < .5 and len(ref)*(p@wrong)**9 >= c
            print(f"p1 {w[1]:.6f}   D {len(ref):2}   false yes {wrong[0]:.9f}"
                  f"   false no {wrong[1]:.9f}   risk {opt:.9f}")
            effects.append(E)
            outcomes.append(wrong)
        # Removing energy coherence makes the one-dimensional test perfect
        # only if the two pinched inputs still have disjoint support.
        keep = abs(H[:, None]-H) < 1e-10
        spectrum = np.linalg.eigvalsh((w[1]*rho[1]-w[0]*rho[0])*keep)
        close((1-abs(spectrum).sum())/2, w@outcomes[0])
        for i in range(101):
            x = i/100
            q = np.array([(1-x)*.4, (1-x)*.6, x])
            loss = errors(np.tensordot(q, effects, axes=1), rho, p, tickets)
            close(loss, q@outcomes)
            assert (q@dim)*(loss@p)**9 >= c
            assert (q@dim)*(loss@w)**9 >= c*min(w)**9
    print("202 lotteries preserve the two conditional errors and satisfy both prices")


if __name__ == "__main__":
    trials()
