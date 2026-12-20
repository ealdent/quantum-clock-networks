"""Read a sharp yes/no question with an exactly conserved joint detector.

Probe each step of the crossing argument with complex, degenerate matrices.
Reconstruct all 18 clock links using the actual five-word Hamiltonians.
Independence of these real numbers requires a separate exact argument.
"""
from itertools import product

import numpy as np

from check_clock_offset import ALLOWED, WORDS, close, operator
from check_clock_spectrum import F, flag_block


def compression(P, H, E, r, T):
    """Analyze a fixed conserved joint effect on *all* system inputs."""
    W = np.kron(np.eye(len(H)), r[:, None])
    close(W.conj().T @ W, np.eye(len(H)))
    J = np.add.outer(H, E).ravel()
    close(T*J, J[:, None]*T)
    close(T, T.conj().T)
    lo, hi = np.linalg.eigvalsh(T)[[0, -1]]
    assert lo > -1e-12 and hi < 1 + 1e-12
    close(P @ P, P)
    close(P, P.conj().T)
    eps = np.linalg.norm(W.conj().T @ T @ W-P, 2)
    D = T @ W-W @ P
    assert np.linalg.norm(D, 2)**2 <= eps + 1e-12
    return W, D, eps


def degenerate(rng):
    H = np.array([0, 0, 1, 2])
    E = np.array([-2, -2, 0, 1, 1, 2])
    # Nontrivial phases in the reference and the target.
    r = operator(len(E), rng)[:, 0]
    U = operator(len(H), rng)[:, :2]
    P = U @ U.conj().T
    J = np.add.outer(H, E).ravel()
    T = np.zeros((len(J), len(J)), complex)
    for j in np.unique(J):
        k = np.where(J == j)[0]
        A = operator(len(k), rng)
        T[np.ix_(k, k)] = (A*rng.random(len(k))) @ A.conj().T
    V, D, eps = compression(P, H, E, r, T)
    # Select each subset of the spectrum on the left and on the right.
    events = 0
    for mask in product([False, True], repeat=len(np.unique(J))):
        sel = np.isin(J, np.unique(J)[list(mask)])
        S = sel[:, None]*V
        mass = abs(r)**2 @ sel.reshape(len(H), len(E)).T
        close(S.conj().T @ T @ V, V.conj().T @ T @ S)
        change = D.conj().T @ S-S.conj().T @ D
        close(change, P*(mass[:, None]-mass))
        assert abs(change).max() <= 2*np.sqrt(eps) + 1e-12
        events += 1
    print(f"Random rank-two detector   {events} energy events   complex crossing identity checked")


def single(n, flat=False):
    # The detector measures plus within each sector of equal total energy.
    k = np.arange(1, n+1)
    raw = np.ones(n) if flat else k*(n+1-k)
    r = raw/np.linalg.norm(raw)
    H, E = np.arange(2), np.arange(n)
    J = np.add.outer(H, E).ravel()
    P = np.full((2, 2), .5)
    T = (J[:, None] == J)/2
    _, _, eps = compression(P, H, E, r, T)
    tv = np.sum(abs(np.diff(np.r_[0, r**2, 0])))/2
    close(eps, (1 - r[:-1] @ r[1:])/2)
    close(tv, (r**2).max())
    assert tv <= 4*np.sqrt(eps)
    for m in range(2*n+1):
        mass = sum((r[:max(0, n-t)]**2).sum() for t in range(m+1))
        assert (m+1)*(1 - 4*m*np.sqrt(eps)) <= mass + 1e-12
        assert mass <= n + 1e-12
    return eps, tv


def clock():
    blocks = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1)]
    energies = np.sort(np.concatenate([np.roots(f) for f in F]))
    lamp = np.diag([int(WORDS[j][-1]) for j in ALLOWED])
    links = []
    for j, costs in enumerate(blocks):
        B = flag_block(*costs)[np.ix_(ALLOWED, ALLOWED)]
        t, V = np.linalg.eigh(B)
        roots = np.sort(np.roots(F[5+j]))
        indices = [abs(t-u).argmin() for u in roots]
        close(t[indices], roots)
        # In the first cubic use every root against zero.
        anchor = 0 if j == 0 else indices.pop()
        close(t[anchor], 0 if j == 0 else roots[-1])
        for idx in indices:
            gap = t[idx]-t[anchor]
            element = abs(V[:, idx] @ lamp @ V[:, anchor])
            assert element > 1e-6
            a = abs(energies-t[idx]).argmin()
            b = abs(energies-t[anchor]).argmin()
            close(gap, energies[a]-energies[b])
            links.append((int(a), int(b), gap, element))
    assert len(links) == 18
    assert [a for a, _, _, _ in links] == [6, 15, 22, 1, 17, 2, 8, 13, 18,
                                          3, 9, 14, 19, 4, 10, 20, 5, 11]
    assert [b for _, b, _, _ in links] == [0]*3+[23]*2+[24]*4+[25]*4+[26]*3+[27]*2
    return links


if __name__ == "__main__":
    degenerate(np.random.default_rng(721))
    print("One gap    n   flat error    curved error   shifted mass TV (curved)")
    for size in (1, 2, 4, 8, 16, 32, 64):
        e, d = single(size)
        u, _ = single(size, flat=True)
        close(u, 1/(2*size))
        assert e <= u + 1e-12
        print(f"        {size:4d}   {u:.8f}    {e:.8f}     {d:.8f}")
    print("Light in the legal blocks   i    j    gap of K      |matrix element|")
    for a, b, gap, value in clock():
        print(f"                           {a:2d}   {b:2d}  {gap: .8f}    {value:.8f}")
