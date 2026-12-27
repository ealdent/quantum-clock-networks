"""What can a stationary third observer learn if agreement is imperfect?

Compute the complete detector table, diagonalize the objective separately
in every total-energy eigenspace of three ordinary banks, then test extra
states, degeneracies, general memory effects and mixed stationary inputs.
"""
import numpy as np

from check_clock_witness import close, find_levels, fourier, operator, sq


def parameters(d, a):
    q = np.arange(d)
    fraction = np.maximum(q, d-q)/d
    reciprocal = fraction/(1+a*(1-fraction))
    r = reciprocal/np.sqrt(np.sum(reciprocal**2/fraction))
    return reciprocal.mean(), r @ r, r.sum()**2/d, r


def counts(d):
    # Physical numbers of excited rings. A has the descending ladder.
    i, j, k = np.indices((d,)*3)
    return (d-1-i)+j+k


def table(d, psi, meter):
    """Resolve both sharp subspaces and both uniformly random complements."""
    F = fourier(d)
    z = psi.copy()
    z[:d] = np.einsum("it,ijk->tjk", F.conj(), z[:d])
    z[:, :d] = np.einsum("js,tjk->tsk", F, z[:, :d])
    amplitudes = np.einsum("tsk,urk->tsur", z, meter, optimize=True)
    resolved = np.sum(abs(amplitudes)**2, axis=-1)
    # Reporting matrices send each unused coordinate to the uniform law.
    def report(n):
        return np.hstack((np.eye(d), np.full((d, n-d), 1/d)))
    prob = np.einsum("at,bs,tsu->abu", report(z.shape[0]), report(z.shape[1]),
                     resolved, optimize=True)
    close(prob.sum(), sq(psi))
    return prob


def scores(p):
    return np.einsum("iik->", p), np.einsum("iii->", p)


def optimal(d, delta, a):
    n = counts(d)
    m = d-1
    middle = m+m//2
    expected, agree, common, v = parameters(d, a)
    psi = np.zeros((d,)*3, dtype=complex)
    # Construct by actual total energy. The multiplicities come from
    # enumerating the plane, independently of the inverse-price formula.
    for k in range(d):
        mask = n[:, :, k] == middle
        q = (k-m//2) % d
        psi[:, :, k][mask] = np.sqrt(d)*v[q]/mask.sum()
    close(sq(psi), 1.)
    close((3*m+n*delta)*psi, (3*m+middle*delta)*psi)
    prob = table(d, psi, fourier(d).T[:, None, :])
    for i in range(3):
        close(prob.sum(axis=tuple(j for j in range(3) if j != i)), np.ones(d)/d)
    actual = scores(prob)
    close(actual, [agree, common])
    close(np.einsum("iii->i", prob), np.full(d, common/d))
    close(common, expected*(1+a*(1-agree)), tol=2.e-10)
    if a == 0:
        close(prob, prob.swapaxes(0, 1))
        close(prob, prob.swapaxes(1, 2))
        close(common, .75+(d % 2)/(4*d*d))
        close(common, np.count_nonzero(psi)/d**2)
        if d == 6:
            assert np.count_nonzero(psi) == 27 and middle == 7
            close(agree, 127/162)
    return actual


def sectors(d, grid):
    # In a fixed charge plane every equal-time Fourier row is constant
    # up to one phase. Test its objective on arbitrary superpositions.
    n = counts(d)
    best = np.zeros(len(grid))
    for charge in range(3*d-2):
        i, j, k = np.nonzero(n == charge)
        agree = (k[:, None] == k)/d
        all_three = np.ones_like(agree)/d**2
        sync = agree * ((i == j)[:, None] & (i == j))
        assert np.linalg.eigvalsh(sync+(d-1)*np.eye(len(i))-d*agree)[0] > -1e-11
        for l, a in enumerate(grid):
            factor = parameters(d, a)[0]
            objective = all_three+factor*a*agree
            top = np.linalg.eigvalsh(objective)[-1]
            best[l] = max(best[l], top/(1+a))
            assert top/(1+a) <= factor+1e-11
    close(best, [parameters(d, a)[0] for a in grid])


def off_grid(d, rng, grid):
    # Degenerate levels both inside and outside each clock ladder.
    m = d-1
    left, right = np.r_[m-np.arange(d), 0, m], np.r_[np.arange(d), m]
    energy = np.r_[np.arange(d), np.arange(d), 0]
    k = len(energy)
    total = left[:, None, None]+right[None, :, None]+energy[None, None, :]
    unitary = operator(k, rng)
    H = (unitary*energy) @ unitary.conj().T
    # A general memory POVM, not tied to those eigenvectors.
    V = operator(k*d, rng)[:, :k].reshape(d, k, k)
    close(np.einsum("irk,irl->kl", V.conj(), V), np.eye(k))
    probs = np.zeros((d,)*3)
    overlap = 0
    for c, w in zip([m, m+m//2, 2*m], [.27, .6, .13]):
        raw = (total == c)*(rng.normal(size=total.shape)+1j*rng.normal(size=total.shape))
        psi = raw @ unitary.T * np.sqrt(w/sq(raw))
        close((left[:, None, None]+right[None, :, None])*psi+psi @ H.T, c*psi)
        probs += table(d, psi, V)
        pair = psi[:d, :d]
        F = fourier(d)
        z = np.einsum("it,jt,ijk->tk", F.conj(), F, pair, optimize=True)
        match, common = scores(table(d, psi, V))
        overlap += sq(np.einsum("iik->k", pair))/d
        leak = w-sq(pair)
        close(match, sq(z)+leak/d)
        sharp = sq(np.einsum("tk,trk->tr", z, V))
        assert -1e-12 <= common-sharp <= leak/d+1e-12
    close(probs.sum(), 1.)
    agree, three = scores(probs)
    assert overlap >= 1-d*(1-agree)-1e-12
    for a in grid:
        assert three <= parameters(d, a)[0]*(1+a*(1-agree))+1e-12


def main():
    delta = find_levels(6, 4)
    rng = np.random.default_rng(4096)
    grid = (0, .5, 4, 32.950891)
    for d in range(2, 13):
        sectors(d, grid)
        off_grid(d, rng, grid)
        cases = [optimal(d, delta, a) for a in grid]
        agreement, common = cases[0]
        if d == 6:
            pair, witness = cases[-1]
            assert pair >= .99 and witness >= .30946712
            assert parameters(6, grid[-1])[0]*(1+.01*grid[-1]) <= .30946713
        print(f"d={d:2} pair={agreement:.8f} all={common:.8f} "
              f"pair(a=4)={cases[2][0]:.8f} all(a=4)={cases[2][1]:.8f}")
    print("PASS: full detector tables, every three-bank energy sector, arbitrary memory tests")


if __name__ == "__main__":
    main()
