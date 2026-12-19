"""Appendix B. Check a local wall Hamiltonian in an invariant subspace.

States |j> = |1^j 0^(n+1-j)> have a controller at the first site and
n record spins. A positive projector on site j (one-based) mixes j-1
and j only when its left and right neighbours read 1 and 0, with
fixed boundary bits 1 and 0. A penalty on each forbidden neighbour
pattern 01 raises all states outside the wall sector by at least one.
That diagonal penalty commutes with all record functions used here,
so only the controlled projectors enter their commutator budgets.
Using just the wall eigenvalues undercounts the full shell, hence
is a stronger check on this restricted example.
"""
import numpy as np

def check(n, delta):
    size = n + 2
    k = 3
    t = (n - 4*k) // 2
    assert t > 0
    amp = np.full(size, delta, dtype=float)
    amp[0] = amp[-1] = 1.
    H = np.zeros((size, size))
    counts = []
    W = np.zeros(n)
    for j in range(1, size):
        # Site j is controlled by its neighbours (when present).
        v = np.array([amp[j], -amp[j-1]])
        v /= np.linalg.norm(v)
        H[j-1:j+1, j-1:j+1] += np.outer(v, v)
        slots = [i-2 for i in (j-1,j,j+1) if 2 <= i <= n+1]
        counts.append(len(slots))
        W[slots] += len(slots)
    L = sum(counts) / (2*t)
    C = sum(a*a for a in counts) / (4*t*t)
    eig, vectors = np.linalg.eigh(H)
    assert abs(eig[0]) < 1.e-12 and eig[1] > 0
    assert abs(vectors[:,0] @ amp / np.linalg.norm(amp)) > .99999999
    ones = np.maximum(0, np.arange(size)-1)
    distances = np.stack([ones, n-ones], axis=1)
    ramps = np.clip(1.-(distances-k)/t,0.,1.)
    assert np.allclose(ramps[:,0]*ramps[:,1], 0)
    eps = 1.e-10
    for i, lam in enumerate(eig):
        psi = vectors[:,i]
        v = psi[:,None]*ramps
        res = H @ v - lam*v
        assert abs(res[:,0] @ res[:,1]) < eps
        prob = psi**2
        eta = prob[1:-1].sum()
        beta = prob[2:-1].sum()
        assert beta <= eta + eps
        assert (res**2).sum() <= beta*L**2 + eps
        assert abs((v*res).sum()) <= beta*C + eps
        # Only a shell containing one eigenvalue gives a nontrivial
        # bound on the top mass for two labels. Its limiting radius
        # from below is the distance to the nearest other eigenvalue.
        E = min(abs(lam - eig[j]) for j in range(size) if j!=i)
        missing = min(prob[0],1-prob[0])
        assert E**2 * (missing-eta) <= beta*L**2 + eps
        if i == 0:
            assert E * (missing-eta) <= beta*C + eps
            # The first controller branch has each record spin zero.
            # The opposite branch gives Bernoulli records.
            d = np.array([prob[ones >= j].sum() / (1-prob[0])
                          for j in range(1,n+1)])
            assert 4*prob[0]*(1-prob[0])*E*np.sum(d**2/W) <= 1 + eps
    return size

if __name__ == "__main__":
    total = sum(check(n,delta) for n in (16,24,32,48,64)
                for delta in (.003,.01,.1,.5,1.))
    print('B1-B2: 25 wall Hamiltonians,',total,'eigenvectors, 25 ground gaps checked.')
