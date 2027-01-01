"""Ground-preserving channels and the cost of a strict write."""
from itertools import product
from functools import reduce
import numpy as np


def embed(x, k, n):
    return reduce(np.kron, [x if i == k else np.eye(2) for i in reversed(range(n))])


def assert_near(a, b):
    assert np.linalg.norm(a-b) < 1e-9


def check_channel(p, k, n):
    # The Kraus labels are a blank apparatus in the physical example.
    local = [np.diag([np.sqrt(1-p), 1]), np.array([[0, 0], [np.sqrt(p), 0]])]
    d = 1 << n
    f = np.ones((d, d))/d
    w = np.array([[1, 1], [1, -1]])/np.sqrt(2)
    W = reduce(np.kron, [w]*n)
    kraus = [embed(w@x@w, k, n) for x in local]
    assert_near(sum(x.T@x for x in kraus), np.eye(d))
    assert_near(sum(x.T@f@x for x in kraus), (1-p)*f)
    for x in kraus:
        assert_near(f@x@(np.eye(d)-f), 0)
        t, s = np.nonzero(abs(W@x@W) > 1e-10)
        assert np.all((t & s) == s)
    rho = (np.eye(d)-f)/(d-1)
    change = sum(x@rho@x.T for x in kraus)-rho
    # Disturbance equals the strictly moved ground population in this example.
    assert abs(abs(np.linalg.eigvalsh(change)).sum()/2-p*(d//2-1)/(d-1)) < 1e-10
    # One bath qubit. Basis order |site,bath>.
    u = np.eye(4)
    u[np.ix_([0, 3], [0, 3])] = [
        [np.sqrt(1-p), -np.sqrt(p)], [np.sqrt(p), np.sqrt(1-p)]]
    assert_near(u.T@u, np.eye(4))
    for b in (0, 1):
        assert_near(u[b::2, ::2], local[b])
    for blank in (0, 1):
        energy = np.diag([blank, blank+.5, 0, .5])
        assert abs(np.linalg.norm(energy@u-u@energy, ord=2)**2-p/4) < 1e-10


def compare_terms():
    # Fixed states in the sign basis: source 01, target 11.
    w = np.array([[1, 1], [1, -1]])/np.sqrt(2)
    W = np.kron(w, w)
    P = np.ones((4, 4))/4
    V = W[:, [0, 1, 3, 2]]@W.T
    H = 4*np.eye(4)+P
    rho = (np.eye(4)-P)/3
    K = np.diag(np.arange(4))
    Y = H-K
    assert_near(V@K@V.T+V@Y@V.T, H)
    assert_near(V@rho@V.T, rho)
    assert np.linalg.norm(V@K@V.T-K) > .1
    unit = np.outer(W[:, 3], W[:, 1])
    assert abs(W[:, 3]@unit@W[:, 1]-1) < 1e-10
    # Every product is in the span of the indicated units.
    units = [np.outer(W[:, j], W[:, i]) for i, j in product(range(4), repeat=2)
             if (i & j) == i]
    assert len(units) == 9
    assert all(abs(W[:, 3]@V@x@V.T@W[:, 1]) < 1e-10 for x in units)


def check_fibres(rng):
    for _ in range(50):
        a, b, m = 4, 5, 3
        mask = rng.integers(2, size=(a, b)).astype(bool)
        P = np.diag(mask.ravel().astype(float))
        order = (~mask[None, :, :] | mask[:, None, :]).all(2)
        A = rng.normal(size=(m, a, a)) + 1j*rng.normal(size=(m, a, a))
        for projected in (False, True):
            M = A*order if projected else A
            leakage = sum(np.linalg.norm((np.eye(a*b)-P)@np.kron(x, np.eye(b))@P)**2
                          for x in M)
            predicted = sum(np.linalg.norm(M[:, j, i])**2 * (mask[i] & ~mask[j]).sum()
                            for i, j in product(range(a), repeat=2))
            assert abs(leakage-predicted) < 1e-9
        # Random classical stochastic kernel, implemented by measured matrix units.
        K = rng.random((a, a))*order
        K /= K.sum(axis=0)
        p = rng.random(a)
        p /= p.sum()
        shift = (K@p-p)@mask
        assert np.all(shift >= -1e-12)
        for i, j in product(range(a), repeat=2):
            assert np.all(shift[mask[j] & ~mask[i]] >= K[j, i]*p[i]-1e-12)


if __name__ == "__main__":
    for n in range(2, 6):
        for k in range(n):
            for p in (0, .1, .5, .77, 1):
                check_channel(p, k, n)
    compare_terms()
    check_fibres(np.random.default_rng(19947))
    print("70 legal channels, 140 sharp energy comparisons, 50 sectors and fixed-data alternatives")
