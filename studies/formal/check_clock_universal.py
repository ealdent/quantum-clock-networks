"""One conserved detector under multiple physical source replacements.

Obtain the five legal cells from the eight-word propagation operators.
Compute the entire simultaneous commutant on that invariant subspace,
including a resonant reference. Compare with graph components and test
the sharp probability bound, residual and a small-amplitude control.
"""
from math import sqrt

import numpy as np
from scipy.sparse import block_diag, csr_matrix, diags
from scipy.sparse.csgraph import connected_components

from check_clock_apparatus import invariant
from check_clock_offset import (ALLOWED, EDGES, WORDS, actions, close, comparison,
                                offsets, operator, pin, private, propagate)


def graph():
    g = np.zeros((5, 5))
    for x, y in EDGES:
        v = np.eye(5)[ALLOWED.index(x)]-np.eye(5)[ALLOWED.index(y)]
        g += np.outer(v, v)
    return g


def pins(a, b):
    d = len(a)
    A, B = np.kron(pin(a), np.eye(d)), np.kron(np.eye(d), pin(b))
    return A, B


def reduced(a, b):
    d = len(a)
    ready = np.array([WORDS[l][:2] for l in ALLOWED]).T == 0
    return np.kron(np.eye(d*d), graph())+sum(
        np.kron(p, np.diag(k)) for p, k in zip(pins(a, b), ready))


def physical(d, samples):
    """Use energy labels 0 through d-1 and, for d=2, an unused energy."""
    n = 3
    m = n*n*d
    w = offsets(d, n)
    write = comparison(d, w)
    terms, cells = [], []
    for x, y in np.ndindex(d, d):
        H, gates = actions(d, n, w, x, y, write)
        terms.append(csr_matrix(H))
        v = propagate(gates, np.kron(w[0], np.eye(d)[0]), np.ones(5))
        cells.append(csr_matrix(v[:, None]*np.repeat(np.eye(8)[:, ALLOWED], m, axis=0)))
    V = block_diag(cells, format="csr")
    close((V.conj().T @ V).toarray(), np.eye(5*d*d))
    left = np.where(np.arange(n) < d, d-1-np.arange(n), d)
    levels = np.tile(np.repeat((left[:, None]+np.arange(n)).ravel(), d), 8*d*d)
    a, delta = -.73, .2
    shared = a*block_diag(terms, format="csr")+diags(delta*(levels-(d-1)))
    for u, v in samples:
        full = shared+a*sum(csr_matrix(private(j, pin(b), m)) for j, b in enumerate((u, v)))
        close((full @ V).toarray(), a*(V @ reduced(u, v)))
        close(np.linalg.norm(full @ (V @ np.kron(np.kron(u, v), np.ones(5)/sqrt(5)))), 0.)
    print(f"d={d}  original dimension {V.shape[0]}  legal cells {V.shape[1]}  "
          f"intertwining checked for {len(samples)} laws")


def nullity(samples, reference):
    """Solve [H,T]=0 on the legal space without imposing block structure.

    Diagonalize one joint Hamiltonian to find *all* entries it permits.
    Restrict the sum of squared remaining commutators to those entries.
    In row order the (ij,kl) element of one Gram matrix is
    (H²)_ik δ_jl + δ_ik (H²)_lj - 2 H_ik H_lj.
    """
    H0, *rest = [reduced(a, b) for a, b in samples]
    e, U = np.linalg.eigh(H0)
    energy = (e[:, None]+reference).ravel()
    i, j = np.where(abs(energy[:, None]-energy) < 1e-8)
    gram = np.zeros((len(i), len(i)), complex)
    row, col = i[:, None], j[:, None]
    for law in rest:
        # Use differences, since the baseline commutator already vanishes.
        H = np.kron(U.conj().T @ (law-H0) @ U, np.eye(len(reference)))
        G = H @ H
        gram += G[row, i]*(col == j)+(row == i)*G[j, col]-2*H[row, i]*H[j, col]
    eigen = np.linalg.eigvalsh(gram)
    assert min(eigen) >= -1e-10
    count = np.count_nonzero(eigen < 1e-9)
    assert eigen[count] > 1e-5
    return count


def vector(d, indices, rng):
    v = np.zeros(d, complex)
    v[indices] = operator(len(indices), rng)[:, 0]
    return v


def chain(d, rng):
    tests = []
    for x in range(d-1):
        tests.append((vector(d, [x, x+1], rng), vector(d, [x, x+1], rng)))
    return tests


def baseline(d):
    v = np.eye(d)
    return [(i, v[0]) for i in v]+[(v[0], j) for j in v[1:]]


def classes(samples):
    # Compute the equivalence relation directly on pairs.
    linked = sum(abs(H) for pair in samples for H in pins(*pair))
    return connected_components(csr_matrix(linked > 1e-12), directed=False)


def ranks(d, rng):
    start = baseline(d)
    single = [(vector(d, [0, 1], rng), np.eye(d)[0])]
    dense = [(vector(d, np.arange(d), rng), vector(d, np.arange(d), rng))]
    steps = chain(d, rng)
    physical(d, start+single+dense+steps)
    e = np.linalg.eigvalsh(reduced(*start[0]))
    # Two equal levels and a gap equal to the smallest positive excitation.
    R = np.array([0., 0., e[1]-e[0]])
    for ref in [np.zeros(1), R]:
        answer = []
        for extra in [[], single, dense, steps]:
            settings = start+extra
            c, _ = classes(settings)
            dimension = nullity(settings, ref)
            assert dimension == c*(5 if len(ref) == 3 else 1)
            answer.append(int(dimension))
        print(f"d={d}  reference dimension {len(ref)}  common operator dimensions "
              f"(sharp, one link, dense, chain) {answer}")


def game(d, rng):
    v = np.eye(d)
    base = baseline(d)
    # For d=6 link 0 through 4 on A and 0 through 3 on B.
    row = vector(d, np.arange(max(d-1, 1)), rng)
    col = vector(d, np.arange(max(d-2, 1)), rng)
    k = [(row, col)]
    dense = [(np.ones(d)/sqrt(d),)*2]
    for name, extra in [("sharp", []), ("partial", k), ("chain", chain(d, rng)), ("full", dense)]:
        count, label = classes(base+extra)
        expected = {"sharp": d*d, "partial": 2*min(d, 3), "chain": 1, "full": 1}
        assert count == expected[name]
        reps = np.unique(label, return_index=True)[1]
        # The optimal measurement can arbitrarily pick a member per class.
        M = np.eye(d*d)[:, reps[label]]
        close(M.sum(axis=0), 1.)
        close(np.trace(M), count)
        for pair in extra:
            for H in pins(*pair):
                close(H*(label[:, None]-label), 0.)
        # Any randomized rule taking the class as its input.
        P = rng.uniform(size=(d*d, count))
        P /= P.sum(axis=0)
        assert P[:, label].trace() <= count+1e-12
        if d == 6:
            print(f"six ticks  {name:7}  laws {len(base+extra):2}  "
                  f"classes {count:2}  best pair guess {np.trace(M)/36:.9f}")
    # A sharp detector can read directly. A full-support replacement forbids it.
    A, B = pins(*dense[0])
    high = np.kron(v[0], np.ones(d))
    assert np.linalg.norm((A+B)*(high[:, None]-high)) > .1


def errors(d, rng):
    R = np.array([0., 0., 7.])
    Q = np.array([invariant(R, rng) for _ in range(d*d)])
    r = operator(len(R), rng)[:, 0]
    m = np.einsum("i,kij,j->k", r.conj(), Q, r).real
    for r0 in range(2):
        f, g = (operator(d, rng)[:, 0] for _ in range(2))
        if r0:
            f = g = np.ones(d)/sqrt(d)
        H = reduced(f, g)
        U = np.kron(H, np.eye(len(R)))+np.kron(np.eye(len(H)), np.diag(R))
        T = block_diag([np.kron(np.eye(5), q) for q in Q], format="csr")
        a = -.68
        # The identity on the flag and exact reference commutation remove
        # the graph and the reference energy from this commutator.
        E = a*(T @ U-U @ T)
        W = np.kron(np.eye(d*d), np.kron(np.eye(5)[0], r)[:, None])
        J = sum(pins(f, g))
        close(W.conj().T @ E @ W, a*J*(m[:, None]-m))
        if d <= 4:
            eps = np.linalg.norm(E, ord=2)
            assert np.max(abs(a*J*(m[:, None]-m))) <= eps+1e-10
            if r0:
                assert np.ptp(m) <= 2*d*eps/abs(a)+1e-10
        if r0 and d == 3:
            # Every sharp test really commutes even though the flat one fails.
            assert np.linalg.norm(E) > 1e-5
            for s in baseline(d):
                D = np.kron(reduced(*s), np.eye(len(R)))
                close(T @ D, D @ T)


def weak():
    d = 6
    for x in [0., 1e-6, .02, 1/sqrt(d)]:
        f = np.r_[sqrt(1-(d-1)*x*x), np.full(d-1, x)]
        P = np.diag(np.eye(d)[0])
        eps = np.linalg.norm(P @ pin(f)-pin(f) @ P, ord=2)
        close(eps, sqrt(d-1)*x*f[0])
        print(f"six ticks  tail amplitude {x:.8f}  direct first-label test residual {eps:.9f}")


if __name__ == "__main__":
    rng = np.random.default_rng(349)
    for d in (2, 3):
        ranks(d, rng)
    for d in range(2, 13):
        game(d, rng)
        if d <= 6:
            errors(d, rng)
    weak()
    print("PASS: joint intervention tests, commutant, exact success and residual")
