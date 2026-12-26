"""Which energy spectra can carry the correlation to a later preparation?

Direct matrix calculation for the sequential source and the two local
measurement sites. Energies are integers here so matching is exact.
"""
from itertools import combinations, product

import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions to check the carrier witness")


def same(a, b):
    np.testing.assert_allclose(a, b, rtol=0, atol=3e-12)


def pinch(x, e):
    return x * (e[:, None] == e[None, :])


def spectra(h):
    first = np.add.outer(h, h).ravel()
    return first, np.subtract.outer(first, first).ravel()


def both(d):
    return np.arange(d)*(d+1)


def required_count(h, memory):
    totals = np.add.outer(2*h, np.unique(memory)).ravel()
    return np.unique(totals, return_counts=True)[1].max()


def target(d):
    v = np.eye(d).ravel()/np.sqrt(d)
    return np.outer(np.kron(v, v), np.kron(v, v))


def emit(prefix, gate):
    # Index order (clock, memory) then memory -> (meter, environment).
    dim, n = gate.shape[1], gate.shape[0]
    same(np.einsum("ibk,jbk->ij", gate, gate.conj()), np.eye(n))
    out = np.einsum("aicj,ibk,jdk->abcd", prefix.reshape(dim, n, dim, n),
                    gate, gate.conj(), optimize=True)
    out = out.reshape(dim*dim, dim*dim)
    same(out.trace(), 1)
    return out


def build(h, memory):
    d, n = len(h), len(memory)
    a, full = spectra(h)
    totals = np.add.outer(2*h, memory)
    t = next(c for c in totals[0] if np.all((totals == c).any(axis=1)))
    ids = np.argmax(totals == t, axis=1)
    prefix = np.zeros((d*d, n))
    prefix[both(d), ids] = 1/np.sqrt(d)
    rho = np.outer(prefix, prefix)
    same(pinch(rho, np.add.outer(a, memory).ravel()), rho)
    # Unused memory states receive separate flags even for degenerate energy.
    tags = [[(m+2*e, -1 if j in ids else j) for e in h] for j, m in enumerate(memory)]
    labels = sorted(set(sum(tags, [])))
    drain = np.array([x for x, _ in labels])
    gate = np.zeros((n, d*d, len(drain)))
    for row, tag in enumerate(tags):
        gate[row, both(d), [labels.index(x) for x in tag]] = 1/np.sqrt(d)
    same(gate*(drain[None, None, :]-a[None, :, None]-memory[:, None, None]), 0)
    out = emit(rho, gate)
    same(out, pinch(target(d), full))
    return out


def measured(rho, h):
    # Change from clock-then-meter to Lina-then-Max wire order.
    d = len(h)
    dim = d*d
    idx = np.arange(dim*dim).reshape([d]*4).transpose(0, 2, 1, 3).ravel()
    state = rho[np.ix_(idx, idx)]
    p = state.diagonal().reshape(dim, dim)
    q = p[both(d), both(d)].sum().real
    score = q
    levels = np.subtract.outer(h, h).ravel()
    for x, y in combinations(both(d), 2):
        votes = []
        for z in (1, 1j):
            m = np.zeros((dim, dim), complex)
            m[x, y], m[y, x] = z, np.conj(z)
            effects = [(np.eye(dim)+s*m)/2 for s in (1, -1)]
            for f in effects:
                same(pinch(f, levels), f)
                assert np.linalg.eigvalsh(f)[0] >= -1e-12
            prob = np.array([np.einsum("ij,ji->", state, np.kron(a, b))
                             for a, b in product(effects, repeat=2)])
            same(prob.imag, 0)
            same(prob.sum(), 1)
            assert prob.real.min() >= -1e-12
            votes.append(prob.real @ [1, -1, -1, 1])
        score += (votes[0]-votes[1])/2
    ids = both(d)*(dim+1)
    direct = rho[np.ix_(ids, ids)]
    same(score, direct.sum())
    same(q, direct.trace())
    return np.array([q, score])


def randomized(h, memory, rng):
    a, _ = spectra(h)
    dim, n = len(a), len(memory)
    levels = np.add.outer(a, memory).ravel()

    def gaussian(shape):
        return rng.normal(size=shape)+1j*rng.normal(size=shape)

    x = gaussian((dim*n, 4))
    rho = pinch(x @ x.conj().T, levels)
    # No energy constraint on this second channel.
    v = np.linalg.qr(gaussian((dim*2, n)))[0].T.reshape(n, dim, 2)
    out = emit(rho/rho.trace(), v)
    q, score = measured(out, h)
    assert score <= q*required_count(h, memory)+3e-12


def main():
    rng = np.random.default_rng(80045)
    for levels in ([0, 1], [0, 1, 3], [0, 1, 4, 6]):
        h = np.array(levels)
        d = len(h)
        good = 2*(max(h)-h)
        for memory in (good, np.append(good[::-1]+7, [7, -1])):
            assert required_count(h, memory) == d
            out = build(h, memory)
            same(measured(out, h), [1/d, 1])
            same(measured(target(d), h), [1/d, 1])
        for _ in range(12):
            randomized(h, rng.integers(-3, 10, d+1), rng)
        print(f"d = {d}: reflected and padded memory reproduce the complete pinched state")
    h = np.array([0, 1, 3])
    bad, good = 2*h, 6-2*h
    gaps = lambda x: set(np.subtract.outer(x, x).ravel())
    assert gaps(good) == gaps(bad)
    assert required_count(h, bad) == 2 and required_count(h, good) == 3
    print("36 random stationary inputs and unconstrained second channels respect the bound")
    print("Same gaps, unequal capacity: [0, 2, 6] carries 2 alternatives; [0, 4, 6] carries 3")


if __name__ == "__main__":
    main()
