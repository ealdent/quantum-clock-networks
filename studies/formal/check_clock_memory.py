"""Two internal observers on a stationary ring. No conditioning on success.

First build local pointer matrices, trace the remaining clocks, and measure
the two registers directly. Then, at N=3, keep the entire product basis
and apply the Hamiltonian, including all the incorrect clock words.
"""
from itertools import product
from math import sqrt

import numpy as np
from scipy.linalg import block_diag

from check_clock_adjacent import forecast, matrix, original, trace
from check_clock_graph import OFF, code, ring, upward, words
from check_clock_order import state
from check_clock_token import laplacian
from check_clock_wall import broken


def close(a, b, tol=5e-12):
    np.testing.assert_allclose(a, b, rtol=0, atol=tol)


def choice(p):
    return np.sqrt([1-p, p])


def front(p):
    # Order: unwritten, positive, negative. Allow a complex ready amplitude.
    return np.array([sqrt(1-p), 1j*sqrt(p), 0])


def pointer(n, q, side):
    unit = np.eye(5*q)
    swap = np.array([[1, 0, 0], [0, 0, 1], [0, 1, 0]])
    tests, blocks = [], []
    for k, cs in enumerate(original(n)):
        a = matrix(n, q, side, k, cs)
        tests.append(a)
        blocks.append((np.kron(np.eye(3), unit+a)+np.kron(swap, unit-a))/2)
    gate = block_diag(*blocks)
    close(gate.conj().T, gate)
    close(gate@gate, np.eye(len(gate)))
    return gate, tests


def local(gate, axis, n, q, ready):
    """Compute each memory effect from the six-dimensional pointer unitary."""
    d = 5*q
    ket = np.kron(choice(axis), front(ready))
    amp = (gate @ np.kron(ket[:, None], np.eye(d))).reshape(6, d, d)
    effects = amp.conj().transpose(0, 2, 1) @ amp
    close(effects.sum(axis=0), np.eye(d))
    return effects


def joint(rho, left, right):
    d = left.shape[1]
    x = left[:, rho.col//d, rho.row//d]
    y = right[:, rho.col % d, rho.row % d]
    obs = (x*rho.data)@y.T
    close(obs.imag, 0)
    close(obs.sum(), 1)
    return obs.real.reshape(2, 3, 2, 3).transpose(0, 2, 1, 3)


def expectation(rho, a, b):
    d = len(a)
    value = rho.data @ (a[rho.col//d, rho.row//d] * b[rho.col % d, rho.row % d])
    close(value.imag, 0)
    return value.real


def table(rho, a, b, r, s):
    # Independent prediction from the original single-site tests.
    u = np.eye(len(a))
    x, y = expectation(rho, a, u), expectation(rho, u, b)
    g = expectation(rho, a, b)
    return np.array([[((1-r)*(1-s) if not i and not j else
                        s*(1-r)*(1+j*y)/2 if not i else
                        r*(1-s)*(1+i*x)/2 if not j else
                        r*s*(1+i*x+j*y+i*j*g)/4)
                      for j in [0, 1, -1]] for i in [0, 1, -1]])


def records(n, q, r, s):
    (ga, a), (gb, b) = (pointer(n, q, j) for j in (0, 1))
    psi = state(n, q)
    labels = np.array([0, 1, -1])
    for site in range(n):
        rho = trace(psi, n, q, site, False)
        both = np.array([[table(rho, x, y, r, s) for y in b] for x in a])
        for p, t in [(.5, .5), (.33, .68), *product((0, 1), repeat=2)]:
            law = joint(rho, local(ga, p, n, q, r), local(gb, t, n, q, s))
            mass = np.outer(choice(p)**2, choice(t)**2)
            close(law.sum(axis=(2, 3)), mass)
            close(law, mass[:, :, None, None]*both)
            close(law[:, :, 1:, 1:].sum(axis=(2, 3)), mass*r*s)
            if (p, t) == (.5, .5):
                seen = 4*law
                close(seen.sum(axis=2)[0], seen.sum(axis=2)[1])
                close(seen.sum(axis=3)[:, 0], seen.sum(axis=3)[:, 1])
                # A shared *setting-dependent* draw of the response pair.
                sampler = seen.reshape(2, 2, 9)
                close(sampler.sum(axis=-1), 1)
                mean = sampler @ np.kron(labels, labels)
                close(mean, labels @ seen @ labels)
                score = mean.sum()-2*mean[1, 1]
                close(score, r*s*forecast(n, original(n), 1))
                if site == 0:
                    reference = seen
                close(seen, reference)
    print(f"n={n} q={q} bonds={n} completion=({r:g},{s:g}) all-trial S={score:.9f}")
    if n == 6 and r == s == .995:
        close(score, 15404789/7680000)
        print("  Settings 11 with both axes fixed, outcomes blank / + / -")
        for row in reference[1, 1]:
            print("  "+" ".join(f"{x:.9f}" for x in row))


def network(n, q):
    """Clock operator with the wall count, including multiple walls."""
    graph = ring(n)
    rows = words(graph, (0,))
    tags = {x: tuple(map(int, code(x))) for x in rows}
    dim = (5*q,)*n

    def key(x, colors):
        return np.ravel_multi_index(tuple(q*y+c for y, c in zip(tags[x], colors)), dim)

    penalty = np.empty(np.prod(dim))
    links = []
    for paint in product(range(q), repeat=n):
        defects = set(broken(paint, q))
        for x in rows:
            k = key(x, paint)
            count = len(defects)
            for i, row in enumerate(x):
                if row is OFF:
                    continue
                valid = sum(z is not OFF for z in row[0]) == int(i not in defects)
                for slot, j in enumerate(graph[i]):
                    sees = row[0][slot] is not OFF
                    valid &= (not sees if x[j] is OFF else
                              sees == (x[j][0][1-slot] is OFF))
                count += int(not valid)
            penalty[k] = count
            for i, y in upward(graph, x, (0,)*n):
                parents = sum(v is not OFF for v in y[i][0])
                if parents == int(i not in defects):
                    links.append((k, key(y, paint)))
            for i in defects:
                j = (i+1) % n
                if j not in defects and x[i] is x[j] is OFF:
                    moved = list(paint)
                    moved[j] = (paint[i]+1) % q
                    links.append((k, key(x, moved)))
    h = laplacian(len(penalty), links, penalty)
    assert penalty.min() == 1 and h.shape == ((5*q)**n,)*2
    return h


def apply(w, a, *axes):
    to = tuple(range(len(axes)))
    v = np.moveaxis(w, axes, to)
    u = a @ v.reshape(a.shape[1], -1)
    return np.moveaxis(u.reshape(v.shape), to, axes)


def budget(p):
    v = np.sqrt(p)
    return ((v-v[::-1])**2+(v-v[:, ::-1])**2).sum()/4


def full():
    n, q = 3, 2
    d = q*5
    h = network(n, q)
    assert h.shape == (1000, 1000)
    gates = [pointer(n, q, j)[0] for j in (0, 1)]
    r, s = .81, .73
    rng = np.random.default_rng(70251)
    base = np.zeros((d,)*n, complex)
    for z, amp in state(n, q).items():
        base[tuple(q*z[j % 2][0][j//2]+z[j % 2][1][j//2] for j in range(n))] = amp
    close(h @ base.ravel(), base.ravel())

    def dress(w):
        return apply(apply(w, gates[0], 0, 2), gates[1], 1, 3)

    def prepare(p):
        # Any joint law, with the four nonnegative square root amplitudes.
        m = np.einsum("ij,a,b->iajb", np.sqrt(p), front(r), front(s)).reshape(6, 6)
        return dress(np.multiply.outer(m, base))

    def pin(choice_prob, ready):
        v = np.kron(choice(choice_prob), front(ready))
        return np.eye(6)-np.outer(v, v.conj())

    def action(w, p=.5, t=.5):
        u = dress(w)
        v = apply(u, h, 2, 3, 4)+apply(u, pin(p, r), 0)+apply(u, pin(t, s), 1)
        return dress(v)

    def switch(w, side, bit):
        # The real symmetric reflections used in the two control proofs.
        a = np.array([[1, 1], [1, -1]])/sqrt(2)
        if bit:
            a = a[::-1, ::-1]
        g = gates[side]
        control = g @ np.kron(a, np.eye(3*d)) @ g
        return apply(w, control, side, side+2)

    def expense(w):
        return np.vdot(w, action(w)-w)

    def measured(w):
        return (abs(w.reshape(2, 3, 2, 3, -1))**2).sum(axis=(1, 3, 4))

    def random_wave():
        x = rng.normal(size=(6, 6, d, d, d, 2))
        z = x[..., 0]+1j*x[..., 1]
        return z/np.linalg.norm(z)

    def product_law(p, t):
        return np.outer([1-p, p], [1-t, t])

    steady = prepare(product_law(.5, .5))
    close(action(steady), steady)
    for k, l in product((0, 1), repeat=2):
        first = switch(steady, 0, k)
        both = switch(first, 1, l)
        close(both, switch(switch(steady, 1, l), 0, k))
        close(both, prepare(product_law(k, l)))
        close(action(both, k, l), both)
        close([expense(first), expense(both)], [.5, 1])
    for _ in range(12):
        w, v = random_wave(), random_wave()
        close(dress(dress(w)), w)
        close(np.vdot(v, action(w)), np.vdot(action(v), w))
        assert expense(w).real >= budget(measured(w))-1e-12
        close(switch(switch(w, 0, 1), 1, 0), switch(switch(w, 1, 0), 0, 1))
        for p in [np.eye(2)/2, rng.dirichlet(np.ones(4)).reshape(2, 2),
                  product_law(*rng.random(2))]:
            z = prepare(p)
            close(measured(z), p)
            close(expense(z), budget(p))
            phase = np.exp(1j*rng.normal(size=(2, 2)))
            u = (z.reshape(2, 3, 2, 3, -1)*phase[:, None, :, None, None]).reshape(w.shape)
            close(measured(u), p)
            assert expense(u).real >= budget(p)-1e-12
    print(f"full n={n} q={q} amplitudes={steady.size} H fair=1 one switch=1.5 both=2")
    print("Fixed-field minimum verified for product, correlated and deterministic choices.")


if __name__ == "__main__":
    for parameters in [(3, 2, 0, 1), (4, 3, .6, .83), (5, 2, 1, .9),
                       (6, 4, .995, .995), (6, 5, 1, 1), (7, 3, 1, 1), (8, 6, 1, 1)]:
        records(*parameters)
    full()
