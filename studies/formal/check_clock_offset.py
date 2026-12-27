"""Internal control of a relative clock reading with two private sources.

Construct the preparation matrix on every flag sector at small d. Also
test the gates, source filters and readout on the clock ladders through
d = 12. The unused energy coordinates at d = 2 test the gate extensions.
"""
from math import sqrt

import numpy as np
from scipy.linalg import block_diag

from check_clock_witness import close, find_levels, fourier, operator, sq


# a, b, stored. Binary order deliberately includes the forbidden sectors.
WORDS = list(np.ndindex(2, 2, 2))
ALLOWED = [0, 4, 2, 6, 7]
EDGES = [(0, 4), (0, 2), (2, 6), (4, 6), (6, 7)]


def profile():
    L = np.zeros((5, 5))
    L[0, 0] = 1
    for i, j in EDGES:
        e = np.eye(5)[ALLOWED.index(i)]-np.eye(5)[ALLOWED.index(j)]
        L += np.outer(e, e)
    values, vectors = np.linalg.eigh(L)
    t = values[0]
    assert .133801737490 <= t <= .133801737491
    close(t**3-8*t**2+16*t, 2)
    a = 3-t
    c = (2-t)*a-2
    close(2*vectors[:, 0]/vectors[0, 0], [2, a, a, c, c/(1-t)])
    return t, vectors[:, 0]


def pin(psi):
    return np.eye(len(psi))-np.outer(psi, psi.conj())


def offsets(d, n):
    w = np.zeros((d, n, n), dtype=complex)
    i = np.arange(d)
    w[:, i, i] = fourier(d)
    return w.reshape(d, -1)


def comparison(d, w):
    I = np.eye(d)
    # Cyclic shift on a separate pointer. Use the identity on the complement.
    return np.eye(w.shape[1]*d) + sum(
        np.kron(np.outer(v, v.conj()), np.roll(I, i, axis=0)-I)
        for i, v in enumerate(w))


def actions(d, n, w, x, y, write):
    z = np.exp(2j*np.pi*np.arange(d)/d)
    left = np.diag(np.r_[z**x, np.ones(n-d)])
    right = np.diag(np.r_[z**(-y), np.ones(n-d)])
    A = np.kron(left, np.eye(n*d))
    B = np.kron(np.kron(np.eye(n), right), np.eye(d))
    close(A @ B, B @ A)
    gates = [A, B, A, B, write]
    I = np.eye(len(A))
    H = np.zeros((8*len(A),)*2, dtype=complex)
    Q = np.eye(8)
    # Independent read and write registers. Each edge contributes R*R.
    for (i, j), U in zip(EDGES, gates):
        R = np.kron(Q[j], I)-np.kron(Q[i], U)
        H += R.conj().T @ R
    initial = np.kron(w[0], np.eye(d)[0])
    for i in range(8):
        if i == 0 or i not in ALLOWED:
            P = np.outer(Q[i], Q[i])
            H += np.kron(P, pin(initial) if i == 0 else I)
    return H, gates


def propagate(gates, v, r):
    out = np.zeros((8, v.size), dtype=complex)
    out[0] = v
    for (i, j), U in zip(EDGES, gates):
        w = U @ out[i]
        if j == 6 and sq(out[j]) > .5:
            close(out[j], w)
        out[j] = w
    out[ALLOWED] *= r[:, None]
    return out.ravel()


def sectors(H, labels):
    close(H, H.conj().T)
    close(H*(labels[:, None]-labels[None, :]), 0.)
    ev = []
    for i in np.unique(labels):
        keep = labels == i
        ev.extend(np.linalg.eigvalsh(H[np.ix_(keep, keep)]))
    return np.sort(ev)


def private(i, S, m):
    d = len(S)
    active = np.diag([float(l[i] == 0) for l in WORDS])
    op = np.kron(S, np.eye(d)) if i == 0 else np.kron(np.eye(d), S)
    return np.kron(op, np.kron(active, np.eye(m)))


def spectrum(d, n, rng, delta):
    t, r = profile()
    m = n*n*d
    w = offsets(d, n)
    W = comparison(d, w)
    close(W.conj().T @ W, np.eye(m))
    h, right, wrong = [], [], []
    for x, y in np.ndindex(d, d):
        H, gates = actions(d, n, w, x, y, W)
        h.append(H)
        u = propagate(gates, np.kron(w[0], np.eye(d)[0]), np.ones(5)/sqrt(5))
        v = propagate(gates, np.kron(w[0], np.eye(d)[1]), r)
        right.append(u[:, None])
        wrong.append(v[:, None])
    K = block_diag(*h)
    V, Z = block_diag(*right), block_diag(*wrong)
    close(V.conj().T @ V, np.eye(d*d))
    close(K @ V, 0.)
    close(V.conj().T @ Z, 0.)
    close(K @ Z, t*Z)
    # One extra energy at each side when n > d.
    a, b = np.arange(n), np.arange(n)
    a = np.where(a < d, d-1-a, d)
    counts = np.repeat((a[:, None]+b[None, :]).ravel(), d)
    levels = np.tile(counts, 8*d*d)
    energies = 2*(d-1)+delta*levels
    bare = sectors(K, levels)
    close(bare[:d*d], 0.)
    close(bare[d*d], t)
    for i in range(2):
        M = operator(d, rng)
        U = np.kron(M, np.eye(d)) if i == 0 else np.kron(np.eye(d), M)
        close(V.conj().T @ private(i, M, m) @ V, 2*U/5)
    for f, g in [(operator(d, rng)[:, 0], operator(d, rng)[:, 0]),
                 (np.eye(d)[1], np.eye(d)[0])]:
        law = K + private(0, pin(f), m) + private(1, pin(g), m)
        ev = sectors(law, levels)
        close(ev[:2], [0., t])
        p = np.kron(f, g)
        u, v = V @ p, Z @ p
        close(law @ u, 0.)
        close(law @ v, t*v)
        close(energies*u, (d-1)*(2+delta)*u)
        close([sq(u), sq(v)], [1., 1.])
        close(np.vdot(u, v), 0.)
        close(np.vdot(v, law @ v), t)
        # Both sources and all other factors retained, including the invalid flags.
        test = rng.normal(size=len(u))+1j*rng.normal(size=len(u))
        test /= np.linalg.norm(test)
        assert np.vdot(test, law @ test).real >= t*(1-abs(np.vdot(u, test))**2)
    print(f"d={d}  ladder width={n}  matrix={len(K)}  common kernel={d*d}  "
          f"selected kernel=1  gap={t:.12f}")

def table(d, rng):
    w = offsets(d, d)
    phi, psi = operator(d, rng)[:, 0], operator(d, rng)[:, 0]
    z = np.exp(2j*np.pi*np.arange(d)/d)
    X = np.eye(d)
    prob = np.zeros((d, d, 8, d))
    kernels = np.zeros_like(prob)
    for x, y in np.ndindex(d, d):
        a = (z**x)[:, None]
        b = (z**(-y))[None, :]
        base = w[0].reshape(d, d)
        pair = (a*base*b).ravel()
        close(pair, w[(x-y) % d])
        # Measure both time bases to check the sign of the difference.
        p = abs(fourier(d).conj().T @ pair.reshape(d, d) @ fourier(d))**2
        close(p, np.roll(X, x-y, axis=0)/d)
        # Apply the comparison as a sum of projectors without building a d³ square.
        pointer = np.outer(pair, X[0])
        record = pointer.copy()
        for j, v in enumerate(w):
            proj = np.outer(v, v.conj() @ pointer)
            record += np.roll(proj, j, axis=1)-proj
        close(record, np.outer(pair, X[(x-y) % d]))
        cells = [np.outer(u.ravel(), X[0]) for u in (base, a*base, base*b)]
        rows = np.array(cells+[pointer, record])
        kernels[x, y, ALLOWED] = (abs(rows)**2).sum(axis=1)/5
        prob[x, y, ALLOWED] = (abs(phi[x]*psi[y]*rows)**2).sum(axis=1)/5
    target = np.outer(abs(phi)**2, abs(psi)**2)
    close(prob.sum(axis=(2, 3)), target)
    close(prob[:, :, ALLOWED].sum(axis=3), np.repeat(target[:, :, None], 5, axis=2)/5)
    close(prob[:, :, [1, 3, 5]], 0.)
    done = prob[:, :, 7].sum(axis=0)
    recovered = np.array([sum(done[y, (x-y) % d] for y in range(d)) for x in range(d)])
    close(recovered, abs(phi)**2/5)
    close(kernels[:, :, 7].mean(axis=1), 1/(5*d))
    for x, y in np.ndindex(d, d):
        close(kernels[x, y, 7], X[(x-y) % d]/5)
        close(prob[x, y]/target[x, y], kernels[x, y])
    for b in [0., .125, .5, .94, 1.]:
        prob_y = (1-b)/d+b*X[1]
        hidden = np.einsum("xym,y->xm", kernels[:, :, 7], prob_y)
        public = sum(prob_y[y]*np.roll(kernels[:, y, 7], y, axis=1) for y in range(d))
        for distribution, dist in [(hidden, b/5), (public, .2)]:
            close(distribution.sum(axis=1), .2)
            tv = abs(distribution[:, None, :]-distribution[None, :, :]).sum(axis=2)/2
            close(tv, dist*(1-X))
    if d == 6:
        print(f"force x=4 y=1  stored m=3: {kernels[4, 1, 7, 3]:.6f}  "
              f"hidden uniform y: {kernels[4, :, 7, 3].mean():.6f}  "
              f"read y and m: {kernels[4, :, 7].sum()/d:.6f}")


if __name__ == "__main__":
    rng = np.random.default_rng(64350)
    delta = find_levels(6, 4)
    spectrum(2, 3, rng, delta)
    spectrum(3, 3, rng, delta)
    for d in range(2, 13):
        table(d, rng)
    print("PASS: all flags, private compression, forcing, decoding and total variation (d=2..12)")
