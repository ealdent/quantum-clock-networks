"""Read the comparison coherently, without discarding unfinished trials.

Trace explicit clock states down to the last flag and pointer. For a
uniform input, construct independent primal and dual certificates for
guessing the label. For a pair of forced labels, diagonalize the state
difference directly. Finally solve for the entire space of commuting
operators confined to these two registers on small devices.
"""
from math import sqrt

import numpy as np

from check_clock_offset import (ALLOWED, actions, close, comparison, offsets,
                                operator, propagate)


def project(u):
    return np.outer(u, u.conj())


def states(d):
    """Keep both source labels fixed. Trace the banks and the first two flags."""
    w = offsets(d, d)
    eye = np.eye(d)
    window = 2*d
    reduced = np.empty((d, d, window, window), dtype=complex)
    for x, y in np.ndindex(d, d):
        k = (x-y) % d
        bank = [w[0], w[x], w[-y], w[k], w[k]]
        v = np.zeros((8, d*d, d), dtype=complex)
        v[ALLOWED] = [np.outer(u, eye[j]) for u, j in zip(bank, [0, 0, 0, 0, k])]
        local = v.reshape(4, 2, d*d, d).transpose(1, 3, 0, 2).reshape(window, -1)/sqrt(5)
        reduced[x, y] = local @ local.conj().T
        close(np.trace(reduced[x, y]), 1.)
    # The two dials are not part of this detector, so tracing an arbitrary
    # second source gives exactly a mixture over its label probabilities.
    close(reduced.mean(axis=1), np.broadcast_to(reduced[0].mean(axis=0), reduced[:, 0].shape))
    return reduced


def positive(matrices):
    assert np.min(np.linalg.eigvalsh(matrices)) >= -5e-12


def discrimination(d, reduced, eta):
    eye = np.eye(2*d)
    ready = eye[0]
    sign = np.diag(np.repeat([-1., 1.], d))
    data = ((1+eta)*reduced+(1-eta)*(sign @ reduced @ sign))/2
    close(data.diagonal(axis1=-2, axis2=-1), reduced.diagonal(axis1=-2, axis2=-1))
    signal = data[:, 0]
    W = (eye[d:]+eta*ready).T
    common = (4-eta**2)*project(ready)
    close(signal, np.stack([(common+project(w))/5 for w in W.T]))
    # Polar factor of the signal matrix. Complete the unused subspace uniformly.
    U, s, Vh = np.linalg.svd(W, full_matrices=False)
    axes = U @ Vh
    length = sqrt(1+d*eta**2)
    close(s, [length]+[1.]*(d-1))
    close(axes.T, eye[d:]+eta/length*ready-(1-1/length)/d*eye[d:].sum(axis=0))
    rest = (eye-axes @ axes.T)/d
    effects = np.stack([project(a)+rest for a in axes.T])
    positive(effects)
    close(effects.sum(axis=0), eye)
    # Dual Y dominates each prior-weighted state. Its trace bounds every POVM.
    dual = (common+s.mean()*(U*s) @ U.T)/(5*d)
    positive(dual-signal/d)
    optimum = ((4-eta**2)/d+((d-1+length)/d)**2)/5
    close(np.trace(dual), optimum)
    favorite = d//2
    for b in [0., .125, .5, 1.]:
        actual = ((1-b)*data.mean(axis=1)+b*data[:, favorite])
        actual = np.roll(actual, -favorite, axis=0)
        mixed = (1-b)*signal.mean(axis=0)/d + b*dual
        positive(mixed-actual/d)
        table = np.einsum("aij,bji->ab", actual, effects).real
        close(table.sum(axis=1), 1.)
        close(np.trace(table)/d, np.trace(mixed))
        close(np.trace(mixed), (1-b)/d+b*optimum)
        # Optimize the event for a pair separately. This measurement may
        # exploit the promise that only two named inputs are possible.
        i, j = 0, d-1
        vals, vec = np.linalg.eigh(actual[i]-actual[j])
        factor = sqrt(1+2*eta**2)
        tv = b*factor/5
        close(vals, [-tv]+[0.]*(2*d-2)+[tv])
        plus = ((1/factor+1)*W[:, i]+(1/factor-1)*W[:, j])/2
        minus = ((1/factor-1)*W[:, i]+(1/factor+1)*W[:, j])/2
        close(actual[i]-actual[j], tv*(project(plus)-project(minus)))
        if b:
            close(project(vec[:, -1]), project(plus))
        close(np.max(abs(actual[i].diagonal()-actual[j].diagonal())), b/5)
    if d == 6:
        print(f"eta={eta:.2f}  six equally likely inputs {optimum:.10f}  "
              f"binary separation {factor/5:.10f}")
    return effects


def commutant(d, n, reduced, rng):
    """Arrange local coordinates last. All hidden-index blocks must commute.

    Source terms act as identity on the last flag and pointer, so every
    private control drops out. Check the simultaneous equations on every
    fixed-source block of the common law including forbidden flag words.
    """
    w = offsets(d, n)
    write = comparison(d, w)
    K = []
    for x, y in np.ndindex(d, d):
        H, gates = actions(d, n, w, x, y, write)
        u = propagate(gates, np.kron(w[0], np.eye(d)[0]), np.ones(5)/sqrt(5))
        rows = u.reshape(4, 2, n*n, d).transpose(1, 3, 0, 2).reshape(2*d, -1)
        close(rows @ rows.conj().T, reduced[x, y])
        shaped = H.reshape((4, 2, n*n, d)*2).transpose(0, 2, 4, 6, 1, 3, 5, 7)
        K.append(shaped.reshape(-1, 2*d, 2*d))
    K = np.concatenate(K)
    I = np.eye(2*d)
    close(K @ I, I @ K)
    # Row span of all environmental blocks. The singular vectors give a
    # compact basis on which to solve the simultaneous commutator equations.
    _, s, Vh = np.linalg.svd(K.reshape(len(K), -1), full_matrices=False)
    basis = Vh[s > 1e-9].reshape(-1, 2*d, 2*d)
    system = np.vstack([np.kron(H, I)-np.kron(I, H.T) for H in basis])
    _, u, V = np.linalg.svd(system, full_matrices=False)
    nullity = int((u < 1e-9).sum())
    assert nullity == 1
    close(abs(np.trace(V[-1].reshape(2*d, 2*d))), sqrt(2*d))
    X = operator(2*d, rng)
    Q = project(X[:, 0])
    assert np.linalg.norm(K @ Q-Q @ K) > .1
    free = np.kron(np.diag(rng.uniform(size=4*n*n)), I)
    local = np.kron(np.eye(4*n*n), Q)
    close(free @ local, local @ free)
    print(f"d={d}  local operator dimension {4*d*d}  commuting dimension {nullity}")


if __name__ == "__main__":
    rng = np.random.default_rng(7187)
    for d in range(2, 13):
        reduced = states(d)
        for eta in [0., .25, .5, .75, 1.]:
            discrimination(d, reduced, eta)
        if d <= 3:
            commutant(d, 3, reduced, rng)
    print("PASS: physical reduction, optimal detection and invariant effects for the comparison")
