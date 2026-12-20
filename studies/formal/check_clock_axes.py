"""Sign of a relative shift from three stationary pairs, ``570–578.

Build actual laboratory density matrices and a common random unitary within
each total-energy sector. For small examples also perform an independent
projection onto the permutation algebra. No Haar sampling is needed to
compute the invariant discrimination score.
"""
from functools import lru_cache, reduce
from itertools import permutations
from math import cos, pi, sin, sqrt

import numpy as np


def close(actual, expected):
    np.testing.assert_allclose(actual, expected, rtol=0, atol=2e-11)


def unitary(n, rng):
    return np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]


def apparatus(values, z, rng):
    """Match outer eigenvalues on a binary ladder and append a partner."""
    d = len(values)
    field = np.zeros(d)
    vectors = np.eye(d)
    a, b = sqrt((1 + z) / 2), sqrt((1 - z) / 2)
    for i in range(d // 2):
        j = d - 1 - i
        field[j] = 1
        vectors[np.ix_([i, j], [i, j])] = [[a, -b], [b, a]]
    left = np.repeat(field, 2)
    total = left + np.tile([0, 1], d)
    inclusion = np.eye(2*d)[:, total == 1]
    source = inclusion @ vectors @ np.diag(values) @ vectors.T @ inclusion.T
    close(np.linalg.eigvalsh(source)[-d:][::-1], values)
    close(source.trace(), 1)
    frame = np.zeros((2*d, 2*d), complex)
    for e in np.unique(total):
        ix = np.flatnonzero(total == e)
        frame[np.ix_(ix, ix)] = unitary(len(ix), rng)
    close(frame @ frame.conj().T, np.eye(2*d))
    close(total[:, None] * frame, frame * total)

    def read(t):
        phase = np.exp(1j * t * left)
        state = phase[:, None] * source * phase.conj()
        # A joint frame change can alter these marginals. Test at the source.
        delta = (state - source).reshape(d, 2, d, 2)
        close(np.trace(delta, axis1=0, axis2=2), 0)
        close(np.trace(delta, axis1=1, axis2=3), 0)
        result = frame @ state @ frame.conj().T
        close(total[:, None] * result, result)
        return result

    return read, inclusion, total


@lru_cache(None)
def permute(d, order):
    n = d**len(order)
    labels = np.arange(n).reshape((d,)*len(order))
    return np.eye(n)[labels.transpose(order).ravel()]


def invariant_score(inputs):
    """Project onto the full commutant via its Gram system.

    Use a least-squares solve since for qubit triples the antisymmetrizer
    vanishes. The trace norm gives the equal-prior Helstrom success.
    """
    m, d = len(inputs[0]), len(inputs[0][0])
    a, b = (reduce(np.kron, port) for port in inputs)
    basis = np.stack([permute(d, p).ravel() for p in permutations(range(m))], axis=1)
    v, *_ = np.linalg.lstsq(basis, (a-b).ravel(), rcond=None)
    diff = (basis @ v).reshape(a.shape)
    close(diff, diff.conj().T)
    return 0.5 + np.abs(np.linalg.eigvalsh(diff)).sum()/4


def laboratory(inputs, total):
    """Evaluate the projections in the whole physical three-port space."""
    d = len(total)
    v = permute(d, (1, 2, 0))
    # V sends |x,y,z> to |y,z,x>. Transposing this convention would
    # preserve the success score while swapping the two named outcomes.
    assert v[d*d, d] == 1  # |0,1,0> maps to |1,0,0>, even for d=2
    e = (total[:, None, None] + total[None, :, None] + total).ravel()
    densities = [reduce(np.kron, port) for port in inputs]
    probs = []
    for k in (0, 1, -1):
        w = np.exp(2j*pi*k/3)
        q = (np.eye(d**3) + w*v + w.conjugate()*v.T)/3
        close(q, q.conj().T)
        close(q @ q, q)
        close(q * e, e[:, None] * q)
        probs.append([np.einsum('ij,ji->', q, p) for p in densities])
    return np.array(probs).T


def formula(values, z, s):
    """Closed form in the explainer, also for unequal pair gaps."""
    re = im = limit = 0
    def dot(x):
        return z*z + (1-z*z)*cos(x)

    for i in range(len(values)//2):
        hi, lo = values[i], values[-1-i]
        g, a = hi - lo, hi + lo
        re += (a**3 + a*g*g*(2*dot(s) + dot(2*s)))/4
        im += g**3*z*(1-z*z)*sin(s)*(1-cos(s))/2
        limit += g**3/4
    if len(values) % 2:
        re += values[len(values)//2]**3
    roots = np.exp(2j*pi*np.array([0, 1, -1])/3)
    sectors = (1 + 2*np.real(np.array([[re + 1j*im], [re - 1j*im]]) * roots))/3
    return sectors, 0.5 + abs(im)/sqrt(3), 0.5 + limit/sqrt(3)


def check(values, z, s, t, rng):
    ports, inc, energy = apparatus(values, z, rng)
    runs = [[ports(t+k*sign*s) for k in range(3)] for sign in (1, -1)]
    sectors, score, ceiling = formula(values, z, s)
    close(sectors.sum(axis=1), 1)
    assert sectors.min() > -2e-12 and score <= ceiling + 2e-12
    close(np.maximum(*sectors).sum()/2, score)
    for port, probs in zip(runs, sectors):
        tau = reduce(np.matmul, port).trace()
        close(tau, (3*probs[0]-1)/2 + 1j*sqrt(3)*(probs[2]-probs[1])/2)
    if len(values) <= 5:
        logical = [[inc.T @ p @ inc for p in port] for port in runs]
        close(invariant_score([port[:2] for port in logical]), 0.5)
        close(invariant_score(logical), score)
    if len(values) <= 3:
        close(laboratory(runs, energy), sectors)
    return sectors, score, ceiling


def main():
    rng = np.random.default_rng(107)
    h = 1/sqrt(3)
    print("dimension rank noise height degrees | Q(1) Q(omega) Q(conj) | score ceiling")
    rows = [(2, 1, 0, h, 120), (2, 1, 0, -h, 120), (2, 1, .2, h, 120),
            (2, 1, 0, 0, 120), (2, 1, 0, 1, 90), (2, 2, 0, h, 120),
            (3, 2, 0, h, 120), (4, 2, 0, h, 120), (5, 4, .15, -.4, 63),
            (6, 3, 0, h, 180), (8, 3, .25, .7, 36), (12, 11, .5, h, 120)]
    for d, r, noise, z, step in rows:
        p = noise/d + (1-noise)*(np.arange(d) < r)/r
        qs, score, limit = check(p, z, step*pi/180, rng.uniform(-20, 20), rng)
        print(f"{d} {r} {noise:g} {z:.12f} {step} |", *(f"{abs(x):.12f}" for x in qs[0]),
              f"| {score:.12f} {limit:.12f}")
    for d in range(2, 13):
        for _ in range(3):
            p = np.sort(rng.dirichlet(np.ones(d)))[::-1]
            for z, s in [(h, 2*pi/3), (rng.uniform(-1, 1), rng.uniform(-pi, pi))]:
                _, score, limit = check(p, z, s, rng.uniform(-200, 200), rng)
                if z == h:
                    close(score, limit)
    print("Checked 12 settings and 66 random-spectrum trials in both directions.")
    print("Compared both local marginals at source, all ternary probabilities,")
    print("the invariant optimum through d=5 and whole-lab projections through d=3.")


if __name__ == "__main__":
    main()
