"""Independent checks of FEEDBACK. All outcomes kept. No Monte Carlo phase approximation.

The ideal policies use the explicitly stated closure of the orbit. A second set
of checks uses actual dates and the simple spectrum of the ten-level competitor.
"""
from itertools import product
from math import atan, cos, pi, sin, sqrt, tan

import numpy as np
from numpy.linalg import norm
from scipy.linalg import block_diag

s2 = sqrt(2)
I = np.eye(2)
X = I[::-1]
Y = np.array([[0, -1j], [1j, 0]])
B = (X-Y)/s2
zero, one = I
plus, minus = (zero+one)/s2, (zero-one)/s2
C = np.array([plus, minus])
b = np.eye(5)[4]
u, v = np.r_[np.kron(zero, plus), 0], np.r_[np.kron(zero, minus), 0]
g = (u+b)/s2
z = (u-b)/s2
W = np.column_stack([g, (z+v)/s2, (z-v)/s2,
                     *(np.r_[np.kron(one, w), 0] for w in np.linalg.eigh(B)[1].T)])
E = np.r_[0, np.sqrt([2, 3, 5, 7, 11, 13, 17, 19, 23])]
G = np.r_[g, np.zeros(5)]
R = np.kron(C, np.eye(5))
assert norm(W.conj().T@W - np.eye(5)) < 2e-15
assert norm(B@B-I) < 1e-15


def projector(angle):
    vecs = [np.r_[np.kron([cos(h), sin(h)], x), 0]
            for h, x in ((pi/4+angle/2, zero), (pi/4-angle/2, one))]
    return sum(np.outer(t, t) for t in vecs)


def lift(a):
    return R@block_diag(projector(a), projector(-a))@R.T


def date(a, time, extended):
    energies, frame, p = (E, block_diag(W, W), lift(a)) if extended else (
        E[:5], W, projector(a))
    unitary = (frame*np.exp(-1j*time*energies))@frame.conj().T
    return unitary@p@unitary.conj().T


def longitude(a, phi, detected=0, extended=False):
    """These phases are targets in the torus closure. The detector is another label."""
    m = detected*B if detected else I
    d = block_diag(I, np.exp(1j*phi)*m, 1)
    if extended:
        full = block_diag(d, d)
        return full@lift(a)@full.conj().T
    return d@projector(a)@d.conj().T


def all_paths(a, blocks, extended=False):
    """Direct multiplication of matrices along the full tree. Exclude the two endpoints
    from blocks. False at the first node contributes exactly zero to the score.
    """
    state = G if extended else g
    first = longitude(a, 0, extended=extended)@state
    lost = norm(state-first)**2
    nodes = [(first, 0, 1)]
    for count in blocks:
        updated = []
        for y, phi, initial in nodes:
            level = [(y, initial)]
            for _ in range(count):
                phi += initial*.5/sqrt(count)
                p = longitude(a, phi, extended=extended)
                nxt = []
                for x, last in level:
                    q = p@x
                    nxt.extend(((q, 1), (x-q, -1)))
                level = nxt
            updated += [(x, phi, r) for x, r in level]
        nodes = updated
    assert abs(lost+sum(norm(x)**2 for x, _, _ in nodes)-1) < 3e-13
    answer = 0.
    for x, phi, sign in nodes:
        for xi in [1, -1]:
            y = longitude(a, phi, xi, extended)@x
            answer += xi*sign*(norm(y)**2-norm(x-y)**2)/2
    return answer


def moment(a, count):
    """Characteristic function of the phase in one block. Signs relative to its start."""
    h = .5/sqrt(count)
    q = (cos(a)*sin(h/2))**2
    b = 2*atan(sin(a)*tan(h/2))
    t = np.array([[(1-q)*np.exp(1j*b), q], [q, (1-q)*np.exp(-1j*b)]])
    return np.linalg.matrix_power(t, count)[:, 0].sum()


def reduced(a, blocks, averaged):
    table = {n: moment(a, n) for n in set(blocks)}
    m = np.prod([table[n] for n in blocks])
    return cos(a)**2*(m.real-(0 if averaged else m.imag))/(4*s2)


def example_checks():
    error = 0.
    grid = [[1], [2], [1, 1], [2, 1, 3], [1]*7, [4, 5], [9]]
    for blocks, a in product(grid, [0., .01, .09, -.17, .25]):
        pos = all_paths(a, blocks)
        mixed = all_paths(a, blocks, True)
        error = max(error, abs(mixed-(pos+all_paths(-a, blocks))/2),
                    abs(reduced(a, blocks, True)-mixed), abs(reduced(a, blocks, False)-pos))
    assert error < 1e-13
    print("all-branch scores, 5 and 10 levels,", 2*len(grid)*5, "cases, worst error", error)
    base = 1/(4*s2)
    for averaged in (True, False):
        ratios = []
        for n in [2, 8, 32, 128, 512, 2048, 8192]:
            for blocks in [[n], [1]*n, [2]*(n//2), [1, n-1], [n//2, n//2]]:
                L = sum(sqrt(k) for k in blocks)
                for scale in [.01, .1, .5, 1.]:
                    a = scale/L
                    delta = base-reduced(a, blocks, averaged)
                    ratios.append(delta/scale**(2 if averaged else 1))
        assert min(ratios) > .008
        print("reduced", "doubled" if averaged else "one sector",
              len(ratios), "normalized score shifts", min(ratios), max(ratios))
    for n in (8, 64, 512, 4096):
        a = .5/n
        print("theta=1/(2n), interior tests", n, "fixed / feedback score change",
              base-reduced(a, [n], True), base-reduced(a, [1]*n, True))


def actual_date_checks():
    rng = np.random.default_rng(21481)
    samples = rng.uniform(-1e4, 1e4, size=14)
    settings = [date(0, t, False) for t in samples]
    vectors = np.column_stack([g, *(p@g for p in settings)])
    sv = np.linalg.svd(np.vstack([vectors.real, vectors.imag]), compute_uv=False)
    assert sv[8] > .01 and sv[9] < 1e-13 and np.min(abs(W.conj().T@projector(0)@g)) > .1
    print("frame rank 9, ninth singular value", sv[8])
    def dictionary(ops):
        return ops+[np.eye(len(ops[0]))-p for p in ops]+[np.eye(len(ops[0]))]
    def probabilities(ops, source):
        f = np.array(dictionary(ops))
        y = f@source
        z = f[:, None]@y[None, :, :, None]
        z = f[:, None, None]@z[None]
        return (abs(z)**2).sum(axis=-2)
    ref = probabilities(settings, g)
    for angle in [.02, .01, .005]:
        extended = probabilities([date(angle, t, True) for t in samples], G)
        opposite = probabilities([date(-angle, t, True) for t in samples], G)
        matched = probabilities([date(angle, t, False) for t in samples], g)
        even = np.max(abs(extended-opposite))
        delta = np.max(abs(extended-ref))/angle**2
        first = np.max(abs(matched-ref))/angle
        assert even < 2e-14 and .01 < delta < 6 and .01 < first < 3
        print("actual dates", angle, ref.size, "max errors / theta^2, theta", delta, first)


if __name__ == "__main__":
    actual_date_checks()
    example_checks()
