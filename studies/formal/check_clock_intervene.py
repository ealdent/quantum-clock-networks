"""Independent full-matrix checks of the nine-site intervention experiment.

No Lean matrices are read. Recover the small certificate by solving a singular
linear system, then check its integer equations exactly. Diagonalize the
physical Hamiltonian separately, including *all* cross terms at equal energy.
"""
from itertools import product
from math import sqrt

import numpy as np


if not __debug__:
    raise RuntimeError("Enable Python assertions for these checks")


def same(x, y):
    np.testing.assert_allclose(x, y, atol=4e-11, rtol=0)


def certificate():
    i = np.eye(16, dtype=np.int64)
    flip = lambda k: i[np.arange(16) ^ k]
    law = sum(i - flip(k) for k in (1, 2, 4))
    law[np.ix_([0, 8], [0, 8])] += np.array([[1, -1], [-1, 1]])
    target = flip(6)
    target[8:] = 0
    comm = np.kron(law, i) - np.kron(i, law)
    system = 4*np.eye(256, dtype=np.int64) - comm @ comm
    # Least squares only suggests the entries. All checks below are integers.
    raw = np.linalg.lstsq(system, 4*28764*target.ravel(), rcond=None)[0]
    u = np.rint(-(comm @ raw)/2).astype(np.int64)
    v = np.rint(raw).astype(np.int64)
    assert max(abs(u).max(), abs(v).max()) < 50000
    assert np.array_equal(comm @ u + 2*v, 57528*target.ravel())
    assert np.array_equal(comm @ v + 2*u, np.zeros_like(v))
    u, v = u.reshape(16, 16), v.reshape(16, 16)
    assert np.array_equal(u, -u.T) and np.array_equal(v, v.T)
    rows = (abs(u) + abs(v)).sum(axis=1)
    assert max(rows[:8] + rows[8:]) == 177870
    print("Integer commutator recovered: both 16 x 16 equations and paired bound 177870")


D, B, X1, X2, A1, A2, Q, K, W = bits = [1 << j for j in reversed(range(9))]
w = np.arange(512)
d, bob, x, y, a, b, q, k, tag = [(w & s) != 0 for s in bits]
sign = 1 - 2*((d & bob) ^ (d & y & a) ^ (~d & x & b) ^ (d & k & ~q & tag))
ground = sign/sqrt(512)
choices = list(product(range(2), repeat=2))


def spin(s, f):
    g = w ^ s
    return sign*sign[g]*f[g]


def z(s, f):
    return (1 - 2*((w & s) != 0))*f


def buttons(i, j, f):
    if i:
        f = spin(X1, f)
    if j:
        f = spin(X2, f)
    return f


def pass_mass(i, j, f):
    flip = A1 ^ A2 ^ (B if i != j else 0)
    return np.vdot(f, f + (-1)**i * f[w ^ flip]).real/2


def law():
    h = np.zeros((512, 512))
    for s in bits:
        j = np.where(a | b | tag, w, w ^ s) if s == D else w ^ s
        h[w, w] += .5
        h[w, j] -= .5*sign*sign[j]
    same(h, h.T)
    same(h @ ground, 0)
    e, v = np.linalg.eigh(h)
    blocks = abs(e[:, None]-e) < 1e-8
    assert (abs(e[:, None]-e)[~blocks] > 1e-4).all()
    assert len(np.unique(e.round(6))) == 33 and (abs(e) < 1e-8).sum() == 1
    for mask in [A1 ^ A2, A1 ^ A2 ^ B]:
        matrix = v.T @ v[w ^ mask]
        same(matrix[blocks], 0)
        # Restricted to energies 0 and 1, the largest possible bias is 1/sqrt(8).
        keep = e < 1 + 1e-8
        same(np.linalg.eigvalsh(matrix[np.ix_(keep, keep)])[[0, -1]],
             np.array([-1, 1])/sqrt(2))
    print("512 dimensions, 33 energies: both parity operators vanish within every energy")
    return h, e, v


def couple(i, j, f, split=False):
    c = 1/sqrt(2) if split else 0
    t = sqrt(1-c*c)
    return ((1-c)*spin(i, f) + (1+c)*spin(j, f)
            + t*z(i, z(j, f-spin(i, spin(j, f)))))/2


def arm(s, f):
    return couple(B, s, couple(K, B, f))


def read(r, f):
    return f*(k == r)


def align(r, f):
    a = read(r, f)
    return spin(K, a) if r else a


def turn(f):
    return (spin(K, f)+z(K, f))/sqrt(2)


def correction(f):
    return (f-spin(X1, f)+spin(X2, f)+spin(X1, spin(X2, f)))/2


def spread(f):
    return couple(X1, X2, arm(X1, f), split=True)


def prepared(h):
    excited = (z(K, ground)+z(X1, ground))/sqrt(2)
    same(h @ excited, excited)
    ready = ground * (~x & ~y) * 2
    best = ground/sqrt(2) + (z(X1, ground)+z(X2, ground))/2
    same(spread(turn(ground)), best)
    same(correction(arm(X2, turn(excited))), ready)
    for r in (0, 1):
        same(spread(align(r, ground)), best/sqrt(2))
        f = buttons(r, r, arm(X2, read(r, excited)))
        same(abs(np.vdot(ready, f)), 1/sqrt(2))
        same(f, np.vdot(ready, f)*ready)
        for s in (0, 1):
            twice = arm(X2, align(s, arm(X1, align(r, ground))))
            same(twice, ready/2)
    for i, j in choices:
        for f, p in [(ground, .5), (excited, .5), (best, .5+1/sqrt(8)), (ready, 1)]:
            same(pass_mass(i, j, buttons(i, j, f)), p)
        same(sum(pass_mass(i, j, buttons(i, j, spread(read(r, ground))))
                 for r in (0, 1)), .5)
    print("Four question pairs: 50% at rest, 85.355339% after one ground read, 100% with help")
    print("Every branch retained: both outputs also match reversible gates with no read")
    return ready


def clock(h, e, v, ready):
    # Derive the energy components independently from the numerical eigenspaces.
    bands = []
    for n in range(3):
        eig = v[:, abs(e-n) < 1e-8]
        bands.append(eig @ (eig.T @ ready))
    bands = np.array(bands)
    same((bands @ h).T + bands.T*np.arange(2, -1, -1), 2*bands.T)
    same(bands.sum(axis=0), ready)
    same(bands @ bands.T, np.diag([.25, .5, .25]))
    for i, j in choices:
        selected = np.array([buttons(i, j, f) for f in bands])
        coeff = v.T @ buttons(i, j, ready)
        for angle in (0, np.pi/7, 1.937, -2.1):
            times = angle + np.arange(4)*np.pi/2
            rows = np.exp(-1j*np.outer(times, np.arange(3)))/2
            same(rows.conj().T @ rows, np.eye(3))
            joint = rows @ selected
            for time, packet in zip(times, joint):
                same(np.vdot(packet, packet), .25)
                same(packet, v @ (np.exp(-1j*e*time)*coeff)/2)
                same(pass_mass(i, j, packet), (1+np.cos(time))/8)
            same(sum(pass_mass(i, j, f) for f in joint), .5)
    for n in (1, 2):
        probes = [bands[0]+s*bands[n] for s in (1, -1)]
        assert max(np.linalg.norm(f) for f in probes) <= 1
        p, q = [abs(np.vdot(f, ready/2))**2 for f in probes]
        same(p-q, 1/8 if n == 1 else 1/16)
    print("64 joint slices agree with free evolution, probe differences 1/8 and 1/16")


if __name__ == "__main__":
    certificate()
    h, e, v = law()
    clock(h, e, v, prepared(h))
