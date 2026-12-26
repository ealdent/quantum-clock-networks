"""Four-qubit comparison with actual local POVMs in sensor/meter order.

Use independent matrix calculations throughout. Include every outcome, test
the joint and crossed preparations, and retain all energy degeneracies.
"""
from itertools import product

import numpy as np

if not __debug__:
    raise RuntimeError("Enable Python assertions for these checks")

settings = list(product(range(2), repeat=2))
roots = np.array([1, 1j, -1, -1j])
energy = np.array([0, 1, 1, 2])
law = np.add.outer(energy, energy).ravel()
batch_energy = np.add.outer(law, law).ravel()


def same(a, b):
    np.testing.assert_allclose(a, b, atol=2e-12, rtol=0)


def dm(x):
    return np.outer(x, np.conj(x))


def pair(z, odd=False):
    return dm(np.array([0, 1, z, 0] if odd else [1, 0, 0, z])/np.sqrt(2))


def equator(z):
    return dm(np.array([1, z])/np.sqrt(2))


def pinch(rho, h=law):
    return rho * (h[:, None] == h)


def state(rho):
    same(np.trace(rho), 1)
    same(rho, rho.conj().T)
    assert np.linalg.eigvalsh(rho)[0] >= -2e-12


def distance(a, b):
    return abs(np.linalg.eigvalsh(a-b)).sum()/2


def retain(rho, keep):
    n = len(rho).bit_length() - 1
    other = [i for i in range(n) if i not in keep]
    order = list(keep)+other
    d, e = 2**len(keep), 2**len(other)
    axes = order + [i+n for i in order]
    x = rho.reshape([2]*(2*n)).transpose(axes).reshape(d, e, d, e)
    return x.trace(axis1=1, axis2=3)


def independent(rho):
    return np.kron(retain(rho, [0, 1]), retain(rho, [2, 3]))


def compare():
    # Local X on the single-excitation sector, fair bit elsewhere.
    c = np.zeros((4, 4))
    c[1, 2] = c[2, 1] = 1
    effects = [(np.eye(4) + s*c)/2 for s in (1, -1)]
    for f in effects:
        assert np.linalg.eigvalsh(f)[0] >= 0
        same(pinch(f, energy), f)
    index = np.arange(16).reshape([2]*4).transpose(0, 2, 1, 3).ravel()
    povm = np.array([np.kron(effects[r], effects[s])[np.ix_(index, index)]
                     for r, s in settings])
    same(povm.sum(axis=0), np.eye(16))
    return povm


detectors = compare()


def table(rho):
    out = []
    for a, b in settings:
        u = np.kron(np.diag([1, 1j**a]), np.diag([1, 1j**b]))
        control = np.kron(u, np.eye(4))
        same(pinch(control), control)
        fired = control @ rho @ control.conj().T
        out.append(np.einsum("ij,kji->k", fired, detectors))
    out = np.array(out).reshape([2]*4)
    same(out.imag, 0)
    same(out.real.sum(axis=(-2, -1)), 1)
    return out.real


def match(t):
    return t[:, :, 0, 0] + t[:, :, 1, 1]


def batch(target, shadow):
    pair_of_runs = np.kron(target, target)
    linked = pinch(pair_of_runs, batch_energy)
    for box in (range(4), range(4, 8), [0, 1, 6, 7], [4, 5, 2, 3]):
        same(retain(pair_of_runs, box), target)
        same(retain(linked, box), shadow)
    separate = np.kron(shadow, shadow)
    same(retain(separate, [0, 1, 6, 7]), independent(shadow))
    same(table(independent(shadow)), .25)
    print("Crossed meters separate independent copies, a common phase survives both pairings")


def test_sources():
    target = np.kron(pair(1), pair(1))
    shadow = pinch(target)
    washed = independent(shadow)
    for x in (target, shadow, washed):
        state(x)
    same(independent(target), target)
    same(sum(np.kron(pair(z), pair(z)) for z in roots)/4, shadow)
    same(distance(washed, shadow), .25)
    t = table(target)
    same(t, table(shadow))
    same(match(t), [[.75, .5], [.5, .25]])
    same(t.sum(axis=-1), .5)
    same(t.sum(axis=-2), .5)
    for i in (0, 1):
        rival = np.kron(pair((-1)**i, True), pair(1, True))
        same(pinch(rival), rival)
        same(independent(rival), rival)
        same(t[i], table(rival)[i])
        same(t[:, i], table(rival)[:, i])
    print("Agreement 75%, 50%, 50%, 25% with fair individual bits and exact row/column fits")
    for f in np.linspace(0, 1, 41):
        candidate = (1-f)*washed + f*shadow
        state(candidate)
        same(pinch(candidate), candidate)
        same(independent(candidate), washed)
        cost = distance(candidate, washed)
        same(cost, f/4)
        error = abs(table(candidate)-t).sum(axis=(-2, -1))/2
        same(error.max()+cost, .25)
        same(2*error.mean()+cost, .25)
    print("41 stationary mixtures saturate both total variation bounds")
    batch(target, shadow)


def test_separable():
    def single_pair(z, v):
        return np.kron(equator(z*v), equator(v.conjugate()))
    soft = sum(single_pair(1, v) for v in roots)/4
    mild = np.kron(soft, soft)
    fake = pinch(mild)
    same(sum(np.kron(single_pair(z, v), single_pair(z, w))
             for z, v, w in product(roots, repeat=3))/64, fake)
    state(mild)
    state(fake)
    same(table(mild), table(fake))
    same(match(table(fake)), [[9/16, .5], [.5, 7/16]])
    same(distance(fake, independent(fake)), 1/16)
    for lost in range(4):
        same(retain(fake, [k for k in range(4) if k != lost]), np.eye(8)/8)
    print("64 products imitate the separable signal, every three-qubit marginal is uniform")


if __name__ == "__main__":
    test_sources()
    test_separable()
