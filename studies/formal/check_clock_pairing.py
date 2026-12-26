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


def decode(t):
    a, b, c, d = match(t).ravel()
    return ((a-d + 1j*(c+b-1))/2, (a+d-1 + 1j*(c-b))/2)


def positive_blocks(n, endpoints, z, u):
    # Each prescribed entry consumes twice its modulus in trace.
    m = np.zeros((n, n), complex)
    for (a, b), value in zip(endpoints, [z, u]):
        m[a, a] = m[b, b] = abs(value)
        m[a, b], m[b, a] = value, value.conjugate()
    assert m.trace().real <= 1 + 1e-12
    m[endpoints[0][0], endpoints[0][0]] += 1 - m.trace()
    state(m)
    return m


def split(z, u):
    def factor(v):
        return v/np.sqrt(abs(v)) if v else 0
    ij = [(0, 3), (1, 2)]
    a = positive_blocks(4, ij, factor(z), factor(u))
    b = positive_blocks(4, ij, np.sqrt(abs(z)), np.sqrt(abs(u)))
    return np.kron(a, b)


def test_regions():
    rng = np.random.default_rng(127)
    for _ in range(96):
        # Arbitrary states including local biases. Recover only the two
        # off-diagonal entries from the four measured agreement rates.
        f = rng.normal(size=(16, 5)) + 1j*rng.normal(size=(16, 5))
        any_state = f @ f.conj().T / np.linalg.norm(f)**2
        t = table(any_state)
        same(table(pinch(any_state)), t)
        same(decode(t), [any_state[3, 12], any_state[6, 9]])
        z, u = decode(t)
        fair = positive_blocks(16, [(3, 12), (6, 9)], z, u)
        same(pinch(fair), fair)
        same(match(table(fair)), match(t))
    n = 0
    for phase in (1, -1j, np.exp(.37j)):
        for k in range(9):
            for scale in (0, .4, 1):
                z = (k/16)**2 * phase * scale
                u = ((8-k)/16)**2 * phase.conjugate() * scale
                x = split(z, u)
                same(independent(x), x)
                same(decode(table(x)), [z, u])
                same(table(pinch(x)), table(x))
                same(distance(pinch(x), independent(pinch(x))), abs(z))
                for d in (.01, .07, .13):
                    a = trim(z.real, d) + 1j*trim(z.imag, d)
                    y = pinch(split(a, u))
                    same(distance(y, independent(y)), abs(a))
                    tv = abs(table(y)-table(x)).sum(axis=(-2, -1))/2
                    assert tv.max() <= d+1e-12
                if z == 0:
                    same(pinch(x), x)
                s = positive_blocks(16, [(3, 12), (6, 9)], k/16*phase, (8-k)/16*phase)
                same(decode(table(s)), [k/16*phase, (8-k)/16*phase])
                n += 1
    print(f"Recovered both coherences on 96 inputs and verified {n} independent constructions")


def trim(x, d):
    return np.sign(x)*max(0., abs(x)-d)


def stationary_fit(t, d):
    z, u = decode(t)
    if max(abs(z.real), abs(z.imag)) > d:
        return None
    v = trim(u.real, d-abs(z.real)) + 1j*trim(u.imag, d-abs(z.imag))
    return v if abs(v) <= .25 else None


def test_noise():
    rng = np.random.default_rng(24)
    yes = no = 0
    for i in range(160):
        p = rng.random((2, 2))
        t = np.zeros((2, 2, 2, 2))
        t[:, :, 0, 0] = p
        d = i/320
        # Independent geometric calculation from the observed intervals.
        # The stationary model predicts [.5+x,.5-y,.5+y,.5+x].
        real = np.array([p[0, 0]-.5, p[1, 1]-.5])
        imag = np.array([.5-p[0, 1], p[1, 0]-.5])
        u = np.array([real, imag])
        lo, hi = u.max(axis=1)-d, u.min(axis=1)+d
        feasible = (lo <= hi).all() and np.linalg.norm(np.clip(0., lo, hi)) <= .25
        v = stationary_fit(t, d)
        assert feasible == (v is not None)
        if feasible:
            yes += 1
            x = split(0, v)
            same(x, pinch(x))
            assert np.max(abs(match(table(x))-p)) <= d+1e-12
        else:
            no += 1
    assert yes and no
    print(f"160 noisy tables verified by interval intersection: {yes} fits and {no} exclusions")


def local_gate(a):
    # Local order is sensor, meter, answer. The two sites never interact.
    h = np.array([[1, 1], [1, -1]])/np.sqrt(2)
    x = np.zeros((8, 8), complex)
    x[:2, :2] = x[6:, 6:] = h
    for i, j, bit in product(range(2), repeat=3):
        x[2+2*j+(bit ^ j), 2+2*i+bit] = h[j, i]
    x = x @ np.kron(np.diag([1, 1j**a]), np.eye(4))
    same(x.conj().T @ x, np.eye(8))
    same(pinch(x, np.repeat(energy, 2)), x)
    return x


def test_records():
    gates = [local_gate(a) for a in range(2)]
    for a, b in settings:
        one = np.kron(gates[a], gates[b])
        # Columns with two blank memories; regroup by sensor pair then meter pair.
        order = np.arange(16).reshape([2]*4).transpose(0, 2, 1, 3).ravel()
        blank = np.array([8*(2*x)+2*y for x in range(4) for y in range(4)])
        init = one[:, blank[order]]
        u = np.kron(np.diag([1, 1j**a]), np.diag([1, 1j**b]))
        turns = np.kron(u, np.eye(4))
        for j, (r, s) in enumerate(settings):
            rows = [16*x+8*r+2*y+s for x in range(4) for y in range(4)]
            m = init[rows]
            same(m.conj().T @ m, turns.conj().T @ detectors[j] @ turns)
        t = np.kron(pair(1), pair(1))
        out = init @ t @ init.conj().T
        h = np.add.outer(np.repeat(energy, 2), np.repeat(energy, 2)).ravel()
        same(pinch(out, h), init @ pinch(t) @ init.conj().T)
    print("Two local memory gates reproduce each effect as a full 16 x 16 matrix")


if __name__ == "__main__":
    test_sources()
    test_separable()
    test_regions()
    test_noise()
    test_records()
