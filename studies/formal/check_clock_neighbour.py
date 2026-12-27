"""Can another register be one report away? Check the stationary predictions.

Every calculation is over separate, undated samples. The count tests at
the end additionally assume the displayed binomial or product law.
"""
from math import comb, sqrt
import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")

# One cell in flag/parity order 00, 01, 10, 11. Persistent pads can
# be traced out after changing to the decoded parity, as can unused lamps.
X = np.array([[0., 1.], [1., 0.]])
H = np.array([[1., 1.], [1., -1.]])/sqrt(2)
PLUS = (np.eye(4) + np.kron(X, H)) / 2
V = np.array([1., 0., -1., -1.])/sqrt(3)
REJECT = np.outer(V, V)
IDEAL = np.array([[2., 0., 1., 1.], [0., 0., 0., 0.],
                  [1., 0., 1., 0.], [1., 0., 0., 1.]])/4


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2e-12, rtol=0)


def reduced(rows, i):
    """Sum amplitudes within each label, then trace every unused bit."""
    groups = {}
    mask = 1 << i
    for a, parity, outside, amp in rows:
        idx = a & ~mask, parity & ~mask, outside
        k = (2 if a & mask else 0) + bool(parity & mask)
        groups.setdefault(idx, np.zeros(4, dtype=complex))[k] += amp
    vecs = np.array(list(groups.values()))
    matrix = np.einsum("ki,kj->ij", vecs, vecs.conj())
    return matrix / np.trace(matrix)


def ring(n):
    # Enumerate directly from the bond energies. Keep both endpoints.
    def cost(a):
        return sum(((a >> j) ^ (a >> ((j-1) % n)) ^ (j == 0)) & 1 for j in range(n))

    masks = [a for a in range(1 << n) if cost(a) == 1]
    assert len(masks) == 2*n
    pairs = [(a, b) for a in masks for b in masks if (a ^ b).bit_count() == 1]
    assert len(pairs) == 4*n
    bare = [(a, a & x, x, 1.) for a in masks for x in range(1 << n)]
    # Coherent over the two possible neighbours, without choosing a direction.
    both = [(a, a & x, (x, b), 1.) for a, b in pairs for x in range(1 << n)]
    for i in range(n):
        p = np.trace(PLUS @ reduced(bare, i))
        q = np.trace(PLUS @ reduced(both, i))
        close(p, .5 + 1/(n*sqrt(2)))
        close(q, .5)
        for a, b in pairs:
            if b <= a or a ^ b != 1 << i:
                continue
            for words, expected in [(bare, 0.), (both, 1/3)]:
                rho = reduced((w for w in words if w[0] in (a, b)), i)
                if words is bare:
                    close(rho, IDEAL)
                close(np.trace(REJECT @ rho), expected)
    print(f"n={n}   every fixed site   resident {p.real:.9f}   paired {q.real:.9f}")


def arbitrary():
    # Include illegal flags and parity values. The simultaneous record
    # is the third register. No restriction on the two banks of marks.
    rng = np.random.default_rng(773)
    n = 3
    data = [(a, m, b) for a in range(8) for m in range(8) for b in range(8)]
    adjacent = np.array([(a ^ b).bit_count() == 1 for a, _, b in data])
    for error in np.linspace(0, .5, 21):
        z = rng.normal(size=len(data)) + 1j*rng.normal(size=len(data))
        for part, weight in ((adjacent, 1-error), (~adjacent, error)):
            z[part] *= sqrt(weight) / np.linalg.norm(z[part])
        for i in range(n):
            rho = reduced([(*r, c) for r, c in zip(data, z)], i)
            plus = np.trace(PLUS @ rho).real
            assert (plus-.5)**2 <= error*(1-error) + 2e-12


def local():
    # Inspect two classical outcomes on the other registers at once.
    # Index by lamp guess, then flag guess. Row one stays forbidden.
    def read(psi):
        rho = psi.reshape(4, -1)
        rho = rho @ rho.T / 4
        close(rho[0, 0], .5)
        close(np.trace(rho), 1.)
        p = (psi[2, 0] @ psi[2, 0] + psi[3, 1] @ psi[3, 1])/2
        g = (np.sum(psi[0, :, 0]**2) + np.sum(psi[2:, :, 1]**2))/4
        return p, g, np.trace(REJECT @ rho), rho

    for t in np.linspace(0, 1, 101):
        x, y = sqrt(t), sqrt(1-t)
        psi = np.zeros((4, 2, 2))
        psi[2] = np.array([[x, x], [y, y]])/sqrt(2)
        psi[3] = np.array([[y, -y], [x, -x]])/sqrt(2)
        psi[0] = psi[2] + psi[3]
        p, g, r, rho = read(psi)
        close(rho, IDEAL)
        close([p, g, r], [t, (1+x*y)/2, 0.])
        close((4*g-2)**2+(2*p-1)**2, 1.)

        psi.fill(0)
        psi[0, 0, 0] = sqrt(2)
        a = (1-t)/sqrt(2)
        b = sqrt(1-a*a)
        psi[2, 0], psi[3, 0] = (a, b), (a, -b)
        p, g, r, _ = read(psi)
        close([p, g, r], [.5, 1-(1-t)**2/4, t*t/6])

        psi.fill(0)
        psi[0, :] = x, y
        psi[2, 0] = psi[3, 1] = y, x
        p, g, r, _ = read(psi)
        close([p, g, r], [1., t, (x-y)**2/3])
        close((2*g-1)**2+(1-3*r)**2, 1.)
    print("101 points on each of three sharp curves, 21 unrestricted error levels")


def panel(n):
    """Read every sign in one tensor-product basis on the same state."""
    rng = np.random.default_rng(n)
    masks = [sum(1 << j for j in range(i)) for i in range(n)]
    masks += [a ^ ((1 << n)-1) for a in masks]
    assert all((masks[i] ^ masks[i-1]).bit_count() == 1 for i in range(2*n))
    # Four disjoint labels, each with an arbitrary fixed hidden lamp word.
    lamps = rng.integers(0, 1 << n, size=4)
    detector = np.kron(X, H)
    basis = (np.diag([1, 1, -1, -1]) + detector)/sqrt(2)
    words = np.indices((4,)*n)
    signed = np.where(words < 2, 1, -1).sum(axis=0)
    noise = rng.normal(size=(2*n, 4)) + 1j*rng.normal(size=(2*n, 4))
    for eps in (0., .001, .05, 1.):
        psi = 1 + eps*noise
        psi /= np.linalg.norm(psi)
        out = np.zeros((4,)*n + (4,), dtype=complex)
        for i, a in enumerate(masks):
            for j, x in enumerate(lamps):
                word = tuple((2 + (x >> k & 1)) if a >> k & 1 else 0 for k in range(n))
                out[word+(j,)] = psi[i, j]
        for k in range(n):
            out = np.moveaxis(np.tensordot(basis, out, axes=(1, k)), 0, k)
        close(np.linalg.norm(out), 1.)
        score = (signed * (abs(out)**2).sum(axis=-1)).sum()
        loss = np.linalg.norm(psi - np.roll(psi, 1, axis=0))**2
        close(score, (2-loss)/sqrt(2))
        w = abs(psi)**2
        exact = w.max(axis=0).sum()
        adjacent = (np.roll(w, 1, axis=0) + np.roll(w, -1, axis=0)).max(axis=0).sum()
        assert 4*(exact-1/(2*n))**2 + 2*score**2 <= 4+2e-12
        assert (adjacent-1/n)**2 + 2*score**2 <= 4+2e-12
        if not eps:
            close([exact, adjacent, score], [1/(2*n), 1/n, sqrt(2)])
        if n == 6 and score >= 1.404:
            assert adjacent < .4066


def envelope():
    # A constant second mask. The fourth local word need not be excluded.
    first = np.eye(4)[0]
    other = np.kron(X, H) @ first
    for e in np.linspace(0, .5, 21):
        for phase in (0., .6, 1.7, np.pi):
            psi = sqrt(e)*np.exp(1j*phase)*first + sqrt(1-e)*other
            close(np.linalg.norm(psi[2:])**2, 1-e)
            close(np.vdot(psi, PLUS @ psi), .5 + np.cos(phase)*sqrt(e*(1-e)))
    print("One cell: 84 boundary and interior states. All signs together: 16 calibrated states.")


def counts():
    # The inequalities themselves are integer comparisons. No simulated trials.
    false_positive = sum(comb(194, k) for k in range(109, 195))
    bound = sum(comb(194, k)*61786**k*38215**(194-k) for k in range(109))
    assert 20*false_positive < 2**194 and 20*bound < 100000**194
    p = .5 + 1/(6*sqrt(2))
    false_negative = sum(comb(194, k)*p**k*(1-p)**(194-k) for k in range(109))
    assert false_negative < bound / 100000**194
    assert 20*5**17 < 6**17 and 20*5**16 > 6**16
    assert 20*2**8 < 3**8 and 20*2**7 > 3**7
    print(f"109 of 194   paired upper tail {false_positive/2**194:.9f}   resident lower tail {false_negative:.9f}")
    print(f"zero rejections   17 at 1/6: {(5/6)**17:.9f}   8 at 1/3: {(2/3)**8:.9f}")


if __name__ == "__main__":
    for k in range(3, 7):
        ring(k)
        panel(k)
    envelope()
    arbitrary()
    local()
    counts()
