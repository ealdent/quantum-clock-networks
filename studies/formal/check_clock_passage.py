"""Four-label clock experiments. Compute physical outputs before scoring.

The readout/retention experiment, reversal assay and repeated path tests
use separate runs. No report or environment outcome is postselected.
"""
from itertools import product
from math import sqrt

import numpy as np


if not __debug__:
    raise RuntimeError("Enable Python assertions for these checks")

CYCLE = np.array([[1, 1, 1, 1], [1, -1, 1j, -1j],
                  [1, 1, -1, -1], [1, -1, -1j, 1j]])/2
GRID = np.kron([[1, 1], [1, -1]], [[1, 1], [1, -1]])/2
READERS = (CYCLE, GRID)
LABELS = range(4)
BALANCED = np.ones(4)/2


def same(a, b):
    np.testing.assert_allclose(a, b, atol=2e-13, rtol=0)


def weight(x):
    return np.vdot(x, x).real


def isometry(rng, m, n):
    q, _ = np.linalg.qr(rng.normal(size=(m, n)) + 1j*rng.normal(size=(m, n)))
    same(q.conj().T @ q, np.eye(n))
    return q


def writer():
    # Controlled additions modulo four on clock, memory and witness.
    j, m, w = np.indices((4, 4, 4)).reshape(3, -1)
    m = (m+j) % 4
    w = (w+m) % 4
    gate = np.eye(64)[:, 16*j + 4*m + w]
    same(gate.T @ gate, np.eye(64))
    return gate


WRITE = writer()
# Columns insert two blank records. Encoding into the coincident triples
# also supplies an independent compression map for the noise test.
BLANK = np.eye(64)[:, ::16]
CODE = WRITE @ BLANK
same(CODE, np.eye(64)[:, ::21])


def tags(p):
    return np.column_stack((np.full(4, sqrt(1-p)), sqrt(p)*np.eye(4)))


def reverse(reader, x, tag, noise=None):
    """Kets have CMW rows and untouched probe columns. A further reference
    copying the probe would only relabel column i as the matched pair i,i.
    """
    start = BLANK @ np.diag(x)
    prepare = WRITE @ np.kron(reader, np.eye(16))
    mid = prepare @ start
    # Attach the tag to the witness. Keep every hidden output component.
    tagged = mid[None, :, :] * tag[np.arange(64) % 4].T[:, :, None]
    if noise is not None:
        tagged = (noise[:, None] @ tagged).reshape(-1, 64, 4)
    out = prepare.conj().T @ tagged
    same(weight(out), 1)
    full = weight(np.einsum("ci,lci->l", start.conj(), out))
    # The paired projector ignores both records. It tests only C = probe.
    paired = weight(np.einsum("limwi->limw", out.reshape(-1, 4, 4, 4, 4)))
    assert full <= paired + 2e-13
    return full, paired


def check_records(rng):
    x = isometry(rng, 4, 1)[:, 0]
    b = np.vstack([isometry(rng, 3, 1).ravel() for _ in LABELS])
    phase_only = np.array([[1], [1j], [-1], [-1j]])
    for reader in READERS:
        same(reader.conj().T @ reader, np.eye(4))
        ops = [np.diag(2*row) for row in reader]
        for j, k in product(LABELS, repeat=2):
            target = (j+k) % 4 if reader is CYCLE else j ^ k
            same(ops[j] @ ops[k], ops[target])
            if reader is GRID:
                same(ops[j] @ GRID[k], GRID[target])
        orders = [next(n for n in range(1, 5)
                       if np.array_equal(np.linalg.matrix_power(op, n), np.eye(4)))
                  for op in ops]
        assert orders == ([1, 4, 2, 4] if reader is CYCLE else [1, 2, 2, 2])
        mid = WRITE @ np.kron(reader, np.eye(16)) @ BLANK @ np.diag(x)
        same(mid.T @ mid.conj(), np.diag(abs(x)**2))
        for j in LABELS:
            branch = mid.reshape(4, 4, 4, 4)[j]
            same(weight(branch), .25)
            same(branch[j, j], ops[j] @ x / 2)
        for p in np.linspace(0, 1, 21):
            same(reverse(reader, x, tags(p)), [1-3*p/4]*2)
        for tag in (b, phase_only):
            full, paired = reverse(reader, BALANCED, tag)
            same(full, weight(tag.mean(axis=0)))
            same(full, paired)
            same(weight(tag[:, None] - tag[None, :]), 32*(1-full))
        same(reverse(reader, BALANCED, phase_only)[0], 0)
    print("The cycle has order-four operations. The grid has only involutions and identity.")
    print("Both give uniform reports, two matching copies and the same unread dephasing.")
    print("Paired and full return agree at 21 tag strengths, from 1 to 1/4.")
    print("Pure phases can give zero return even with a one-dimensional tag.")


def rotation(g, t):
    x, y, z = sqrt(g), sqrt(max(0, 4*t-g)), sqrt(max(0, 1-4*t))
    u = np.kron([[x+1j*y, 1j*z], [1j*z, x-1j*y]], np.eye(2))
    same(u.conj().T @ u, np.eye(4))
    return u


def encoded(u):
    # Uncopy, operate on the label, then restore both records.
    return (WRITE @ np.kron(u, np.eye(16)) @ WRITE.T)[None, :, :]


def check_noise(rng):
    ps = np.linspace(0, 1, 5)

    def curve(k):
        return np.array([[reverse(r, BALANCED, tags(p), k)[0] for p in ps] for r in READERS])

    # Also test coherent, nonorthogonal pointer states instead of copies.
    pointer = np.vstack([isometry(rng, 16, 1).ravel() for _ in LABELS])
    states = [(r[:, None, :]*pointer[:, :, None]/2).reshape(64, 4) for r in READERS]
    rho = states[0] @ states[0].conj().T
    same(rho, states[1] @ states[1].conj().T)
    for _ in range(4):
        noise = isometry(rng, 3*64, 64).reshape(3, 64, 64)
        for mid in states:
            same([np.vdot(mid, k @ mid) for k in noise],
                 [np.trace(k @ rho) for k in noise])
        compressed = CODE.T @ noise @ CODE
        g = weight(np.trace(compressed, axis1=1, axis2=2)/4)
        t = weight(np.diagonal(compressed, axis1=1, axis2=2))/16
        assert g/4 <= t <= .25
        measured = curve(noise)
        same(measured, np.tile((1-ps)*g + ps*t, (2, 1)))
        same(curve(encoded(rotation(g, t))), measured)
    for g, f in product(np.linspace(0, 1, 9), np.linspace(0, 1, 5)):
        lo, hi = g*(1-3*ps/4), (1-ps)*g + ps/4
        unitary = rotation(g, (g+f*(1-g))/4)
        same(curve(encoded(unitary)), np.tile((1-f)*lo + f*hi, (2, 1)))
    print("Four three-Kraus channels on 64 levels match their compressed predictions")
    print("and single-unitary simulations. Both readers attain 45 sampled response curves.")
    shift = encoded(np.roll(np.eye(4), 1, axis=0))
    same([reverse(r, np.eye(4)[2], tags(0), shift)[0] for r in READERS], [1, 0])
    print("Unbalanced input |2> with a label shift gives cycle return 1 and grid return 0.")


def sector(reader, instrument):
    # Report j, output clock k, untouched probe/reference pair i,i.
    same(instrument.conj().T @ instrument, np.eye(4))
    ket = (instrument @ np.diag(BALANCED)).reshape(4, 4, 4)
    keep = sum(weight(ket[:, k, k]) for k in LABELS)
    fidelity = 0
    for row, branch in zip(reader, ket):
        rho = branch.T @ branch.conj()  # trace over the final clock
        fidelity += np.vdot(row, rho @ row).real
    assert fidelity + keep <= 1.5 + 2e-13
    assert 4*fidelity <= (sqrt(keep)+sqrt(3*max(0, 1-keep)))**2 + 2e-13
    return keep, fidelity


def check_sector(rng):
    for reader in READERS:
        for s in np.linspace(0, 1, 101):
            kernel = np.full((4, 4), sqrt((1-s)/3))
            np.fill_diagonal(kernel, sqrt(s))
            instrument = (reader[:, None, :] * kernel).reshape(16, 4)
            same(sector(reader, instrument), [s, (sqrt(s)+sqrt(3*(1-s)))**2/4])
            sector(reader, isometry(rng, 16, 4))
    print("Sector frontier attained at 101 retentions per reader and respected by 202 random maps.")
    print("At retentions 1/4, 3/4 and 1 the best unconditional phase scores are 1, 3/4 and 1/4.")


def check_flags():
    # Keep both copies. In both arms project onto the SAME grid preparation.
    grid, cycle = (CODE @ r / 2 for r in (GRID, CYCLE))
    z = np.vdot(grid, cycle)
    same(z, (3+1j)/4)
    for p in np.linspace(0, 1, 21):
        joint = np.stack([CODE @ (CYCLE*b[:, None])/2 for b in tags(p).T])
        y = np.array([np.vdot(grid, branch) for branch in joint])
        same(weight(y), 5/8-7*p/16)
        # Construct a preserving output environment at the exact flag limit.
        r = sqrt(1-.7*p)
        env = (z*r).conjugate()*y/weight(y)
        same(weight(env), 1)
        same(np.vdot(env[:, None, None]*grid, joint), r*z)
    # A coherent sign changes the obstruction without changing any branch density.
    signed = CODE @ (np.diag([1, 1, -1, -1]) @ CYCLE)/2
    same(np.vdot(grid, signed), 0)
    for a, b in zip(CODE.T @ signed, CODE.T @ cycle):
        same(np.outer(a, a.conj()), np.outer(b, b.conj()))
    print("Grid projection on cycle falls from 5/8 to 3/16. Flag limit met at 21 strengths.")
    print("Changing two record signs preserves conditional states but makes joint overlap zero.")


def check_static(rng):
    # A terminal instrument on the 16 populated (record, probe) modes.
    # Reconstruct one direct test on the original clock and probe, then
    # compare its full amplitude vector and an alternative feedback protocol.
    code = np.eye(16)[:, ::5]
    mismatch = np.eye(16) - code @ code.T
    for reader in READERS:
        for _ in range(12):
            x = isometry(rng, 4, 1).ravel()
            t = isometry(rng, 23, 16)
            m = np.einsum("yji,ji->yi", t.reshape(23, 4, 4), reader)
            direct = np.vstack([m @ code.T, mismatch])
            same(direct.conj().T @ direct, np.eye(16))
            for row in direct:
                effect = np.outer(row.conj(), row)
                same(mismatch @ effect, effect @ mismatch)
            staged = t @ (reader @ np.diag(x)).ravel()
            same(direct @ code @ x, np.r_[staged, np.zeros(16)])
            for b in READERS:
                corrected = (2*b.conj()) * (b @ np.diag(x))
                same((m @ corrected.T).T, np.tile(staged/2, (4, 1)))
        plus, minus = (reader @ np.diag(x) for x in GRID[:2])
        same(plus @ plus.conj().T, minus @ minus.conj().T)
        same(plus.conj().T @ plus, minus.conj().T @ minus)
        same([abs(np.vdot(plus, out))**2 for out in (plus, minus)], [1, 0])
    print("24 joint readouts conserve the penalty and match every staged amplitude.")
    print("Either fixed feedback basis works. Identical marginals allow joint scores 1 and 0.")


def check_paths(rng):
    # A coherent continuation mixes earlier paths at each interface.
    # Compare an explicit pure environment with an iterated density update.
    gates = [isometry(rng, 4, 4) for _ in range(4)]
    for p in (0, .25, .5, .75, 1):
        ket = BALANCED[:, None]
        rho = ket @ ket.T
        clean = BALANCED
        equal = np.ones(1)
        for n, u in enumerate(gates, 1):
            ket = u @ (ket[:, :, None]*tags(p)[:, None, :]).reshape(4, -1)
            rho = u @ ((1-p)*rho + p*np.diag(np.diag(rho))) @ u.conj().T
            same(ket @ ket.conj().T, rho)
            clean = u @ clean
            survival = (1-3*p/4)**n
            # Test all rank-one final effects by checking the difference is PSD.
            diff = rho - survival*np.outer(clean, clean.conj())
            assert np.linalg.eigvalsh(diff).min() >= -2e-13
            equal = np.kron(equal, tags(p).T @ (BALANCED/2))
            same(weight(equal), survival)
        print(f"Four contacts   p={p:.2f}   equal-prior echo success {1-weight(equal)/2:.8f}")


if __name__ == "__main__":
    rng = np.random.default_rng(1423)
    check_records(rng)
    check_noise(rng)
    check_sector(rng)
    check_flags()
    check_paths(rng)
    check_static(rng)
