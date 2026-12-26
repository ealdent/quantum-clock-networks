"""Write the first reading reversibly, keeping all positions, labels and answers."""
import numpy as np

from check_clock_pairing import dm, same
from check_clock_renew import basis


def writer(n):
    projectors = np.array([dm(v) for v in basis(n)])
    k, b = np.indices((n, n))
    return projectors[k-b].transpose(0, 2, 1, 3).reshape(n*n, n*n)


def local(n, rng):
    w = writer(n)
    same(w.conj().T @ w, np.eye(n*n))
    # Unknown classical starting position, arbitrary entangled switch.
    a = rng.normal(size=(n, n, 3)) + 1j*rng.normal(size=(n, n, 3))
    a /= np.linalg.norm(a)
    y = np.einsum('kqbi,bix->kqbx', w.reshape((n,)*4), a)
    reduced = np.einsum('kqbx,kqby->kqxy', y, y.conj())
    same(reduced, np.broadcast_to(reduced.mean(axis=1, keepdims=True), reduced.shape))
    same(reduced.sum(axis=(0, 1)), np.einsum('bix,biy->xy', a, a.conj()))
    # A perfectly coherent uniform memory has a different effect.
    z = np.kron(np.ones(n)/np.sqrt(n), a[0].T).T
    same(w @ z, z)


def panel(rng):
    # Two clock levels. Restrict the apparatus to |jjkk> (four states).
    # The measurement is the product of local yes/no projections.
    n, m, d = 4, 2, 4
    j, k = np.indices((m, m)).reshape(2, -1)
    total = j-k
    sums = np.indices((n, n)).reshape(2, -1).sum(axis=0)
    desired = np.array([dm(np.exp(1j*np.pi*s*j/m)/m) for s in sums])
    blocked = desired*np.equal.outer(total, total)
    turns = np.array([dm(np.exp(1j*np.pi*s*total/m)) for s in sums])
    # Index order memory pair, switch pair, apparatus.
    labels = n*n
    p = labels**2
    plan = np.tile(blocked, (labels, 1, 1))/p
    conserved = np.equal.outer(total, total)
    yes = (j == k).astype(float)
    yy = dm(yes/m)
    first = np.diag(yes/m)
    detector = np.array([yy, first-yy, first-yy, np.eye(d)-2*first+yy])
    wanted = np.einsum('qab,yba->qy', desired, detector).real/p
    same(detector*conserved, detector)
    # The stationary input is the inverse image of a classical schedule.
    # Form its blocks by conjugating the diagonal schedules separately.
    w = writer(n).reshape((n,)*4)
    left_right = np.einsum('abcd,efgh->aebfcgdh', w, w).reshape(p, p)
    arbitrary, _ = np.linalg.qr(rng.normal(size=(p, p)) + 1j*rng.normal(size=(p, p)))
    for u in [left_right, arbitrary]:
        source = np.zeros((p, p, d, d), dtype=complex)
        output = np.zeros((p, d, d), dtype=complex)
        for a in range(d):
            for b in range(d):
                if conserved[a, b]:
                    block = (u.conj().T*plan[:, a, b]) @ u
                    source[:, :, a, b] = block
                    output[:, a, b] = np.diag(u @ block @ u.conj().T)
        same(np.trace(source, axis1=2, axis2=3), np.eye(p)/p)
        same(source*conserved, source)
        same(output, plan)
        outputs = output.reshape(labels, labels, d, d)*turns[None]
        actual = np.einsum('kqab,yba->kqy', outputs, detector)
        same(actual, np.broadcast_to(wanted, actual.shape))
        same(actual.sum(), 1)


if __name__ == "__main__":
    generator = np.random.default_rng(80851)
    for size in range(2, 9):
        local(size, generator)
    panel(generator)
    print("Two through eight labels. All writer matrices are unitary.")
    print("Classical pointer positions preserve fresh labels. Uniform coherent positions leave inputs intact.")
    print("Two levels, four settings. Local writers and a dense unitary, 256-dimensional control panel.")
    print("The initial joint panel is maximally mixed. Both stationary replacements match all 1024 records.")
