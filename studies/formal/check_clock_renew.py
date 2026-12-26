"""Two complementary local readings on arbitrary joint inputs with no postselection."""
import numpy as np

from check_clock_pairing import dm, same


def basis(s):
    n = np.arange(s)
    return np.exp(2j*np.pi*np.outer(n, n)/s)/np.sqrt(s)


def check(s, rng):
    u = basis(s)
    proj = np.array([dm(v) for v in u])
    same(proj.sum(axis=0), np.eye(s))
    same(proj @ proj, proj)
    vecs = np.kron(u, u)
    steps = np.array([dm(v) for v in vecs])
    for i in range(s):
        for j in range(s):
            same(steps[i*s+j], np.kron(proj[i], proj[j]))
    # Gram matrices of the s^2 environment columns for each output.
    same(np.einsum('dai,daj->aij', steps, steps.conj()),
         np.broadcast_to(np.eye(s*s)/s**2, steps.shape))
    n = s*s
    for _ in range(6):
        # The last two indices are a separate system and a purification.
        x = rng.normal(size=(n, 5, 3)) + 1j*rng.normal(size=(n, 5, 3))
        x /= np.linalg.norm(x)
        target = np.einsum('iar,ibr->ab', x, x.conj())
        out = np.einsum('dji,iar->djar', steps, x, optimize=True)
        # We may see the classical outcome d. Each command pair j must
        # be independent of both d and everything outside the switch.
        blocks = np.einsum('djar,djbr->djab', out, out.conj())
        total = blocks.sum(axis=1)
        same(total.sum(axis=0), target)
        same(blocks, np.broadcast_to(total[:, None]/n, blocks.shape))
        same(blocks.sum(axis=0), np.broadcast_to(target/n, (n, 5, 5)))
    # The original command basis does not work. A supplier can force 0.
    same(np.abs(vecs[0])**2, np.full(n, 1/n))
    assert np.max(np.abs(np.eye(n)[0]-1/n)) > .5


def three():
    # Work on the span |jjkk>. The controls on the two links are
    # included for the conditioned stationary imitation.
    s, m = 6, 3
    j, k = np.indices((m, m)).reshape(2, -1)
    choices = np.indices((s, s)).reshape(2, -1).sum(axis=0)
    w = np.exp(1j*np.pi*np.outer(choices, j)/m)/m
    target = np.array([dm(v) for v in w])
    imitation = target * np.equal.outer(j-k, j-k)
    p = np.kron(basis(s), basis(s))
    # The imitating state starts label-diagonal. First measure the
    # Fourier basis and then use the ordinary labels, counting all runs.
    after = (abs(p.T)**2 @ abs(p)**2) @ imitation.reshape(s*s, -1)
    phase = np.exp(1j*np.pi*np.outer(choices, j-k)/m)
    changed = after.reshape(imitation.shape) * np.array([dm(v) for v in phase])
    # Both local yes events require matching clock and meter labels.
    test = dm((j == k)/m)

    def yes(r):
        return np.einsum('iab,ba->i', r, test)/s**2

    same(yes(imitation), yes(target))
    same(972*yes(target)[[0, s+1]], [3, 0])
    same(972*yes(changed), np.ones(s*s))


if __name__ == "__main__":
    generator = np.random.default_rng(7345)
    for size in range(2, 9):
        check(size, generator)
    three()
    print("42 arbitrary correlated inputs, two to eight labels each, all local outcomes retained.")
    print("Each pair of labels has equal weight even given the two classical outcomes and the spectator.")
    print("Three levels. Expected joint hits in 972 runs at labels (0,0) and (1,1).")
    print("Proposed source 3 and 0. Stationary imitation 3 and 0 before the intervention, 1 and 1 after.")
