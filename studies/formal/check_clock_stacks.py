"""Build stacks by the local tests, without choosing an orbit.

Fix the common lamp and pad sector for the combinatorial calculation.
The last two checks use one fixed bank and two allowed words in each
of five other banks. They test an example, not a claim about a gap
on the entire unconstrained Hilbert space.
"""
from itertools import combinations, product
from math import ceil, sqrt

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def failures(a):
    return tuple((x == a[i-1]) == (i == 0) for i, x in enumerate(a))


def stack_table(n):
    masks = list(product(range(2), repeat=n))
    legal = [a for a in masks if sum(failures(a)) == 1]

    def accepts(a, b):
        d = failures(a)
        mismatch = tuple(i != j for i, j in zip(a, b))
        return all((not mismatch[i] or d[i] != d[(i+1) % n])
                   and (not d[i] or mismatch[i] != mismatch[i-1]) for i in range(n))

    def side(a, b):
        k, = [i for i in range(n) if a[i] != b[i]]
        return failures(a)[k]

    links = {a: [b for b in masks if accepts(a, b)] for a in legal}
    assert all(len(bs) == 2 and set(bs) <= set(legal) for bs in links.values())
    lines = [(a,) for a in legal]
    for m in range(2, 2*n+2):
        lines = [s+(b,) for s in lines for b in links[s[-1]]
                 if m == 2 or all(x == y or y == z for x, y, z in zip(s[-2], s[-1], b))]
        assert len(lines) == 4*n
        for s in lines:
            assert len({side(a, b) for a, b in zip(s, s[1:])}) == 1
        for i in range(m):
            assert len({(s[i], side(s[0], s[1])) for s in lines}) == 4*n
        unseen = max(sum(not any(col) for col in zip(*s)) for s in lines)
        assert unseen == max(0, n-m+1)
        distance = min(sum(x != y for x, y in zip(s, t)) for s, t in combinations(lines, 2))
        assert distance == m-ceil(m/n)
        if n == 6 and m <= 8:
            print(f"{m:2} banks   {unseen:2} never lit   {2**max(0,unseen-1):2} sources   {distance:2} apart")
        if m == n:
            at_anchor = [s for s in lines if not any(s[0])]
    return at_anchor


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2e-12, rtol=0)


def bank_block(rows, error):
    """Five binary bank choices. Bits 0,1 form X, bits 2,3,4 form Y.
    Both logical codewords agree at the omitted, fixed sixth bank.
    Every term touches at most X and bit 2, or Y and bit 1.
    """
    a, b = rows
    assert a[0] == b[0] and all(x != y for x, y in zip(a[1:], b[1:]))
    basis = list(product(range(2), repeat=5))
    valid = [s for s in basis if (a[0],)+tuple(rows[v][j+1] for j, v in enumerate(s)) in rows]
    assert valid == [basis[0], basis[-1]]
    p = 1-error
    coupling = sqrt(error*p/2)
    H = np.zeros((32, 32))
    for i, s in enumerate(basis):
        x, y = s[:2], s[2:]
        # Local diagonal terms. A mixed group shifts the diagonal toward 1/2.
        base = ((error, .5), (p, error))[s[1]][s[2]]
        dx, dy = len(set(x)) > 1, len(set(y)) > 1
        H[i, i] = base+(.5-base)*dx+(.5-base)*dy
        if not dx and s[2] == 0:
            H[i, basis.index(tuple(1-v for v in x)+y)] = -coupling
        if not dy and s[1] == 1:
            H[i, basis.index(x+tuple(1-v for v in y))] = -coupling
    close(H, H.T)
    close(H[0, -1], 0)
    values, vectors = np.linalg.eigh(H)
    close(values[[0, 1, -1]], [0, error, 1])
    w = vectors[:, 0]**2
    close(w[[0, -1, basis.index((1, 1, 0, 0, 0))]], [p/2, p/2, error])
    # Separate example on a single bank. The two components differ only
    # in the first binary choice. The second is an invalid alignment.
    phi = np.zeros(32)
    phi[0], phi[16] = sqrt(p), sqrt(error)
    local = np.array([[1-sqrt(error), sqrt(p)], [sqrt(p), 1+sqrt(error)]])/2
    test = np.kron(local, np.eye(16))
    close(test @ test, test)
    close(test, test.T)
    diff = phi @ test @ phi - test[0, 0]
    close(diff, sqrt(error))
    return diff, (values[1]-values[0])/(values[-1]-values[0])


print("Six cells per bank. Counts use the least informative valid line.")
for n in range(2, 10):
    rows = stack_table(n)
    if n == 6:
        example = rows
print("Verified 2..9 cells, stack lengths 2 through 2n+1")
print("Separate five-bit examples: faulty weight, probability shift, gap/width")
for fraction in (.0001, .01, .04, .10):
    shift, ratio = bank_block(example, fraction)
    print(f"{fraction:.4f}   {shift:.4f}   {ratio:.4f}")
