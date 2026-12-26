"""A finite check of the sharp two-site classical label alphabet.

Label functions are arbitrary maps with one value for each of ten memory
energy eigenstates. The two links need not use the same encoding.
"""
from itertools import product

import numpy as np

from check_clock_pairing import table, match, pair, same, pinch, law

rungs = range(10)


def trits():
    labels = np.array(list(product(range(3), repeat=10)), dtype=np.int8)
    # A row with an internal collision at separation 6 already fails:
    # use that pair on one side and an unchanged energy on the other.
    keep = (labels[:, 6:] != labels[:, :4]).all(axis=1)
    words = labels[keep]
    # Two labelings with the same set of monochromatic distances are
    # interchangeable in this existence test. Both signs are allowed.
    gaps = np.column_stack([(words[:, k:] == words[:, :10-k]).any(axis=1)
                            for k in rungs])
    masks = np.unique(gaps, axis=0)
    signed = np.hstack([masks[:, :0:-1], masks]).astype(int)
    # Count pairs of signed distances with sum 6.
    witness = signed[:, 6:] @ signed[:, 6:][:, ::-1].T
    assert witness.min() > 0
    print(f"{len(labels)} ternary rules per site, {len(masks)} surviving distance patterns")
    print(f"Each of {len(labels)**2} pairs of rules leaves at least one hidden gap of six")


def four_labels():
    # Energy k/3. The two clocks together have gap 2.
    tag = lambda k: k//3 % 4
    for a, b, c, d in product(rungs, repeat=4):
        if a+b == c+d+6:
            assert (tag(a), tag(b)) != (tag(c), tag(d))
    # Check both signs, fractional energies and many periods using
    # integer arithmetic in units such that the requested gap is 2*n.
    n = 17
    values = np.arange(-1200, 1201)
    colors = values//n % 4
    repeated = {int(t) for t in range(1, len(values))
                if np.any(colors[t:] == colors[:-t])}
    signed = repeated | {-k for k in repeated} | {0}
    assert all(2*n-k not in signed for k in signed)
    print("Four labels separate the gap on both ladders and a 2401-point signed grid")


def delivered(paths, active):
    # Two matching clock states |00> and |11>, correlated with memory
    # basis states carried on the two links. Energies are thirds.
    mem = np.array(paths)
    before = np.array([0, 6])+mem.sum(axis=1)
    assert before[0] == before[1]
    # Apply both independent record writes on the supported subspace.
    flags = (mem//3 % 4)*np.array(active)
    which = 4*flags[:, 0]+flags[:, 1]
    write = np.zeros((2, 16))
    write[np.arange(2), which] = 1
    prefix = (write @ write.T)/2
    # Send the meter pair with complementary labels. Environment retains
    # the energy difference. Its distinct energies are orthogonal states.
    energy = mem.sum(axis=1)[:, None]-np.array([6, 0])
    e = np.unique(energy)
    v = np.zeros((2, 4, len(e)))
    for i, j in product(range(2), repeat=2):
        v[i, 3*(1-j), e == energy[i, j]] = 1/np.sqrt(2)
    same(np.einsum("ibr,jbr->ij", v, v), np.eye(2))
    state = np.zeros((4, 4))
    state[np.ix_([0, 3], [0, 3])] = prefix
    out = np.einsum("ac,abr,cdr->abcd", state, v[[0, 0, 0, 1]], v[[0, 0, 0, 1]])
    return out.reshape(16, 16)


def trials():
    reference = np.kron(pair(1), pair(1))
    free = match(table(reference))
    same(free, [[.75, .5], [.5, .25]])
    total = 0
    for i, j, k, l in product(rungs, repeat=4):
        if i+j != k+l+6:
            continue
        paths = [(i, j), (k, l)]
        total += 1
        for a, b in product(range(2), repeat=2):
            out = delivered(paths, (a, b))
            same(out, pinch(out, law))
            same(out.trace(), 1)
            if not a and not b:
                same(out, pinch(reference, law))
            actual = table(out)
            dist = np.abs(table(reference)-actual).sum(axis=(-1, -2))/2
            lost = (a and i//3 != k//3) or (b and j//3 != l//3)
            same(match(actual), np.full((2, 2), .5) if lost else free)
            if a and b:
                same(dist.max(), .25)
                same(dist.mean(), .125)
    print(f"{total} stationary layouts, four independent recording choices, all answer pairs verified")
    print("Both sites write: worst error 0.250, average 0.125 over the four clock turns")


if __name__ == "__main__":
    trits()
    four_labels()
    trials()
