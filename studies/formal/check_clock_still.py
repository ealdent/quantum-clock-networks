"""Stationary rivals for the local clock game. Each edge flips one bit.

Build the projectors from neighbourhood rules and independently test each
support using one-site X and Z commutators. Compare the lowest eigenvector
to a signed ray and its detector tables to the earlier scheduled circuit.
The optional hidden record H is separate from W. In a separate test, release
Q by dropping its penalty and exchange the encoded bit with a local intent R.
"""
from itertools import product
from math import sqrt

import numpy as np
from scipy import sparse

import check_clock_order_echo as reference


if not __debug__:
    raise RuntimeError("Enable Python assertions for these checks")

# An optional leading Fourier register H is absent in the base model.
H, D, B, X1, X2, A1, A2, Q, K, W = bits = [1 << j for j in reversed(range(10))]
hadamard = np.array([[1, 1], [1, -1]]) / sqrt(2)


def same(a, b):
    np.testing.assert_allclose(a, b, atol=2e-11, rtol=0)


def phase(words):
    h, d, b, i, j, a, c, q, k, w = [(words & bit) != 0 for bit in bits]
    parity = (d & b) ^ (d & j & a) ^ (~d & i & c) ^ (d & k & ~q & w) ^ (d & k & h)
    return 1 - 2*parity


def edge_sign(bit, words):
    """Neighbourhood rules. For a D flip the guard has already been applied."""
    h, d, b, i, j, a, c, q, k, w = [(words & mask) != 0 for mask in bits]
    rule = {
        D: b, B: d, X1: ~d & c, X2: d & a, A1: d & j, A2: ~d & i,
        Q: d & k & w, K: d & ((~q & w) ^ h), W: d & k & ~q, H: d & k,
    }
    return 1 - 2*rule[bit]


def support(p, words):
    """A bit is idle exactly when its two Pauli generators commute with p."""
    out = []
    for bit in bits:
        if bit >= len(words):
            continue
        x = sparse.csr_matrix((np.ones(len(words)), (words, words ^ bit)), shape=p.shape)
        z = sparse.diags(np.where(words & bit, -1., 1.))
        if (p @ x - x @ p).nnz or (p @ z - z @ p).nnz:
            out.append(bit)
    return out


def terms(pin, tag):
    n = 1024 if tag else 512
    words = np.arange(n)
    signs = phase(words)
    for bit in bits if tag else bits[1:]:
        if bit == Q and pin is not None:
            p = sparse.diags(((words & Q != 0) != pin).astype(float))
        else:
            active = words if bit != D else words[words & (A1 | A2 | W | H) == 0]
            targets = active ^ bit
            off = -.5 * edge_sign(bit, active)
            same(off, -.5 * signs[active] * signs[targets])
            flip = sparse.csr_matrix((off, (active, targets)), shape=(n, n))
            p = flip + sparse.diags(np.isin(words, active).astype(float)/2)
        p = p.tocsr()
        assert (p - p.T).nnz == (p @ p - p).nnz == 0
        local = support(p, words)
        assert bit in local and len(local) <= 5 + int(tag and bit == D)
        if bit == D:
            assert local == ([H] if tag else []) + [D, B, A1, A2, W]
        yield bit, p, len(local)


def ground(pin, tag):
    penalties = list(terms(pin, tag))
    law = sum(p for _, p, _ in penalties)
    sizes = [size for _, _, size in penalties]
    words = np.arange(law.shape[0])
    ray = phase(words)
    if pin is not None:
        ray[(words & Q != 0) != pin] = 0
    same(law @ ray, 0)
    energies, vectors = np.linalg.eigh(law.toarray())
    same(energies[0], 0)
    gap = energies[1] - energies[0]
    assert gap > .01
    if tag:
        assert .0402681 < gap < .0402683
    else:
        assert .0760557 < gap < .0760558
        # Removing the phase leaves independent flips except in the X_D = -1
        # sector. Its lowest block is diag(0,1,2,3) + u u^T / 8,
        # u = (1,sqrt(3),sqrt(3),1), on the three guard bits.
        same(np.polyval([4, -28, 62, -44, 3], gap), 0)
    psi = vectors[:, 0] * np.sign(vectors[:, 0] @ ray)
    same(psi, ray / np.linalg.norm(ray))
    return psi.reshape((-1,) + (2,)*9), gap, sizes


def exchange(arms):
    """Check ClockStillChoice, using the two pinned eigenstates as code columns."""
    released = sum(p for bit, p, _ in terms(None, False) if bit != Q)
    n = released.shape[0]
    code = np.column_stack(arms)
    same(code.T @ code, np.eye(2))
    same(released @ code, 0)
    # Conjugating by the signs gives a graph Laplacian. One kernel vector
    # per connected component proves the two columns exhaust the kernel.
    gauge = sparse.diags(phase(np.arange(n)).astype(float))
    lap = gauge @ released @ gauge
    edges = sparse.diags(lap.diagonal()) - lap
    assert edges.min() >= 0 and (edges - edges.T).nnz == 0
    same(lap @ np.ones(n), 0)
    assert sparse.csgraph.connected_components(edges, directed=False, return_labels=False) == 2

    # R occupies the leading bit here. No hidden H is present.
    R = n
    words = np.arange(2*n)
    differ = (words & R != 0) ^ (words & Q != 0)
    target = words ^ (differ * (R | Q))
    sign = 1 - 2*(differ & (words & (D | K | W) == (D | K | W)))
    swap = sparse.csr_matrix((sign, (words, target)), shape=(2*n, 2*n))
    assert support(swap, words) == [R, D, Q, K, W]
    assert (swap - swap.T).nnz == (swap @ swap - sparse.eye(2*n)).nnz == 0
    law = sparse.kron(sparse.eye(2), released, format="csr")
    assert (law @ swap - swap @ law).nnz == 0
    basis = np.kron(np.eye(2), code)  # columns in logical (R,Q) order
    same(swap @ basis, basis[:, [0, 2, 1, 3]])
    print("Without P_Q the kernel has dimension 2. The five-site signed swap commutes with the law and exchanges R and logical Q.")


def decode_state(psi):
    # X basis for H (if present), B, A1, A2 and W. Bob's bit remains coherent.
    hidden = hadamard if len(psi) == 2 else np.eye(1)
    return np.einsum("th,pb,ra,sc,uw,hdbijacqkw->tdpijrsqku", hidden,
                     hadamard, hadamard, hadamard, hadamard, psi, optimize=True)


def decode(psi, pin, tag):
    logical = decode_state(psi)
    predicted = np.zeros_like(logical)
    for d, i, j, q, k in product(range(2), repeat=5):
        if pin is None or q == pin:
            predicted[tag*d*k, d, d, i, j, d*j, (1-d)*i, q, k, d*k*(1-q)] = 1
    same(logical, predicted / np.linalg.norm(predicted))
    return logical


def detector_table(ket):
    """P(q,k,a1,a2,b,c | x1,x2,y,z). The input labels have joint mass 1/4."""
    # In the circuit the final target differs between D branches only if
    # the A records already separate them, so no target is needed here.
    out = np.empty((2,)*10)
    for y, z in product(range(2), repeat=2):
        bob = (np.eye(2), hadamard)[y]
        charlie = np.array([[4, (-1)**z * 3], [(-1)**z * 3, -4]]) / 5
        amps = np.einsum("eb,fd,hdbijacqkw->qkijacefwh", bob, charlie, ket)
        out[:, :, :, :, y, z] = 4*(amps**2).sum(axis=(-2, -1))
    return out


def complementary(psi, table):
    """These two measurements require separate copies from the detector test."""
    words = np.arange(psi.size)
    sign = np.where(words & (D | K | W) == (D | K | W), -1., 1.)
    split = [psi * (words & Q == q*Q).reshape(psi.shape) for q in (0, 1)]
    same(sum(detector_table(decode_state(part)) for part in split), table)
    for states, expected in (([psi], [.875, 1]), (split, [.5, .5])):
        pair = sum(state.ravel() * state.ravel()[words ^ Q] for state in states)
        same([(1 + pair.sum())/2, (1 + pair @ sign)/2], expected)
    print("P(+X_Q), P(+signed X_Q)   coherent 0.875, 1.000    Z-dephased 0.500, 0.500")


def five_qubits():
    """Standalone bet in physical D,B,Q,K,W order. There are no setting sites."""
    words = np.arange(32)
    masks = [16, 8, 4, 2, 1]
    d, b, q, k, w = [(words & mask) != 0 for mask in masks]
    rules = [b, d, d & k & w, d & ~q & w, d & k & ~q]
    law = np.zeros((32, 32))
    sizes = []
    for mask, rule in zip(masks, rules):
        active = words[~w] if mask == 16 else words
        p = np.zeros_like(law)
        p[active, active] = .5
        p[active, active ^ mask] = rule[active] - .5
        same(p.T, p)
        same(p @ p, p)
        sizes.append(len(support(sparse.csr_matrix(p), words)))
        law += p
    assert sizes == [3, 2, 4, 4, 4]
    energies, states = np.linalg.eigh(law)
    same(energies[:2], [0, 1 - 1/sqrt(2)])
    ray = (1 - 2*((d & b) ^ (d & k & ~q & w))) / sqrt(32)
    psi = states[:, 0] * np.sign(states[:, 0] @ ray)
    same(psi, ray)

    # Bob reads physical Z. Charlie reads (7Z+24X)/25 on D. Sum all K,W.
    charlie = np.array([[4, 3], [3, -4]]) / 5
    amps = np.einsum("cd,dbqkw->qbckw", charlie, psi.reshape((2,)*5))
    joint = (amps**2).sum(axis=(3, 4))
    same(joint.sum(axis=(1, 2)), [.5, .5])
    equal = np.trace(joint, axis1=1, axis2=2)
    same(equal, [.37, .49])
    win = joint[0, 0, 1] + joint[0, 1, 0] + equal[1]
    same([equal.sum(), win], [.86, .62])
    print(f"Five qubits D,B,Q,K,W  supports {''.join(map(str, sizes))}  "
          f"agreement {equal.sum():.2f}  unconditional win {win:.2f}")


def check():
    bell = (reference.basis(0) + reference.basis(1)) / sqrt(2)
    print("Term support sizes in order (H),D,B,X1,X2,A1,A2,Q,K,W. H is an extra hidden tag.")
    arms = []
    for pin, tag in ((None, False), (0, False), (1, False), (None, True)):
        psi, gap, sizes = ground(pin, tag)
        if pin is not None:
            arms.append(psi.ravel())
        probs = detector_table(decode(psi, pin, tag))
        same(probs.sum(axis=(0, 1, 6, 7, 8, 9)), 1)
        for q, k in product(range(2), repeat=2):
            weight = .25 if pin is None else .5*(q == pin)
            arm = "echo" if q and not tag else "partial"
            same(probs[q, k], weight*reference.table(bell, arm, tick=k, tune=24/7))
        # Agreement is tested at x1=x2=0, y=1, z=0. Both k values count.
        cells = probs[:, :, 0, 0, 1, 0].sum(axis=(1, 2, 3))
        mass = cells.sum(axis=(1, 2))
        equal = np.trace(cells, axis1=1, axis2=2)
        same(equal, mass * [.74, .74 if tag else .98])
        win = mass[0] - equal[0] + equal[1]
        p = .5 if pin is None else pin
        same(win, (1-p)*.26 + p*(.74 if tag else .98))
        g, h, score = reference.scores(probs.sum(axis=(0, 1)))
        same([g, h], [1, .69+.12*p*(1-tag)])
        name = "extra H" if tag else "fair q" if pin is None else f"pin q={pin}"
        print(f"{name:8} gap {gap:.8f}  supports {''.join(map(str, sizes))}  "
              f"agreement {equal.sum():.2f}  win {win:.2f}  S {score:.2f}")
        if pin is None:
            complementary(psi, probs)
    print("Each kernel is one-dimensional. All four 1024-entry tables match.")
    exchange(arms)
    five_qubits()


if __name__ == "__main__":
    check()
