"""Local clock switch. Compare the autonomous drain with the two-slot game.

The simulation constructs each reversible link on ten bits. The terminal
detectors use explicit real basis vectors. The earlier circuit is only an
independent reference for the joint table, including both internal coins.
"""
from itertools import product
from math import sqrt

import numpy as np
from scipy import sparse
from scipy.linalg import expm, solve_continuous_lyapunov

import check_clock_order_echo as reference


if not __debug__:
    raise RuntimeError("Enable Python assertions for these checks")

SITES = 15
DIM = 2**10
# Basis masks from most to least significant bit.
B, D, T, C, A1, A2, M, W, Q, K = (1 << j for j in reversed(range(10)))


def same(a, b):
    np.testing.assert_allclose(a, b, atol=2e-11, rtol=0)


def contact(j, command=False):
    """One resident command sector. Backward hopping uses the adjoint."""
    col = np.arange(DIM)
    row = col.copy()
    lab1 = (col & D != 0) == (j > 8)
    if j == 8:
        row[col & K != 0] ^= C
    elif j != 7:
        slot = j if j < 7 else j-8
        if slot == 1:
            a = np.where(lab1, A1, A2)
            swap = (col & T != 0) != (col & a != 0)
            row[swap] ^= T | a[swap]
        elif slot in (2, 6):
            row[lab1 & (col & C != 0)] ^= M
        elif slot in (3, 5):
            flip = lab1 & (col & M != 0)
            if slot == 5:
                flip &= col & Q != 0
            row[flip] ^= W
    # The gap Hadamard acts on both rails. The resident coin acts at lab 1.
    if j in (4, 7, 12):
        bit = K if j == 7 else Q
        active = col if j == 7 else col[lab1]
        diagonal = np.ones(DIM)
        diagonal[active] = np.where(active & bit, -1, 1)/sqrt(2)
        coin = sparse.diags(diagonal) + sparse.csr_matrix(
            (np.full(len(active), 1/sqrt(2)), (active ^ bit, active)), shape=(DIM, DIM))
        if command and bit == Q:
            # The local Z is part of the contact, after the two writes.
            return coin @ sparse.diags(np.where(lab1 & (col & Q != 0), -1., 1.))
        return coin
    return sparse.csr_matrix((np.ones(DIM), (row, col)), shape=(DIM, DIM))


def walk(links):
    """Full no-capture generator, with a single route-blind end drain."""
    blocks = sparse.block_diag(links, format="coo")
    n = SITES*DIM
    hop = sparse.csr_matrix((blocks.data, (blocks.row + DIM, blocks.col)), shape=(n, n))
    # The jump acts on position only, tensored with identity on all ten bits.
    drain = sqrt(2)*sparse.eye(DIM, n, k=n-DIM)
    generator = -1j*(hop + hop.conj().T) - (drain.T @ drain)/2
    same(sparse.linalg.norm(generator + generator.conj().T + drain.T @ drain), 0)
    return generator, drain


def reduced_walk():
    """Check mass balance, mean capture time and the finite-time bound."""
    shift = np.diag(np.ones(SITES-1), -1)
    a = shift - shift.T
    a[-1, -1] = -1
    same(a.T + a, -2*np.diag(np.arange(SITES) == SITES-1))
    integral = solve_continuous_lyapunov(a.T, -np.eye(SITES))
    same(integral[0, 0], 29/2)
    print("15 sites, mean capture time 14.5 in inverse hopping units")
    for t in (10, 15, 50, 145, 1000):
        f = expm(t*a)[:, 0]
        survival = f @ f
        assert 0 <= survival <= min(1, 29/(2*t)) + 1e-12
        print(f"t = {t:4d}   survival {survival:.8f}   captured {1-survival:.8f}")
    return a


def terminal(links, full, drain, reduced, x1, x2, seed, flip=False):
    initial = np.zeros((2,)*10)
    for d in (0, 1):
        initial[d, d, 0, 0, x1, x2, 0, 0, :, 0] = seed/sqrt(2)
    states = [initial.ravel()]
    for u in links:
        states.append(u @ states[-1])
    # Test the full generator on every column of this invariant subspace.
    lift = sparse.block_diag([((-1j)**j * state)[:, None] for j, state in enumerate(states)])
    same(sparse.linalg.norm(full @ lift - lift @ sparse.csr_matrix(reduced)), 0)
    same((lift.conj().T @ lift).toarray(), np.eye(SITES))
    captured = (drain @ lift).toarray()
    same(captured[:, :-1], 0)
    same(captured[:, -1], sqrt(2)*(-1j)**(SITES-1)*states[-1])
    end = states[-1].reshape((2,)*10)
    for d, q, k in product(range(2), repeat=3):
        weight = (seed[0] + (-1)**(q+flip) * seed[1])**2 / 8
        # No route information in M,W when k=0, for either q.
        same(np.sum(end[d, d, :, k, :, :, 0, d*k*(1-q), q, k]**2), weight)
    return end


def history(links, x1, x2, seed):
    """A different law on the same links. Trace position without filtering."""
    cols = np.zeros((2,)*10)
    for d in (0, 1):
        cols[d, d, 0, 0, x1, x2, 0, 0, :, 0] = seed/sqrt(2)
    rows = [cols.ravel()]
    for u in links + [sparse.eye(DIM)]*2:
        rows.append(2*(u @ rows[-1]))
    ket = np.stack(rows)
    ket /= np.linalg.norm(ket)
    for j, u in enumerate(links):
        same(ket[j+1] - 2*(u @ ket[j]), 0)
    same(ket[-2:], 2*ket[-3:-1])
    return ket.reshape((-1,) + (2,)*10)


def measure(states, r, route_tag=False):
    """Return P(q,k,a1,a2,b,c | x1,x2,y,z), keeping every coin outcome."""
    out = np.empty((2,)*10)
    bob = [np.eye(2), np.array([[1, 1], [1, -1]])/sqrt(2)]
    for (x1, x2), ket in states.items():
        for y, z in product(range(2), repeat=2):
            u, v = sqrt((1+r)/2), (-1)**z * sqrt((1-r)/2)
            charlie = np.array([[u, v], [v, -u]])
            # Sum the route amplitudes before squaring unless an extra
            # register contains an orthogonal copy of the route j.
            amps = np.einsum("bi,cj,ijtdafmwqk->qkafbctdmwj", bob[y], charlie, ket)
            if not route_tag:
                amps = amps.sum(axis=-1)
            out[:, :, x1, x2, y, z] = (amps**2).reshape((2,)*6 + (-1,)).sum(axis=-1)
    same(out.sum(axis=(0, 1, 6, 7, 8, 9)), 1)
    return out


def internal_game(probs):
    """Score every trial at fixed bases. Predict agreement iff the local coin says erase."""
    joint = probs[:, :, 0, 0, 1, 0].sum(axis=(1, 2, 3))
    return sum(joint[q, b, c] for q, b, c in product(range(2), repeat=3) if q == (b == c))


def check():
    links = [contact(j) for j in range(1, SITES)]
    for u in links:
        same(sparse.linalg.norm(u.T @ u - sparse.eye(DIM)), 0)
    full, drain = walk(links)
    reduced = reduced_walk()
    bell = (reference.basis(0) + reference.basis(1))/sqrt(2)
    print("Seed   r         G           H           S     (both coins ignored)")
    for name, seed, visibility in [("+", np.array([1, 1])/sqrt(2), .5),
                                    ("0", np.array([1, 0]), .75),
                                    ("-", np.array([1, -1])/sqrt(2), 1)]:
        states = {(i, j): terminal(links, full, drain, reduced, i, j, seed)
                  for i, j in product(range(2), repeat=2)}
        if name == "-":
            controlled = [contact(j, command=True) for j in range(1, SITES)]
            gen, jump = walk(controlled)
            for (i, j), end in states.items():
                same(terminal(controlled, gen, jump, reduced, i, j,
                              np.array([1, 1])/sqrt(2), flip=True), end)
        for r in (7/25, 1/sqrt(2)):
            s = sqrt(1-r*r)
            probs = measure(states, r)
            for q, k in product(range(2), repeat=2):
                arm = "echo" if q else "partial"
                weight = (seed[0] + (-1)**q * seed[1])**2 / 4
                same(probs[q, k], weight*reference.table(bell, arm, tick=k, tune=s/r))
            total = probs.sum(axis=(0, 1))
            g, h, score = reference.scores(total)
            same([g, h], [1, .5 + (r + visibility*s)/4])
            if r == 7/25:
                bc = total[0, 0, 1, 0].sum(axis=(0, 1))
                same(bc.sum(axis=0), [.5, .5])
                same(bc.sum(axis=1), [.5, .5])
                same(np.trace(bc), .5 + .48*visibility)
                histories = {key: history(links, *key, seed) for key in states}
                # Normalize each history site for measure(), then restore its Born weight.
                weights = 4.**np.arange(SITES+2)
                weights /= weights.sum()
                approx = sum(w*measure({key: ket[j]/sqrt(w) for key, ket in histories.items()}, r)
                             for j, w in enumerate(weights))
                tv = np.abs(approx - probs).sum(axis=(0, 1, 6, 7, 8, 9))/2
                assert tv.max() <= 1/64
                rival = reference.scores(approx.sum(axis=(0, 1)))[2]
                print(f"     Agreement {np.trace(bc):.2%}   stationary score {rival:.8f}   max TV {tv.max():.8f}")
                if name != "0":
                    assert (score > 1.75) == (rival > 1.75)
            print(f"{name:4} {r:.6f}  {g:.8f}  {h:.8f}  {score:.8f}")
            # A distinguishable route tag removes both off-diagonal blocks.
            tagged = measure(states, r, route_tag=True)
            same(reference.scores(tagged.sum(axis=(0, 1)))[2], 1.5 + r/4)
            if name == "0" and r == 7/25:
                # An extra copy of the write d*k marks the route only when k=1.
                written = probs.copy()
                written[:, 1] = tagged[:, 1]
                same([internal_game(table) for table in (probs, written, tagged)], [.62, .5, .5])
                print("     Internal coin wins 62.00%, with a hidden copy 50.00%")
    print("Orthogonal route tag at r = 7/25 gives 1.57000000 for every seed.")


if __name__ == "__main__":
    check()
