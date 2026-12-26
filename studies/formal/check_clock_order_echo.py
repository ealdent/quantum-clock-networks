"""Order-record intervention on the switch of van der Lugt, Barrett & Chiribella.

Use their Fig. 3 and Eq. (6), https://doi.org/10.1038/s41467-023-40162-8.
The two reversible records and controls below are proposed additions.
All amplitudes here are real. Sum all branches without postselection.
"""
from itertools import product
from math import sqrt

import numpy as np


if not __debug__:
    raise RuntimeError("Enable Python assertions for these checks")


def same(a, b):
    np.testing.assert_allclose(a, b, atol=2e-14, rtol=0)


# Prepare B (Bob), D (order control), M (memory), W (witness).
def basis(d):
    ket = np.zeros((2,) * 4)
    ket[d, d, 0, 0] = 1
    return ket


def cnot(ket, control, target):
    out = ket.copy()
    view = np.moveaxis(out, (control, target), (0, 1))
    view[1] = view[1, ::-1].copy()
    return out


def write(ket):
    return cnot(cnot(ket, 1, 2), 2, 3)


def undo(ket):
    return cnot(cnot(ket, 2, 3), 1, 2)


def visit(state, arm, filter_m):
    """The axes are B,C,M,W,A1,A2,T. Alice 1 touches only C,M,W,A1,T."""
    state = state.swapaxes(4, 6)
    if arm == "bypass":
        return state
    # Axis 1 here is C, the local two-tick clock. D is outside the lab.
    state = write(state)
    if arm == "keep":
        return state
    if arm == "partial":
        return cnot(state, 1, 2)
    assert arm == "echo"
    return undo(state * np.array(filter_m).reshape(1, 1, 2, 1, 1, 1, 1))


def table(ket, arm="bypass", filter_m=(1, 1), tick=1, tune=1):
    """Shape x1,x2,y,z,a1,a2,b,c. The ket can be a subnormalized branch."""
    z_op, x_op = np.diag([1, -1]), np.array([[0, 1], [1, 0]])
    bob = [z_op, x_op]
    charlie = [(z_op + sign*tune*x_op) / sqrt(1+tune**2) for sign in (1, -1)]
    # Columns of eigh are ordered by eigenvalue. Output bit 0 means +1.
    def bras(op):
        return np.linalg.eigh(op)[1].T[::-1]

    result = np.empty((2,) * 8)
    for x1, x2 in product(range(2), repeat=2):
        # Axes B,D,C,M,W,A1,A2,T. Each Alice swaps her setting with the target,
        # keeping the incoming bit for a Z readout. No later gate touches it.
        state = np.zeros((2,) * 8)
        state[:, :, 0, :, :, x1, x2, 0] = ket
        # Slot 1, X (or identity in the stopped control) on C, then slot 2.
        state[:, 0] = visit(state[:, 0], arm, filter_m).copy()
        state[:, 1] = state[:, 1].swapaxes(5, 6).copy()
        if tick:
            state = np.flip(state, axis=2)
        state[:, 0] = state[:, 0].swapaxes(5, 6).copy()
        state[:, 1] = visit(state[:, 1], arm, filter_m).copy()
        same(state[:, :, 1-tick], 0)
        if arm != "bypass":
            # Readback calibration for both slots, including the unused witness.
            for d in range(2):
                m, w = tick*d*(arm == "keep"), tick*d*(arm != "echo")
                same((state[:, d, tick, m, w]**2).sum(), (state[:, d]**2).sum())
        for y, z in product(range(2), repeat=2):
            amps = np.einsum("bi,cj,ijmwakt->akbcmwt", bras(bob[y]), bras(charlie[z]), state[:, :, tick])
            result[x1, x2, y, z] = (amps**2).sum(axis=(-3, -2, -1))
    return result


def scores(t):
    same(t.sum(axis=(4, 5, 6, 7)), 1)
    g = sum(t[i, j, 0, z, :, i, 0, :].sum() + t[i, j, 0, z, j, :, 1, :].sum()
            for i, j, z in product(range(2), repeat=3)) / 8
    h = sum(t[0, 0, y, z, :, :, b, b ^ (y*z)].sum()
            for y, z, b in product(range(2), repeat=3)) / 4
    return g, h, g+h


def simulator(v):
    """Sample space of two independent fair bits and Charlie's three choices."""
    r, t = 1/sqrt(2), v/sqrt(2)
    assert 0 <= t <= 1-r
    out = np.zeros((2,) * 8)
    for i, j, y, z, d, k, c in product(range(2), repeat=7):
        a1, a2 = (j, 0) if d else (0, i)
        b = k if y else d
        u = t if i == j == 0 else 0
        out[i, j, y, z, a1, a2, b, c] += (r*(d == c) + u*((k ^ z) == c) + (1-r-u)/2)/4
    return out


def check():
    for d in range(2):
        recorded = write(basis(d))
        same(recorded[d, d, d, d], 1)
        same(undo(recorded), basis(d))
        same(cnot(recorded, 1, 2)[d, d, 0, d], 1)

    bell = (basis(0) + basis(1)) / sqrt(2)
    records = write(bell)
    same(undo(records), bell)
    bypass = table(bell)
    mixture = (table(basis(0)) + table(basis(1))) / 2
    # The only differing input cells are 001z (x1=x2=0, Bob reads X).
    delta = np.max(np.abs(bypass - mixture), axis=(4, 5, 6, 7))
    assert np.argwhere(delta > 1e-14).tolist() == [[0, 0, 1, 0], [0, 0, 1, 1]]
    # Project M at the record, sum *probabilities* after reversal.
    project = sum(table(bell, "echo", projector) for projector in np.eye(2))
    # Independent Z phase on M, with no conditioning on the random bit.
    flipped = table(bell, "echo", (1, -1))
    echo = table(bell, "echo")
    keep, partial = table(bell, "keep"), table(bell, "partial")
    # A tag written directly from D before routing imitates reading a ticking C.
    same(keep, table(records))
    same(partial, table(cnot(records, 1, 2)))
    same(flipped, table(undo(records * np.array([1, -1])[None, None, :, None])))
    # Skip X without changing the slots. Only the D tag still labels the order.
    stopped_project = sum(table(bell, "echo", proj, tick=0) for proj in np.eye(2))
    print("Circuit                     G           H           S")
    for name, t, visibility in [
        ("Bypass", bypass, 1),
        ("Keep M and W", keep, 0),
        ("Clear only M", partial, 0),
        ("Undo both", echo, 1),
        ("Project M then undo", project, 0),
        ("Fair phase then undo", (echo + flipped)/2, 0),
        ("Definite mixture", mixture, 0),
        ("No tick, keep M and W", table(bell, "keep", tick=0), 1),
        ("No tick, project+undo", stopped_project, 1),
        ("No tick, keep D tag", table(records, tick=0), 0),
    ]:
        same(t, bypass if visibility else mixture)
        same(t.sum(axis=7), bypass.sum(axis=7))  # all Alice and Bob reports
        g, h, s = scores(t)
        same([g, h], [1, .5 + (1+visibility)/(4*sqrt(2))])
        print(f"{name:22} {g:.8f}  {h:.8f}  {s:.8f}")

    for p in np.linspace(0, 1, 101):
        t = (1-p)*echo + p*project
        same(t, (1-p/2)*echo + (p/2)*flipped)
        same(scores(t)[2], 1.5 + (2-p)/(4*sqrt(2)))
        if 1-p <= sqrt(2)-1:
            same(t, simulator(1-p))
    print("101 projection strengths match random phases in all 256 entries.")
    print("The definite-order simulator reproduces all 42 grid points below threshold.")
    for v in (0, .25, sqrt(2)-1, .5, 1):
        tuned = v*table(bell, tune=v) + (1-v)*table(bell, "keep", tune=v)
        s = scores(tuned)[2]
        same(s, 1.5 + sqrt(1+v*v)/4)
        assert (s > 1.75) == (v > 0)
        print(f"Visibility {v:.6f}   tuned score {s:.8f}")


if __name__ == "__main__":
    check()
