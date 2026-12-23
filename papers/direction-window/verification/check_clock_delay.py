# SPDX-License-Identifier: Apache-2.0
"""Independent finite checks for How Long Can a Quantum Clock Hide the Direction of Time?

Use actual kets and their inverse-step partners, including a dense change of
basis and a scalar step phase. The small permutation Gram matrices give an
independent numerical minimax check. Compare them with the twirled density
difference on the logical tensor product before the stationary encoding.
No sampling over candidate detectors.
"""
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial, pi, sqrt

import numpy as np


if not __debug__:
    raise RuntimeError("Enable Python assertions for these checks")


def same(x, y, tol=3e-11):
    error = np.max(np.abs(np.asarray(x) - y), initial=0)
    assert error <= tol, (error, tol)


def splitter(d, a, z):
    """Basis order e_0,...,e_(t-1), w. Columns are images of basis states."""
    t = d - 1
    b = sqrt(1 - a*a)
    u = np.zeros((d, d), complex)
    u[1:t, :t-1] = np.eye(t-1)
    u[0, t-1], u[t, t-1] = a, b
    u[0, t], u[t, t] = z*b, -z*a
    same(u.conj().T @ u, np.eye(d))
    return u


def orbit(step, x, count):
    states = np.empty((count, len(x)), complex)
    states[0] = x
    for j in range(1, count):
        states[j] = step @ states[j-1]
    return states


def gram(states):
    return states.conj() @ states.T


def oriented(g, i, j, k):
    return g[i, j] * g[j, k] * g[k, i]


def real_gate(d):
    """Check Theorem 3, Section 3.3 of Zenodo 24914421 against the pointed matrix."""
    eye = np.eye(d)
    x = eye[-1]
    h = eye.copy()
    h[:2, :2] = np.array([[1., 1.], [1., -1.]]) / sqrt(2)
    shift = np.roll(eye, 1, axis=0)
    original = (shift @ h).T
    w = shift.T @ h
    change = h if d > 2 else np.diag([-1., 1.])
    same(change @ x, x)
    same(change @ original @ change.T, w)
    basis = eye[:, ::-1].copy()
    basis[:, -1] *= -1
    same(basis.T @ w @ basis, splitter(d, 1/sqrt(2), -1))
    t = d - 1
    real = orbit(w, x, 2*t+1)
    same(gram(real).imag, 0)
    # The phase acts on the input coordinate 1 in the real orbit.
    step = w.astype(complex)
    step[:, 1] *= 1j
    y = orbit(step, x, len(real))
    for a, b in zip(real[:-1], y[:-1]):
        same(np.outer(a, a.conj()), np.outer(b, b.conj()))
    # Q commutes up to date 2t-2. At 2t-1 the ket has both
    # a component on |1> and another one orthogonal to it.
    prob = np.abs(real[:, 1])**2
    same(prob[:2*t-1] * (1-prob[:2*t-1]), 0)
    same(prob[2*t-1], .5)
    same(oriented(gram(y), 0, t, 2*t), .25 - 1j * 2**(-(d+2)/2))


@lru_cache(None)
def labels(m):
    return np.array(list(permutations(range(m))))


def permuted_gram(g, dates):
    """Gram of m! relabellings, product of m single-port overlaps."""
    a = np.asarray(dates)[labels(len(dates))]
    return np.prod(g[a[:, None, :], a[None, :, :]], axis=-1)


def regular(g, h, dates):
    """Trace norm of the signed permutation Gram matrix in the regular representation."""
    k = permuted_gram(g, dates) - permuted_gram(h, dates)
    same(k, k.conj().T)
    same(np.trace(k), 0)
    ev = np.linalg.eigvalsh(k)
    return .5 + np.abs(ev).sum() / (4 * factorial(len(dates)))


def later_dates():
    """Check the first-window restriction on the six-level clock of Section 1.2."""
    # Put F_k = z^k a^(k mod 2) R_k. Since z^5 = -i, Eq. (7) becomes
    # R_(k+6) = i R_k + c (i R_(k+1) - R_(k+5)), with c = a² for even k,
    # 1 otherwise. Keep real and imaginary parts rational throughout.
    a2 = Fraction(3, 4)
    r = [(1, 0)] + [(0, 0)]*4 + [(0, 1)]
    for k in range(15):
        c = a2 if k % 2 == 0 else 1
        u, v = r[k]
        p, q = r[k+1]
        s, t = r[k+5]
        r.append((-v - c*(q+s), u + c*(p-t)))

    # z^10 = -1 and z^20 = 1. Compare Im(F_j² conj(F_2j)) at j = 5 and 10.
    x, y = -r[10][0], -r[10][1]
    m, n = r[20]
    first = -a2*y
    later = 2*x*y*m - (x*x-y*y)*n
    assert first == Fraction(27, 256)
    assert later == -Fraction(38474757, 268435456)
    assert abs(later) > abs(first)

    # Independently form the forward and inverse powers of the same matrix.
    step = splitter(6, sqrt(a2), np.exp(-1j*pi/10))
    g, h = (gram(orbit(u, np.eye(6)[0], 21)) for u in (step, step.conj().T))
    same(g[0, 10], complex(x, y))
    same(g[0, 20], complex(m, n))
    for j, signal in ((5, first), (10, later)):
        dates = (0, j, 2*j)
        same(oriented(g, *dates).imag, float(signal))
        score = .5 + float(abs(signal))/sqrt(3)
        same(regular(g, h, dates), score)
        print(f"d=6  dates {dates}  Im(B) = {signal}  success {score:.12f}")


def logical_average(forward, backward):
    """Use Eq. (4) directly, projecting the logical density difference onto the commutant."""
    n, d = forward.shape
    shape = (d,) * n
    basis = np.arange(d**n).reshape(shape)
    # Each row lists, for every output word, the input word moved there.
    actions = np.array([basis.transpose(p).ravel() for p in labels(n)])
    u, v = (reduce(np.kron, states) for states in (forward, backward))
    # Hilbert-Schmidt normal equations. Tr(P* Q) counts identical entries.
    metric = np.array([np.count_nonzero(actions == row, axis=1) for row in actions])
    rhs = np.array([np.vdot(u[row], u) - np.vdot(v[row], v) for row in actions])
    # If n > d these matrices are dependent. Only their weighted sum matters.
    c, _, rank, _ = np.linalg.lstsq(metric, rhs, rcond=1e-11)
    assert (rank == len(actions)) == (d >= n)
    same(metric @ c, rhs)

    # The operator sum_g c_g P_g preserves the multiset of letters.
    # Diagonalize all its blocks, including all multiplicities, without a d^(2n) array.
    sectors = {}
    for i, word in enumerate(np.ndindex(shape)):
        sectors.setdefault(tuple(sorted(word)), []).append(i)
    norm = trace = 0.
    for indices in sectors.values():
        idx = np.array(indices)
        cols = np.searchsorted(idx, actions[:, idx])
        assert np.array_equal(idx[cols], actions[:, idx])
        block = np.zeros((len(idx), len(idx)), complex)
        np.add.at(block, (np.arange(len(idx)), cols), c[:, None])
        same(block, block.conj().T)
        eig = np.linalg.eigvalsh(block)
        norm += np.abs(eig).sum()
        trace += eig.sum()
    same(trace, 0)
    assert norm <= 2 + 1e-11
    return .5 + norm/4


def check_average():
    """Compare the two trace calculations, including linearly dependent permutations."""
    scores = {}
    for d in (2, 3, 6):
        t = d-1
        step = splitter(d, sqrt(d/(d+2)), np.exp(-1j*pi/(2*t)))
        f, b = (orbit(w, np.eye(d)[0], 2*t+1) for w in (step, step.conj().T))
        triple = [0, t, 2*t]
        schedules = [triple, triple + [t]]
        if d > 2:
            schedules.extend([triple + [1], triple + [1, t+1]])
        for dates in schedules:
            score = logical_average(f[dates], b[dates])
            same(score, regular(gram(f), gram(b), dates))
            scores[d, tuple(dates)] = score
    return scores


def five_response(states):
    """Apply both three-cycle Fourier tests on the full five-input tensor."""
    omega = np.exp(2j*pi/3)
    ket = states[0]
    for x in states[1:]:
        ket = np.multiply.outer(ket, x)

    def sector(v, axes, z):
        moved = v.transpose(axes)
        return (v + z*moved + z.conjugate()*moved.transpose(axes)) / 3

    # NumPy lists the old axes in the order of the new tensor.
    # This left rotation gives <ket,C ket> = <0|1><1|2><2|0>.
    first = (1, 2, 0, 3, 4)
    second = (0, 1, 3, 4, 2)
    same(np.vdot(ket, ket.transpose(first)), oriented(gram(states), 0, 1, 2))
    yes = sector(ket, first, omega.conjugate())
    more = sector(sector(ket, first, 1), second, omega)
    return np.vdot(yes, yes).real + np.vdot(more, more).real


def four_prediction(dates, t, a, signal):
    first, i, j, last = dates
    if first != 0 or last != 2*t:
        return .5
    if t in (i, j):
        return .5 + signal/sqrt(3)
    r = a*a
    gap = j - i
    if gap < t:
        return .5
    ratio = (1-r) if gap == t else (1-r)**2 * r**(gap-t-1)
    return .5 + ratio*signal/2


def example(d, a, phase):
    t = d-1
    z = np.exp(1j*phase/t)
    step = splitter(d, a, z)
    # Rotate the whole model, then apply a separate common hidden frame.
    fourier = np.fft.fft(np.eye(d)) / sqrt(d)
    gauge = np.exp(0.213j)
    w = gauge * fourier @ step @ fourier.conj().T
    frame = fourier @ np.diag(np.exp(0.719j*np.arange(d))) @ fourier
    f = orbit(w, fourier[:, 0], 4*t+1) @ frame.T
    b = orbit(w.conj().T, fourier[:, 0], 4*t+1) @ frame.T
    g, h = gram(f), gram(b)
    same(h, g.conjugate())
    same(g[0, 1:t], 0)
    same(abs(g[0, t]), a)
    tri = oriented(g, 0, t, 2*t)
    same(tri, a**4 + (1-a*a)*a**d * (-1)**(d-2) * (z**t).conjugate())
    signal = abs(tri.imag)
    if 0 < a < 1:
        j = np.arange(len(f) if abs(np.sin(phase)) < 1e-12 else 2*t)
        phases = gauge**(2*j) * z**(2*(j % t))
    else:
        # At the endpoints the rays cycle through an orthonormal set.
        j = np.arange(len(f))
        period = t+1 if a == 0 else t
        phases = gauge**(2*j) * (z if a == 0 else 1)**(2*(j//period))
    same(g[:len(j), :len(j)], h[:len(j), :len(j)] * np.outer(phases.conj(), phases))

    dates = range(2*t+1)
    p3 = .5 + signal/sqrt(3)
    p5 = .5 + (1+(1-a*a)/9)*signal/sqrt(3)
    triples = fours = repeats = fives = 0
    p4 = .5 + signal/sqrt(2)
    test = None
    for i, j, k in combinations_with_replacement(dates, 3):
        expected = p3 if (i, j, k) == (0, t, 2*t) else .5
        same(.5 + abs(oriented(g, i, j, k).imag)/sqrt(3), expected)
        same(regular(g, h, (j, i, k)), expected)
        triples += 1
    for a4 in combinations(dates, 4):
        expected = four_prediction(a4, t, a, signal)
        same(regular(g, h, a4[::-1]), expected)
        assert expected <= p3 + 1e-12
        if signal > 1e-7:
            assert bool(abs(expected - p3) < 1e-10) == {0, t, 2*t}.issubset(a4)
        fours += 1
    for slots in combinations_with_replacement(dates, 4):
        if len(set(slots)) == 4:
            continue
        expected = p4 if {0, t, 2*t}.issubset(slots) else .5
        same(regular(g, h, slots[::-1]), expected)
        repeats += 1
    for j in range(1, t):
        selected = [0, t, 2*t, j, j+t]
        diff = five_response(f[selected]) - five_response(b[selected])
        same(diff / 2, (1+(1-a*a)/9)*tri.imag/sqrt(3))
        same(.5 + abs(diff)/2, p5)
        optimum = regular(g, h, selected)
        assert optimum + 1e-11 >= p5
        if j == 1:
            test = optimum
        if signal > 1e-7:
            assert p5 > p3
        fives += 1
    return (triples, fours, repeats, fives), (signal, p3, p4, p5, test)


def alias():
    # The same unitary at integral times, different centered energy laws.
    laws = np.array([[-1, 0, 1], [-1, 0, 4]]) * (2*pi/3)
    same(np.exp(1j*laws[0]), np.exp(1j*laws[1]))
    signals = []
    for energies in laws:
        states = np.exp(1j * np.outer([0, 1/8, 1/4], energies)) / sqrt(3)
        signals.append(oriented(gram(states), 0, 1, 2).imag)
    same(signals[0], 0)
    same(signals[1], 2/27)
    return signals[1]


def main():
    for d in range(2, 49):
        real_gate(d)
    print("Real step, initial ray and phase modification verified for d = 2 through 48.")
    print("First window of 2d-1 dates for maximally delayed clocks.")
    totals = np.zeros(4, int)
    for d in range(2, 9):
        a = sqrt(d/(d+2))
        for magnitude, phase in [(0, 1.2), (1, -2.), (.67, pi), (.41, .85),
                                  (.79, -.6), (a, pi/2), (a, -pi/2)]:
            count, result = example(d, magnitude, phase)
            totals += count
        signal, p3, p4, p5, test = result
        same(signal, 2/(d+2)*a**d)
        five = f"{p5:.10f}" if d >= 3 else "unavailable"
        print(f"d={d}  max signal {signal:.10f}  best triple {p3:.10f}"
              f"  best four with repeats {p4:.10f}  five-date witness {five}")
        if d == 6:
            same(signal, 27/256)
            same(p5, .5 + 37*sqrt(3)/1024)
            same(p4, .5 + 27*sqrt(2)/512)
            assert test > p5 and test < p4
            print(f"     fixed five ports 0,5,10,1,6  numerical minimax {test:.10f}")
    print(f"Checked {totals[0]} triples including repetitions, {totals[1]} distinct-date "
          f"quartets, {totals[2]} quartets with repeats and {totals[3]} five-date tests.")
    print("Same six-level clock with two different observation spans.")
    later_dates()
    scores = check_average()
    print(f"Logical tensor-product trace norms agree on {len(scores)} schedules in d = 2, 3 and 6."
          f"  Five ports at d = 6 give {scores[6, (0, 5, 10, 1, 6)]:.10f}.")
    print(f"Same integer step with two generators, imaginary product at spacing 1/8"
          f" is zero or {alias():.10f}.")


if __name__ == "__main__":
    main()
