"""Finite checks for the clock note. Run with Python 3.10+ and NumPy.

Set the common angular frequency to one. These tests check examples and
identities. They cannot certify optimality over all allowed measurements.
"""
from collections import defaultdict
from fractions import Fraction
from functools import reduce
from itertools import combinations_with_replacement, product
from math import comb, cos, fsum, pi, sqrt

import numpy as np


I = np.eye(2)
PAULI = (np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]),
         np.diag([1, -1]))
BELL = np.array([[0], [1], [1], [0]])/sqrt(2)


def basis(degree):
    """All traceless permutation-invariant terms on one or two qubits."""
    if degree == 1:
        return list(PAULI)
    assert degree == 2
    terms = [np.kron(p, I) + np.kron(I, p) for p in PAULI]
    for i, j in combinations_with_replacement(range(3), 2):
        p, q = PAULI[i], PAULI[j]
        terms.append(np.kron(p, q) + (np.kron(q, p) if i != j else 0))
    return terms


def act(op, slots, state):
    """Apply a local operator to each column of the factor state, rho = state state*."""
    axes = tuple(range(len(slots)))
    front = np.moveaxis(state, slots, axes)
    out = (op @ front.reshape(len(op), -1)).reshape(front.shape)
    return np.moveaxis(out, axes, slots)


def generator_test(edges, mixed, rng):
    # The columns of I_4/2 represent a maximally mixed pair.
    factors = [np.eye(4)/2 if i in mixed else BELL for i in range(len(edges))]
    state = reduce(np.kron, factors).reshape((2,)*(2*len(edges)) + (-1,))
    owners = [v for edge in edges for v in edge]
    total = np.zeros_like(state, dtype=complex)
    columns, r, predicted = [], {}, 0.
    for v in sorted(set(owners)):
        slots = tuple(i for i, owner in enumerate(owners) if owner == v)
        terms = basis(len(slots))
        for term in terms:
            y = act(term, slots, state)
            columns.append((y - np.vdot(state, y)*state).ravel())
        weights = rng.normal(size=len(terms))
        r[v] = weights[:3]
        local = rng.normal()*np.eye(len(terms[0])) + sum(w*p for w, p in zip(weights, terms))
        total += act(local, slots, state)
        residual = sum((w*p for w, p in zip(weights[3:], terms[3:])), np.zeros_like(local))
        predicted += np.vdot(residual, residual).real/len(residual)
    for i, (a, b) in enumerate(edges):
        if i in mixed:
            predicted += r[a] @ r[a] + r[b] @ r[b]
        else:
            delta = r[a] + [1, 1, -1]*r[b]
            predicted += delta @ delta
    direct = np.vdot(total, total).real - abs(np.vdot(state, total))**2
    np.testing.assert_allclose(direct, predicted, rtol=1e-12)
    # Real coefficients for Hermitian generators, scalar identities omitted.
    rows = np.stack(columns)
    gram = (rows.conj() @ rows.T).real
    return int(len(rows) - np.linalg.matrix_rank(gram, tol=1e-10))


def generators():
    rng = np.random.default_rng(2718)
    for n, expected in ((2, 3), (3, 1), (4, 3)):
        edges = [(0, 1)] if n == 2 else [(v, (v+1) % n) for v in range(n)]
        nullities = [generator_test(edges, mixed, rng)
                     for mixed in (set(), {0}, set(range(len(edges))))]
        assert nullities == [expected, 0, 0]
        print(f"N={n} variance agrees, nullities (Bell, one mixed, all mixed) = {nullities}")


def conditional_information(lengths):
    """Group equiprobable edge assignments by the complete helper record."""
    groups = defaultdict(lambda: [0, 0, 0])
    starts = (0,) if len(lengths) == 1 else (0, lengths[0])
    helpers = [i for i in range(sum(lengths)) if i not in starts]
    for z in product(range(2), repeat=sum(lengths)):
        count = sum(z[i] for i in starts)
        key = tuple(1-z[i-1]+z[i] for i in helpers)
        moments = groups[key]
        moments[0] += 1
        moments[1] += count
        moments[2] += count**2
    return 4*sum(Fraction(n*s2-s1*s1, n) for n, s1, s2 in groups.values())/2**sum(lengths)


def helpers():
    paths = [(i,) for i in range(1, 9)]
    rings = [(i, j) for i, j in combinations_with_replacement(range(1, 9), 2) if i+j >= 3]
    for lengths in paths + rings:
        info = conditional_information(lengths)
        assert info == sum(Fraction(2, 2**i) for i in lengths)
        # Unit resistors in series on each arc, with the arcs in parallel.
        conductance = sum(Fraction(1, i) for i in lengths)
        assert info <= conductance
        assert (info == conductance) == (max(lengths) <= 2)
    print(f"Exact conditional variances and conductance bounds: {len(paths)} paths, {len(rings)} rings")


def scores():
    print(" m   no label     one bit     full label")
    for m in range(1, 17):
        d = [comb(m, k) for k in range(m+1)]
        pairs = list(zip(d, d[1:]))
        bare = Fraction(sum(min(a, b) for a, b in pairs), 2**m)
        assert bare == 1 - Fraction(max(d), 2**m)
        full = fsum(sqrt(a*b) for a, b in pairs)/2**m
        bit = 2*fsum(cos(pi*(i-.5)/(2*a))*cos(pi*(i-.5)/(2*b))
                    for a, b in pairs for i in range(1, min(a, b)+1))/2**m
        assert 1/(2*(m+1)) <= 1-full <= 1-bit+1e-13 <= pi**2/(m+1)
        assert float(bare) <= bit+1e-13
        if m in (2, 4, 8, 16):
            print(f"{m:2}   {float(bare):.8f}   {bit:.8f}   {full:.8f}")
    print("Binomial identity and loss bounds verified for m=1..16")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are disabled. Run without -O.")
    generators()
    helpers()
    scores()
