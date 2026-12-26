"""Numerically reduce a complex unitary using only adjacent controlled gates.
The active sign bits use low-index-first ordering. Zero is never changed.
"""
from collections import deque
from itertools import combinations
import numpy as np
from scipy.linalg import schur


X = np.array([[0, 1], [1, 0]], complex)


def line_reduction(n, rng):
    d = 1 << n
    q = rng.normal(size=(d-1, d-1))+1j*rng.normal(size=(d-1, d-1))
    a = np.eye(d, dtype=complex)
    a[1:, 1:] = np.linalg.qr(q)[0]
    gates = 0

    def neighbor(c, t, u):
        nonlocal gates
        assert abs(c-t) == 1 and 0 <= c < n and 0 <= t < n
        assert np.linalg.norm(u.conj().T@u-np.eye(2)) < 1e-9
        gates += 1
        for j in range(d):
            if (j & (1 << c)) and not (j & (1 << t)):
                pair = [j, j+(1 << t)]
                assert min(pair) > 0
                a[pair] = u@a[pair]

    def swap(i, j):
        neighbor(i, j, X)
        neighbor(j, i, X)
        neighbor(i, j, X)

    def controlled(c, t, u):
        if abs(c-t) == 1:
            neighbor(c, t, u)
            return
        k = c+(1 if c < t else -1)
        swap(c, k)
        controlled(k, t, u)
        swap(c, k)

    def positive(controls, t, u):
        c, *rest = controls
        if not rest:
            controlled(c, t, u)
            return
        # Schur factors also handle degenerate eigenvalues.
        tri, w = schur(u, output="complex")
        r = w@np.diag(np.sqrt(tri.diagonal()))@w.conj().T
        assert np.linalg.norm(r@r-u) < 1e-10
        positive(rest, c, X)
        controlled(c, t, r.conj().T)
        positive(rest, c, X)
        controlled(c, t, r)
        positive(rest, t, r)

    def pattern(one, zero, t, u):
        if not zero:
            positive(one, t, u)
            return
        c, *rest = zero
        pattern(one, rest, t, u)
        pattern([c, *one], rest, t, u.conj().T)

    def edge(i, j, u):
        assert i and j and (i ^ j).bit_count() == 1
        k = (i ^ j).bit_length()-1
        one = [b for b in range(n) if b != k and i & 1 << b]
        zero = [b for b in range(n) if b != k and not i & 1 << b]
        assert one
        pattern(one, zero, k, u if i < j else X@u@X)

    def pair(i, j, u):
        ref = a.copy()
        ref[[i, j]] = u@ref[[i, j]]
        queue = deque([[i]])
        seen = {i}
        while queue:
            path = queue.popleft()
            if path[-1] == j:
                break
            for k in range(n):
                m = path[-1] ^ (1 << k)
                if m and m not in seen:
                    queue.append([*path, m])
                    seen.add(m)
        assert path[-1] == j
        route = list(zip(path[:-2], path[1:-1]))
        for p, q in route:
            edge(p, q, X)
        edge(path[-2], j, u)
        for p, q in reversed(route):
            edge(p, q, X)
        assert np.linalg.norm(a-ref) < 1e-9

    for i, j in combinations(range(1, d), 2):
        x, y = a[i, i], a[j, i]
        r = np.hypot(abs(x), abs(y))
        if r:
            pair(i, j, np.array([[x.conjugate(), y.conjugate()], [-y, x]])/r)
    for j in range(1, d):
        pair(j, 1 if j != 1 else 2, np.diag([np.exp(-1j*np.angle(a[j, j])), 1]))
    assert np.linalg.norm(a-np.eye(d)) < 1e-9
    return gates


if __name__ == "__main__":
    gen = np.random.default_rng(72919)
    result = [line_reduction(n, gen) for n in (2, 3, 4)]
    print(f"Complex unitaries in legal dimensions 3, 7, 15 reduced by {result} adjacent controls")
