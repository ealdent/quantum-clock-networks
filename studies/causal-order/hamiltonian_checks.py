"""Exact small-system checks of the unweighted, one-carrier Hamiltonian.

Run with Python 3.10+ and assertions enabled. No numerical libraries needed.
The full basis includes all flag strings, even strings that violate the
degree conditions. We build 5H directly from local rules, independently
enumerate paths for candidate integer null vectors, and certify the
remaining rank over a prime field. All propagation penalties are positive
by construction. These finite checks do not prove the general theorem.
"""
from collections import defaultdict
from itertools import combinations
from math import isqrt

P = 65537
SCALE = 5
# Each matrix divided by 5 is a real unitary. Include noncommuting
# reflections and a nonsymmetric rotation to test the adjoint on retraction.
GATES = (
    ((3, -4), (4, 3)),
    ((5, 0), (0, -5)),
    ((3, 4), (4, -3)),
    ((0, 5), (5, 0)),
    ((0, -5), (5, 0)),
    ((4, 3), (3, -4)),
)


def apply(gate, vector):
    a, b = vector
    return tuple(x*a + y*b for x, y in gate)


def index(n, root, end, flags):
    """Index of carrier state 0; state 1 immediately follows."""
    return 2*((flags*n + root)*n + end)


def local_matrix(n, edges, *, pin=True, guard_pair=False):
    """Sparse integer rows of the Hamiltonian multiplied by SCALE."""
    rows = [defaultdict(int) for _ in range(2*n*n*(1 << len(edges)))]
    incident = [0]*n
    for j, (u, v) in enumerate(edges):
        incident[u] |= 1 << j
        incident[v] |= 1 << j

    def propagate(a, b, gate):
        # The squared norm of psi_b - (gate / SCALE) psi_a.
        for i in range(2):
            rows[a+i][a+i] += SCALE
            rows[b+i][b+i] += SCALE
            for j in range(2):
                rows[b+i][a+j] -= gate[i][j]
                rows[a+j][b+i] -= gate[i][j]

    for flags in range(1 << len(edges)):
        degree = [(mask & flags).bit_count() for mask in incident]
        for r in range(n):
            for u in range(n):
                a = index(n, r, u, flags)
                violations = 0
                for v, d in enumerate(degree):
                    if v == r == u:
                        violations += d != 0
                    elif v in (r, u):
                        violations += d != 1
                    else:
                        violations += d not in (0, 2)
                for i in range(2):
                    rows[a+i][a+i] += SCALE*violations
                if pin and r == u:
                    rows[a+1][a+1] += SCALE

        for j, (s, t) in enumerate(edges):
            # In the intended model the paired hop ignores the flags.
            # The guarded version is a deliberately broken negative control.
            if not guard_pair or (degree[s] == degree[t] == 0):
                propagate(index(n, s, s, flags), index(n, t, t, flags),
                          ((SCALE, 0), (0, SCALE)))
            bit = 1 << j
            if flags & bit:
                continue
            for u, v in ((s, t), (t, s)):
                if degree[v] != 0:
                    continue
                for r in range(n):
                    if r != v:
                        propagate(index(n, r, u, flags),
                                  index(n, r, v, flags | bit), GATES[j])
    return rows


def path_state(n, edges, carrier):
    """Predict from simple paths alone, without probing the matrix."""
    adjacent = [[] for _ in range(n)]
    for j, (u, v) in enumerate(edges):
        adjacent[u].append((v, j))
        adjacent[v].append((u, j))
    vector = [0]*(2*n*n*(1 << len(edges)))
    visited = set()

    def extend(r, u, seen, flags, data):
        a = index(n, r, u, flags)
        assert a not in visited
        visited.add(a)
        multiplier = SCALE**(n-len(seen))
        vector[a:a+2] = [x*multiplier for x in data]
        for v, j in adjacent[u]:
            if v not in seen:
                extend(r, v, seen | {v}, flags | (1 << j), apply(GATES[j], data))

    for r in range(n):
        extend(r, r, {r}, 0, (1-carrier, carrier))
    assert sum(x*x for x in vector) == len(visited)*SCALE**(2*(n-1))
    return vector, len(visited)


def annihilates(rows, vector):
    return all(sum(value*vector[j] for j, value in row.items()) == 0
               for row in rows)


def modular_rank(rows):
    """A nonzero minor modulo P certifies the same rank lower bound over C."""
    pivots = {}
    for row in rows:
        work = {j: a % P for j, a in row.items() if a % P}
        while work:
            i = min(work)
            value = work[i]
            if i not in pivots:
                inv = pow(value, -1, P)
                pivots[i] = {j: a*inv % P for j, a in work.items()}
                break
            for j, a in pivots[i].items():
                b = (work.get(j, 0) - value*a) % P
                if b:
                    work[j] = b
                else:
                    work.pop(j, None)
    return len(pivots)


def check(name, n, edges):
    rows = local_matrix(n, edges)
    ground, paths = path_state(n, edges, 0)
    assert annihilates(rows, ground)
    assert modular_rank(rows) == len(rows)-1
    print(f"{name}: dimension {len(rows)}, simple paths {paths}, "
          f"rank {len(rows)-1}, exact ground nullity 1")
    if name != "K4":
        return

    free = local_matrix(n, edges, pin=False)
    other, _ = path_state(n, edges, 1)
    assert annihilates(free, ground) and annihilates(free, other)
    assert sum(a*b for a, b in zip(ground, other)) == 0
    assert modular_rank(free) == len(free)-2
    print("K4 without carrier pin: exact nullity 2")

    guarded = local_matrix(n, edges, guard_pair=True)
    assert annihilates(guarded, ground)
    # The four isolated-marker / stray-triangle configurations are distinct
    # basis vectors and have disjoint support from every simple path.
    for r in range(n):
        flags = sum(1 << j for j, edge in enumerate(edges) if r not in edge)
        i = index(n, r, r, flags)
        stray = [0]*len(rows)
        stray[i] = 1
        assert ground[i] == 0
        assert annihilates(guarded, stray) and not annihilates(rows, stray)
    assert modular_rank(guarded) == len(guarded)-5
    print("K4 with guarded paired hopping: exact nullity 5, four stray triangles")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable exact checks.")
    assert all(P % i for i in range(2, isqrt(P)+1))
    for (a, b), (c, d) in GATES:
        assert a*a+c*c == b*b+d*d == SCALE**2 and a*b+c*d == 0
    x, z = GATES[:2]
    assert apply(x, apply(z, (1, 0))) != apply(z, apply(x, (1, 0)))
    print(f"Exact integer null vectors and modular rank certificates, prime {P}")
    check("Path4", 4, [(0, 1), (1, 2), (2, 3)])
    check("Star4", 4, [(0, 1), (0, 2), (0, 3)])
    check("K3", 3, list(combinations(range(3), 2)))
    check("Triangle with pendant", 4, [(0, 1), (1, 2), (0, 2), (2, 3)])
    check("K4", 4, list(combinations(range(4), 2)))
