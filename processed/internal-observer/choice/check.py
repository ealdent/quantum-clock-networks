"""Exact arithmetic checks of the record tradeoffs. Run with Python 3.10+."""
from fractions import Fraction as F
from itertools import product
from math import comb


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def tr(a):
    return [list(v) for v in zip(*a, strict=True)]


def mm(a, b):
    return [[dot(u, v) for v in tr(b)] for u in a]


def add(a, b, scale=1):
    return [[x + scale*y for x, y in zip(u, v, strict=True)]
            for u, v in zip(a, b, strict=True)]


def gram(z):
    return mm(tr(z), z)


def inner(a, b):
    return sum(dot(u, v) for u, v in zip(a, b, strict=True))


def determinant(m):
    (a, b), (c, d) = m
    return a*d - b*c


def adjugate(m):
    (a, b), (c, d) = m
    return [[d, -b], [-c, a]]


def record_frontier():
    # The noncommuting examples have a rank-two source and rank-one target.
    # A rational parametrization makes det(M) a square. W/h is then rational.
    checks = comparisons = 0
    unit = [[1, 0], [0, 1]]
    pairs = [(F(a, c), F(b, c)) for a, b, c in [(3, 4, 5), (5, 12, 13), (8, 15, 17)]]
    for (a, b), (u, v) in product(pairs, repeat=2):
        z0 = [[a, 0], [0, b], [0, 0], [0, 0]]
        z1 = [[0, 0], [0, 0], [u, v], [0, 0]]
        rho, sigma = gram(z0), gram(z1)
        assert mm(rho, sigma) != mm(sigma, rho)
        sq = [[a, 0], [0, b]]
        assert mm(tr(z0), z1) == [[0, 0], [0, 0]]
        d = u*u/(a*a) + v*v/(b*b)
        # Independent candidate outputs from local orthogonal reflections.
        feasible = []
        for vec in product([-1, 0, 1], repeat=4):
            if not any(vec):
                continue
            w = add([[int(i == j) for j in range(4)] for i in range(4)],
                    [[x*y for y in vec] for x in vec], -F(2, dot(vec, vec)))
            z = mm(w, z0)
            assert gram(z) == rho
            feasible.append((abs(inner(z, z0)), abs(inner(z, z1))))
        last = 0
        for j in range(1, 21):
            t = F(j, 50)
            assert d*t*t < 1
            r = 2*t/(1 - d*t*t)
            det_root = a*a*b*b*(1 + d*t*t)/(1 - d*t*t)
            c = mm(add(z0, z1, r), sq)
            m = gram(c)
            assert determinant(m) == det_root**2
            h2 = m[0][0] + m[1][1] + 2*det_root
            n = add(m, unit, det_root)
            inv = [[z/determinant(n) for z in row] for row in adjugate(n)]
            w_over_h = mm(c, inv)
            assert gram(w_over_h) == [[1/h2, 0], [0, 1/h2]]
            z_over_h = mm(w_over_h, sq)
            assert [[h2*z for z in row] for row in gram(z_over_h)] == rho
            x = inner(z_over_h, z0)
            y = inner(z_over_h, z1)
            assert x + r*y == 1 and min(x, y) > 0
            mass, transfer = h2*x*x, h2*y*y
            failure = 1 - mass - transfer
            assert last < transfer < a*a*u*u + b*b*v*v
            assert failure >= (transfer/(1-failure)*(a*a-u*u))**2
            for xx, yy in feasible:
                assert (xx + r*yy)**2 <= h2
                comparisons += 1
            last = transfer
            checks += 1
    return checks, comparisons


def positive_definite(a):
    # Successive Schur complements over the rationals.
    while a:
        pivot = a[0][0]
        if pivot <= 0:
            return False
        a = [[a[i][j] - a[i][0]*a[0][j]/pivot for j in range(1, len(a))]
             for i in range(1, len(a))]
    return True


def walls():
    checks = moves = 0
    action = [[F(3, 5), -F(4, 5)], [F(4, 5), F(3, 5)]]
    assert gram(action) == [[1, 0], [0, 1]]
    for m in (3, 5, 7, 9, 11):
        central = m//2
        valid = {}
        for bits in product((0, 1), repeat=m):
            for agent in (0, 1):
                wrong = sum(a < b for a, b in zip(bits, bits[1:])) + (bits[central] != agent)
                if wrong == 0:
                    valid[(bits, agent)] = sum(bits)
        assert len(valid) == m+1 and set(valid.values()) == set(range(m+1))
        # Inspect every nonzero local coupling, including the penalized sector.
        for bits in product((0, 1), repeat=m):
            for agent, i in product((0, 1), range(m)):
                if (i and not bits[i-1]) or (i+1 < m and bits[i+1]):
                    continue
                if i == central and agent != bits[i]:
                    continue
                changed = (bits[:i] + (1-bits[i],) + bits[i+1:], agent ^ (i == central))
                here = (bits, agent)
                assert (changed in valid) == (here in valid)
                if here in valid:
                    assert sorted([valid[here], valid[changed]]) == [i, i+1]
                moves += 1
        for lam in [F(1, 4), F(1, 8), F(1, 16)]:
            amplitudes = [1] + [lam]*(m-1) + [1]
            z = dot(amplitudes, amplitudes)
            p = [v*v/z for v in amplitudes]
            s = p[1]
            d = s*(m-1)
            err = []
            for i in range(m):
                assert sum(p[j] for (bits, _), j in valid.items() if bits[i]) == (1-d)/2+(m-1-i)*s
                err.append(sum(p[j] for (bits, a), j in valid.items() if bits[i] != a))
            assert max(err) == d/2 and err[central] == 0
            assert sum(err)/m == d*(m+1)/(4*m)
            # Check the decoded hopping form on four distinct vectors.
            energy = []
            for f in ([1]*(m+1), [F(j, m) for j in range(m+1)],
                      [F((j*j-2*j) % 7, 4) for j in range(m+1)],
                      [int(j > central) for j in range(m+1)]):
                y = []
                for j in range(m+1):
                    vec = [[amplitudes[j]*f[j]*x] for x in [F(5, 13), F(12, 13)]]
                    y.append(mm(action, vec) if j > central else vec)
                val = 0
                for i in range(m):
                    left = mm(action, y[i]) if i == central else y[i]
                    h = add([[lam*u/amplitudes[i]] for (u,) in left],
                            [[lam*u/amplitudes[i+1]] for (u,) in y[i+1]], -1)
                    val += inner(h, h)/z
                assert val == s * sum((u-v)**2 for u, v in zip(f, f[1:]))
                energy.append(val)
            assert energy[0] == 0 and energy[1] == s/m and energy[3] == s
            # Lower gap by positive definiteness after fixing the constant gauge.
            g = 4*s/m
            lap = [[s*(int(i == j)*(1 + int(i > 0))-int(abs(i-j) == 1))
                    for j in range(m)] for i in range(m)]
            cov = [[int(i == j)*p[i]-p[i]*p[j] for j in range(m)] for i in range(m)]
            assert positive_definite(add(lap, cov, -g))
            variance = sum(p[j]*(F(j, m) - F(1, 2))**2 for j in range(m+1))
            assert g <= energy[1]/variance <= g/(1-d)
            # A rational arc also gives the claimed inverse-square order.
            tags = [[(1-t*t)/(1+t*t), 2*t/(1+t*t)] for t in (F(j, m) for j in range(m+1))]
            assert all(dot(tag, tag) == 1 for tag in tags)
            assert dot(tags[0], tags[-1]) == 0
            cost = 2*s*sum(1-dot(u, v) for u, v in zip(tags, tags[1:]))
            assert 0 < cost <= 4*s/m
            checks += 1
    return checks, moves


def independent_tails():
    count = 0
    for m, k, error in product(range(6, 65, 2), (1, 2), (F(1, 5), F(1, 10), F(1, 17))):
        threshold = m//2 - k
        exact = sum(comb(m, j)*error**j*(1-error)**(m-j) for j in range(threshold, m+1))
        bound = (4*error*(1-error))**(m//2) * ((1-error)/error)**k
        assert exact <= bound
        count += 1
    return count


def empty_slab():
    h = [[0, 1, 0], [1, 0, 1], [0, 1, 0]]
    assert mm(h, [[1], [0], [-1]]) == [[0], [0], [0]]
    assert mm(h, [[1], [0], [0]]) == [[0], [1], [0]]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization.")
    n, q = record_frontier()
    k, m = walls()
    empty_slab()
    print(f"PASS {n} noncommuting frontier points, {q} local comparisons, "
          f"{k} wall spectra bounded, {m} moves, {independent_tails()} tail bounds, "
          "one excited-state counterexample.")
