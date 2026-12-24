#!/usr/bin/env python3
"""Floating-point evaluation of the vacuum mutual information of the chiral current.

Two independent routes to one function of the cross ratio eta.

A. The closed expression of Arias, Casini, Huerta and Pontello
   (arXiv:1809.00026, their equations 5.74 and 5.75 as transcribed for this
   note): I = -(1/6) log(1 - eta) + U(eta), with U an integral over s of the
   phase of 2F1(1 + is, -is; 1; eta).
B. A direct Gaussian calculation with N smeared currents in each interval.
   It uses only the commutator, the two-point function and the entropy of a
   Gaussian state, and gives a lower bound that rises with N.

Pure Python floats. Nothing here is exact.
"""
import cmath
import math

EULER = 0.5772156649015329


# ------------------------------------------------------------ A. the formula
def digamma(z):
    acc = 0j
    while z.real < 12:
        acc -= 1 / z
        z += 1
    w = 1 / (z * z)
    return acc + cmath.log(z) - 1 / (2 * z) - w * (1 / 12 - w * (1 / 120 - w * (1 / 252 - w * (
        1 / 240 - w / 132))))


def hyp_series(s, eta):
    """2F1(1 + is, -is; 1; eta) by its power series."""
    a, b = complex(1, s), complex(0, -s)
    term = tot = 1 + 0j
    k = 0
    while True:
        term *= (a + k) * (b + k) / ((k + 1) ** 2) * eta
        tot += term
        k += 1
        if k > 20 and abs(term) < 1e-17 * abs(tot):
            return tot


def hyp_near_one(s, y):
    """The same function from its expansion in y = 1 - eta."""
    a, b = complex(1, s), complex(0, -s)
    pa, pb, p1 = digamma(a), digamma(b), -EULER
    ly = math.log(y)
    tot = 0j
    coef = 1 + 0j
    yn = 1.0
    n = 0
    while True:
        term = coef * (2 * p1 - pa - pb - ly) * yn
        tot += term
        if n > 3 and abs(term) < 1e-17 * abs(tot):
            break
        coef *= (a + n) * (b + n) / ((n + 1) ** 2)
        pa += 1 / (a + n)
        pb += 1 / (b + n)
        p1 += 1 / (n + 1)
        yn *= y
        n += 1
    return -1j * math.sinh(math.pi * s) / math.pi * tot


def u_term(y, near=None, h=0.02, smax=6.0):
    """U as pi times the integral of s arg(2F1) / sinh^2(pi s), y = 1 - eta."""
    if near is None:
        near = y < 0.5
    tot = prev = off = 0.0
    for i in range(int(smax / h)):
        s = (i + 0.5) * h
        val = hyp_near_one(s, y) if near else hyp_series(s, 1 - y)
        ph = cmath.phase(val) + off
        while ph - prev > math.pi:
            ph -= 2 * math.pi
            off -= 2 * math.pi
        while ph - prev < -math.pi:
            ph += 2 * math.pi
            off += 2 * math.pi
        prev = ph
        tot += s * ph / math.sinh(math.pi * s) ** 2
    return math.pi * tot * h


def info(y, **kw):
    """Mutual information at cross ratio eta = 1 - y."""
    return -math.log(y) / 6 + u_term(y, **kw)


# ------------------------------------------------- B. the Gaussian calculation
def commutators(n):
    """[J(f_m), J(f_n)] = i C_mn for the Chebyshev modes of one interval."""
    return [[(1.0 / (j * j - i * i) if (i + j) % 2 else 0.0) for j in range(1, n + 1)]
            for i in range(1, n + 1)]


def cross(n, ca, ha, cb, hb, nodes=400):
    """Covariance between mode m of interval A and mode n of interval B."""
    g = [[0.0] * n for _ in range(n)]
    for k in range(nodes):
        phi = (k + 0.5) * math.pi / nodes
        z = (cb + hb * math.cos(phi) - ca) / ha
        sig = z - math.copysign(math.sqrt(z * z - 1), z)
        cosn = [math.cos(j * phi) for j in range(1, n + 1)]
        p = 1.0
        for m in range(1, n + 1):
            p *= sig
            w = p / (4 * m) * math.pi / nodes
            row = g[m - 1]
            for j in range(n):
                row[j] += w * cosn[j]
    return g


def cholesky(g):
    n = len(g)
    low = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = g[i][j] - sum(low[i][k] * low[j][k] for k in range(j))
            low[i][j] = math.sqrt(s) if i == j else s / low[j][j]
    return low


def forward(low, rhs):
    n, m = len(low), len(rhs[0])
    out = [[0.0] * m for _ in range(n)]
    for i in range(n):
        li = low[i]
        for c in range(m):
            out[i][c] = (rhs[i][c] - sum(li[k] * out[k][c] for k in range(i))) / li[i]
    return out


def jacobi(a):
    n = len(a)
    a = [row[:] for row in a]
    for _ in range(80):
        if sum(a[i][j] ** 2 for i in range(n) for j in range(i + 1, n)) < 1e-28:
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                if abs(a[p][q]) < 1e-300:
                    continue
                th = (a[q][q] - a[p][p]) / (2 * a[p][q])
                t = (1.0 if th >= 0 else -1.0) / (abs(th) + math.sqrt(th * th + 1))
                c = 1 / math.sqrt(t * t + 1)
                s = t * c
                for k in range(n):
                    x, y = a[k][p], a[k][q]
                    a[k][p], a[k][q] = c * x - s * y, s * x + c * y
                for k in range(n):
                    x, y = a[p][k], a[q][k]
                    a[p][k], a[q][k] = c * x - s * y, s * x + c * y
    return sorted(a[i][i] for i in range(n))


def entropy(com, cov):
    """Entropy of a Gaussian state from its commutators and its covariance."""
    n = len(cov)
    low = cholesky(cov)
    y = forward(low, com)
    mt = forward(low, [[y[j][i] for j in range(n)] for i in range(n)])
    sq = [[sum(mt[i][k] * mt[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
    ev = jacobi(sq)
    nus = [1 / math.sqrt(0.5 * (ev[k] + ev[k + 1])) for k in range(0, n, 2)]
    tot = 0.0
    for nu in nus:
        d = nu - 0.5
        if d > 1e-15:
            tot += (nu + 0.5) * math.log(nu + 0.5) - d * math.log(d)
    return tot, min(nus)


def modes(n, eta, nodes=400):
    """Mutual information of n modes in each of two unit-radius intervals."""
    gap = 2 / math.sqrt(eta) - 2
    com = commutators(n)
    diag = [math.pi / (8 * (m + 1)) for m in range(n)]
    x = cross(n, 0.0, 1.0, 2.0 + gap, 1.0, nodes)
    back = cross(n, 2.0 + gap, 1.0, 0.0, 1.0, nodes)
    assert max(abs(x[i][j] - back[j][i]) for i in range(n) for j in range(n)) < 1e-13
    sa, nu_a = entropy(com, [[(diag[i] if i == j else 0.0) for j in range(n)] for i in range(n)])
    cab = [[0.0] * (2 * n) for _ in range(2 * n)]
    gab = [[0.0] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        gab[i][i] = gab[n + i][n + i] = diag[i]
        for j in range(n):
            cab[i][j] = cab[n + i][n + j] = com[i][j]
            gab[i][n + j] = gab[n + j][i] = x[i][j]
    sab, nu_ab = entropy(cab, gab)
    assert min(nu_a, nu_ab) > 0.5 - 1e-9          # the uncertainty relation
    return 2 * sa - sab, nu_a


def main():
    print("A. the closed expression")
    for eta in (0.3, 0.5, 0.8):
        one, two = u_term(1 - eta, near=False), u_term(1 - eta, near=True)
        assert abs(one - two) < 1e-12
    assert abs(u_term(0.5) - u_term(0.5, h=0.01, smax=8.0)) < 1e-12
    print("   the series in eta and the expansion in 1 - eta agree to 1e-12 at eta = 0.3, 0.5, 0.8")
    for eta in (0.01, 0.02):
        val, series = info(1 - eta), eta ** 2 / 60 + eta ** 3 / 70
        assert abs(val / series - 1) < 5e-4
    print("   small eta: eta^2/60 + eta^3/70 to five parts in ten thousand at eta = 0.01, 0.02")

    print("B. the Gaussian calculation against it")
    sizes = (4, 8, 12, 16, 20)
    print("   eta    closed       " + "  ".join(f"N = {n:<7d}" for n in sizes) + " extrapolated")
    for eta in (0.01, 0.05, 0.1, 0.25, 0.5, 0.75, 0.9):
        closed = info(1 - eta)
        vals = [modes(n, eta)[0] for n in sizes]
        assert all(x < y for x, y in zip(vals, vals[1:])) and vals[-1] < closed
        assert closed - vals[-1] < 0.02 * closed
        guess = vals[-1] + (vals[-1] - vals[-2]) * 256 / 144     # error taken as 1 / N^2
        assert abs(guess / closed - 1) < 5e-3
        print(f"   {eta:<5g}  {closed:.4e}   " + "  ".join(f"{v:.4e}" for v in vals) + f"  {guess:.4e}")
    nu = [modes(n, 0.5)[1] for n in (4, 8, 16)]
    assert nu[0] > nu[1] > nu[2] > 0.5 and nu[2] - 0.5 < 1e-8
    print(f"   smallest symplectic value of one interval: {nu[0]:.6f}, {nu[1]:.6f}, {nu[2]:.10f}")
    print("   every finite N lies below the closed value and rises toward it")

    print("C. the two rays of the diamond in the vacuum of the strip")
    print("   w/L     s       eta           I (nats)   (1/6) log(1 + e^{2s})   remainder")
    last = 0.0
    for w in (0.5, 1, 2, 3, 4, 6, 8, 12, 16, 24, 40):
        a = w / 2
        s = math.log(math.sinh(a))
        y = 1 / math.cosh(a) ** 2
        val = info(y)
        lead = -math.log(y) / 6
        assert abs(lead - math.log1p(math.exp(2 * s)) / 6) < 1e-12 and last < val < lead
        last = val
        rem = val - (lead - 0.5 * math.log(-math.log(y))) if y < 0.2 else float("nan")
        print(f"   {w:<5g}  {s:7.3f}  {1 - y:.10f}  {val:.6f}   {lead:.6f}"
              + (f"                {rem:.4f}" if rem == rem else ""))
    print("   remainder: I minus [(1/6) log(1/(1 - eta)) - (1/2) log log(1/(1 - eta))]")
    slope = (info(1 / math.cosh(20) ** 2) - info(1 / math.cosh(12) ** 2)) / 16
    assert 0.14 < slope < 1 / 6
    print(f"   growth per unit of w/L between w = 24L and 40L: {slope:.4f}, against 1/6 = 0.1667")

    print("D. one ray: the two sides of a buffer, by the rule that places its edges")
    ks = (1, 2, 4, 8, 16, 32, 64)
    rows = {"affine fractions 0.45, 0.55": [], "paper's labels 1/3, 2/3": [],
            "centre-line distances": [], "far-corner distances": []}
    for k in ks:
        third = k * math.log(1.1)
        b = math.sinh(3 * third)
        rows["affine fractions 0.45, 0.55"].append((0.45 / 0.55) ** 2)
        s1, s2, s3 = math.sinh(third), math.sinh(2 * third), b
        rows["paper's labels 1/3, 2/3"].append(s1 * (s3 - s2) / (s2 * (s3 - s1)))
        rows["centre-line distances"].append(0.03 * (b - 0.04) / (0.04 * (b - 0.03)))
        rows["far-corner distances"].append(0.001 * (b * b - 0.002) / (0.002 * (b * b - 0.001)))
    print("   reading s                    " + "  ".join(f"{math.log(math.sinh(3 * k * math.log(1.1))):9.2f}"
                                                      for k in ks))
    for name, etas in rows.items():
        vals = [info(1 - e) for e in etas]
        print(f"   {name:28s} " + "  ".join(f"{v:.3e}" for v in vals))
        if name.startswith("affine"):
            assert max(vals) - min(vals) < 1e-12
        elif name.startswith("paper"):
            assert vals[2] > vals[0] and vals[-1] < 1e-6
        else:
            assert all(x < y for x, y in zip(vals, vals[1:])) and vals[-1] - vals[-2] < 1e-6
    print("   fixed fractions: constant. The paper's labels: a small rise, then a fall to nothing.")
    print("   Metric distances: a rise to a ceiling.")

    print("E. the tip half of the right ray with the whole left ray")
    line = []
    for s in (-2, -1, 0, 1, 2, 3):
        od = 0.5 * math.exp(2 * s)
        line.append(info(1 / (1 + od)))
    assert all(x < y for x, y in zip(line, line[1:]))
    print("   s = -2 .. 3:  " + "  ".join(f"{v:.3e}" for v in line))
    print("PASS")


if __name__ == "__main__":
    main()
