#!/usr/bin/env python3
"""Floating-point evaluation of the vacuum correlations of the chiral current.

Mutual information, by two independent routes to one function of the cross
ratio eta.

A. The closed expression of Arias, Casini, Huerta and Pontello
   (arXiv:1809.00026, their equations 5.74 and 5.75 as transcribed for this
   note): I = -(1/6) log(1 - eta) + U(eta), with U an integral over s of the
   phase of 2F1(1 + is, -is; 1; eta).
B. A direct Gaussian calculation with N smeared currents in each interval.
   It uses only the commutator, the two-point function and the entropy of a
   Gaussian state, and gives a lower bound that rises with N.

Logarithmic negativity, for which no closed expression is used: the same
Gaussian calculation with the sign of one interval's commutators reversed
(sections F to J). Every finite N is a lower bound.

Pure Python floats. Nothing here is exact.
"""
import cmath
import math
import sys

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


# ------------------------------------------- F. the negativity of two intervals
def tridiagonal(a):
    """Householder reduction of a symmetric matrix: its diagonal and off-diagonal."""
    n = len(a)
    a = [row[:] for row in a]
    e = [0.0] * n
    for i in range(n - 1, 0, -1):
        last = i - 1
        ai = a[i]
        scale = sum(abs(ai[k]) for k in range(i)) if last > 0 else 0.0
        if scale == 0.0:
            e[i] = ai[last]
            continue
        h = 0.0
        for k in range(i):
            ai[k] /= scale
            h += ai[k] * ai[k]
        f = ai[last]
        g = -math.copysign(math.sqrt(h), f)
        e[i] = scale * g
        h -= f * g
        ai[last] = f - g
        f = 0.0
        for j in range(i):
            aj = a[j]
            g = sum(aj[k] * ai[k] for k in range(j + 1)) + sum(a[k][j] * ai[k] for k in range(j + 1, i))
            e[j] = g / h
            f += e[j] * ai[j]
        hh = f / (h + h)
        for j in range(i):
            f = ai[j]
            g = e[j] - hh * f
            e[j] = g
            aj = a[j]
            for k in range(j + 1):
                aj[k] -= f * e[k] + g * ai[k]
    return [a[i][i] for i in range(n)], e


def implicit_ql(d, e):
    """Eigenvalues of a symmetric tridiagonal matrix, ascending."""
    n = len(d)
    d = d[:]
    e = e[1:] + [0.0]
    for low in range(n):
        sweeps = 0
        while True:
            m = low
            while m < n - 1:
                dd = abs(d[m]) + abs(d[m + 1])
                if abs(e[m]) + dd == dd:
                    break
                m += 1
            if m == low:
                break
            sweeps += 1
            assert sweeps < 100
            g = (d[low + 1] - d[low]) / (2.0 * e[low])
            r = math.hypot(g, 1.0)
            g = d[m] - d[low] + e[low] / (g + math.copysign(r, g))
            s = c = 1.0
            p = 0.0
            i = m - 1
            deflated = False
            while i >= low:
                f, b = s * e[i], c * e[i]
                r = math.hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    deflated = True
                    break
                s, c = f / r, g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2.0 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
                i -= 1
            if deflated:
                continue
            d[low] -= p
            e[low] = g
            e[m] = 0.0
    return sorted(d)


def values(com, low):
    """Symplectic values of a covariance with Cholesky factor low, against commutators com."""
    n = len(low)
    y = forward(low, com)
    mt = forward(low, [[y[j][i] for j in range(n)] for i in range(n)])
    sq = [[sum(a * b for a, b in zip(mt[i], mt[j])) for j in range(n)] for i in range(n)]
    ev = implicit_ql(*tridiagonal(sq))
    return [1 / math.sqrt(0.5 * (ev[k] + ev[k + 1])) for k in range(0, n, 2)]


def gauss_entropy(nus):
    tot = 0.0
    for nu in nus:
        d = nu - 0.5
        if d > 1e-15:
            tot += (nu + 0.5) * math.log(nu + 0.5) - d * math.log(d)
    return tot


def log_negativity(nus):
    """Sum of -log(2 nu) over the values below one half."""
    return sum(-math.log(2 * nu) for nu in nus if nu < 0.5)


def cross_diamond(n, y, nodes=None):
    """Covariance between the modes of the two rays, y = 1 - eta = cos^2(sigma_S).

    In the circle coordinate the rays are (-t, t) and its image under z -> -1/z.
    Carrying the second ray's modes back through that map leaves the kernel
    log(1 + a x x') with a = t^2, and its expansion in x gives the entries.
    """
    nodes = nodes or max(600, 12 * n)
    root = math.sqrt(y)
    a = (1 - root) / (1 + root)
    g = [[0.0] * n for _ in range(n)]
    for k in range(nodes):
        phi = (k + 0.5) * math.pi / nodes
        b = a * math.cos(phi)
        rho = -b / (1 + math.sqrt(1 - b * b))
        cosn = [math.cos(j * phi) for j in range(1, n + 1)]
        p = 1.0
        for m in range(1, n + 1):
            p *= rho
            w = p / (4 * m) * math.pi / nodes
            row = g[m - 1]
            for j in range(n):
                row[j] += w * cosn[j]
    return g


def cross_series(n, y):
    """The same entries from the power series of log(1 + a x x')."""
    root = math.sqrt(y)
    a = (1 - root) / (1 + root)
    g = [[0.0] * n for _ in range(n)]
    k = 0
    while True:
        k += 1
        c = math.pi / 4 * (-a) ** k / k
        if abs(c) < 1e-19:
            return g
        half = [math.comb(k, (k - m) // 2) / (1 << k) for m in range(k % 2 or 2, min(k, n) + 1, 2)]
        for i, bm in enumerate(half):
            row = g[(k % 2 or 2) + 2 * i - 1]
            for j, bn in enumerate(half):
                row[(k % 2 or 2) + 2 * j - 1] += c * bm * bn


def pair(n, x):
    """Mutual information and negativity of two intervals with cross covariance x."""
    com = commutators(n)
    diag = [math.pi / (8 * (m + 1)) for m in range(n)]
    same = [[0.0] * (2 * n) for _ in range(2 * n)]
    flip = [[0.0] * (2 * n) for _ in range(2 * n)]
    cov = [[0.0] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        cov[i][i] = cov[n + i][n + i] = diag[i]
        for j in range(n):
            same[i][j] = same[n + i][n + j] = flip[i][j] = com[i][j]
            flip[n + i][n + j] = -com[i][j]
            cov[i][n + j] = cov[n + j][i] = x[i][j]
    low = cholesky(cov)
    whole = values(same, low)
    one = values(com, [[(math.sqrt(diag[i]) if i == j else 0.0) for j in range(n)] for i in range(n)])
    assert min(whole) > 0.5 - 1e-9 and min(one) > 0.5 - 1e-9      # the uncertainty relation
    turned = values(flip, low)
    return (2 * gauss_entropy(one) - gauss_entropy(whole), log_negativity(turned),
            sum(1 for nu in turned if nu < 0.5 - 1e-12))


def rays(n, y):
    return pair(n, cross_diamond(n, y))


def limit(coarse, fine, n1=64, n2=96):
    """Extrapolation with the error taken as 1 / N^2."""
    return fine + (fine - coarse) * n1 * n1 / (n2 * n2 - n1 * n1)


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

    print("F. the negativity routine on a state whose answer is known")
    for r in (0.1, 0.37, 1.0):
        ch, sh = math.cosh(2 * r) / 2, math.sinh(2 * r) / 2
        cov = [[ch, 0, sh, 0], [0, ch, 0, -sh], [sh, 0, ch, 0], [0, -sh, 0, ch]]
        same = [[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]]
        flip = [[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]
        low = cholesky(cov)
        pure, turned = values(same, low), values(flip, low)
        assert max(abs(nu - 0.5) for nu in pure) < 1e-12
        assert abs(min(turned) - math.exp(-2 * r) / 2) < 1e-12
        assert abs(log_negativity(turned) - 2 * r) < 1e-12
    print("   two modes squeezed by r: values 1/2, 1/2 before the flip, exp(-2r)/2 and exp(2r)/2")
    print("   after it, negativity 2r, to 1e-12 at r = 0.1, 0.37, 1")

    print("G. the covariance between the two rays, by quadrature and by its power series")
    worst = 0.0
    for y in (0.9, 0.5, 0.1, 1e-3):
        one, two = cross_diamond(24, y), cross_series(24, y)
        worst = max(worst, max(abs(one[i][j] - two[i][j]) for i in range(24) for j in range(24)))
        assert max(abs(one[i][j] - one[j][i]) for i in range(24) for j in range(24)) < 1e-15
    assert worst < 1e-14
    print(f"   largest difference over 24 by 24 entries at four widths: {worst:.1e}")

    print("H. the two rays of the diamond: mutual information and negativity from N modes a ray")
    print("   w/L   eta          I closed   I from N     E_N at N = 32, 64, 96                 "
          "E_N limit    E_N / I   values < 1/2")
    table = {}
    for w in (1, 2, 3, 4, 6, 8, 12, 16):
        y = 1 / math.cosh(w / 2) ** 2
        closed = info(y)
        runs = [rays(n, y) for n in (32, 64, 96)]
        mi, neg = limit(runs[1][0], runs[2][0]), limit(runs[1][1], runs[2][1])
        assert runs[0][0] < runs[1][0] < runs[2][0] < closed
        assert abs(mi / closed - 1) < (2e-4 if w <= 12 else 3e-3)
        assert 0 < runs[0][1] < runs[1][1] < runs[2][1] < neg
        table[w] = (closed, neg)
        print(f"   {w:<4d}  {1 - y:.8f}   {closed:.6f}   {mi:.6f}     "
              + "  ".join(f"{r[1]:.6e}" for r in runs)
              + f"    {neg:.6e}   {neg / closed:.5f}   {runs[2][2]}")
    ws = sorted(table)
    assert all(table[a][1] < table[b][1] for a, b in zip(ws, ws[1:]))
    assert all(table[a][1] / table[a][0] < table[b][1] / table[b][0] for a, b in zip(ws, ws[1:]))
    assert all(table[w][1] < table[w][0] for w in ws)
    print("   I from N and E_N limit: N = 64 and 96 with the error taken as 1 / N^2")
    print("   every finite N lies below the next; the negativity and its share of I rise with w")
    grow_e = [(table[b][1] - table[a][1]) / (b - a) for a, b in ((6, 8), (8, 12), (12, 16))]
    grow_i = [(table[b][0] - table[a][0]) / (b - a) for a, b in ((6, 8), (8, 12), (12, 16))]
    assert grow_e[0] < grow_e[1] < grow_e[2] < 1 / 8
    assert all(0.6 < e / i < 0.75 for e, i in zip(grow_e, grow_i))
    print("   growth per unit of w/L over 6..8, 8..12, 12..16: E_N "
          + ", ".join(f"{g:.4f}" for g in grow_e) + " (1/8 = 0.125);  I "
          + ", ".join(f"{g:.4f}" for g in grow_i) + " (1/6 = 0.1667)")

    print("I. small diamonds: the negativity falls faster than the mutual information")
    print("   eta    1/sqrt(eta)   I closed     E_N limit    E_N / I     -d log E_N / d (1/sqrt(eta))")
    prev = None
    slopes = []
    for eta in (0.6, 0.45, 0.3, 0.2, 0.15):
        coarse, fine = rays(48, 1 - eta), rays(64, 1 - eta)
        neg, closed = limit(coarse[1], fine[1], 48, 64), info(1 - eta)
        x = 1 / math.sqrt(eta)
        slope = (prev[1] - math.log(neg)) / (x - prev[0]) if prev else float("nan")
        if prev:
            slopes.append(slope)
            assert neg / closed < prev[2]
        prev = (x, math.log(neg), neg / closed)
        print(f"   {eta:<5g}  {x:.4f}        {closed:.4e}   {neg:.4e}   {neg / closed:.3e}"
              + (f"   {slope:.2f}" if slope == slope else ""))
    assert all(7.5 < v < 10.5 for v in slopes)
    print("   I falls like eta^2 / 60. E_N falls like exp(-k / sqrt(eta)) with k between 8 and 10 here.")

    print("J. the same negativity from modes laid out on a line instead of the circle")
    for eta in (0.5, 0.9):
        gap = 2 / math.sqrt(eta) - 2
        flat = [pair(n, cross(n, 0.0, 1.0, 2.0 + gap, 1.0, 10 * n))[1] for n in (32, 48)]
        ring = [rays(n, 1 - eta)[1] for n in (32, 48)]
        one, two = limit(flat[0], flat[1], 32, 48), limit(ring[0], ring[1], 32, 48)
        assert abs(one / two - 1) < 0.01
        print(f"   eta = {eta}: line {one:.5e}, circle {two:.5e}")
    print("PASS")


def long_run():
    """More modes at large widths. Takes about a minute; the checker does not run it."""
    for w in (8, 12, 16, 20):
        y = 1 / math.cosh(w / 2) ** 2
        closed = info(y)
        sizes = (64, 96, 128, 192)
        runs = [rays(n, y) for n in sizes]
        print(f"w/L = {w}: I closed {closed:.6f}")
        for n, r in zip(sizes, runs):
            print(f"   N = {n:<4d} I {r[0]:.6f}   E_N {r[1]:.6f}   values below 1/2: {r[2]}")
        for k in range(len(sizes) - 1):
            print(f"   limit from N = {sizes[k]}, {sizes[k + 1]}:  "
                  f"I {limit(runs[k][0], runs[k + 1][0], sizes[k], sizes[k + 1]):.6f}   "
                  f"E_N {limit(runs[k][1], runs[k + 1][1], sizes[k], sizes[k + 1]):.6f}")


if __name__ == "__main__":
    long_run() if "--long" in sys.argv else main()
