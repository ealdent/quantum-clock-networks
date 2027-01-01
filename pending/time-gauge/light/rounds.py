"""A clock with two hands: a slow wave (frequency 1) and a fast wave (frequency q) act on an atom with two levels.
A solution with one exact energy is computed with the full interaction. Then the two waves are asked with exclusive answers:
cells of 2J numbers of quanta for each wave, and 2J marks for each wave on every cell.
Printed are the error of Schroedinger's equation along the marks (root of the mean square over all answers, nothing is fitted)
and how much the atom differs between two rounds of the fast wave at the same mark of it."""
import cmath, math, random
def state(l, E0, q, w, W):
    # basis: atom s=0,1 ; n2 ; n1 with |n1+q n2-E0|<=W ; ordered by n2
    idx = {}; lst = []
    for n2 in range(0, int((E0 + W) / q) + 1):
        for n1 in range(max(0, math.ceil(E0 - W - q * n2)), math.floor(E0 + W - q * n2) + 1):
            for s in (0, 1): idx[(n1, n2, s)] = len(lst); lst.append((n1, n2, s))
    D = len(lst); rows = [dict() for _ in range(D)]
    for i, (n1, n2, s) in enumerate(lst):
        rows[i][i] = n1 + q * n2 + (w if s else 0.0)
        for a, b, c in ((n1 + 1, n2, n1 + 1), (n1, n2 + 1, n2 + 1)):
            j = idx.get((a, b, 1 - s))
            if j is not None: rows[i][j] = rows[j][i] = l * math.sqrt(c)
    bw = max(abs(i - j) for i in range(D) for j in rows[i])
    E = E0 + 0.317; rnd = random.Random(3); x = [rnd.gauss(0, 1) for _ in range(D)]
    for it in range(60):
        # one step of inverse iteration at the last energy: elimination inside the band, with pivots
        A = [[0.0] * (3 * bw + 1) for _ in range(D)]
        for i in range(D):
            for j, v in rows[i].items(): A[i][j - i + bw] = v
            A[i][bw] -= E
        b = x[:]
        for k in range(D):
            m = min(D, k + bw + 1)
            p = max(range(k, m), key=lambda r: abs(A[r][k - r + bw]))
            if p != k:
                # swap rows with shifted storage
                hi = min(D - 1, k + 2 * bw)
                for j in range(k, hi + 1):
                    u, v = A[k][j - k + bw], (A[p][j - p + bw] if 0 <= j - p + bw < 3 * bw + 1 else 0.0)
                    A[k][j - k + bw] = v
                    if 0 <= j - p + bw < 3 * bw + 1: A[p][j - p + bw] = u
                b[k], b[p] = b[p], b[k]
            piv = A[k][bw]; Ak = A[k]; hi = min(D - 1, k + 2 * bw); seg = Ak[bw:bw + hi - k + 1]
            for r in range(k + 1, m):
                o = k - r + bw; f = A[r][o] / piv
                if f:
                    Ar = A[r]
                    Ar[o:o + len(seg)] = [y - f * z for y, z in zip(Ar[o:o + len(seg)], seg)]
                    b[r] -= f * b[k]
        for k in range(D - 1, -1, -1):
            hi = min(D - 1, k + 2 * bw); Ak = A[k]
            b[k] = (b[k] - sum(Ak[j - k + bw] * b[j] for j in range(k + 1, hi + 1))) / Ak[bw]
        n = math.sqrt(sum(v * v for v in b)); x = [v / n for v in b]
        E = sum(x[i] * sum(v * x[j] for j, v in rows[i].items()) for i in range(D))
        res = math.sqrt(sum((sum(v * x[j] for j, v in rows[i].items()) - E * x[i]) ** 2 for i in range(D)))
        if res < 1e-10: break
    return E, {lst[i]: x[i] for i in range(D)}, res
def check(l, E0, q, J, w=.7, W=10, sub=12):
    E, v, res = state(l, E0, q, w, W)
    m1 = sum(n[0] * a * a for n, a in v.items()); s1 = math.sqrt(sum((n[0] - m1) ** 2 * a * a for n, a in v.items()))
    L = 2 * J; cells = sorted({(n[0] // L, n[1] // L) for n in v}); by = {}
    for (n1, n2, s), a in v.items(): by.setdefault((n1 // L, n2 // L), []).append((n1, n2, s, a))
    R = [cmath.exp(2j * math.pi * k / L) for k in range(L)]
    err = tot = rounds = 0.0
    for (c1, c2), lst in by.items():
        g1, g2 = 2 * l * math.sqrt(c1 * L + J), 2 * l * math.sqrt(c2 * L + J)   # strength at the middle of the cell
        for a in range(L):
            lf = []
            for b in range(L):
                x = [0j, 0j]
                for n1, n2, s, z in lst: x[s] += z * R[(n1 * b + n2 * (a + q * b)) % L]
                lf.append([x[0] / L, x[1] / L])
            u = lf[0][:]; dt = math.pi / J / sub
            H = lambda t: g1 * math.cos(t) + g2 * math.cos(q * t + 2 * math.pi * a / L)
            f = lambda c, u: (-1j * c * u[1], -1j * (w * u[1] + c * u[0]))
            for b in range(L):
                ph = cmath.exp(-1j * E * b * math.pi / J)
                err += sum(abs(ph * p - r) ** 2 for p, r in zip(lf[b], u)); tot += sum(abs(p) ** 2 for p in lf[b])
                for i in range(sub):
                    t = b * math.pi / J + i * dt; h1, h2, h3 = H(t), H(t + dt / 2), H(t + dt)
                    k1 = f(h1, u); k2 = f(h2, [p + dt / 2 * k for p, k in zip(u, k1)]); k3 = f(h2, [p + dt / 2 * k for p, k in zip(u, k2)]); k4 = f(h3, [p + dt * k for p, k in zip(u, k3)])
                    u = [p + dt / 6 * (x + 2 * y + 2 * z + o) for p, x, y, z, o in zip(u, k1, k2, k3, k4)]
            step = L // q
            for b in range(L - step):
                p, r = lf[b], lf[b + step]
                M = [[r[i] * r[j].conjugate() - p[i] * p[j].conjugate() for j in (0, 1)] for i in (0, 1)]
                rounds += math.sqrt(sum(abs(M[i][j]) ** 2 for i in (0, 1) for j in (0, 1)))
    err = math.sqrt(err)
    print(f"strength {l:.3f} energy {E:8.3f} rest {res:.0e} rounds {q} marks {L:2d} quanta of the slow wave {m1:6.1f} +- {s1:5.1f} all answers {tot:.4f} error {err:.3f} change between rounds {rounds:.3f}", flush=True)
    assert res < 1e-9 and abs(tot - 1) < 1e-9
    return err, rounds
if __name__ == "__main__":
    a = [check(l, E0, 2, J, sub=6) for l, E0, J in ((.1, 60, 4), (.05, 240, 4), (.05, 240, 8), (.05, 240, 16), (.035, 490, 16))]
    assert all(x[0] > y[0] for x, y in zip(a, a[1:])) and all(r > .3 for _, r in a)
    e, r = check(.05, 240, 3, 12, sub=6)
    assert r > .5
