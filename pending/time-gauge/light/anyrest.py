"""One wave as the clock for an atom together with a second wave.
The atom has two levels. Both waves act on it with the true strength of light. One state of the whole with one exact energy is computed.
The first wave is the clock: its numbers of quanta are cut into blocks of L numbers, and each block has L exclusive marks.
Everything else, the atom and the second wave, is the rest. Its law contains the unbounded force of the second wave.
For each block one solution of Schroedinger's equation for the rest is started at the first mark. Nothing is fitted.
Printed are the mean square error over all answers, the bound of the theorem, and the changes of the rest beside the energy between the first wave and the rest."""
import cmath, math, random
W = 0.7          # energy of the upper level
F2 = 0.77        # frequency of the second wave; the first has the frequency 1
def state(l, g, E0, top, width, seed=3):
    """l: strength of a quantum of the first wave, g: of the second; the second wave has at most top quanta"""
    idx, lst = {}, []
    for n in range(max(0, int(E0) - width), int(E0) + width + 1):
        for m in range(top + 1):
            for s in (0, 1): idx[n, m, s] = len(lst); lst.append((n, m, s))
    D = len(lst); rows = [dict() for _ in range(D)]
    for i, (n, m, s) in enumerate(lst):
        rows[i][i] = n + F2 * m + W * s
        for key, c in (((n + 1, m, 1 - s), l * math.sqrt(n + 1)), ((n, m + 1, 1 - s), g * math.sqrt(m + 1))):
            j = idx.get(key)
            if j is not None: rows[i][j] = rows[j][i] = c
    bw = max(abs(i - j) for i in range(D) for j in rows[i])
    rnd = random.Random(seed); x = [rnd.gauss(0, 1) * math.exp(-((n - E0) / width) ** 2 * 8 - m / 2) for n, m, s in lst]; E = E0 + .3
    for it in range(80):
        A = [[0.0] * (3 * bw + 1) for _ in range(D)]; b = x[:]
        for i in range(D):
            for j, v in rows[i].items(): A[i][j - i + bw] = v
            A[i][bw] -= E
        for k in range(D):
            m = min(D, k + bw + 1); p = max(range(k, m), key=lambda r: abs(A[r][k - r + bw])); hi = min(D - 1, k + 2 * bw)
            if p != k:
                for j in range(k, hi + 1):
                    u, inside = A[k][j - k + bw], 0 <= j - p + bw < 3 * bw + 1
                    A[k][j - k + bw] = A[p][j - p + bw] if inside else 0.0
                    if inside: A[p][j - p + bw] = u
                b[k], b[p] = b[p], b[k]
            Ak = A[k]; seg = Ak[bw:bw + hi - k + 1]
            for r in range(k + 1, m):
                o = k - r + bw; q = A[r][o] / Ak[bw]
                if q: Ar = A[r]; Ar[o:o + len(seg)] = [y - q * z for y, z in zip(Ar[o:o + len(seg)], seg)]; b[r] -= q * b[k]
        for k in range(D - 1, -1, -1):
            hi = min(D - 1, k + 2 * bw); Ak = A[k]
            b[k] = (b[k] - sum(Ak[j - k + bw] * b[j] for j in range(k + 1, hi + 1))) / Ak[bw]
        N = math.sqrt(sum(v * v for v in b)); x = [v / N for v in b]
        E = sum(x[i] * sum(v * x[j] for j, v in rows[i].items()) for i in range(D))
        rest = math.sqrt(sum((sum(v * x[j] for j, v in rows[i].items()) - E * x[i]) ** 2 for i in range(D)))
        if rest < 1e-10: break
    assert rest < 1e-9
    return E, {k: x[i] for k, i in idx.items()}
def check(l, g, E0, L, top=12, width=24, sub=8):
    E, v = state(l, g, E0, top, width); R = range(top + 1)
    ns = sorted({n for n, m, s in v}); T = sum((n + 1) * a * a for (n, m, s), a in v.items())
    edge = sum(a * a for (n, m, s), a in v.items() if m >= top - 1 or n in (ns[0], ns[-1]))
    loss = lambda e: e * sum(v.get((k, m, s), 0) ** 2 for k in (e - 1, e) for m in R for s in (0, 1))
    first = min(range(1, L + 1), key=lambda s: sum(loss(e) for e in range(s, ns[-1] + 2 + L, L)))
    cuts = [0] + list(range(first, ns[-1] + 2 + L, L)); root = [math.sqrt(m) for m in range(top + 2)]
    def H(u, t, c):   # the energy of the rest and the force of the classical wave; u[s][m]
        F = 2 * l * math.sqrt(c) * math.cos(t); o = []
        for s in (0, 1):
            y = u[1 - s]; z = u[s]
            o.append([(F2 * m + W * s) * z[m] + F * y[m] + g * ((root[m] * y[m - 1] if m else 0) + (root[m + 1] * y[m + 1] if m < top else 0)) for m in R])
        return o
    err = tot = change = 0.0; top_err = 0.0
    for c, d in zip(cuts, cuts[1:]):
        M = d - c; part = [(n, [[v.get((n, m, s), 0.0) for m in R] for s in (0, 1)]) for n in range(c, d)]
        if sum(a * a for _, p in part for q in p for a in q) < 1e-14: continue
        left = []
        for b in range(M):
            ph = [cmath.exp(2j * math.pi * n * b / M) / math.sqrt(M) for n, _ in part]
            left.append([[sum(f * p[s][m] for f, (_, p) in zip(ph, part)) for m in R] for s in (0, 1)])
        u = [q[:] for q in left[0]]; steps = max(1, math.ceil(sub * 48 / M)); h = 2 * math.pi / M / steps; first_answer = None
        for b in range(M):
            f = cmath.exp(-1j * E * 2 * math.pi * b / M)
            e = sum(abs(f * p - q) ** 2 for s in (0, 1) for p, q in zip(left[b][s], u[s])); err += e
            tot += sum(abs(p) ** 2 for s in (0, 1) for p in left[b][s])
            answer = l * sum(2 * (left[b][0][m].conjugate() * left[b][1][m]).real for m in R)
            if first_answer is None: first_answer = answer
            change += 2 * math.sqrt(c) * abs(answer - first_answer)
            for i in range(steps):
                t = 2 * math.pi * b / M + i * h; w = lambda a, k, r: [[x - 1j * r * y for x, y in zip(a[s], k[s])] for s in (0, 1)]
                k1 = H(u, t, c); k2 = H(w(u, k1, h / 2), t + h / 2, c); k3 = H(w(u, k2, h / 2), t + h / 2, c); k4 = H(w(u, k3, h), t + h, c)
                u = [[x - 1j * h / 6 * (p + 2 * q + 2 * r + z) for x, p, q, r, z in zip(u[s], k1[s], k2[s], k3[s], k4[s])] for s in (0, 1)]
    J = sum(2 * l * math.sqrt(n + 1) * a * v.get((n + 1, m, 1 - s), 0) for (n, m, s), a in v.items())
    bound = 4 * (2 * math.pi) ** 2 * l * l * (L + 2 * T / L)
    print(f"quantum {l:.4f} energy {E:9.3f} strength {2 * l * math.sqrt(T):.2f} marks {L:3d} edge {edge:.0e} all {tot:.6f} mean square error {err:.2e} bound {bound:.2e}   energy between {J:+.3f} changes {change:.3f}", flush=True)
    assert err <= bound and abs(J) <= change + math.sqrt(8 * l * l * (L + 2 * T / L)) and abs(tot - 1) < 1e-9
    return err, change
if __name__ == "__main__":
    for l, E0, L in ((.05, 100, 10), (.05, 100, 24), (.025, 400, 24), (.0125, 1600, 24), (.00625, 6400, 24)): check(l, .15, E0, L)
