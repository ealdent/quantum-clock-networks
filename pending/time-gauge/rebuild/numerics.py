#!/usr/bin/env python3
"""Floating-point tables for the attempt to rebuild the reading from pairs of regions.

The matter on the two rays is one current on a circle of circumference 2 pi.
At reading s the right ray is the arc (-sigma, sigma) and the left ray the arc
(pi - sigma, pi + sigma), with tan(sigma) = exp(s) = sinh(w / 2L). Each ray is
cut once, which gives six points and six arcs.

What is given to the rebuilding is a state and the list of arcs, and no angle.
For a pair of arcs it has the mutual information I, and it turns that into an
apparent cross ratio by the function F of the lowest state, eta = F^-1(I).
The arrangement of the points is never used on that side. It is used here only
to prepare the state and to say what the answer would be.

A. the machinery against the closed expression, in the lowest state.
B. a relabelled lowest state, computed from its own two-point function with
   no use of the map: every pair gives the cross ratio of the image.
C. three readings of one diamond, from the rays, from the wedges and from
   four pairs of pieces, in nine states and at three widths.
D. all thirty pairs of arcs of the six points: three of them rebuild an
   arrangement and the other twenty-seven are compared with it.
E. two small arcs: the mutual information against the square of the kernel.
F. what Liouville's equation leaves over for the kernel of each state.

The mutual information of a state with quanta in a few modes of the circle is
the closed value of the lowest state plus a difference. The difference comes
from a Gaussian calculation with 12 and with 18 smeared currents in each arc,
extrapolated as in ../field/numerics.py. Nothing here is exact.
"""
import cmath
import importlib.util
import math
from pathlib import Path

_spec = importlib.util.spec_from_file_location(
    "field_numerics", Path(__file__).resolve().parent.parent / "field" / "numerics.py")
field = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(field)

TWO_PI = 2 * math.pi
ORDERS = (12, 18)
CUTS = (0.4, 0.55)                           # fractions at which the two rays are cut


# ------------------------------------------------------------ arcs and charts
def gap_after(a, b):
    """Length of the arc from the end of a to the start of b."""
    return (b[0] - a[1]) % TWO_PI


def chart(arc, proj):
    """Centre and half length of the image of an arc on the line, seen from the point proj."""
    t1, t2 = (proj + ((t - proj) % TWO_PI) for t in arc)
    assert proj < t1 < t2 < proj + TWO_PI, (arc, proj)
    x1, x2 = (math.tan((t - proj - math.pi) / 2) for t in (t1, t2))
    return (x1 + x2) / 2, (x2 - x1) / 2


def angles(c, h, proj, nodes):
    return [proj + math.pi + 2 * math.atan(c + h * math.cos((j + 0.5) * math.pi / nodes))
            for j in range(nodes)]


def cosines(n, nodes):
    return [[math.cos(m * (j + 0.5) * math.pi / nodes) * math.pi / nodes for j in range(nodes)]
            for m in range(1, n + 1)]


def mutual(n, ga, gb, x):
    com = field.commutators(n)
    both = [[0.0] * (2 * n) for _ in range(2 * n)]
    cov = [[0.0] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            both[i][j] = both[n + i][n + j] = com[i][j]
            cov[i][j] = ga[i][j]
            cov[n + i][n + j] = gb[i][j]
            cov[i][n + j] = cov[n + j][i] = x[i][j]
    ent = lambda c, g: field.gauss_entropy(field.values(c, field.cholesky(g)))
    return ent(com, ga) + ent(com, gb) - ent(both, cov)


def add(p, q):
    return [[a + b for a, b in zip(r, s)] for r, s in zip(p, q)]


class Pair:
    """Two arcs of the circle with a gap on each side."""

    def __init__(self, a, b):
        self.a, self.b = a, b
        g1, g2 = gap_after(a, b), gap_after(b, a)
        self.proj = a[1] + g1 / 2 if g1 >= g2 else b[1] + g2 / 2
        (self.ca, self.ha), (self.cb, self.hb) = chart(a, self.proj), chart(b, self.proj)
        p, q, r, t = self.ca - self.ha, self.ca + self.ha, self.cb - self.hb, self.cb + self.hb
        self.eta = (q - p) * (t - r) / ((r - p) * (t - q))
        self.closed = field.info(1 - self.eta)
        self._vac, self._waves = {}, {}

    def vacuum(self, n):
        if n not in self._vac:
            diag = [[(math.pi / (8 * (i + 1)) if i == j else 0.0) for j in range(n)]
                    for i in range(n)]
            x = field.cross(n, self.ca, self.ha, self.cb, self.hb, max(400, 12 * n))
            self._vac[n] = (diag, x, mutual(n, diag, diag, x))
        return self._vac[n]

    def waves(self, n, k, nodes=240):
        """Transforms of exp(i k theta) over the modes of the two arcs."""
        if (n, k) not in self._waves:
            cs, out = cosines(n, nodes), []
            for c, h in ((self.ca, self.ha), (self.cb, self.hb)):
                e = [cmath.exp(1j * k * t) for t in angles(c, h, self.proj, nodes)]
                out.append([sum(w * v for w, v in zip(row, e)) for row in cs])
            self._waves[(n, k)] = out
        return self._waves[(n, k)]

    def quanta(self, n, state):
        """Mutual information with N_k quanta and pairing M_k in mode k. state: k -> (N_k, M_k)."""
        diag, x, _ = self.vacuum(n)
        daa, dbb, dab = ([[0.0] * n for _ in range(n)] for _ in range(3))
        for k, (nk, mk) in state.items():
            ea, eb = self.waves(n, k)
            for block, u, v in ((daa, ea, ea), (dbb, eb, eb), (dab, ea, eb)):
                for i in range(n):
                    ui, row = u[i], block[i]
                    for j in range(n):
                        vj = v[j].conjugate()
                        row[j] += (nk * (ui * vj).real + mk * (ui.conjugate() * vj).real) / (
                            TWO_PI * k)
        return mutual(n, add(diag, daa), add(diag, dbb), add(x, dab))

    def relabelled(self, n, label, nodes=64):
        """Mutual information in the lowest state of another label, from its two-point function."""
        f, f1 = label
        diag, x, _ = self.vacuum(n)
        cs = cosines(n, nodes)
        th = [angles(c, h, self.proj, nodes) for c, h in ((self.ca, self.ha), (self.cb, self.hb))]
        fv = [[f(t) for t in arc] for arc in th]

        def block(i, j):
            d = [[0.0] * nodes for _ in range(nodes)]
            for a in range(nodes):
                for b in range(nodes):
                    if i == j and a == b:
                        d[a][b] = -math.log(f1(th[i][a])) / (4 * math.pi)
                    else:
                        d[a][b] = -(math.log(abs(math.sin((fv[i][a] - fv[j][b]) / 2)))
                                    - math.log(abs(math.sin((th[i][a] - th[j][b]) / 2)))) / (
                                        4 * math.pi)
            half = [[sum(w * v for w, v in zip(row, d[a])) for row in cs] for a in range(nodes)]
            return [[sum(cs[m][a] * half[a][k] for a in range(nodes)) for k in range(n)]
                    for m in range(n)]

        sym = lambda g: [[(g[i][j] + g[j][i]) / 2 for j in range(n)] for i in range(n)]
        return mutual(n, add(diag, sym(block(0, 0))), add(diag, sym(block(1, 1))),
                      add(x, block(0, 1)))

    def info(self, kind, arg=None):
        """Mutual information of the pair in a state."""
        if kind == "closed":
            return self.closed
        if kind == "modes":
            return field.limit(*(self.vacuum(n)[2] for n in ORDERS), *ORDERS)
        fn = self.quanta if kind == "quanta" else self.relabelled
        diff = [fn(n, arg) - self.vacuum(n)[2] for n in ORDERS]
        return self.closed + field.limit(*diff, *ORDERS)


def apparent(target):
    """The cross ratio at which the lowest state has this mutual information."""
    g = lambda u: math.log(field.info(1 / (1 + math.exp(u)))) - math.log(target)
    lo, hi = -20.0, 30.0
    glo, ghi = g(lo), g(hi)
    assert glo < 0 < ghi, target
    for _ in range(200):
        mid = hi - ghi * (hi - lo) / (ghi - glo)
        gm = g(mid)
        if abs(gm) < 1e-13 or hi - lo < 1e-13:
            break
        if (gm < 0) == (glo < 0):
            lo, glo, ghi = mid, gm, ghi / 2
        else:
            hi, ghi, glo = mid, gm, glo / 2
    return 1 / (1 + math.exp(-mid))


# --------------------------------------------------------------- the diamond
def diamond(w):
    """The six points of a diamond of width w with each ray cut once, and its reading."""
    sg = math.atan(math.sinh(w / 2))
    b = math.tan(sg)
    cut_r = 2 * math.atan(CUTS[0] * b) - sg
    cut_l = math.pi + 2 * math.atan(CUTS[1] * b) - sg
    return [-sg, cut_r, sg, math.pi - sg, cut_l, math.pi + sg], math.log(b)


def six_pairs(pts):
    p = pts
    return {"rays": Pair((p[0], p[2]), (p[3], p[5])),
            "wedges": Pair((p[2], p[3]), (p[5], p[0] + TWO_PI)),
            "R1L1": Pair((p[0], p[1]), (p[3], p[4])), "R1L2": Pair((p[0], p[1]), (p[4], p[5])),
            "R2L1": Pair((p[1], p[2]), (p[3], p[4])), "R2L2": Pair((p[1], p[2]), (p[4], p[5]))}


def readings(eta):
    """The reading from the rays, from the wedges and from the four pairs of pieces."""
    left = 1.0
    for key in ("R1L1", "R1L2", "R2L1", "R2L2"):
        left *= 1 - eta[key]
    return (0.5 * math.log(eta["rays"] / (1 - eta["rays"])),
            0.5 * math.log((1 - eta["wedges"]) / eta["wedges"]),
            0.5 * math.log(1 / left - 1))


def thirty(pts):
    """Every pair of arcs with ends among the six points and a gap on each side."""
    out = []
    for i in range(6):
        for j in range(i + 1, 6):
            for k in range(j + 1, 6):
                for m in range(k + 1, 6):
                    out.append(((i, j, k, m), Pair((pts[i], pts[j]), (pts[k], pts[m]))))
                    out.append(((j, k, m, i), Pair((pts[j], pts[k]), (pts[m], pts[i] + TWO_PI))))
    return out


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def cr_points(x, idx):
    a, b, c, d = (x[i] for i in idx)
    return det(a, b) * det(c, d) / (det(a, c) * det(b, d))


def rebuild(eta_of):
    """An arrangement of six points from three apparent cross ratios.

    Points 0, 1 and 2 are put at 0, 1 and infinity. Point j is then fixed by
    the pair of the arcs (0, 1) and (2, j): eta = 1 / (1 - x_j).
    """
    x = [(0.0, 1.0), (1.0, 1.0), (1.0, 0.0)]
    for j in (3, 4, 5):
        x.append((1 - 1 / eta_of[(0, 1, 2, j)], 1.0))
    return x


# ------------------------------------------------------------------- states
def squeezed(k, r):
    return {k: (math.sinh(r) ** 2, -math.sinh(r) * math.cosh(r))}


def thermal(beta, top=12):
    return {k: (1 / math.expm1(beta * k), 0.0) for k in range(1, top + 1)}


def dilation(lam):
    """tan F = lam tan theta."""
    return (lambda t: math.atan2(lam * math.sin(t), math.cos(t)),
            lambda t: lam / (math.cos(t) ** 2 + lam * lam * math.sin(t) ** 2))


def wiggle(p):
    """F = theta + a sin 2 theta + b sin 4 theta, as in ../apart/numerics.py."""
    b = (p - 1) * (p * p + p - 8) / 96
    a = (p - 1) / 2 - 2 * b
    return (lambda t: t + a * math.sin(2 * t) + b * math.sin(4 * t),
            lambda t: 1 + 2 * a * math.cos(2 * t) + 4 * b * math.cos(4 * t))


def image_reading(pts, label):
    f = label[0]
    q = [f(t) for t in pts]
    pair = Pair((q[0], q[2]), (q[3], q[5]))
    return 0.5 * math.log(pair.eta / (1 - pair.eta)), q


# ------------------------------------------------------------------ kernels
def kernel_quanta(state):
    def k(x, y):
        v = 1 / (4 * math.sin((x - y) / 2) ** 2)
        for m, (nm, mm) in state.items():
            v -= 2 * m * (nm * math.cos(m * (x - y)) - mm * math.cos(m * (x + y)))
        return v
    return k


def kernel_label(label):
    f, f1 = label
    return lambda x, y: f1(x) * f1(y) / (4 * math.sin((f(x) - f(y)) / 2) ** 2)


def left_over(k, x, y, h=4e-3):
    """Mixed second derivative of log |k| plus 2 |k|, from two step sizes."""
    lg = lambda u, v: math.log(abs(k(u, v)))
    mixed = lambda d: (lg(x + d, y + d) - lg(x + d, y - d) - lg(x - d, y + d)
                       + lg(x - d, y - d)) / (4 * d * d)
    return (4 * mixed(h / 2) - mixed(h)) / 3 + 2 * abs(k(x, y))


def main():
    w0 = 2.0
    pts, s0 = diamond(w0)
    six = six_pairs(pts)

    print("A. the lowest state at width 2 L: the closed expression against the Gaussian calculation")
    print("   pair      cross ratio   I closed       I from modes   relative difference")
    eta_modes = {}
    for key, pair in six.items():
        got = pair.info("modes")
        eta_modes[key] = apparent(got)
        print(f"   {key:7s}   {pair.eta:.6f}      {pair.closed:.6e}   {got:.6e}   "
              f"{got / pair.closed - 1:+.1e}")
        assert abs(got / pair.closed - 1) < 1.5e-3
        assert abs(apparent(pair.closed) - pair.eta) < 1e-9
    floor = readings(eta_modes)
    print(f"   reading of the diamond {s0:+.4f}; rebuilt from the modes: rays {floor[0]:+.4f}, "
          f"wedges {floor[1]:+.4f}, pieces {floor[2]:+.4f}")
    noise = max(abs(v - s0) for v in floor)
    print(f"   largest error of the machinery in a reading: {noise:.1e}")
    assert noise < 2e-3

    print("\nB. the lowest state of another label, from its own two-point function")
    labels = {"stretched by 0.8": dilation(0.8), "wiggled, 1.2": wiggle(1.2)}
    eta_label = {}
    for name, label in labels.items():
        target, q = image_reading(pts, label)
        img = six_pairs(q)
        eta_label[name] = {}
        worst = 0.0
        for key, pair in six.items():
            got = pair.info("relabelled", label)
            eta_label[name][key] = apparent(got)
            worst = max(worst, abs(got / img[key].closed - 1))
        r = readings(eta_label[name])
        print(f"   {name:17s} largest relative difference from the image, six pairs: {worst:.1e}")
        print(f"   {'':17s} rays {r[0]:+.4f}, wedges {r[1]:+.4f}, pieces {r[2]:+.4f}; "
              f"image {target:+.4f}; diamond {s0:+.4f}")
        assert worst < 1.5e-3
        assert max(abs(v - target) for v in r) < 3e-3
        assert abs(target - s0) > 0.05
    assert abs(image_reading(pts, labels["stretched by 0.8"])[0] - (s0 + math.log(0.8))) < 1e-12

    print("\nC. three readings of one diamond")
    states = [("lowest state", "closed", None),
              ("stretched by 0.8", "relabelled", labels["stretched by 0.8"]),
              ("wiggled, 1.2", "relabelled", labels["wiggled, 1.2"]),
              ("mode 1, 0.01 quanta", "quanta", {1: (0.01, 0.0)}),
              ("mode 1, 0.02 quanta", "quanta", {1: (0.02, 0.0)}),
              ("mode 1, 0.5 quanta", "quanta", {1: (0.5, 0.0)}),
              ("mode 2 squeezed 0.5", "quanta", squeezed(2, 0.5)),
              ("mode 2 squeezed 0.05", "quanta", squeezed(2, 0.05)),
              ("warm, beta = 2", "quanta", thermal(2.0))]
    spread = {}
    for w in (1.0, 2.0, 4.0):
        p, s = (pts, s0) if w == w0 else diamond(w)
        pairs = six if w == w0 else six_pairs(p)
        print(f"   width {w:g} L, reading {s:+.4f}")
        print("     state                   rays      wedges    pieces    spread   sum of the two cross ratios")
        for name, kind, arg in states:
            if "0.02" in name and w != w0:
                continue
            if kind == "relabelled" and w == w0:
                eta = eta_label[name]
            else:
                eta = {key: apparent(pair.info(kind, arg)) for key, pair in pairs.items()}
            r = readings(eta)
            spread[(name, w)] = max(r) - min(r)
            print(f"     {name:21s}   {r[0]:+.4f}   {r[1]:+.4f}   {r[2]:+.4f}   "
                  f"{spread[(name, w)]:.4f}   {eta['rays'] + eta['wedges']:.4f}")
            if kind == "closed":
                assert spread[(name, w)] < 1e-8 and abs(r[0] - s) < 1e-8
            elif kind == "relabelled":
                assert spread[(name, w)] < 4e-3
            else:
                assert spread[(name, w)] > 20 * noise
    ratio = spread[("mode 1, 0.02 quanta", w0)] / spread[("mode 1, 0.01 quanta", w0)]
    print(f"   width {w0:g} L: doubling 0.01 quanta multiplies the spread by {ratio:.3f}")
    assert 1.85 < ratio < 2.1

    print("\nD. all thirty pairs of arcs of the six points at width 2 L")
    print("   three pairs rebuild an arrangement; the other twenty-seven are compared with it")
    print("   state                   largest gap in cross ratio   pairs within 0.002   against")
    every = thirty(pts)
    label = labels["stretched by 0.8"]
    q = image_reading(pts, label)[1]
    truth = [(math.tan((t - 1.0) / 2), 1.0) for t in pts]
    image = [(math.tan((t - 1.0) / 2), 1.0) for t in q]
    for name, kind, arg, known in (("lowest state, modes", "modes", None, truth),
                                   ("stretched by 0.8", "relabelled", label, image),
                                   ("mode 1, 0.01 quanta", "quanta", {1: (0.01, 0.0)}, None),
                                   ("mode 2 squeezed 0.05", "quanta", squeezed(2, 0.05), None)):
        eta_of = {idx: apparent(pair.info(kind, arg)) for idx, pair in every}
        x = rebuild(eta_of)
        gaps = [abs(eta_of[idx] - cr_points(x, idx)) for idx, _ in every
                if idx not in ((0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 2, 5))]
        assert len(gaps) == 27
        within = sum(g < 2e-3 for g in gaps)
        note = ""
        if known is not None:
            off = max(abs(cr_points(x, idx) - cr_points(known, idx)) for idx, _ in every)
            note = f"largest gap from the {'points' if known is truth else 'image'}: {off:.1e}"
            assert max(gaps) < 2e-3 and off < 2e-3
        else:
            assert max(gaps) > 0.01 and within < 14
        print(f"   {name:21s}   {max(gaps):.1e}                      {within:2d} of 27"
              f"            {note}".rstrip())
    for idx, pair in every:
        assert abs(pair.eta - cr_points(truth, idx)) < 1e-9

    print("\nE. two small arcs of half length 0.02: mutual information against the kernel")
    print("   0.1 quanta in mode 1; the ratio is to the lowest state")
    print("   separation   I lowest / (eta^2 / 60)   I ratio    kernel ratio squared")
    state = {1: (0.1, 0.0)}
    kq, k0 = kernel_quanta(state), kernel_quanta({})
    for sep in (math.pi / 2, 2 * math.pi / 3, math.pi):
        pair = Pair((-0.02, 0.02), (sep - 0.02, sep + 0.02))
        vac, dis = pair.vacuum(8)[2], pair.quanta(8, state)
        want = (kq(0.0, sep) / k0(0.0, sep)) ** 2
        print(f"   {sep:.4f}       {pair.closed / (pair.eta ** 2 / 60):.4f}                    "
              f"{dis / vac:.4f}     {want:.4f}")
        assert abs(pair.closed / (pair.eta ** 2 / 60) - 1) < 2e-3
        assert abs(dis / vac / want - 1) < 5e-3

    print("\nF. what Liouville's equation leaves over, at the points (0, t)")
    print("   state                   t = pi/3      t = 2 pi/3    t = pi")
    seps = (math.pi / 3, 2 * math.pi / 3, math.pi)
    rows = [("lowest state", kernel_quanta({}), 0),
            ("stretched by 0.8", kernel_label(labels["stretched by 0.8"]), 0),
            ("wiggled, 1.2", kernel_label(labels["wiggled, 1.2"]), 0),
            ("mode 1, 0.01 quanta", kernel_quanta({1: (0.01, 0.0)}), 1),
            ("mode 1, 0.5 quanta", kernel_quanta({1: (0.5, 0.0)}), 1),
            ("mode 2 squeezed 0.5", kernel_quanta(squeezed(2, 0.5)), 1),
            ("warm, beta = 2", kernel_quanta(thermal(2.0)), 1)]
    for name, k, fails in rows:
        vals = [left_over(k, 0.3, 0.3 + t) if "wiggled" in name or "stretched" in name
                else left_over(k, 0.0, t) for t in seps]
        print(f"   {name:21s}   " + "   ".join(f"{v:+.3e}" for v in vals))
        if fails:
            assert max(abs(v) for v in vals) > 1e-2
        else:
            assert max(abs(v) for v in vals) < 1e-7
    for nq in (0.01, 0.5):
        got = left_over(kernel_quanta({1: (nq, 0.0)}), 0.0, math.pi)
        want = 16 * nq * (1 + 2 * nq) / (1 + 8 * nq)
        print(f"   {nq} quanta at the opposite point: {got:.6f}, closed {want:.6f}")
        assert abs(got - want) < 1e-5
    tiny = 1e-4
    for t in seps:
        got = left_over(kernel_quanta({1: (tiny, 0.0)}), 0.0, t) / tiny
        want = 8 * (math.cos(2 * t) - math.cos(t))
        assert abs(got - want) < 1e-2, (t, got, want)
    print("   to first order in the quanta N of mode 1 it is 8 N (cos 2t - cos t)")
    print("PASS")


if __name__ == "__main__":
    main()
