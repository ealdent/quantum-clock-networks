"""A universe with one size a and fields f_x that act on each other: numbers for the energy estimate.
Floating point, standard library only, one process.      python3 fieldflow.py      (under a minute)

Equation:   K^-2 (-Psi_aa + sum_x Psi_xx) = V Psi + 2 K^-1 E Psi,    E = exp(3a) h,
            V = exp(6a) (LAM + MU2 sum f_x^2) + exp(4a) G sum_x sum_{y next to x} (f_x - f_y)^2  - kc exp(4a).
kc = 0 is flat space (V > 0).  kc > 0 is a closed space: V < 0 for small sizes and small fields.
Data at the size a0 = 0, zero for |f| > R0.  Second order scheme in a and f (leapfrog), da = df/2.

Part 1 (one field) and part 2 (two fields that act on each other) measure, between the sizes lo and hi:
  P       the momenta of the data, as in the hypothesis: second slopes against first slopes and the state
  ratio   largest energy / smallest energy,  energy(a) = integral K^-2|Psi_a|^2 + K^-2 sum|Psi_x|^2 + <Psi,(V + 2E/K)Psi> df
  rate    largest |ln(energy(a)/energy(a0))| / |a - a0|       (the proof gives at most 6 (1 + O(1/K)))
  L       integral over lo..hi of (|Psi|^2 + K^-2 |all slopes|^2)  /  integral over the inner half of |Psi|^2
  Q0,Qmax K^-2 |sum_x Psi_xx| against the state and its first slopes, at a0 and the largest among all sizes
  cone    share of |Psi|^2 outside |f| <= R0 + |a - a0|
Part 3 (one field, content with two levels h = +H0, -H0): share of the weight of all starts of the grid that are
not good.  Good: Hamilton's rule within DELTA, the history of relativity (lapse exp(-3a), proper time) stays in the
region for the time T, and the content as a ray is within ETA of Schroedinger's equation at T/2 and at T.
The weight of ALL momenta at a place is known exactly (Parseval); everything that is not good counts as failing.
"size turns" is the weight of the followed starts along whose history the size stands still at some moment.  This
happens only where the rule is broken by more than v / C (least V over the ratio of the lapses), as never_still says.
The output is the same at every run; the time used goes to stderr.
"""
import cmath, math, random, sys, time
from operator import mul, sub

T0 = time.time()
LAM, MU2, G = 1.0, 1.0, 2.0
C = 0.25                                     # (da/df)^2


def bump(x):
    return (1 - x*x)**4 if abs(x) < 1 else 0.0


def sq(v):
    m = list(map(abs, v))
    return sum(map(mul, m, m))


# ---------------------------------------------------------------- one field

def run1(K, h, kc, data, lo, hi, R0, dac, every, store=None):
    da = dac/K; df = 2*da
    nup = int(round(hi/da)); ndn = int(round(-lo/da))
    m = int(math.ceil((R0 + max(nup, ndn)*df)/df)) + 6
    f = [i*df for i in range(-m, m + 1)]
    A = [LAM + MU2*x*x for x in f]; Ain = A[1:-1]
    u0, v0 = data(K, f)
    k2 = da*da*K*K

    def coef(a):
        e3 = math.exp(3*a); w = -kc*math.exp(4*a) + 2*e3*h/K
        return 2 - 2*C - k2*w, k2*e3*e3, e3*e3, w

    rec = []; rows = {}

    def look(a, u, na):
        mod = list(map(abs, u)); wt = list(map(mul, mod, mod)); n0 = sum(wt)
        e3 = math.exp(3*a); w = -kc*math.exp(4*a) + 2*e3*h/K
        nf = sq(map(sub, u[2:], u))/(4*df*df*K*K)
        pot = e3*e3*sum(map(mul, wt, A)) + w*n0
        r = (R0 + abs(a) + 2*df)/df
        out = sum(wt[:max(int(math.ceil(m - r)), 0)]) + sum(wt[int(math.floor(m + r)) + 1:])
        lap = sq(xl - 2*x + xr for x, xl, xr in zip(u[1:-1], u, u[2:]))/(df*K)**4
        rec.append((a, n0*df, na*df, nf*df, pot*df, out*df, lap*df))

    def keep(j, u):
        if store:
            sa, sf, fmax = store
            if j % sa == 0:
                w = int(fmax/df)//sf*sf
                rows[j//sa] = u[m - w:m + w + 1:sf]

    look(0., u0, sq(v0)/(K*K)); keep(0, u0)
    d2 = [(xl - 2*x + xr)/(df*df) for x, xl, xr in zip(u0[1:-1], u0, u0[2:])]
    d1 = [(xr - xl)/(2*df) for xl, xr in zip(u0, u0[2:])]; dv = [(xr - xl)/(2*df) for xl, xr in zip(v0, v0[2:])]
    P = math.sqrt((sq(dv) + sq(d2))/K**4/(sq(v0)/K**2 + sq(d1)/K**2 + sq(u0)))
    for sg, steps in ((1, nup), (-1, ndn)):
        b, g, _, _ = coef(0.)
        u = [0j] + [x + sg*da*v + .5*((b - g*a - 2)*x + C*(xl + xr)) for a, x, v, xl, xr in zip(Ain, u0[1:-1], v0[1:-1], u0, u0[2:])] + [0j]
        up = u0
        for j in range(1, steps + 1):
            a = sg*j*da; b, g, _, _ = coef(a)
            new = [(b - g*a_)*x - xp + C*(xl + xr) for a_, x, xp, xl, xr in zip(Ain, u[1:-1], up[1:-1], u, u[2:])]
            new.insert(0, 0j); new.append(0j)
            if j % every == 0: look(a, u, sq(map(sub, new, up))/(4*da*da*K*K))
            keep(sg*j, u)
            up, u = u, new
        assert u[0] == 0 and u[1] == 0 and u[-1] == 0 and u[-2] == 0       # the rim of the grid was never reached
    rec.sort()
    return summary(rec, lo, hi, P), rows, df


def summary(rec, lo, hi, P):
    en = [r[2] + r[3] + r[4] for r in rec]; e0 = next(e for r, e in zip(rec, en) if r[0] == 0.)
    inner = [r for r in rec if (3*lo + hi)/4 - 1e-12 <= r[0] <= (lo + 3*hi)/4 + 1e-12]
    rate = max(abs(math.log(abs(e/e0)))/abs(r[0]) for r, e in zip(rec, en) if abs(r[0]) > .02 and e != 0)
    q = [math.sqrt(r[6]/(r[1] + r[2] + r[3])) for r in rec]
    return dict(P=P, Q0=next(x for r, x in zip(rec, q) if r[0] == 0.), Qmax=max(q), ratio=max(en)/min(en), rate=rate, L=sum(r[1] + r[2] + r[3] for r in rec)/sum(r[1] for r in inner),
                cone=sum(r[5] for r in rec)/sum(r[1] for r in rec), swell=max(r[1] for r in rec)/min(r[1] for r in rec), posen=min(en) > 0)


PACK1 = ((-.2, .5, 1), (.1, -.3, 1), (.2, .2, -1))          # middle, momentum in f, +1 expands / -1 contracts


def packets1(R0):
    def data(K, f):
        u = []; v = []
        for x in f:
            chi = bump(x/R0); s0 = s1 = 0j
            if chi:
                for c0, k, sg in PACK1:
                    z = math.exp(-(x - c0)**2/(2*.08**2))*cmath.exp(1j*K*k*x)
                    s0 += z; s1 += -1j*K*sg*math.sqrt(k*k + LAM + MU2*c0*c0)*z
            u.append(chi*s0); v.append(chi*s1)
        return u, v
    return data


def random1(R0, seed, kmax=.8, waves=6):
    rnd = random.Random(seed); ks = [rnd.uniform(-kmax, kmax) for _ in range(waves)]
    cs = [complex(rnd.gauss(0, 1), rnd.gauss(0, 1)) for _ in range(2*waves)]

    def data(K, f):
        u = []; v = []
        for x in f:
            chi = bump(x/R0); s0 = s1 = 0j
            if chi:
                for i, k in enumerate(ks):
                    z = cmath.exp(1j*K*k*x); s0 += cs[i]*z; s1 += K*cs[waves + i]*z
            u.append(chi*s0); v.append(chi*s1)
        return u, v
    return data


def rest1(R0):
    return lambda K, f: ([complex(bump(x/R0)) for x in f], [0j]*len(f))


# ---------------------------------------------------------------- two fields that act on each other

def run2(K, h, data, lo, hi, R0, dac, every):
    da = dac/K; df = 2*da
    nup = int(round(hi/da)); ndn = int(round(-lo/da))
    m = int(math.ceil((R0 + max(nup, ndn)*df)/df)) + 6
    n = 2*m + 1; N = n*n
    f = [(i - m)*df for i in range(n)]
    A = [LAM + MU2*(x*x + y*y) for x in f for y in f]
    B = [2*G*(x - y)**2 for x in f for y in f]              # each of the two places is next to the other
    rad = [math.hypot(x, y) for x in f for y in f]
    u0, v0 = data(K, f)
    i0, i1 = n + 1, N - n - 1
    Ain = A[i0:i1]; Bin = B[i0:i1]; pad = [0j]*(n + 1); k2 = da*da*K*K

    def coef(a):
        e3 = math.exp(3*a); w = 2*e3*h/K
        return 2 - 4*C - k2*w, k2*e3*e3, k2*math.exp(4*a)

    rec = []

    def look(a, u, na):
        mod = list(map(abs, u)); wt = list(map(mul, mod, mod)); n0 = sum(wt)
        e3 = math.exp(3*a)
        nf = (sq(map(sub, u[2*n:], u)) + sq(map(sub, u[2:], u)))/(4*df*df*K*K)
        pot = e3*e3*sum(map(mul, wt, A)) + math.exp(4*a)*sum(map(mul, wt, B)) + 2*e3*h/K*n0
        rho = R0 + abs(a) + 2*df
        out = sum(w for w, r in zip(wt, rad) if r > rho)
        lap = sq(xl + xr + xd + xu - 4*x for x, xl, xr, xd, xu in zip(u[i0:i1], u[n:], u[n + 2:], u[1:], u[2*n + 1:]))/(df*K)**4
        rec.append((a, n0*df*df, na*df*df, nf*df*df, pot*df*df, out*df*df, lap*df*df))

    look(0., u0, sq(v0)/(K*K))
    num = den = 0.
    for i in range(i0, i1):
        if rad[i] < R0 + 2*df:
            x = u0[i]
            d11 = (u0[i + n] - 2*x + u0[i - n])/df**2; d22 = (u0[i + 1] - 2*x + u0[i - 1])/df**2
            d12 = (u0[i + n + 1] - u0[i + n - 1] - u0[i - n + 1] + u0[i - n - 1])/(4*df*df)
            g1 = (u0[i + n] - u0[i - n])/(2*df); g2 = (u0[i + 1] - u0[i - 1])/(2*df)
            w1 = (v0[i + n] - v0[i - n])/(2*df); w2 = (v0[i + 1] - v0[i - 1])/(2*df)
            num += (abs(w1)**2 + abs(w2)**2 + abs(d11)**2 + abs(d22)**2 + 2*abs(d12)**2)/K**4
            den += (abs(v0[i])**2 + abs(g1)**2 + abs(g2)**2)/K**2 + abs(x)**2
    P = math.sqrt(num/den)
    for sg, steps in ((1, nup), (-1, ndn)):
        b, g6, g4 = coef(0.)
        u = pad + [x + sg*da*v + .5*((b - g6*a - g4*bb - 2)*x + C*(xl + xr + xd + xu)) for a, bb, x, v, xl, xr, xd, xu in
                   zip(Ain, Bin, u0[i0:i1], v0[i0:i1], u0[n:], u0[n + 2:], u0[1:], u0[2*n + 1:])] + pad
        up = u0
        for j in range(1, steps + 1):
            a = sg*j*da; b, g6, g4 = coef(a)
            new = pad + [(b - g6*a_ - g4*bb)*x - xp + C*(xl + xr + xd + xu) for a_, bb, x, xp, xl, xr, xd, xu in
                         zip(Ain, Bin, u[i0:i1], up[i0:i1], u[n:], u[n + 2:], u[1:], u[2*n + 1:])] + pad
            if j % every == 0: look(a, u, sq(map(sub, new, up))/(4*da*da*K*K))
            up, u = u, new
        assert not any(u[:2*n]) and not any(u[-2*n:]) and not any(u[::n]) and not any(u[1::n]) and not any(u[n - 1::n])
    rec.sort()
    return summary(rec, lo, hi, P)


PACK2 = (((-.15, .1), (.4, -.2), 1), ((.1, .15), (-.3, .3), 1), ((.1, -.15), (.2, .4), -1))


def packets2(R0):
    def data(K, f):
        u = []; v = []
        for x in f:
            for y in f:
                chi = bump(math.hypot(x, y)/R0); s0 = s1 = 0j
                if chi:
                    for (cx, cy), (kx, ky), sg in PACK2:
                        z = math.exp(-((x - cx)**2 + (y - cy)**2)/(2*.1**2))*cmath.exp(1j*K*(kx*x + ky*y))
                        om = math.sqrt(kx*kx + ky*ky + LAM + MU2*(cx*cx + cy*cy) + 2*G*(cx - cy)**2)
                        s0 += z; s1 += -1j*K*sg*om*z
                u.append(chi*s0); v.append(chi*s1)
        return u, v
    return data


def random2(R0, seed, waves=6):
    rnd = random.Random(seed); ks = []
    while len(ks) < waves:
        k = (rnd.uniform(-.7, .7), rnd.uniform(-.7, .7))
        if math.hypot(*k) <= .7: ks.append(k)
    cs = [complex(rnd.gauss(0, 1), rnd.gauss(0, 1)) for _ in range(2*waves)]

    def data(K, f):
        ex = [[cmath.exp(1j*K*k[0]*x) for x in f] for k in ks]; ey = [[cmath.exp(1j*K*k[1]*y) for y in f] for k in ks]
        u = []; v = []
        for ix, x in enumerate(f):
            for iy, y in enumerate(f):
                chi = bump(math.hypot(x, y)/R0); s0 = s1 = 0j
                if chi:
                    for i in range(waves):
                        z = ex[i][ix]*ey[i][iy]; s0 += cs[i]*z; s1 += K*cs[waves + i]*z
                u.append(chi*s0); v.append(chi*s1)
        return u, v
    return data


# ---------------------------------------------------------------- the share of the starts that fail (one field)

H0, RP, TIME, DELTA, ETA, PFMAX = 3.0, .12, .10, .6, .10, 1.6
SLAB, FMAX = .35, .60


def cut(r):
    rim = max(2*r/RP**2 - 1, 0.)
    return max(1 - rim**3, 0.)**3


def history(a, f, pa, pf, T, steps=6):
    """Hamilton's equations for half of N (-pa^2 + pf^2 + V), N = exp(-3a): the parameter is the time of a clock at rest."""
    def rhs(y):
        a, f, pa, pf = y; N = math.exp(-3*a); e6 = math.exp(6*a); V = e6*(LAM + MU2*f*f)
        return (-N*pa, N*pf, -.5*N*(6*V - 3*(-pa*pa + pf*pf + V)), -N*e6*MU2*f)
    y = (a, f, pa, pf); dt = T/steps
    for _ in range(steps):
        k1 = rhs(y); k2 = rhs(tuple(p + dt/2*q for p, q in zip(y, k1))); k3 = rhs(tuple(p + dt/2*q for p, q in zip(y, k2)))
        k4 = rhs(tuple(p + dt*q for p, q in zip(y, k3)))
        y = tuple(p + dt/6*(q + 2*r + 2*s + t) for p, q, r, s, t in zip(y, k1, k2, k3, k4))
    return y


def shares(K, name, data, places):
    dac, sa, sf = .125, 4, 2
    rows = []
    for h in (H0, -H0):
        _, r, df = run1(K, h, 0., data, -SLAB, SLAB, .5, dac, 8, store=(sa, sf, FMAX))
        rows.append(r)
    D = sa*dac/K; assert abs(D - sf*df) < 1e-12               # the stored grid has the same spacing D in a and in f
    ncol = len(rows[0][0]); mid = ncol//2; nw = int(RP/D)
    rK = math.sqrt(K); dp = math.pi/(2*RP*K)

    def window(q, p):
        """index of the first grid point and the list  g(x) exp(-iKpx)  over the grid points within RP of q"""
        j0 = int(math.ceil((q - RP)/D)); j1 = int(math.floor((q + RP)/D))
        return j0, [math.exp(-K*x*x/2)*cut(x*x)*cmath.exp(-1j*K*p*x) for x in (j*D - q for j in range(j0, j1 + 1))]

    def told(a, f, pa, pf):
        ja, wa = window(a, pa); jf, wf = window(f, pf); c0 = jf + mid; c1 = c0 + len(wf)
        return tuple(D*D*sum(w*sum(map(mul, wf, r[ja + i][c0:c1])) for i, w in enumerate(wa)) for r in rows)

    total = good = frozen = fast = onrule = moved = turned = 0.
    still = LAM*math.exp(-6*SLAB)*math.exp(-6*SLAB)                 # never_still asks for C delta < v: v = least V, C = ratio of the lapses
    for (qa, qf) in places(rK):
        ja, ga = window(qa, 0.); jf, gf = window(qf, 0.); c0 = jf + mid; c1 = c0 + len(gf)
        total += (4*RP)**2*D*D*sum(x*x*sum(map(mul, [y*y for y in map(abs, gf)], [abs(z)**2 for z in r[ja + i][c0:c1]])) for r in rows for i, x in enumerate(map(abs, ga)))
        V = math.exp(6*qa)*(LAM + MU2*qf*qf); starts = []
        xs = [j*D - qf for j in range(jf, jf + len(gf))]; xa = [j*D - qa for j in range(ja, ja + len(ga))]
        for nf in range(-int(PFMAX/dp), int(PFMAX/dp) + 1):
            pf = nf*dp; wf = [g*cmath.exp(-1j*K*pf*x) for g, x in zip(gf, xs)]
            col = [[sum(map(mul, wf, r[ja + i][c0:c1])) for i in range(len(ga))] for r in rows]
            n0 = math.sqrt(max(pf*pf + V - DELTA, 0.))/dp; n1 = math.sqrt(pf*pf + V + DELTA)/dp
            for na in [n for n in range(-int(n1), int(n1) + 1) if n0 <= abs(n) <= n1]:
                pa = na*dp; wa = [g*cmath.exp(-1j*K*pa*x) for g, x in zip(ga, xa)]
                x0 = tuple(D*D*sum(map(mul, wa, c)) for c in col)
                starts.append((abs(x0[0])**2 + abs(x0[1])**2, pa, pf, x0))
        starts.sort(reverse=True); w_all = sum(s[0] for s in starts); onrule += w_all; seen = 0.
        for w, pa, pf, x0 in starts:
            if seen > .999*w_all: break                          # the rest counts as failing
            seen += w; ok = fr = fa = True; tu = False; ham0 = -pa*pa + pf*pf + V
            for t in (TIME/2, TIME):
                a, f, p1, p2 = history(qa, qf, pa, pf, t)
                if p1*pa <= 0: tu = True
                if abs(a) + RP > SLAB or abs(f) + RP > FMAX: ok = fr = fa = False; break
                x = told(a, f, p1, p2); nx = abs(x[0])**2 + abs(x[1])**2
                def ray(s):
                    ov = (cmath.exp(-1j*H0*s)*x0[0]).conjugate()*x[0] + (cmath.exp(1j*H0*s)*x0[1]).conjugate()*x[1]
                    return math.sqrt(max(1 - abs(ov)**2/(w*nx), 0.)) if nx > 0 else 1.
                if ray(t) > ETA: ok = False
                if ray(0.) > ETA: fr = False
                if ray(1.6*t) > ETA: fa = False
            if ok: good += w; moved += w*abs(a - qa)
            if tu: turned += w; assert abs(ham0) > still            # the size stands still only if the rule is broken by more than v / C
            if fr: frozen += w
            if fa: fast += w
    return dict(fail=1 - good/total, off=1 - onrule/total, frozen=1 - frozen/total, fast=1 - fast/total, turned=turned/total, moved=moved/good if good else 0.)


def grid_places(count_a, count_f):
    def places(rK):
        ma = int(.1*rK); mf = int(.3*rK)
        sa = sorted(set(round(ma*(2*i/(count_a - 1) - 1)) for i in range(count_a))) if count_a > 1 else [0]
        sfl = sorted(set(round(mf*(2*i/(count_f - 1) - 1)) for i in range(count_f))) if count_f > 1 else [0]
        return [(i/rK, j/rK) for i in sa for j in sfl]
    return places


# ---------------------------------------------------------------- run

def show(title, names, Ks, out, keys):
    print(title)
    print("  state     K    " + "".join(f"{k:>11s}" for k in keys))
    for nm in names:
        for K in Ks:
            if (nm, K) in out: print(f"  {nm:8s}{K:4d}   " + "".join(f"{out[nm, K][k]:11.3g}" for k in keys))


def main():
    R0, lo, hi = .4, -.2, .2
    # part 1: one field, V > 0
    sets = (("packets", packets1(R0)), ("random", random1(R0, 11)), ("at rest", rest1(R0)))
    out = {}; Ks = (25, 50, 100, 200, 400)
    for nm, d in sets:
        for K in Ks:
            out[nm, K] = run1(K, 1.5, 0., d, lo, hi, R0, .125, 4)[0]
    show(f"1. One field, V = exp(6a)(1 + f^2) > 0, h = 1.5, sizes {lo} .. {hi}, data at 0 within |f| <= {R0}", [s[0] for s in sets], Ks, out, ("P", "Q0", "Qmax", "ratio", "rate", "L", "cone"))
    bound = math.exp(6.5*(hi - lo))
    for nm, _ in sets:
        v = [out[nm, K] for K in Ks if (nm, K) in out]
        assert all(x["posen"] and x["ratio"] < bound and x["rate"] < 6.5 and x["cone"] < 1e-6 and x["L"] < 40 for x in v), (nm, v)
        big = [x for x, K in zip(v, Ks) if K >= 50]
        assert max(x["ratio"] for x in big) < 1.15*min(x["ratio"] for x in big), nm          # no growth with K
        assert max(x["L"] for x in big) < 1.25*min(x["L"] for x in big), nm
        assert max(x["P"] for x in v) < 1.5 and max(x["Qmax"] for x in big) < 1.3*big[0]["Qmax"] + .05   # the momenta stay bounded at all sizes
    print(f"   the proof allows ratio <= exp(6 (hi - lo)) = {math.exp(6*(hi - lo)):.1f};  exp(3 (hi - lo)) = {math.exp(3*(hi - lo)):.2f} is what a slowly changing wave gives", flush=True)

    # part 1b: the wrong sign: a closed space, V = exp(6a)(1 + f^2) - 1.3 exp(4a) < 0 for a < 0.13 and small f
    setsw = (("random", random1(R0, 11)), ("at rest", rest1(R0)))
    outw = {}; Kw = (25, 50, 100, 200)
    for nm, d in setsw:
        for K in Kw: outw[nm, K] = run1(K, 1.5, 1.3, d, lo, hi, R0, .125, 4)[0]
    show("1b. The same with the curvature of a closed space, V = exp(6a)(1 + f^2) - 1.3 exp(4a): negative on a part", [s[0] for s in setsw], Kw, outw, ("P", "Q0", "Qmax", "L", "swell"))
    for nm, _ in setsw:
        v = [outw[nm, K]["L"] for K in Kw]
        assert all(b > 3*a for a, b in zip(v, v[1:])) and v[-1] > 1e4*v[0], (nm, v)      # L grows with K, faster than any power
        assert max(outw[nm, K]["P"] for K in Kw) < 1.5                                   # with the same bounded momenta
    print(f"   swell = largest / smallest integral of |Psi|^2 over f, among the sizes", flush=True)

    # part 2: two fields that act on each other
    lo2, hi2 = -.15, .15
    sets2 = (("packets", packets2(R0)), ("random", random2(R0, 5)))
    out2 = {}; K2 = (20, 40, 80)
    for nm, d in sets2:
        for K in K2: out2[nm, K] = run2(K, 1.5, d, lo2, hi2, R0, .25, 2)
    show(f"2. Two fields, V = exp(6a)(1 + f1^2 + f2^2) + 4 exp(4a)(f1 - f2)^2, sizes {lo2} .. {hi2}", [s[0] for s in sets2], K2, out2, ("P", "Q0", "Qmax", "ratio", "rate", "L", "cone"))
    for nm, _ in sets2:
        v = [out2[nm, K] for K in K2]
        assert all(x["posen"] and x["ratio"] < math.exp(6.5*(hi2 - lo2)) and x["rate"] < 6.5 and x["cone"] < 1e-6 and x["L"] < 40 for x in v), (nm, v)
        assert max(x["ratio"] for x in v[1:]) < 1.15*min(x["ratio"] for x in v[1:]) and max(x["L"] for x in v) < 1.3*min(x["L"] for x in v) and max(x["Qmax"] for x in v) < 1.3*v[0]["Qmax"], (nm, v)
    print(f"", flush=True)

    # part 3: the share of the starts that fail
    print(f"3. One field, content with the levels +-{H0}: share of the weight of all starts at the sampled places that are not good")
    print(f"   (time {TIME} of a clock at rest, error {ETA}, rule within {DELTA}, packets cut at {RP})")
    print("  state     K  places   not good  off the rule  if content frozen  if time 1.6x   size moved   size turns")
    out3 = {}
    for nm, d in (("packets", packets1(.5)), ("random", random1(.5, 11, waves=4))):
        for K, pl in ((100, grid_places(3, 5)), (200, grid_places(3, 3)), (400, grid_places(1, 3))):
            if K == 400 and nm != "packets": continue
            o = out3[nm, K] = shares(K, nm, d, pl)
            print(f"  {nm:8s}{K:4d}  {len(pl(math.sqrt(K))):4d}   {o['fail']:9.3f}  {o['off']:12.3f}  {o['frozen']:17.3f}  {o['fast']:12.3f}  {o['moved']:11.3f}  {o['turned']:11.1e}", flush=True)
    for nm in ("packets", "random"):
        assert out3[nm, 200]["fail"] < .6*out3[nm, 100]["fail"], nm                      # fewer fail at larger K
        assert all(o["frozen"] > .9 and o["fast"] > .9 for (n_, K), o in out3.items() if n_ == nm), nm
    assert out3["packets", 400]["fail"] < .6*out3["packets", 200]["fail"]
    print(f"{time.time() - T0:.0f} s", file=sys.stderr)
    print("all checks passed")


main()
