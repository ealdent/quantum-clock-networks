"""Does the content follow Schroedinger's equation along every history of the heavy variables?  Standard library only.

The equation without time, for heavy variables q (sizes, fields) and a content with two levels:
    K^-2 sum_i eta_i d_i^2 Psi = V Psi + (2/K) h Psi.
A history is a solution of q' = eta p, p' = -V'/2 (Einstein's equations of the model).  Along it runs a packet g_s,
about 1/sqrt K wide.  F(s) = int conj(g_s) Psi is what the state says about the content at the moment s.
The neighbours of F are the same integral with up to three factors sqrt K (q - q0(s)) in it;
B is the largest neighbour (1 to 3 factors) on the whole history, B0 also counts F itself.
w is the weight of everything that is near the place, whatever its motion.

First statement  (n = 1):  |F(t) - phi(t)| <= C/sqrt K B + C/K w,   phi solves i phi' = h(q0(s)) phi, phi(0) = F(0).
Second statement:          |C0| |F| <= C/sqrt K B0 + C/K w,         C0 = sum eta p^2 + V, zero if Einstein's constraint holds.

The script solves the equation without time and looks at both sides.  Two solvers:
  two heavy variables, V and h depend on both (waves in the field f, steps in the log of the size a);
  two, three or four heavy variables, V and h depend on a only:  Psi = sum_b e^{iK b.x} psi_b(a), many b.
Run:  python3 packets.py       (about 50 s; stops at the first check that fails)
"""
import cmath, math, random, time
from fractions import Fraction
from operator import mul

T0 = time.time()
cexp, exp, pi, sqrt = cmath.exp, math.exp, math.pi, math.sqrt
L = 2.4                      # period of the field f
KAP = 2*pi/L
A0, A1 = -0.9, 0.7           # the domain in a
R = 0.4                      # the packet is cut off at this distance
# V = .9 e^{2a} - .2 e^{4a} + e^{6a}(.05 + .4 u^2 + .3 u^3),  u = sin(KAP f)/KAP
VL, VC, V0, V2, V3 = .9, .2, .05, .4, .3
# h = 1.5 e^{3a} sz + e^{2a}(.8 + 1.5 u) sx + .8 e^{3a} u sy
HZ, HX0, HX1, HY = 1.5, .8, 1.5, .8

nrm = lambda u: sqrt(sum(abs(z)**2 for z in u))
dist = lambda u, v: nrm([a-b for a, b in zip(u, v)])
rms = lambda v: sqrt(sum(x*x for x in v)/len(v))


def slope(Ks, v):
    """The power of K that fits best."""
    X, Y = [math.log(k) for k in Ks], [math.log(q) for q in v]
    mx, my = sum(X)/len(X), sum(Y)/len(Y)
    return sum((a-mx)*(b-my) for a, b in zip(X, Y))/sum((a-mx)**2 for a in X)


def cut(t):
    """The cut at t = distance^2/R^2: exactly one up to t = 1/2, zero from t = 1."""
    return 1.0 if t <= .5 else (1-(2*t-1)**3)**3 if t < 1 else 0.0


def pot(a, f):
    u, up = math.sin(KAP*f)/KAP, math.cos(KAP*f)
    upp = -KAP*KAP*u
    e2, e4, e6 = exp(2*a), exp(4*a), exp(6*a)
    P, P1, P2 = V0+V2*u*u+V3*u**3, 2*V2*u+3*V3*u*u, 2*V2+6*V3*u
    Pf, Pff = P1*up, P2*up*up+P1*upp
    return (VL*e2-VC*e4+e6*P, 2*VL*e2-4*VC*e4+6*e6*P, e6*Pf,
            4*VL*e2-16*VC*e4+36*e6*P, 6*e6*Pf, e6*Pff)


def ham(a, f):
    u = math.sin(KAP*f)/KAP
    z, x, y = HZ*exp(3*a), exp(2*a)*(HX0+HX1*u), HY*exp(3*a)*u
    return z, complex(x, -y)               # [[z, b], [conj b, -z]]


# ------------------------------------------------------------------ the equation without time
AL = (1, -2, 2, -1, 0, -1, 2, -2, 1)
BE = (0, 17671, -23622, 61449, -50516, 61449, -23622, 17671, 0)
for m in range(10):                         # exact order conditions: order 8
    assert sum(Fraction(al)*j**m for j, al in enumerate(AL)) == \
        (m*(m-1)*sum(Fraction(b, 12096)*j**(m-2) for j, b in enumerate(BE)) if m > 1 else 0)


class Solver:
    def __init__(self, K, refine=1, wide=1.0, window=None):
        """window = (pc, W): only the modes with |k/K - pc| < W (for narrow states at large K)."""
        self.K = K
        pc, W = window or (0.0, 1.35)
        self.m0 = round(K*pc/KAP)
        self.M = int(W*wide*K*L/(2*pi))+14
        self.k2 = [(KAP*(self.m0+m))**2 for m in range(-self.M, self.M+1)]
        self.n = 2*self.M+1
        N = 64
        while N < 2.3*self.M: N *= 2
        self.N = N
        rows = int((A1-A0)*K*2.6*2.6/(2*pi))+1     # stored rows
        self.stride = refine*max(1, math.ceil((A1-A0)/rows*K*2.6/0.55))
        self.rows, self.dr = rows, (A1-A0)/rows
        self.H = self.dr/self.stride

    def rhs(self, a, y):
        K = self.K
        e2, e3, e4, e6 = exp(2*a), exp(3*a), exp(4*a), exp(6*a)
        KK = K*K
        v0 = KK*(VL*e2-VC*e4+e6*(V0+V2/(2*KAP**2)))
        # u = (E - E^-1)/(2i KAP); u^2 = (2 - E^2 - E^-2)/(4KAP^2); u^3 = (3 sin - sin3)/(4 KAP^3)
        v1 = -KK*e6*V3*3/(4*KAP**3)/2j
        v2 = KK*e6*V2/(4*KAP**2)
        v3 = KK*e6*V3/(4*KAP**3)/2j
        z = 2*K*HZ*e3
        x0 = -2*K*e2*HX0
        xu, yu = e2*HX1, HY*e3
        b1 = -2*K*complex(xu, -yu)/(2j*KAP)
        b2 = -2*K*complex(xu, yu)/(2j*KAP)
        A, B = y
        zz = [0j]*3
        out = []
        for P, Q, s, c in ((A, B, z, b1), (B, A, -z, b2)):
            p = zz+P+zz
            q = [0j]+Q+[0j]
            d = v0+s
            out.append([x0*q0+c*(qm-qp)-(k+d)*p0+v1*(pm-pp)+v2*(p2m+p2p)+v3*(p3m-p3p)
                        for k, p0, pm, pp, p2m, p2p, p3m, p3p, q0, qm, qp in
                        zip(self.k2, P, p[2:], p[4:], p[1:], p[5:], p, p[6:], Q, q, q[2:])])
        return out

    def solve(self, y, v):
        H, st = self.H, self.stride
        keep = [y]
        ys, sub = [y], 24
        h = H/sub
        for i in range(7*sub):                         # Nystrom start
            a = A0+i*h
            k1 = self.rhs(a, y)
            k2 = self.rhs(a+h/2, [[p+h/2*q+h*h/8*r for p, q, r in zip(*t)] for t in zip(y, v, k1)])
            k3 = self.rhs(a+h, [[p+h*q+h*h/2*r for p, q, r in zip(*t)] for t in zip(y, v, k2)])
            y = [[p+h*q+h*h/6*(r+2*s) for p, q, r, s in zip(*t)] for t in zip(y, v, k1, k2)]
            v = [[q+h/6*(r+4*s+w) for q, r, s, w in zip(*t)] for t in zip(v, k1, k2, k3)]
            if (i+1) % sub == 0: ys.append(y)
        fs = [None]+[self.rhs(A0+j*H, ys[j]) for j in range(1, 7)]
        c1, c2, c3, c4 = (H*H*b/12096 for b in BE[1:5])
        for j in range(1, 8):
            if j % st == 0: keep.append(ys[j])
        for n in range(8, st*self.rows+1):
            fs.append(self.rhs(A0+(n-1)*H, ys[7]))
            new = [[2*(y7-y6+y1-y2)+y5+y3-y0+c1*(f7+f1)+c2*(f6+f2)+c3*(f5+f3)+c4*f4
                    for y0, y1, y2, y3, y5, y6, y7, f1, f2, f3, f4, f5, f6, f7 in zip(
                        ys[0][c], ys[1][c], ys[2][c], ys[3][c], ys[5][c], ys[6][c], ys[7][c],
                        fs[1][c], fs[2][c], fs[3][c], fs[4][c], fs[5][c], fs[6][c], fs[7][c])]
                   for c in (0, 1)]
            ys = ys[1:]+[new]
            fs = fs[1:]
            if n % st == 0: keep.append(new)
        self.tail = max(abs(z) for r in keep for c in r for z in c[:3]+c[-3:]) / \
            max(abs(z) for r in keep for c in r for z in c)
        return Field(self, keep)


TW = {}


def fft(x):                                  # sum_m x_m exp(+2 pi i m j/N)
    n = len(x)
    if n == 2: return [x[0]+x[1], x[0]-x[1]]
    if n == 4:
        a, b, c, d = x
        s, t, u, w = a+c, a-c, b+d, 1j*(b-d)
        return [s+u, t+w, s-u, t-w]
    e, o = fft(x[::2]), fft(x[1::2])
    w = TW.get(n)
    if w is None: w = TW[n] = [cexp(2j*pi*k/n) for k in range(n//2)]
    o = list(map(mul, w, o))
    return [a+b for a, b in zip(e, o)]+[a-b for a, b in zip(e, o)]


class Field:
    """exp(-i k0 f) Psi on the grid (rows in a, N points in f from -L/2)."""
    def __init__(self, sv, keep):
        self.K, self.N, self.da, self.df, self.k0 = sv.K, sv.N, sv.dr, L/sv.N, KAP*sv.m0
        M, N = sv.M, sv.N
        sg = [(-1)**(m % 2) for m in range(-M, M+1)]
        self.g = []
        for row in keep:
            cs = []
            for c in row:
                c = list(map(mul, sg, c))
                cs.append(fft(c[M:]+[0j]*(N-2*M-1)+c[:M]))
            self.g.append((cs[0], cs[1], [sqrt(a.real**2+a.imag**2+b.real**2+b.imag**2) for a, b in zip(*cs)]))


# ------------------------------------------------------------------ the history and its packet
def deriv(y):
    a, f, p1, p2, S, m11, m12, m22, c = y
    v, va, vf, vaa, vaf, vff = pot(a, f)
    return (-p1, p2, -va/2, -vf/2, .5*(-p1*p1+p2*p2)-.5*v,
            m11*m11-m12*m12-vaa/2, m11*m12-m12*m22-vaf/2, m12*m12-m22*m22-vff/2, -.5*(-m11+m22)*c)


def rk(F, y, h):
    k1 = F(y); k2 = F([a+h/2*b for a, b in zip(y, k1)])
    k3 = F([a+h/2*b for a, b in zip(y, k2)]); k4 = F([a+h*b for a, b in zip(y, k3)])
    return [a+h/6*(b+2*c+2*d+e) for a, b, c, d, e in zip(y, k1, k2, k3, k4)]


def start(a, f, pf, sign=1, dp=0.0):
    """sign=+1: the universe grows (a' = -p_a > 0).  dp: momentum that breaks the constraint."""
    return [a, f, -sign*(sqrt(pot(a, f)[0]+pf*pf)+dp), pf, 0.0, 1j, .2+0j, 1.1j, 1+0j]


def path(F, y, T, nout, sub=40):
    """(nout+1 moments, all small steps, size of a step)"""
    fine = [y]
    for _ in range(nout*sub): fine.append(rk(F, fine[-1], T/(nout*sub)))
    return fine[::sub], fine, T/(nout*sub)


def evolve(u, fine, ds, nout, hh):
    """i u' = hh(y) u with hh = (z, b) for [[z, b], [conj b, -z]]; two fine steps are one step."""
    def g(y, u):
        z, b = hh(y)
        return -1j*(z*u[0]+b*u[1]), -1j*(b.conjugate()*u[0]-z*u[1])
    out, n = [u], (len(fine)-1)//2
    for i in range(n):
        y0, y1, y2 = fine[2*i:2*i+3]
        h = 2*ds
        k1 = g(y0, u); k2 = g(y1, [a+h/2*b for a, b in zip(u, k1)])
        k3 = g(y1, [a+h/2*b for a, b in zip(u, k2)]); k4 = g(y2, [a+h*b for a, b in zip(u, k3)])
        u = [a+h/6*(b+2*c+2*d+e) for a, b, c, d, e in zip(u, k1, k2, k3, k4)]
        if (i+1) % (n//nout) == 0: out.append(u)
    return out


def compare(obs, hist, hh):
    """Numbers for one state along one history.  obs = (F, B, w) at the moments.  Controls: the content does not
    change; the time is conformal (dt/a instead of dt, same rate at the start); the energy of the content has the
    wrong sign in its mixing part."""
    out, fine, ds = hist
    F, n = [o[0] for o in obs], len(obs)-1
    err = lambda g: max(dist(a, b) for a, b in zip(F, evolve(F[0], fine, ds, n, g)))
    a0 = out[0][0]
    def conf(y): z, b = hh(y); r = exp(a0-y[0]); return r*z, r*b
    def flip(y): z, b = hh(y); return z, -b
    mF, B = max(nrm(f) for f in F), max(o[1] for o in obs)
    return dict(err=err(hh), F=mF, B=B, B0=max(B, mF), w=max(o[2] for o in obs), F0=F[0],
                still=max(dist(a, F[0]) for a in F), conf=err(conf), flip=err(flip))


# ------------------------------------------------------------------ two heavy variables, V and h depend on both
def see2(fd, y, wide=True):
    """F, the largest neighbour with 1 to 3 factors, and the weight w."""
    K = fd.K
    a, f, p1, p2, S, m11, m12, m22, c = y
    assert A0+R-1e-6 <= a <= A1-R+1e-6 and abs(f)+R < L/2, (a, f)
    im11, im12, im22 = m11.imag, m12.imag, m22.imag
    det = im11*im22-im12*im12
    assert im11 > 0 and det > 0              # the packet stays a packet
    XA, XF = min(R, sqrt(128/K*im22/det)), min(R, sqrt(128/K*im11/det))     # beyond: weight below e^-32
    i0, i1 = math.ceil((a-XA-A0)/fd.da), math.floor((a+XA-A0)/fd.da)
    j0, j1 = math.ceil((f-XF+L/2)/fd.df), math.floor((f+XF+L/2)/fd.df)+1
    xs = [-L/2+j*fd.df-f for j in range(j0, j1)]
    E = [cexp(-1j*K*((p2-fd.k0/K)*x+.5*m22.conjugate()*x*x)) for x in xs]
    W = [-K*im22*x*x/4 for x in xs]
    r2 = [x*x/(R*R) for x in xs]
    tot = [[0j]*4 for _ in range(8)]         # [4*level + power of x1][power of x2]
    w = 0.0
    for i in range(i0, i1+1):
        x1 = A0+i*fd.da-a
        q = x1*x1/(R*R)
        if q >= 1: continue
        A, B, nn = fd.g[i]
        e1 = cexp(-1j*K*(p1*x1+.5*m11.conjugate()*x1*x1))
        cr = -1j*K*m12.conjugate()*x1
        G = [e*cexp(cr*x)*cut(q+r) for e, x, r in zip(E, xs, r2)]
        c0, c1 = -K*im11*x1*x1/4, -K*im12*x1/2
        if wide and i % 2 == 0:              # every second row is enough for the weight
            w += 2*sum([exp(c0+c1*x+v)*n for x, v, n, r in zip(xs, W, nn[j0:j1], r2) if r+q < 1])
        for ic, Z in ((0, A), (4, B)):
            d = list(map(mul, G, Z[j0:j1]))
            ms = [sum(d)]
            for _ in range(3):
                d = list(map(mul, d, xs)); ms.append(sum(d))
            for k in range(4):
                pw = e1*x1**k
                for l in range(4-k): tot[ic+k][l] += pw*ms[l]
    pre = (c*cexp(1j*(K*S-fd.k0*f))).conjugate()*fd.da*fd.df
    B = max(abs(pre)*K**((k+l)/2)*sqrt(abs(tot[k][l])**2+abs(tot[4+k][l])**2)
            for k in range(4) for l in range(4-k) if k+l)
    return [pre*tot[0][0], pre*tot[4][0]], B, w*abs(c)*fd.da*fd.df


ham2 = lambda y: ham(y[0], y[1])
follow2 = lambda fd, hist: compare([see2(fd, y) for y in hist[0]], hist, ham2)


def random2(sv, rng, P=0.8):
    """All waves |k/K| < P, random phases and sizes, growing and shrinking parts of equal strength."""
    K, M = sv.K, sv.M
    G = lambda: complex(rng.gauss(0, 1), rng.gauss(0, 1))
    y, v = [[], []], [[], []]
    va = pot(A0, 0)[0]
    for m in range(-M, M+1):
        k = KAP*(sv.m0+m)/K
        for c in (0, 1):
            a, b = (G(), G()) if abs(k) < P else (0j, 0j)
            y[c].append(a+b); v[c].append(1j*K*sqrt(va+k*k)*(a-b))
    return y, v


def beam2(sv, y0, shift, u=(0.8, 0.6j)):
    """A narrow beam along the history, displaced sideways by shift/sqrt K at a = A0."""
    K, M, N = sv.K, sv.M, sv.N
    y = y0
    while y[0] > A0: last, y = y, rk(deriv, y, -1e-3)
    t = (last[0]-A0)/(last[0]-y[0])
    f0, pf = (last[1]+t*(y[1]-last[1])+shift/sqrt(K)), last[3]+t*(y[3]-last[3])
    xs = [-L/2+j*L/N-f0 for j in range(N)]
    z = fft([cexp(1j*(K*(pf*x+.5j*x*x)-KAP*sv.m0*(x+f0))).conjugate() for x in xs])
    gm = [(-1)**(m % 2)*z[m % N].conjugate()/N for m in range(-M, M+1)]
    vc = [-1j*sqrt(K*K*pot(A0, f0)[0]+k2)*q for k2, q in zip(sv.k2, gm)]
    return [[c*q for q in gm] for c in u], [[c*q for q in vc] for c in u]


def histories2():
    """Two that grow and one that shrinks."""
    return [path(deriv, start(-.49, -.35, .45), .80, 4), path(deriv, start(-.48, .30, -.15), .88, 4),
            path(deriv, start(.29, .10, -.40, -1), .58, 4)]


def many2(n=6):
    rng, ens = random.Random(11), []
    while len(ens) < n:
        sg = rng.choice((1, -1))
        try: H = path(deriv, start(-.49 if sg > 0 else .29, rng.uniform(-.5, .5), rng.uniform(-.5, .5), sg), rng.uniform(.5, .8), 4)
        except OverflowError: continue
        if all(A0+R <= y[0] <= A1-R and abs(y[1])+R < L/2 for y in H[0]): ens.append(H)
    return ens


# ------------------------------------------------------------------ 1 + d heavy variables, V and h depend on a only
# Psi = sum_b e^{iK b.x} psi_b(a),   psi_b'' = -K^2 (|b|^2 + V) psi_b - 2 K h psi_b.   The b lie on spheres, so that a few
# hundred ordinary equations serve for thousands of waves.  The packet stays round in the d fields, which turns the
# integral over the fields into one over the distance r, with the Bessel functions below.
def bessel(d, z):
    """f_m = 0F1(; d/2+m; -z^2/4) for m = 0..3 (d = 1: f_0 = cos z; d = 2: f_0 = J_0; d = 3: f_0 = sin z / z)."""
    nu, y = d/2, -z*z/4
    if z < 4:
        out = []
        for m in range(4):
            t = s = 1.0
            for k in range(1, 30):
                t *= y/(k*(nu+m+k-1)); s += t
            out.append(s)
        return out
    if d == 1: f = [math.cos(z), math.sin(z)/z]
    elif d == 3: f = [math.sin(z)/z, 3*(math.sin(z)-z*math.cos(z))/z**3]
    else:
        n = int(z/4)+12
        sn = [math.sin(pi*(i+.5)/(2*n)) for i in range(n)]
        f = [sum([math.cos(z*s) for s in sn])/n, 2*sum([s*math.sin(z*s) for s in sn])/n/z]
    while len(f) < 4:
        g = nu+len(f)-1
        f.append(g*(g-1)*(f[-2]-f[-1])/y)
    return f


def gauss(n):
    """Nodes and weights of Gauss and Legendre on (0, 1)."""
    out = []
    for i in range(n):
        x = math.cos(pi*(i+.75)/(n+.5))
        for _ in range(50):
            p, q = 1.0, 0.0
            for k in range(n): p, q = ((2*k+1)*x*p-k*q)/(k+1), p
            dp = n*(x*p-q)/(x*x-1)
            x, old = x-p/dp, x
            if abs(x-old) < 1e-15: break
        out.append(((1+x)/2, 1/((1-x*x)*dp*dp)))
    return out


NODES = gauss(40)
BMAX = .8


class Many:
    """A random state: about `waves` waves b spread evenly over the ball |b| < .8 in d dimensions."""
    def __init__(self, K, d, rng, waves, shells=64, refine=1):
        self.K, self.d = K, d
        rad = [BMAX*(i+.5)/shells for i in range(shells)]
        tot = sum(r**(d-1) for r in rad)
        self.b, self.shell = [], []
        for i, r in enumerate(rad):
            for j in range(2 if d == 1 else max(1, round(waves*r**(d-1)/tot))):
                g = [rng.gauss(0, 1) for _ in range(d)] if d > 1 else [(-1.0)**j]
                self.b.append([r*x/nrm(g) for x in g]); self.shell.append(i)
        G = lambda: complex(rng.gauss(0, 1), rng.gauss(0, 1))
        va, self.co = pot(A0, 0)[0], []           # start values and slopes: growing and shrinking waves equally strong
        for i in self.shell:
            a, b = (G(), G()), (G(), G())
            q = 1j*sqrt(va+rad[i]**2)
            self.co.append((a[0]+b[0], a[1]+b[1], q*(a[0]-b[0]), q*(a[1]-b[1])))
        self.solve([r*r for r in rad for _ in range(4)], refine)

    def solve(self, b2, refine):
        """Four real solutions for each shell: value or slope one in one of the two levels at a = A0 (slope / K)."""
        K, n = self.K, len(b2)
        kmax = sqrt(max(pot(A0+(A1-A0)*i/50, 0)[0] for i in range(51))+BMAX**2)
        rows = int((A1-A0)*(1.35*K*kmax+10*sqrt(K))/(2*pi))+1
        self.da = (A1-A0)/rows
        st = refine*max(1, math.ceil(self.da*K*kmax/.55))
        H = self.da/st
        def rhs(a, y):
            v, e = K*K*pot(a, 0)[0], exp(2*a)
            z, x = 2*K*HZ*e*exp(a), -2*K*HX0*e
            P, Q = y
            return ([x*q-(k+v+z)*p for k, p, q in zip(k2, P, Q)], [x*p-(k+v-z)*q for k, p, q in zip(k2, P, Q)])
        k2 = [K*K*b for b in b2]
        y = [[float(i % 4 == c) for i in range(n)] for c in (0, 1)]
        v = [[K*float(i % 4 == c+2) for i in range(n)] for c in (0, 1)]
        ys, sub = [y], 24
        h = H/sub
        for i in range(7*sub):
            a = A0+i*h
            k1 = rhs(a, y)
            s2 = rhs(a+h/2, [[p+h/2*q+h*h/8*r for p, q, r in zip(*t)] for t in zip(y, v, k1)])
            k3 = rhs(a+h, [[p+h*q+h*h/2*r for p, q, r in zip(*t)] for t in zip(y, v, s2)])
            y = [[p+h*q+h*h/6*(r+2*s) for p, q, r, s in zip(*t)] for t in zip(y, v, k1, s2)]
            v = [[q+h/6*(r+4*s+w) for q, r, s, w in zip(*t)] for t in zip(v, k1, s2, k3)]
            if (i+1) % sub == 0: ys.append(y)
        keep = [ys[j] for j in range(0, 8, st)]
        fs = [None]+[rhs(A0+j*H, ys[j]) for j in range(1, 7)]
        c1, c2, c3, c4 = (H*H*b/12096 for b in BE[1:5])
        for m in range(8, st*rows+1):
            fs.append(rhs(A0+(m-1)*H, ys[7]))
            ys.append([[2*(y7-y6+y1-y2)+y5+y3-y0+c1*(f7+f1)+c2*(f6+f2)+c3*(f5+f3)+c4*f4
                        for y0, y1, y2, y3, y5, y6, y7, f1, f2, f3, f4, f5, f6, f7 in zip(
                            *(ys[j][c] for j in (0, 1, 2, 3, 5, 6, 7)), *(fs[j][c] for j in range(1, 8)))] for c in (0, 1)])
            ys, fs = ys[1:], fs[1:]
            if m % st == 0: keep.append(ys[7])
        # row -> level -> shell -> four numbers
        self.g = [[[c[i:i+4] for i in range(0, n, 4)] for c in r] for r in keep]

    def along(self, pf, width, E=11):
        """The waves whose sideways motion fits the packet up to e^-E, and what the tensors need."""
        K, d = self.K, self.d
        km = min(max(sqrt(2*width*E/K), 70/K), BMAX+abs(pf)+.01)     # at small K the cut lets in more
        sel = []
        for b, i, c in zip(self.b, self.shell, self.co):
            k = [x-(pf if j == 0 else 0) for j, x in enumerate(b)]
            q = sqrt(sum(x*x for x in k))
            if q <= km: sel.append((q, k, b, i, c))
        nt = 48                                    # table in |b - p|, read by six-point interpolation
        h = km/(nt-7)
        look = []
        for q, *_ in sel:
            i = int(q/h)
            t = q/h-i
            w = []
            for a in range(6):
                p = 1.0
                for e in range(6):
                    if e != a: p *= (t+2-e)/(a-e)
                w.append(p)
            look.append([(abs(i-2+a), w[a]) for a in range(6)])
        words = {1: [(i,) for i in range(d)], 2: [(i, j) for i in range(d) for j in range(i+1)],
                 3: [(i, j, k) for i in range(d) for j in range(i+1) for k in range(j+1)]}
        kt = {w: [math.prod(s[1][i] for i in w) for s in sel] for l in words for w in words[l]}
        return dict(sel=sel, h=h, nt=nt, look=look, words=words, kt=kt)

    def see(self, y, pf, al, wide=None):
        """F, the largest neighbour (1 to 3 factors), and the weight w (by sampling `wide` places)."""
        K, d, da = self.K, self.d, self.da
        a, x0, pa, S, m1, mf, c = y
        assert A0+R-1e-6 <= a <= A1-R+1e-6 and m1.imag > 0 and mf.imag > 0
        XA, XR = min(R, sqrt(38/(K*m1.imag))), min(R, sqrt(38/(K*mf.imag)))
        i0, i1 = math.ceil((a-XA-A0)/da), math.floor((a+XA-A0)/da)
        area = {1: 2, 2: 2*pi, 3: 4*pi}[d]
        rs = [XR*u for u, _ in NODES]
        ker = [XR*wt*area*r**(d-1)*cexp(-.5j*K*mf.conjugate()*r*r) for r, (_, wt) in zip(rs, NODES)]
        bes = [[bessel(d, K*j*al['h']*r) for r in rs] for j in range(al['nt'])]
        nu, kk = d/2, -K*K/2
        pre = [1, kk/nu, kk**2/(nu*(nu+1)), kk**3/(nu*(nu+1)*(nu+2))]
        mats = [[[pre[m]*t[m]*r**(2*m) for t, r in zip(row, rs)] for row in bes] for m in range(4)]
        sel, words, kt, look = al['sel'], al['words'], al['kt'], al['look']
        ph = [cexp(1j*K*b[0]*x0) for _, _, b, _, _ in sel]
        co = [[p*z for z in s[4]] for p, s in zip(ph, sel)]
        sh = [s[3] for s in sel]
        cache, tot = None, {}
        def add(key, v): tot[key] = tot.get(key, 0)+v
        for i in range(i0, i1+1):
            x1 = A0+i*da-a
            q = (x1/R)**2
            if q+(XR/R)**2 > .5 or cache is None:
                kr = [k*cut(q+(r/R)**2) for k, r in zip(ker, rs)]
                tab = [[sum(map(mul, kr, row)) for row in mt] for mt in mats]
                cache = [[t[l[0][0]]*l[0][1]+t[l[1][0]]*l[1][1]+t[l[2][0]]*l[2][1]+t[l[3][0]]*l[3][1]
                          + t[l[4][0]]*l[4][1]+t[l[5][0]]*l[5][1] for l in look] for t in tab]
                if q+(XR/R)**2 > .5: D, cache = cache, None
                else: D = cache
            else: D = cache
            e1 = cexp(-1j*K*(pa*x1+.5*m1.conjugate()*x1*x1))
            for lev in (0, 1):
                g = self.g[i][lev]
                psi = [z[0]*g[s][0]+z[1]*g[s][1]+z[2]*g[s][2]+z[3]*g[s][3] for z, s in zip(co, sh)]
                D0, D1, D2, D3 = (list(map(mul, psi, t)) for t in D)
                val = {(): sum(D0)}
                s1, s2 = sum(D1), {w: sum(map(mul, D2, kt[w])) for w in words[1]}
                for w in words[1]: val[w] = sum(map(mul, D1, kt[w]))/(1j*K)
                for w in words[2]: val[w] = -(sum(map(mul, D2, kt[w]))+(s1 if w[0] == w[1] else 0))/K**2
                for w in words[3]:
                    t = sum(map(mul, D3, kt[w]))
                    for u, v_, o in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                        if w[u] == w[v_]: t += s2[(w[o],)]
                    val[w] = t*1j/K**3             # 1/(iK)^3
                for w, v in val.items():
                    p = e1
                    for k in range(4-len(w)):
                        add((lev, k, w), p*v); p *= x1
        pr = (c*cexp(1j*K*S)).conjugate()*da
        near = {(k, w): abs(pr)*K**((k+len(w))/2)*sqrt(abs(v)**2+abs(tot[1, k, w])**2) for (lev, k, w), v in tot.items() if lev == 0}
        self.near = near
        F = [pr*tot[0, 0, ()], pr*tot[1, 0, ()]]
        return F, max(v for k, v in near.items() if k != (0, ())), self.weight(y, *wide) if wide else 0.0

    def weight(self, y, n, rng):
        """int |c| exp(-K/4 x.Im M x) |Psi| over the ball of the cut, from n places drawn from the Gaussian."""
        K, d = self.K, self.d
        a, x0, pa, S, m1, mf, c = y
        s1, sf, tot = sqrt(2/(K*m1.imag)), sqrt(2/(K*mf.imag)), 0.0
        for _ in range(n):
            i = round((a+rng.gauss(0, s1)-A0)/self.da)
            x = [rng.gauss(0, sf) for _ in range(d)]
            if (A0+i*self.da-a)**2+sum(t*t for t in x) >= R*R: continue
            x[0] += x0
            g0, g1 = self.g[i]
            P = Q = 0j
            for b, z, s in zip(self.b, self.co, self.shell):
                e = cexp(1j*K*sum(map(mul, b, x)))
                u, v = g0[s], g1[s]
                P += e*(z[0]*u[0]+z[1]*u[1]+z[2]*u[2]+z[3]*u[3]); Q += e*(z[0]*v[0]+z[1]*v[1]+z[2]*v[2]+z[3]*v[3])
            tot += sqrt(abs(P)**2+abs(Q)**2)
        return abs(c)*(4*pi/K)**((d+1)/2)/sqrt(m1.imag*mf.imag**d)*tot/n


def deriv_many(d, pf):
    def F(y):
        a, x, pa, S, m1, mf, c = y
        v, va, _, vaa, _, _ = pot(a, 0)
        return (-pa, pf, -va/2, .5*(-pa*pa+pf*pf)-.5*v, m1*m1-vaa/2, -mf*mf, -.5*(-m1+d*mf)*c)
    return F


def path_many(d, a, pf, sign, T, nout=3, dp=0.0, wid=1.0):
    """A history with sideways motion pf.  dp: momentum that breaks the constraint."""
    y = [a, .1, -sign*(sqrt(pot(a, 0)[0]+pf*pf)+dp), 0.0, 1j, 1j*wid, 1+0j]
    return path(deriv_many(d, pf), y, T, nout)+(pf, wid)


ham1 = lambda y: ham(y[0], 0)


def follow_many(st, hist, wide=None, E=11):
    out, fine, ds, pf, wid = hist
    al = st.along(pf, wid, E)
    return compare([st.see(y, pf, al, wide if i in (0, len(out)-1) else None) for i, y in enumerate(out)], (out, fine, ds), ham1)


# ------------------------------------------------------------------ the exact part, and the time of relativity
def g_and_Dg(K, y, a, f):
    """The packet and the closed formula for D g = g' + (iK/2)(-K^-2 sum eta d^2 + V) g: what the packet does not follow.
    Only V beyond its bend is left, and the slopes of the cut."""
    a0, f0, p1, p2, S, m11, m12, m22, c = y
    x1, x2 = a-a0, f-f0
    r = x1*x1+x2*x2
    if r >= R*R: return 0j, 0j
    e = c*cexp(1j*K*(S+p1*x1+p2*x2+.5*(m11*x1*x1+2*m12*x1*x2+m22*x2*x2)))
    v, va, vf, vaa, vaf, vff = pot(a0, f0)
    rem = pot(a, f)[0]-(v+va*x1+vf*x2+.5*(vaa*x1*x1+2*vaf*x1*x2+vff*x2*x2))
    rim = max(2*r/R**2-1, 0)
    u = 1-rim**3
    chi, c1, c2 = u**3, -18/R**2*u*u*rim**2, 216/R**4*u*rim**4-72/R**4*u*u*rim
    bend = -x1*(m11*x1+m12*x2)+x2*(m12*x1+m22*x2)
    return e*chi, e*(.5j*K*rem*chi+2*c1*bend-.5j/K*(4*c2*(x2*x2-x1*x1)))


def check_slope(K=50):
    rng, worst, rim = random.Random(5), 0, 0
    d = 4e-4
    D1 = lambda F: (8*(F(d)-F(-d))-F(2*d)+F(-2*d))/(12*d)
    D2 = lambda F: (16*(F(d)+F(-d))-F(2*d)-F(-2*d)-30*F(0))/(12*d*d)
    G = lambda y, a, f: g_and_Dg(K, y, a, f)[0]
    for H in histories2():
        for y in H[0][1:4]:
            for _ in range(12):
                a, f = y[0]+rng.uniform(-.27, .27), y[1]+rng.uniform(-.27, .27)
                num = D1(lambda s: G(rk(deriv, y, s), a, f)) + .5j*K*(
                    -(D2(lambda e: G(y, a, f+e))-D2(lambda e: G(y, a+e, f)))/K**2+pot(a, f)[0]*G(y, a, f))
                worst = max(worst, abs(num-g_and_Dg(K, y, a, f)[1])/abs(y[8]))
                rim += .5 < ((a-y[0])**2+(f-y[1])**2)/R**2 < 1
    return worst, rim


def check_friedmann():
    """Size + scalar field.  Hamilton's equations with V = e^{6a} u(f) - k e^{4a} and t = int e^{3a} ds, against Einstein's
    equations in proper time: a'' = -3 f'^2 + k e^{-2a}, f'' = -3 a' f' - u_f/2 (a = log size, f = phi sqrt(4 pi G/3),
    u = 8 pi G U/3)."""
    k, u = .3, lambda f: .7+.5*f*f
    def ham_(y):
        a, f, p, q, t = y
        return [-p, q, -.5*(6*exp(6*a)*u(f)-4*k*exp(4*a)), -.5*exp(6*a)*f, exp(3*a)]
    def ein(y):
        a, f, A, B = y
        return [A, B, -3*B*B+k*exp(-2*a), -3*A*B-.5*f]
    a, f, q = -.3, .4, .25
    y = [a, f, -sqrt(q*q+exp(6*a)*u(f)-k*exp(4*a)), q, 0.0]
    z = [a, f, -y[2]*exp(-3*a), q*exp(-3*a)]
    for _ in range(1000): y = rk(ham_, y, 8e-4)
    for _ in range(1000): z = rk(ein, z, y[4]/1000)
    return max(abs(y[0]-z[0]), abs(y[1]-z[1])), y[0], y[4]


# ------------------------------------------------------------------ the checks
P = lambda *a: print(*a, flush=True)
HEAD = ('   heavy  state     K  runs | err/|F|  err/bound  sqrtK err/B | |F|/w   B/|F| (middle, 95%) | over |F|: B/sqrtK   w/K   old bound w/sqrtK\n'
        '                            (rms)    (largest)  (largest)        bound = B/sqrtK + w/K')


def line(n, name, K, rs):
    """One line of the table; returns (err/|F|, largest sqrtK err/B, |F|/w, largest err/(B/sqrtK + w/K))."""
    med = sorted(r['B']/r['F'] for r in rs)
    mF, mw, mB = (rms([r[k] for r in rs]) for k in ('F', 'w', 'B'))
    e, big = rms([r['err'] for r in rs])/mF, max(r['err']/r['B'] for r in rs)*sqrt(K)
    both = max(r['err']/(r['B']/sqrt(K)+r['w']/K) for r in rs)
    P('   %3d    %-8s %4d  %3d |  %.4f    %.3f      %.3f     | %.4f    %5.2f  %6.2f       |          %.3f    %.4f    %.3f' % (
        n, name, K, len(rs), e, both, big, mF/mw, med[len(med)//2], med[int(.95*len(med))], mB/mF/sqrt(K), mw/mF/K, mw/mF/sqrt(K)))
    return e, big, mF/mw, both


def powers(Ks, col, name):
    s = [slope(Ks, [c[i] for c in col]) for i in (0, 1, 2)]
    P('          %s powers of K: err/|F| %.2f, largest sqrtK err/B %.2f, |F|/w %.2f' % (name, *s))
    return s


def controls(rows):
    P('   heavy    K   true law | content frozen | conformal time | wrong h   (error over |F|; in brackets sqrtK error/B, largest)')
    for n, K, rs in rows:
        mF = rms([r['F'] for r in rs])
        v = [(rms([r[k] for r in rs])/mF, sqrt(K)*max(r[k]/r['B'] for r in rs)) for k in ('err', 'still', 'conf', 'flip')]
        P('   %3d   %4d   ' % (n, K)+' | '.join('%.3f (%.1f)' % x for x in v))
    assert min(x[0] for x in v[1:]) > .15 and min(x[0] for x in v[1:]) > 4*v[0][0]


def two():
    """Two heavy variables; V and h depend on both."""
    hs, ens, res = histories2(), many2(), {}
    for K, seeds in ((50, 3), (100, 3), (200, 1), (400, 1)):
        sv = Solver(K)
        for seed in range(seeds):
            fd = sv.solve(*random2(sv, random.Random(100*K+seed)))
            res.setdefault(('random', K), []).extend(follow2(fd, H) for H in hs+ens)
    y0, PC = hs[0][0][0], .45
    for K in (100, 400, 800):
        sv = Solver(K, window=(PC, .06+7/sqrt(K)))
        for name, sh in (('centred', 0), ('shifted', 1)):
            res[name, K] = [follow2(sv.solve(*beam2(sv, y0, sh)), hs[0])]
    P(HEAD)
    for name, Ks in (('random', (50, 100, 200, 400)), ('centred', (100, 400, 800)), ('shifted', (100, 400, 800))):
        col = [line(2, name, K, res[name, K]) for K in Ks]
        s = powers(Ks, col, name)
        assert max(c[3] for c in col) < 2 and max(c[1] for c in col) < 4 and s[0] < -.4 and s[1] < .1
    controls([(2, K, res['random', K]) for K in (50, 100, 200, 400)]+[(2, 800, res['centred', 800])])


def paths_many(d):
    return [path_many(d, -.45, .3, 1, .7), path_many(d, -.48, -.1, 1, .7), path_many(d, .28, .45, -1, .55)]


WAVES = {1: lambda K: 0, 2: lambda K: 4*K, 3: lambda K: 2*K**1.5}   # about 5 waves inside a packet for d = 2, 3


def states(d, K, seeds):
    for seed in range(seeds):
        rng = random.Random(1000*K+10*d+seed)
        yield Many(K, d, rng, WAVES[d](K), 128 if d == 1 else 64), (12 if d < 3 else 8, rng)


def many(d, plan):
    """1 + d heavy variables; V and h depend on the size only."""
    col, rows = [], []
    for K, seeds in plan:
        rs = [follow_many(st, H, wide) for st, wide in states(d, K, seeds) for H in paths_many(d)]
        col.append(line(d+1, 'random', K, rs)); rows.append((d+1, K, rs))
    s = powers([k for k, _ in plan], col, 'random')
    assert max(c[3] for c in col) < 2 and max(c[1] for c in col) < 4 and s[0] < -.4 and s[1] < .1 and s[2] < .2-d/4   # free waves: -d/4; w also grows along the history, and at small K the cut hides that
    return rows


def off(d, plan):
    """The second statement: histories with a momentum that breaks Einstein's constraint."""
    T, a, pf = .4, -.45, .3
    q = sqrt(pot(a, 0)[0]+pf*pf)
    P('   heavy    K   momentum wrong by   |C0|   |F| / |F| on the shell   |C0| |F| sqrtK / B0 (largest)')
    top = 0
    for K, seeds in plan:
        sts = [s for s, _ in states(d, K, seeds)]
        al = sts[0].along(pf, 1.0)
        on = None
        for dp in (0, 1/sqrt(K), 2/sqrt(K), 4/sqrt(K), .3):
            H, v, F = path_many(d, a, pf, 1, T, 2, dp), [], []
            for st in sts:
                al = st.along(pf, 1.0)
                ob = [st.see(y, pf, al) for y in H[0]]
                mF = max(nrm(o[0]) for o in ob)
                F.append(mF); v.append(mF*abs(2*q*dp+dp*dp)*sqrt(K)/max([mF]+[o[1] for o in ob]))
            on = on or rms(F)
            P('   %3d   %4d   %-18s %.3f   %.1e                   %.3f' % (d+1, K, '%.3f%s' % (dp, '' if dp in (0, .3) else ' = %g/sqrtK' % round(dp*sqrt(K), 1)), 2*q*dp+dp*dp, rms(F)/on, max(v)))
            top = max(top, *v)
    assert rms(F)/on < 2e-3                    # the largest K, momentum wrong by 0.3
    assert top < 4


def main():
    w, rim = check_slope()
    P('1. slope of the packet: closed formula against finite differences, worst difference / |c|: %.1e (%d of the points where the cut bends)' % (w, rim)); assert w < 1e-5 and rim > 20
    e, a, t = check_friedmann()
    P('2. size + scalar field: |Hamilton(t = int e^{3a} ds) - Einstein(t)| = %.1e (a from -0.3 to %.2f, t = %.2f)' % (e, a, t)); assert e < 1e-8
    P('3. two heavy variables, V and h depend on both')
    two()
    P('   [%.0f s]\n4. V and h depend on the size only; error = largest |F(s) - phi(s)| along a history' % (time.time()-T0))
    P(HEAD)
    rows = many(2, ((50, 3), (100, 3), (400, 3), (1600, 1)))
    controls(rows)
    rows = many(1, ((50, 3), (100, 3), (400, 3), (800, 1)))
    rows = many(3, ((50, 2), (100, 2), (400, 2)))
    P('   [%.0f s]\n5. histories that break the constraint' % (time.time()-T0))
    off(2, ((100, 2), (400, 2)))
    P('all checks passed: the content follows Schroedinger in proper time along every history tried, up to a bounded multiple of B/sqrt K + w/K  (%.0f s)' % (time.time()-T0))


if __name__ == '__main__': main()
