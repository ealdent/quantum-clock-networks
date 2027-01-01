"""Which share of a state tells time?  Standard library only, fixed seeds, about 50 s.   python3 mostof.py

THE MODEL.  Two heavy variables, a (counted negative) and f (counted positive, on a circle of length 2), and a content with
two levels.  The state obeys     K^-2 (-d_a^2 + G(a) d_f^2) Psi = V(a,f) Psi + 2 K^-1 h(a,f) Psi
with G = e^{.7a}, V = .45 e^{.6a} + .12 e^{.5a} cos(pi f) + .08 sin(pi f), and an energy h of the content that depends on a and
f and does not commute with itself at different places.  Histories follow Hamilton's equations of -pa^2 + G pf^2 + V for the
time T = .33; the packet has the width i at the start and is cut off at the distance R = .5.
THE STARTS.  Places on the grid 1/sqrt K with |a| <= .125, |f| <= .6; momenta on the grid pi/(2RK) with |pa| <= 1.1,
|pf| <= .8: 7875 starts at K = 50 and 7 million at K = 400.  Starts where Hamilton's function is not zero belong to them.
For each start:  error = the larger of |told(s) - phi(s)| at s = T/2 and s = T, where i phi' = h phi and phi(0) = told(0);
weight = |told(0)|^2;  relative error = error/|told(0)|.
Not all starts are followed.  150 are drawn, with chances in proportion to |told(0)|^2 + sum |beside(0)|^2, and the chances
are divided out again.  The weights behind the columns on Hamilton's function use all momenta at the (at most 10) drawn places.

THE STATES.  random: all waves with |kf| < .5, both directions of a.  wave: one quick wave.  narrow: a beam half as wide as
a packet, so that nearly all histories of the region are outside it.  cancel: three waves 1, -2, 1 that almost cancel at some
places, 1.2/sqrt K apart in the momentum.  worst: among all sums of five such waves with any contents (ten complex numbers) the
one with the largest error, found from 250 starts and then judged on new ones.

WHAT IT SHOWS
1. C = K * sum |error|^2 / sum |told(0)|^2 lies between .4 and .75 for all these states and for K = 50 to 400, with no growth.
   By Chebyshev the share of the weight with a relative error above l/sqrt K is then at most C/l^2.  The true shares
   fall faster: about .07 to .23 at l = 1, about .01 or less at l = 2, almost nothing at l = 4, none seen at l = 8.
2. At a fixed relative error (.2) the share falls from .01-.05 at K = 50 to less than .001 at K = 400.
3. The weight sits where Hamilton's function is zero: K * mean of H^2 stays at 1.1 to 1.8, so the share with |H| > d is at most
   about 1.8/(K d^2); for d = .2 it falls from about .27 to about .002.
4. Controls: with frozen content, with time 1.6 times as fast, or with the wrong sign of the metric, nearly all the weight
   has an error above .2 at every K, and C grows in proportion to K.
5. "Share of the weight" has to mean the weight of the whole state, or the region has to hold a fixed part of it.  In a region
   that the state avoids, C measured with the weight of the region only grows with K (2.0, 3.6, 5.3 at K = 50, 100, 200);
   measured with all the weight it is tiny and falls.

CHECKED ONCE, NOT IN THIS RUN.  All 6831 starts inside the edges of the grid followed at K = 50 (random): C = .603, share .150
at l = 1 and .005 at l = 2, against .62 +- .04, .149, .004 from the draws.  Finite differences of the state fulfil the equation
to 1e-7.  C of the worst state at K = 200 and 400: .52 and .50.  C at K = 800 (error at T only): .45 to .56.

WHAT IT DOES NOT SHOW.  It is no proof, and says nothing on how C depends on T, R, the region, V, h or the number of variables:
one model, one T, two heavy variables.  The metric is diagonal and depends on a only; there is no shift.  The largest C over
all states is not found, only over ten complex numbers at K = 50 and 100, and the search fits its own 250 starts in part.
The error is seen at two moments, not on all of [0,T].  Shares below about .01 rest on a few draws.
"""
import cmath, math, random, time
from itertools import accumulate, repeat
from operator import mul
cexp, exp, pi, sqrt = cmath.exp, math.exp, math.pi, math.sqrt
R, T, STEPS = .5, .33, 16
L = 4*R
AL = (1, -2, 2, -1, 0, -1, 2, -2, 1)
BE = (0, 17671, -23622, 61449, -50516, 61449, -23622, 17671, 0)
GA, VA = .7, .6
KP = 2*pi/L

def law(a, f):
    """G and V with the slopes and bends."""
    g = exp(GA*a); c, s = math.cos(KP*f), math.sin(KP*f)
    v0, v1, v2 = .45*exp(VA*a), .12*exp(.5*a), .08
    return (g, GA*g, GA*GA*g, v0+v1*c+v2*s, VA*v0+.5*v1*c, KP*(-v1*s+v2*c), VA*VA*v0+.25*v1*c, -.5*KP*v1*s, -KP*KP*(v1*c+v2*s))

def ham(a, f):
    c, s = math.cos(KP*f), math.sin(KP*f)
    return 1.6*exp(.8*a), complex(1.2+.9*s, -exp(-.5*a)*c)   # [[z, b], [conj b, -z]]

class State:
    def __init__(self, K, data, mlo, mhi, refine=1):
        """data = (values, slopes), each two lists over the modes mlo..mhi."""
        self.K = K
        n = mhi-mlo+1
        N = 64
        while N < 1.22*K*refine: N *= 2
        self.N = N; self.d = L/N
        st = max(1, math.ceil(self.d*K*1.45*refine/.5)); H = self.d/st
        self.k2 = [(KP*m)**2 for m in range(mlo, mhi+1)]
        keep = self.solve(data[0], data[1], H, st)
        self.tail = max(abs(z) for r in keep for c in r for z in c[:3]+c[-3:])/max(abs(z) for r in keep for c in r for z in c)
        sg = [(-1)**(m % 2) for m in range(mlo, mhi+1)]
        self.g = []
        for r in keep:
            o = []
            for c in r:
                z = [0j]*N
                for m, s, x in zip(range(mlo, mhi+1), sg, c): z[m % N] += s*x
                z = fft(z); o.append(z+z)
            self.g.append(o)
    def rhs(self, a, y):
        K = self.K; KK = K*K; g = exp(GA*a)
        v0, v1, v2 = KK*.45*exp(VA*a), KK*.12*exp(.5*a), KK*.08
        up, dn = complex(v1/2, -v2/2), complex(v1/2, v2/2)     # cos = (E+1/E)/2, sin = (E-1/E)/2i ; up multiplies y[m-1]
        z, x0, xs, yc = 2*K*1.6*exp(.8*a), 2*K*1.2, 2*K*.9, 2*K*exp(-.5*a)
        # b = x0 + xs sin - i yc cos ; conj b = x0 + xs sin + i yc cos
        out = []
        for P, Q, s, sg in ((y[0], y[1], z, -1), (y[1], y[0], -z, 1)):
            bu, bd = complex(0, -xs/2+sg*yc/2), complex(0, xs/2+sg*yc/2)
            p, q = [0j]+P+[0j], [0j]+Q+[0j]
            d = v0+s
            out.append([-(g*k+d)*p0-up*pm-dn*pp-x0*q0-bu*qm-bd*qp for k, p0, pm, pp, q0, qm, qp in zip(self.k2, P, p, p[2:], Q, q, q[2:])])
        return out
    def solve(self, y, v, H, st):
        rhs = self.rhs
        ys, sub = [y], 12
        h = H/sub
        for i in range(7*sub):
            a = -1+i*h
            k1 = rhs(a, y)
            k2 = rhs(a+h/2, [[p+h/2*q+h*h/8*r for p, q, r in zip(*t)] for t in zip(y, v, k1)])
            k3 = rhs(a+h, [[p+h*q+h*h/2*r for p, q, r in zip(*t)] for t in zip(y, v, k2)])
            y = [[p+h*q+h*h/6*(r+2*s) for p, q, r, s in zip(*t)] for t in zip(y, v, k1, k2)]
            v = [[q+h/6*(r+4*s+w) for q, r, s, w in zip(*t)] for t in zip(v, k1, k2, k3)]
            if (i+1) % sub == 0: ys.append(y)
        keep = [ys[j] for j in range(0, 8, st)]
        fs = [None]+[rhs(-1+j*H, ys[j]) for j in range(1, 7)]
        c1, c2, c3, c4 = (H*H*b/12096 for b in BE[1:5])
        for n in range(8, st*self.N+1):
            fs.append(rhs(-1+(n-1)*H, ys[7]))
            new = [[2*(y7-y6+y1-y2)+y5+y3-y0+c1*(f7+f1)+c2*(f6+f2)+c3*(f5+f3)+c4*f4
                    for y0, y1, y2, y3, y5, y6, y7, f1, f2, f3, f4, f5, f6, f7 in zip(
                        *(ys[j][c] for j in (0, 1, 2, 3, 5, 6, 7)), *(fs[j][c] for j in range(1, 8)))] for c in (0, 1)]
            ys = ys[1:]+[new]; fs = fs[1:]
            if n % st == 0: keep.append(new)
        return keep

TW = {}
def fft(x):                                  # sum_m x_m exp(+2 pi i m j/N)
    n = len(x)
    if n == 4:
        a, b, c, d = x
        s, t, u, w = a+c, a-c, b+d, 1j*(b-d)
        return [s+u, t+w, s-u, t-w]
    e, o = fft(x[::2]), fft(x[1::2])
    w = TW.get(n)
    if w is None: w = TW[n] = [cexp(2j*pi*k/n) for k in range(n//2)]
    o = list(map(mul, w, o))
    return [a+b for a, b in zip(e, o)]+[a-b for a, b in zip(e, o)]

def cut(t): return 1.0 if t <= .5 else (1-(2*t-1)**3)**3 if t < 1 else 0.0

def deriv(y, n=-1):
    """Hamilton's equations for n pa^2 + G pf^2 + V, and the packet.  n = -1 is the true sign."""
    a, f, p, q, S, m11, m12, m22, c = y
    g, ga, gaa, v, va, vf, vaa, vaf, vff = law(a, f)
    return (n*p, g*q, -.5*(ga*q*q+va), -.5*vf, .5*(n*p*p+g*q*q-v),
            -.5*(gaa*q*q+vaa)-2*ga*q*m12-n*m11*m11-g*m12*m12, -.5*vaf-ga*q*m22-n*m11*m12-g*m12*m22,
            -.5*vff-n*m12*m12-g*m22*m22, -.5*(n*m11+g*m22)*c)

def history(a, f, p, q, n=-1):
    y = [a, f, p, q, 0.0, 1j, 0j, 1j, 1+0j]
    out, h = [y], T/STEPS
    for _ in range(STEPS):
        k1 = deriv(y, n); k2 = deriv([a+h/2*b for a, b in zip(y, k1)], n)
        k3 = deriv([a+h/2*b for a, b in zip(y, k2)], n); k4 = deriv([a+h*b for a, b in zip(y, k3)], n)
        y = [a+h/6*(b+2*c+2*d+e) for a, b, c, d, e in zip(y, k1, k2, k3, k4)]
        out.append(y)
    return out

def evolve(u, H, pace=1.0):
    def g(y, u):
        z, b = ham(y[0], y[1]); z *= pace; b *= pace
        return -1j*(z*u[0]+b*u[1]), -1j*(b.conjugate()*u[0]-z*u[1])
    h = 2*T/STEPS
    for i in range(0, len(H)-1, 2):
        k1 = g(H[i], u); k2 = g(H[i+1], [a+h/2*b for a, b in zip(u, k1)])
        k3 = g(H[i+1], [a+h/2*b for a, b in zip(u, k2)]); k4 = g(H[i+2], [a+h*b for a, b in zip(u, k3)])
        u = [a+h/6*(b+2*c+2*d+e) for a, b, c, d, e in zip(u, k1, k2, k3, k4)]
    return u

def told(states, y, far=14):
    """What each of the states says with the packet y."""
    st = states[0]; K, N, d = st.K, st.N, st.d
    a, f, p, q, S, m11, m12, m22, c = y
    i11, i12, i22 = m11.imag, m12.imag, m22.imag
    det = i11*i22-i12*i12
    assert i11 > 0 and det > 0
    XA, XF = min(R, sqrt(2*far/K*i22/det)), min(R, sqrt(2*far/K*i11/det))
    i0, i1 = math.ceil((a-XA+1)/d), math.floor((a+XA+1)/d)
    assert i0 >= 0 and i1 <= N, (a, XA)
    j0, j1 = math.ceil((f-XF+1)/d), math.floor((f+XF+1)/d)+1
    xs = [-1+j*d-f for j in range(j0, j1)]
    n = len(xs); J = j0 % N
    E = [cexp(-1j*K*(q*x+.5*m22.conjugate()*x*x)) for x in xs]
    r2 = [(x/R)**2 for x in xs]
    tot = [[0j, 0j] for _ in states]
    for i in range(i0, i1+1):
        x1 = -1+i*d-a; t = (x1/R)**2
        cr = -1j*K*m12.conjugate()*x1
        G = list(map(mul, E, accumulate(repeat(cexp(cr*d), n-1), mul, initial=cexp(-1j*K*(p*x1+.5*m11.conjugate()*x1*x1)+cr*xs[0]))))
        if t+r2[0] > .5 or t+r2[-1] > .5: G = [z if t+r <= .5 else z*cut(t+r) for z, r in zip(G, r2)]
        for s, o in zip(states, tot):
            A, B = s.g[i]
            o[0] += sum(map(mul, G, A[J:J+n])); o[1] += sum(map(mul, G, B[J:J+n]))
    pre = (c*cexp(1j*K*S)).conjugate()*d*d
    return [[pre*o[0], pre*o[1]] for o in tot]

def modes(K, P=.5):
    M = int((P+.35)*K/KP)+12
    return -M, M

def random_data(K, rng, lo=-.5, hi=.5, M=None):
    a, b = M or modes(K)
    G = lambda: complex(rng.gauss(0, 1), rng.gauss(0, 1))
    y, v = [[], []], [[], []]
    for m in range(a, b+1):
        k = KP*m/K
        for c in (0, 1):
            r, l = (G(), G()) if lo <= k <= hi else (0j, 0j)
            y[c].append(r+l); v[c].append(1j*K*sqrt(law(-1, 0)[3]+law(-1, 0)[0]*k*k)*(r-l))
    return y, v
nrm = lambda u: sqrt(sum(abs(z)**2 for z in u))
dist = lambda u, v: nrm([a-b for a, b in zip(u, v)])


# ---- the grid of starts
AZ = .125                                  # the region: |a| <= AZ, |pa| <= PZ, |pf| <= QZ, |f| <= FZ
DEL = (.1, .2, .4)                         # how far Hamilton's function is from zero
STEP = pi/(2*R)                            # the step of the momenta times K


def starts(states, rng, n, nplaces, box=(1.1, .8, .6)):
    """n starts drawn from the grid, each with the number that undoes the chance with which it is drawn.
    A start is drawn with a chance in proportion to |told|^2 + sum |beside|^2, so sums over all starts of the grid of
    anything below a multiple of that have a small spread.  Also: the exact weights of the drawn places."""
    (PZ, QZ, FZ), st = box, states[0]; K, N, d = st.K, st.N, st.d
    X = min(R, sqrt(28/K)); hop = max(1, N//128)
    na, nf = int(AZ*sqrt(K)+1e-9), int(FZ*sqrt(K)+1e-9)
    places = [(i/sqrt(K), j/sqrt(K)) for i in range(-na, na+1) for j in range(-nf, nf+1)]
    if nplaces is None: nplaces = 6*len(places)
    dens = {}
    def row(i):
        if i not in dens:
            dens[i] = [sum(abs(s.g[i][c][j])**2 for s in states for c in (0, 1)) for j in range(0, N, hop)]
            dens[i] += dens[i]
        return dens[i]
    En, Ew = [], []
    for a, f in places:                    # (2R)^2 int |g|^2 |Psi|^2 is the sum over all momenta (Parseval)
        i0, i1 = math.ceil((a-X+1)/d/hop), math.floor((a+X+1)/d/hop)
        j0, j1 = math.ceil((f-X+1)/d/hop), math.floor((f+X+1)/d/hop)+1
        J, n2 = j0 % (N//hop), j1-j0
        x2 = [(-1+j*d*hop-f)**2 for j in range(j0, j1)]
        e = w = 0.0
        for i in range(i0, i1+1):
            x1 = (-1+i*d*hop-a)**2
            r = row(i*hop)[J:J+n2]
            g = [exp(-K*(x1+x))*cut((x1+x)/R**2)**2 for x in x2]
            e += sum(map(mul, g, r)); w += sum([p*q*(1+K*(x1+x)) for p, q, x in zip(g, r, x2)])
        En.append(e*(d*hop)**2*L**2); Ew.append(w)
    tot = sum(Ew)
    cum = list(accumulate(Ew)); u = rng.random()
    hits = {}
    for k in range(nplaces):
        t, i = (k+u)/nplaces*tot, 0
        while i < len(cum)-1 and cum[i] < t: i += 1
        hits[i] = hits.get(i, 0)+1
    out, inside, every = [], 0.0, 0.0
    hist = [0.0]*len(DEL); h2 = 0.0
    mp, mq = int(PZ*K/STEP), int(QZ*K/STEP)
    Nf = N//2 if N >= 256 else N
    for i, h in hits.items():
        a, f = places[i]
        F = spectrum(states, a, f, X, mp, mq, Nf)       # |told|^2 and the chance, for all momenta
        cp = h/nplaces/(Ew[i]/tot)                     # undoes the chance of the place
        g, ga, gaa, V = law(a, f)[:4]
        S = []
        for r in range(1, 2*mp):
            p = (r-mp)*STEP/K
            for c in range(1, 2*mq):
                q = (c-mq)*STEP/K
                w, s = F(r, c)
                S.append((s, w, p, q))
                H = abs(-p*p+g*q*q+V)
                inside += cp*w; h2 += cp*w*H*H
                for k, dl in enumerate(DEL):
                    if H > dl: hist[k] += cp*w
        every += cp*En[i]
        # systematic draw of the momenta
        m = max(1, round(n*h/nplaces)); sm = sum(s[0] for s in S)
        t = rng.random(); acc = 0.0; k = 0
        for s, w, p, q in S:
            acc += s*m/sm
            while k < m and acc > t+k:
                out.append((a, f, p, q, cp*sm/(s*m))); k += 1
    return out, dict(inside=inside, every=every, off=[x/inside for x in hist], h2=h2/inside*K, places=len(places), grid=len(places)*(2*mp+1)*(2*mq+1))


def spectrum(states, a, f, X, mp, mq, Nf):
    """|told|^2 at one place for all momenta of the grid, by Fourier's sum.  The distance x is replaced by
    sin(pi x/2R) 2R/pi, which lies between .64 x and x and is a difference of neighbouring momenta."""
    st = states[0]; K, N, d = st.K, st.N, st.d
    hop = N//Nf
    i0, i1 = math.ceil((a-X+1)/d), math.floor((a+X+1)/d)
    j0, j1 = math.ceil((f-X+1)/d/hop), math.floor((f+X+1)/d/hop)+1
    x2 = [-1+j*d*hop-f for j in range(j0, j1)]
    e2 = [exp(-K*x*x/2) for x in x2]; r2 = [(x/R)**2 for x in x2]
    J = (j0*hop) % N; sel = [(-c) % Nf for c in range(-mq, mq+1)]
    T2 = None
    pw = [[0.0]*(2*mq+1) for _ in range(2*mp+1)]; nb = [[0.0]*(2*mq+1) for _ in range(2*mp+1)]
    kk = K*(2*R/pi)**2/4
    pre = (d*d*hop)**2
    for s in states:
        for c in (0, 1):
            rows = []
            for i in range(i0, i1+1):
                x1 = -1+i*d-a; t = (x1/R)**2; e1 = exp(-K*x1*x1/2)
                z = s.g[i][c][J:J+(j1-j0)*hop:hop]
                z = [y*e*e1*cut(t+r) for y, e, r in zip(z, e2, r2)]
                z = fft(z+[0j]*(Nf-len(z)))
                rows.append([z[k] for k in sel])
            pad = [0j]*(N-len(rows))
            cols = []
            for col in zip(*rows):
                z = fft(list(col)+pad)
                cols.append([z[(-r) % N] for r in range(-mp, mp+1)])
            # F = value with the momentum r STEP/K ; the phases of the corners drop out of |F|, not of the differences
            ph1 = cexp(-1j*STEP*(-1+i0*d-a)); ph2 = cexp(-1j*STEP*x2[0])
            for k in range(2*mq+1):
                C = cols[k]
                for r in range(2*mp+1): pw[r][k] += pre*(C[r].real**2+C[r].imag**2)
                if 0 < k < 2*mq:
                    A, B = cols[k-1], cols[k+1]
                    u1, u2 = ph1, ph1.conjugate()
                    v1, v2 = ph2, ph2.conjugate()
                    for r in range(1, 2*mp):
                        nb[r][k] += pre*kk*(abs(C[r+1]*u1-C[r-1]*u2)**2+abs(B[r]*v1-A[r]*v2)**2)
    return lambda r, c: (pw[r][c], pw[r][c]+nb[r][c])


LAM = (1, 2, 4, 8)
FIX = .2
PC = .2

def waves(K, parts, M):
    """parts: (mode, content, +1 growing or -1 shrinking)"""
    a, b = M
    y, v = [[0j]*(b-a+1) for _ in (0, 1)], [[0j]*(b-a+1) for _ in (0, 1)]
    for m, u, sg in parts:
        w = law(-1, 0); r = -1j*sg*K*sqrt(w[3]+w[0]*(KP*m/K)**2)
        for c in (0, 1): y[c][m-a] += u[c]; v[c][m-a] += r*u[c]
    return y, v

def beam(K, M, squeeze=1.0, u=(.8, .6j)):
    q = PC; w = law(0, .1)
    y = [0.0, .1, -sqrt(w[3]+w[0]*q*q), q, 0.0, 1j, 0j, 1j, 1+0j]
    while y[0] > -1:
        h = -2e-3
        k1 = deriv(y); k2 = deriv([a+h/2*b for a, b in zip(y, k1)]); k3 = deriv([a+h/2*b for a, b in zip(y, k2)]); k4 = deriv([a+h*b for a, b in zip(y, k3)])
        y = [a+h/6*(b+2*c+2*d+e) for a, b, c, d, e in zip(y, k1, k2, k3, k4)]
    f0, q0 = y[1], y[3]
    return waves(K, [(m, [x*cexp(-1j*KP*m*f0-K*(KP*m/K-q0)**2/(2*squeeze)) for x in u], 1) for m in range(M[0]+8, M[1]-7)], M)

def near(K): return round(1.2*sqrt(K)/KP)            # neighbouring waves: 1.2/sqrt K apart

def cancel(K, M):
    m0, s = round(PC*K/KP), near(K)
    return waves(K, [(m0+(i-1)*s, [x*z for x in (.8, .6j)], 1) for i, z in enumerate((1, -2, 1))], M)

def measure(states, zs, controls=True):
    """For every start: the number of the draw, told(0), told and phi at T/2 and T, and the sizes of the wrong answers."""
    out = []
    for a, f, p, q, x in zs:
        H = history(a, f, p, q); h = len(H)//2
        u0, um, u1 = (told(states, H[i]) for i in (0, h, -1))
        pm = [evolve(u, H[:h+1]) for u in u0]
        r = [x, u0, um, pm, u1, [evolve(u, H[h:]) for u in pm]]
        if controls:
            W = history(a, f, p, q, 1)
            uw = told(states, W[-1])
            r += [[dist(a, b) for a, b in zip(u1, u0)], [dist(a, evolve(u, H, 1.6)) for a, u in zip(u1, u0)],
                  [dist(a, evolve(u, W)) for a, u in zip(uw, u0)]]
        out.append(r)
    return out


def shares(rec, K, info):
    """From the draws: shares of the weight, and Chebyshev's number C = K sum |err|^2 / sum |told(0)|^2."""
    F = [max(nrm(r[1][0]), 1e-300) for r in rec]
    w = [r[0]*f*f for r, f in zip(rec, F)]; W = sum(w)
    rel = [max(dist(r[2][0], r[3][0]), dist(r[4][0], r[5][0]))/f for r, f in zip(rec, F)]
    sh = lambda v, lim: sum(a for a, x in zip(w, v) if x > lim)/W
    C = K*sum(a*x*x for a, x in zip(w, rel))/W
    o = dict(info, C=C, se=sqrt(sum((a*(K*x*x-C))**2 for a, x in zip(w, rel)))/W, lam=[sh(rel, l/sqrt(K)) for l in LAM], fix=sh(rel, FIX), W=W)
    if len(rec[0]) > 6:
        bad = [[r[i][0]/f for r, f in zip(rec, F)] for i in (6, 7, 8)]
        o['ctrl'] = [sh(v, FIX) for v in bad]
        o['ctrlC'] = [K*sum(a*x*x for a, x in zip(w, v))/W for v in bad]
    return o


class Mix:
    """A sum of states with given numbers in front."""
    def __init__(self, states, co):
        s = states[0]; self.K, self.N, self.d = s.K, s.N, s.d
        self.g = [[[sum(map(mul, co, t)) for t in zip(*(s.g[i][c] for s in states))] for c in (0, 1)] for i in range(len(s.g))]


def solve_linear(B, b):
    n = len(b); M = [list(r)+[x] for r, x in zip(B, b)]
    for i in range(n):
        k = max(range(i, n), key=lambda k: abs(M[k][i])); M[i], M[k] = M[k], M[i]
        for j in range(i+1, n):
            t = M[j][i]/M[i][i]
            M[j] = [y-t*x for x, y in zip(M[i], M[j])]
    x = [0j]*n
    for i in reversed(range(n)): x[i] = (M[i][n]-sum(M[i][j]*x[j] for j in range(i+1, n)))/M[i][i]
    return x


def worst(K, rng, n):
    """The worst state among all sums of five neighbouring waves with any contents (ten complex numbers): the largest value
    of sum |err|^2 / sum |told(0)|^2.  Both sums are quadratic in the ten numbers.  Returns the state and its C on the
    starts that were used to find it."""
    m0, s = round(PC*K/KP), near(K); M = (m0-int(.5*K/KP)-2*s-12, m0+int(.5*K/KP)+2*s+12)
    st = [State(K, waves(K, [(m0+j*s, u, 1)], M), *M) for j in (-2, -1, 0, 1, 2) for u in ((1, 0), (0, 1))]
    zs, _ = starts(st, rng, n, 12)
    rec = measure(st, zs, False); d = len(st)
    A, B = ([[0j]*d for _ in range(d)] for _ in (0, 1))
    for r in rec:
        e = [[a-b for a, b in zip(u, v)] for u, v in zip(r[4], r[5])]
        for Q, v in ((A, e), (B, r[1])):
            for i in range(d):
                for j in range(d): Q[i][j] += r[0]*(v[i][0].conjugate()*v[j][0]+v[i][1].conjugate()*v[j][1])
    x = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(d)]
    for _ in range(60):
        x = solve_linear(B, [sum(map(mul, r, x)) for r in A]); t = nrm(x); x = [z/t for z in x]
    form = lambda Q: sum(x[i].conjugate()*Q[i][j]*x[j] for i in range(d) for j in range(d)).real
    return Mix(st, x), K*form(A)/form(B)


def make(name, K, rng):
    M = modes(K)
    if name == 'worst': return worst(K, rng, 250)[0]
    return State(K, {'random': lambda: random_data(K, rng), 'wave': lambda: waves(K, [(round(.45*K/KP), (.8, .6j), 1)], M),
                     'beam': lambda: beam(K, M), 'narrow': lambda: beam(K, M, 4.0), 'cancel': lambda: cancel(K, M)}[name](), *M)


# ---- the run
def accuracy(K=100):
    """Steps and grid twice as fine: the largest change of told / the largest told."""
    v = []
    for fine in (1, 2):
        s = State(K, random_data(K, random.Random(K)), *modes(K), refine=fine)
        if fine == 1: zs = starts([s], random.Random(1), 40, 10)[0]
        v.append([told([s], history(*z[:4])[i])[0] for z in zs for i in (0, -1)])
    return max(dist(a, b) for a, b in zip(*v))/max(map(nrm, v[0]))


def main():
    t0, P, ok = time.time(), lambda *a: print(*a, flush=True), []
    row = lambda v: ' '.join('%.4f' % x for x in v)
    def check(what, good): ok.append(good); P('   %s  %s' % ('ok  ' if good else 'BAD ', what))
    e = accuracy()
    P('numerical error of told at K = 100: %.0e of the largest\n' % e)
    P('   K  state   starts on  | C = K sum err^2  | share of the weight with error > l/sqrt K | error | Hamilton off by more than | K * mean')
    P('                the grid  | / sum told^2     | l = 1    2      4      8                 | > %.1f  | 0.1    0.2    0.4         | of H^2' % FIX)
    Ks, res = (50, 100, 200, 400), {}
    for name in ('random', 'wave', 'narrow', 'cancel', 'worst'):
        for K in Ks if name != 'worst' else Ks[:2]:
            rng = random.Random(K)
            s = make(name, K, rng)
            zs, info = starts([s], rng, 150, 10)
            o = res[name, K] = shares(measure([s], zs), K, info)
            P('%4d  %-7s %9d  |  %.2f +- %.2f     | %s           | %.4f | %s      | %.2f' % (
                K, name, o['grid'], o['C'], o['se'], row(o['lam']), o['fix'], row(o['off']), o['h2']))
    P('\ncontrols (random state): share with error > %.1f, and C' % FIX)
    P('   K   true law       | content frozen  | time 1.6 times as fast | sign of the metric wrong')
    for K in Ks:
        o = res['random', K]
        P('%4d   ' % K+' | '.join('%.3f %6.1f  ' % x for x in [(o['fix'], o['C'])]+list(zip(o['ctrl'], o['ctrlC']))))
    P('\nregion that the state avoids (|pa| <= .45, the state has |pa| > .68 there): weights of the region only')
    out = []
    for K in Ks[:3]:
        s = make('random', K, random.Random(K))
        zs, info = starts([s], random.Random(0), 150, None, (.45, .5, .2))
        o = shares(measure([s], zs, False), K, info); part = info['inside']/info['every']; out.append((o['C'], o['C']*part))
        P('%4d   C = %.2f +- %.2f of the weight in the region (%.0e of all), %.0e of all the weight' % (K, o['C'], o['se'], part, out[-1][1]))
    P('\nchecks')
    top = lambda K: max(o['C'] for (n, k), o in res.items() if k == K)
    true = [o for (n, K), o in res.items()]
    check('numerical error far below 1/sqrt K', e < 1e-3)
    check('one C for all states and all K: largest %.2f, and %.2f at K = 50, %.2f at K = 400' % (max(map(top, Ks)), top(50), top(400)), max(map(top, Ks)) < 1.2 and top(400) < 1.3*top(50))
    check('the share with error > %.1f is at most .005 at K = 400' % FIX, max(o['fix'] for (n, K), o in res.items() if K == 400) < .005 < max(o['fix'] for (n, K), o in res.items() if K == 50))
    check('Hamilton\'s function: K * mean of H^2 stays below 2.5, the share off by .2 falls each time', max(o['h2'] for o in true) < 2.5 and all(res[n, a]['off'][1] > res[n, b]['off'][1] for n in ('random', 'wave', 'narrow', 'cancel') for a, b in zip(Ks, Ks[1:])))
    check('controls: the share stays above .9 for all states and K, and C grows at least 4 times from K = 50 to 400', min(min(o['ctrl']) for o in true) > .9 and all(res[n, 400]['ctrlC'][i] > 4*res[n, 50]['ctrlC'][i] for n in ('random', 'wave', 'narrow', 'cancel') for i in range(3)))
    check('the draws add up to the weight of the region within 10 %', all(abs(o['W']/o['inside']-1) < .1 for o in true))
    check('the region holds at least .9 of the weight at its places', min(o['inside']/o['every'] for o in true) > .9)
    check('in a region that the state avoids C grows, measured with the weight of the region only', out[2][0] > 1.5*out[0][0] and out[2][1] < out[0][1])
    P('%s   (%.0f s)' % ('PASS' if all(ok) else 'FAIL', time.time()-t0))


if __name__ == '__main__': main()
