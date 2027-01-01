"""A clock inside the universe, and one law in its reading: a test of `alone` and `one_time` in Clockinside.lean with numbers.
Floating point, standard library only, one process, fixed seeds.      python3 clockinside.py      (under a minute)

THE UNIVERSE.  One size a and one field f:   K^-2 (-Psi_aa + Psi_ff) = V Psi + 2 K^-1 exp(3a) H Psi,
    V = exp(6a) U(f) + exp(4a) Q(f) + .02 exp(3a) + .02 exp(2a),   U = .2 + .04 cos(pi f) + .015 sin(2 pi f),  Q = .02 (1 - sin(pi f)).
The content is a clock with the levels 0, w, ..., 7 w (w = pi) and a rest with two levels, 6 apart.  H = g + clock.  The clock tells
marks apart that are about 2 pi/(8 w) = .25 apart, and comes back after 2.  A number in g puts the middle of all levels at zero; this is
the same as a small change of the amount of matter.  The levels of H are conserved, so the state is 16 numbers with one equation each,
and g can be taken diagonal.  Everything has the period 2 in f, so each number is a list of waves exp(i pi n f) that depends on a.
THE STARTS of the state, at the size a = 0, as in the theorem:  Psi = exp(iKS) phi and Psi_a = iK exp(iKS) phi1 with smooth S, phi, phi1.
    set        the clock shows 0 at the size a = 0:  phi = (all levels equally strong) x y(f), phi1 the same with y1(f)
    one level  a clock with one level, which shows all marks equally at all times; any phi, phi1 for the rest
    random     random phi and phi1 for each level of the clock
THE TEST.  Packets start at the size -.28 (space grows) or .28 (space shrinks) and cross the size 0.  They follow Hamilton's equations
with the lapse exp(-3a) and are asked at the moments 0, .125, .25, ... as long as |a| <= .33; these are 8 to 12 moments, other numbers
for other histories.  The starts are drawn from a grid with chances in proportion to their weight; lapse times |-pa^2 + pf^2 + V|
is at most .04.  A history is good if its content obeys Schroedinger's equation up to the relative error eta = .3.  At the mark b
    R(b) = sum over the good histories x and ALL their moments i of |hand_b x_i><hand_b x_i|        (2 x 2; no moment is named)
and R(b+u), u = .25, is compared with exp(-iug) R(b) exp(iug) in the trace norm.  This is the largest difference over all questions B with
norm at most one.  The theorem:  distance <= ends + errors, where `ends` is what the clock shows at b+u in the first two moments and at
b in the last two.  `errors` is measured here along each history, from one moment to the one u later.

WHAT IT SHOWS
1. The bound holds in all cases, for each mark by itself, for growing histories alone, shrinking ones alone, and both together.
2. Clock set at one size: the ends are 2 to 3 % of what is asked, and the distance is about 1 %.  R(b) really changes with b: the rest at
   the mark b has moved for the time b, to .003, for |b| <= .25.  The clock tells the time.
3. The distance itself does not go to zero with K.  It goes to a number below the ends, because the hand of a clock with equally strong
   levels has long tails.  What is left without the ends falls about as 1/K.
4. One level: R(b) does not change with b at all, and the law is still true, because the ends are 40 % of what is asked.  So the
   clock tells nothing.  The distance is 4 to 11 %: this is how far the sum over a history is from being at rest.
5. Random starts: the ends are 43 to 55 %, the distance is 19 to 28 %.  This is hardly better than to say that nothing changes
   with the mark (23 to 26 %).  The law is true and says nearly nothing.
6. Controls, clock set: with a g that is 20 % too small the distance is 7 to 18 times as large, and if the rest is not moved with the
   mark 30 to 85 times.  They do not fall to zero with K.
7. The theorem's own term for the errors, 4 eta (1 + 2 eta) times the number of moments, is 2 to 5 times what is asked at these K (both together).  So
   in this form the bound says something only for much larger K.  The error measured along the histories is .02 to .06.

CHECKED ONCE, NOT IN THIS RUN.  Finite differences of the state fulfil the equation to 2e-7.  The answers agree with a direct double
integral to 5e-4 (K = 300), and with steps of half the size to 5e-4 and 2e-4 at K = 600 and 1000.
With 120 to 144 draws instead of 72, clock set, the part without the ends is .0121, .0071, .0044 for shrinking histories at
K = 300, 600, 1000, and .0109 and .0022 for growing ones at K = 300 and 1000.  With 36 draws it scatters by .001 to .002.

WHAT IT DOES NOT SHOW.  It is no proof.  One universe, one field, one clock, few states.  The distances rest on draws, so the powers of
K are rough.  That the clock is set at one size is put in by hand.  The histories begin at two sizes only, and starts far from
Hamilton's rule are left out; the weight of both is not counted.  Eta is seen at the moments of the sum, not in between.  The packets are
not cut off at a distance R as in the theorem.  The clock is ideal, and its hand is asked up to half a history away from the mark 0.
"""
import cmath, math, random, sys, time
from operator import mul
exp, cexp, pi, sqrt = math.exp, cmath.exp, math.pi, math.sqrt

U0, U1, U2, Q0, D0, L0 = .2, .04, .015, .02, .02, .02  # U = U0 + U1 cos(pi f) + U2 sin(2 pi f),  Q = Q0 (1 - sin(pi f))
m, w = 8, pi                                          # the clock: levels 0, w, ..., (m-1) w; it tells marks apart that are 2 pi/(m w) = .25 apart
GZ, GB = 1.8, 2.4*cexp(.7j)                           # the rest: g = MID + [[GZ, GB], [conj GB, -GZ]]
GAM = sqrt(GZ*GZ + abs(GB)**2)                        # so its levels are MID + GAM and MID - GAM
R = .5
SIDE, EDGE = .28, .33                                 # histories begin at the size -SIDE or SIDE and are followed while |a| <= EDGE
CA = 1.5                                              # all packets begin with the width diag(i CA, i)
SIG, STEP = .125, 2                                   # the moments are SIG apart; the mark is moved by u = STEP SIG
RULE, ETA = .04, .3
CUT = 3.5                                             # the sums over the size stop at this many widths of the packet
BE = [b/12096 for b in (0, 17671, -23622, 61449, -50516, 61449, -23622, 17671, 0)]
STEPH = .65                                           # the largest phase in one step


# ---------------------------------------------------------------- the rest and the clock

def eigen():
    """Columns: the two states of the rest with the energies +GAM and -GAM."""
    n = sqrt(2*GAM*(GAM + GZ))
    return ((GAM + GZ)/n, GB.conjugate()/n), (-GB/n, (GAM + GZ)/n)


EIG = eigen()


def levels(m):
    """The energies of clock and rest.  The number MID in g puts their middle at zero."""
    mid = -(m - 1)*w/2
    return [(k, b, mid + k*w + (GAM if b == 0 else -GAM)) for k in range(m) for b in (0, 1)]


def hand(s, x):
    """The rest, in the basis in which g is diagonal, if the clock shows s.  x: 2 m numbers in the order of `levels`."""
    m = len(x)//2; z = [cexp(1j*w*k*s)/sqrt(m) for k in range(m)]
    return sum(map(mul, z, x[::2])), sum(map(mul, z, x[1::2]))


def go(s, r, pace=1.0):
    """exp(-i s g) r exp(i s g) for a 2 x 2 matrix, in the basis in which g is diagonal."""
    z = cexp(-2j*GAM*s*pace)
    return [[r[0][0], r[0][1]*z], [r[1][0]*z.conjugate(), r[1][1]]]


def tracenorm(r, q):
    """Sum of the sizes of the two levels of the self-adjoint matrix r - q."""
    a, b, c = (r[0][0] - q[0][0]).real, (r[1][1] - q[1][1]).real, r[0][1] - q[0][1]
    h = sqrt((a - b)**2/4 + abs(c)**2)
    return abs((a + b)/2 + h) + abs((a + b)/2 - h)


# ---------------------------------------------------------------- the state

def V(a, f):
    c, s, c2, s2 = math.cos(pi*f), math.sin(pi*f), math.cos(2*pi*f), math.sin(2*pi*f)
    return exp(6*a)*(U0 + U1*c + U2*s2) + exp(4*a)*Q0*(1 - s) + exp(3*a)*D0 + exp(2*a)*L0


class State:
    """The state on rows of sizes j d, as one list of waves for each level, exp(i pi n f), |n| <= M."""
    def __init__(self, K, lev, start, reach, fine=1):
        self.K, self.lev = K, lev; m = len(lev)//2
        M = self.M = int(.25*K/pi) + 44
        size = 2*M + 1; self.line = size + 4; self.pads = [i*self.line + j for i in range(2*m) for j in (0, 1, size + 2, size + 3)]
        n = 256
        while n < 4*M: n *= 2
        y, v = [0j]*(2*m*self.line), [0j]*(2*m*self.line)
        fs = [2*j/n for j in range(n)]
        vals = [start(f, K) for f in fs]
        rot = [[z.conjugate() for z in e] for e in EIG]
        for i, (k, b, _) in enumerate(lev):
            for out, part in ((y, 0), (v, 1)):
                g = fft([(rot[b][0]*x[part][k][0] + rot[b][1]*x[part][k][1]).conjugate()/n for x in vals])
                for l in range(-M, M + 1): out[i*self.line + 2 + l + M] = g[l % n].conjugate()
        self.k2 = [(pi*(j - M - 2))**2 for _ in range(2*m) for j in range(self.line)]
        self.en = [2*K*e for _, _, e in lev for _ in range(self.line)]
        self.d = 1.25/K/fine
        self.rows = {0: self.cutout(y)}
        for sg in (1, -1):
            top = sqrt(V(reach[sg] if sg > 0 else 0., 0.) + (pi*M/K)**2); n = int(math.ceil(reach[sg]/self.d))
            st = max(1, math.ceil(self.d*K*top*fine/STEPH)); st = st*fine if fine > 1 else st
            self.run(y, [sg*z for z in v], sg, self.d/st, st, n)
        self.used = {}; self.full = fine > 1             # full: the sums leave out no row

    def tail(self):
        """The waves at the edge of the list against the largest one, on each row that was asked, times the height of the packet there."""
        big = max(abs(z) for c in self.rows[0] for z in c)
        return max(h*abs(z) for j, h in self.used.items() for c in self.rows[j] for z in c[:2] + c[-2:])/big

    def cutout(self, y):
        L = self.line
        return [y[i*L + 2:(i + 1)*L - 2] for i in range(len(self.lev))]

    def rhs(self, a, y):
        K2 = self.K**2; e3 = exp(3*a); e6, e4 = K2*e3*e3, K2*exp(4*a)
        c0 = e6*U0 + e4*Q0 + K2*(e3*D0 + exp(2*a)*L0)
        up, up2 = complex(e6*U1/2, e4*Q0/2), complex(0, -e6*U2/2); dn, dn2 = up.conjugate(), up2.conjugate()
        p = [0j, 0j] + y + [0j, 0j]
        o = [-(c0 + k + e3*e)*u - up*b - up2*c - dn*f - dn2*g for k, e, u, c, b, f, g in zip(self.k2, self.en, y, p, p[1:], p[3:], p[4:])]
        for i in self.pads: o[i] = 0j
        return o

    def run(self, y, v, sg, H, st, n):
        rhs = lambda b, y: self.rhs(sg*b, y)
        ys, fs, sub = [y], [rhs(0., y)], 4
        h = H/sub
        for i in range(7*sub):
            b = i*h
            k1 = rhs(b, y)
            k2 = rhs(b + h/2, [p + h/2*q + h*h/8*r for p, q, r in zip(y, v, k1)])
            k3 = rhs(b + h, [p + h*q + h*h/2*r for p, q, r in zip(y, v, k2)])
            y = [p + h*q + h*h/6*(r + 2*s) for p, q, r, s in zip(y, v, k1, k2)]
            v = [q + h/6*(r + 4*s + t) for q, r, s, t in zip(v, k1, k2, k3)]
            if (i + 1) % sub == 0: ys.append(y); fs.append(rhs((i + 1)*h, y))
        for j in range(st, 8, st): self.rows[sg*(j//st)] = self.cutout(ys[j])
        c1, c2, c3, c4 = (H*H*b for b in BE[1:5]); fs = fs[1:]
        for j in range(8, st*n + 1):
            new = [2*(y7 - y6 + y1 - y2) + y5 + y3 - y0 + c1*(f7 + f1) + c2*(f6 + f2) + c3*(f5 + f3) + c4*f4
                   for y0, y1, y2, y3, y5, y6, y7, f1, f2, f3, f4, f5, f6, f7 in zip(*(ys[i] for i in (0, 1, 2, 3, 5, 6, 7)), *fs)]
            ys = ys[1:] + [new]; fs = fs[1:] + [rhs(j*H, new)]
            if j % st == 0: self.rows[sg*(j//st)] = self.cutout(new)


TW = {}
def fft(x):                                           # sum_j x_j exp(+2 pi i j l/n), n a power of two
    n = len(x)
    if n == 1: return x
    e, o = fft(x[::2]), fft(x[1::2])
    if n not in TW: TW[n] = [cexp(2j*pi*k/n) for k in range(n//2)]
    o = list(map(mul, TW[n], o))
    return [a + b for a, b in zip(e, o)] + [a - b for a, b in zip(e, o)]


# ---------------------------------------------------------------- histories and packets

def slope(y):
    """Hamilton's equations, the width, the number and the phase of the packet: Motion and Goes for timed V (content h) proper."""
    a, f, p, q, A, M11, M12, M22, c = y
    N = exp(-3*a); e3, e1, e_ = exp(3*a), exp(a), exp(-a)
    C, S, C2, S2 = math.cos(pi*f), math.sin(pi*f), math.cos(2*pi*f), math.sin(2*pi*f)
    u, uf, uff = U0 + U1*C + U2*S2, pi*(-U1*S + 2*U2*C2), -pi*pi*(U1*C + 4*U2*S2)
    r, rf, rff = Q0*(1 - S), -pi*Q0*C, pi*pi*Q0*S
    W = e3*u + e1*r + D0 + e_*L0                      # the lapse times the potential
    Wa, Waa = 3*e3*u + e1*r - e_*L0, 9*e3*u + e1*r + e_*L0
    Wf, Waf, Wff = e3*uf + e1*rf, 3*e3*uf + e1*rf, e3*uff + e1*rff
    k = N*(q*q - p*p)
    return (-N*p, N*q, -.5*(Wa - 3*k), -.5*Wf, .5*(k - W),
            -.5*(9*k + Waa) - 6*N*(p*M11 - q*M12) - N*(M12*M12 - M11*M11),
            -.5*Waf - 3*N*(p*M12 - q*M22) - N*(M12*M22 - M11*M12),
            -.5*Wff - N*(M22*M22 - M12*M12),
            (-.5*N*(M22 - M11) - 3*N*p)*c)


def history(a, f, p, q, sub=4):
    """The packet at the moments 0, SIG, 2 SIG, ... as long as the size is in the range."""
    y = (a, f, p, q, 0., 1j*CA, 0j, 1j, 1 + 0j); out = []; h = SIG/sub
    while abs(y[0]) <= EDGE and len(out) < 40:
        out.append(y)
        for _ in range(sub):
            k1 = slope(y); k2 = slope([x + h/2*k for x, k in zip(y, k1)]); k3 = slope([x + h/2*k for x, k in zip(y, k2)]); k4 = slope([x + h*k for x, k in zip(y, k3)])
            y = tuple(x + h/6*(b + 2*c + 2*d + e) for x, b, c, d, e in zip(y, k1, k2, k3, k4))
    return out


def width(y, K):
    M11, M12, M22 = y[5].imag, y[6].imag, y[7].imag
    return CUT*sqrt(M22/(M11*M22 - M12*M12)/K)


def reaches(K):
    """How far the sizes go that the packets touch, from a survey of histories."""
    lo = hi = 0.
    for sg in (1, -1):
        for f in range(-10, 10):
            for q in (-.25, 0., .25):
                v = V(-sg*SIDE, f/10) + q*q
                for e in (-RULE, 0., RULE):
                    for y in history(-sg*SIDE, f/10, -sg*sqrt(v + e*exp(-3*sg*SIDE)), q): x = width(y, K); lo = min(lo, y[0] - x); hi = max(hi, y[0] + x)
    return {1: hi*1.03, -1: -lo*1.03}


def told(st, y):
    """The state seen through the packet y: 16 numbers.  The integral over the field is done exactly for each wave."""
    K, d, M = st.K, st.d, st.M
    a, f, p, q, A, M11, M12, M22, c = y
    m11, m12, m22 = M11.conjugate(), M12.conjugate(), M22.conjugate()
    i11, i12, i22 = M11.imag, M12.imag, M22.imag; det = i11*i22 - i12*i12
    assert i11 > 0 and det > 0
    X = width(y, K); al = 1j*K*m22; ia = 1/(2*al); re = ia.real
    Z = CUT/sqrt(2*re)*1.1
    ro = st.rows; L = range(len(st.lev)); tot = [0j]*len(st.lev)
    quick = abs(p) + sqrt(V(a + X, 0.)) + CUT**2/(X*K) + .25   # the integrand turns at most by K quick per length
    hop = 1 if st.full else max(1, int(2*pi/quick/(K*d)))
    for j in range(math.ceil((a - X)/d), math.floor((a + X)/d) + 1, hop):
        x = j*d - a; b = K*(q + m12*x); Y = Z*sqrt(1 - min(1., (x/X)**2)) + 1
        mid = b.real - b.imag*ia.imag/re                   # the middle of the waves that count, in units of K
        n0, n1 = max(-M, math.ceil((mid - Y)/pi)), min(M, math.floor((mid + Y)/pi))
        u = -1j*K*(p*x + .5*m11*x*x) - b*b*ia
        g = 1j*pi*f + 2*b*pi*ia; h = pi*pi*ia
        W = [cexp(u + n*(g - n*h)) for n in range(n0, n1 + 1)]
        row = ro[j]; st.used[j] = max(st.used.get(j, 0.), exp(-.5*(CUT*x/X)**2)); lo, hi = n0 + M, n1 + M + 1
        for i in L: tot[i] += sum(map(mul, W, row[i][lo:hi]))
    z = (c*cexp(1j*K*A)).conjugate()*cmath.sqrt(2*pi/al)*d*hop
    return [z*t for t in tot]


def begin(st, a, f, ps, qs):
    """What the state says to all starts at one place that keep the rule exp(-3a) |-pa^2 + pf^2 + V| <= RULE: a list (weight, a, f, p, q)."""
    K, d, M = st.K, st.d, st.M; X = CUT/sqrt(K*CA); v = V(a, f); out = []
    js = range(math.ceil((a - X)/d), math.floor((a + X)/d) + 1); xs = [j*d - a for j in js]; g = [exp(-K*CA*x*x/2)*d*sqrt(2*pi/K) for x in xs]
    Z = CUT*sqrt(K) + 1; rows = [st.rows[j] for j in js]; wave = {}
    for q in qs:
        good = [p for p in ps if exp(-3*a)*abs(-p*p + q*q + v) <= RULE]
        if not good: continue
        n0, n1 = max(-M, math.ceil((K*q - Z)/pi)), min(M, math.floor((K*q + Z)/pi))
        W = [cexp(1j*pi*n*f - (pi*n - K*q)**2/(2*K)) for n in range(n0, n1 + 1)]; lo, hi = n0 + M, n1 + M + 1
        cols = [[sum(map(mul, W, r[i][lo:hi])) for r in rows] for i in range(len(st.lev))]
        for p in good:
            if p not in wave: wave[p] = [e*cexp(-1j*K*p*x) for x, e in zip(xs, g)]
            out.append((sum(abs(sum(map(mul, wave[p], c)))**2 for c in cols), a, f, p, q))
    return out


# ---------------------------------------------------------------- the starts at the size a = 0

def phase(f): return .03*math.sin(pi*f)               # S: slope at most .1


def noise(rnd, top=1):
    c = [complex(rnd.gauss(0, 1), rnd.gauss(0, 1)) for _ in range(2*top + 1)]
    return lambda f: sum(z*cexp(1j*pi*(i - top)*f) for i, z in enumerate(c))


def tilt(y, n): return lambda f: .18*y(f) + .12*n(f)


def make(kind):
    """The levels and start(f, K) = (Psi, its slope in a) at the size a = 0.  As in the theorem: exp(i K S) phi and i K exp(i K S) phi1."""
    rnd = random.Random({'set': 3, 'one level': 4, 'random': 5}[kind]); n = 1 if kind == 'one level' else m
    y = [[noise(rnd) for _ in (0, 1)] for _ in range(n if kind == 'random' else 1)]; z = [[tilt(f, noise(rnd)) for f in r] for r in y]      # so that growing and shrinking histories weigh about the same
    if kind == 'set': y, z = y*n, z*n                 # all levels of the clock equally strong: it shows 0 at the size a = 0
    def start(f, K):
        e = cexp(1j*K*phase(f))
        p, q = [[e*x(f) for x in r] for r in y[:1 if kind == 'set' else n]], [[1j*K*e*x(f) for x in r] for r in z[:1 if kind == 'set' else n]]
        return (p*n, q*n) if kind == 'set' else (p, q)
    return levels(n), start


# ---------------------------------------------------------------- the test

def draw(st, rnd, side, places, n):
    """n starts at the size `side`, growing if side < 0 and shrinking if side > 0, drawn with chances in proportion to their weight.
    Returns them and the whole weight of the starts at these places."""
    K = st.K; rK = sqrt(K); step = pi/(2*R*K); hop = max(1, round(.8/rK/step))*step
    nf = int(rK); off = rnd.random(); pick = [int((i + off)/places*2*nf) - nf for i in range(places)]
    top = int(.35/hop); ptop = int(1.7/hop); sg = 1 if side > 0 else -1
    S = [s for j in pick for s in begin(st, side, j/rK, [sg*i*hop for i in range(1, ptop + 1)], [i*hop for i in range(-top, top + 1)])]
    W = sum(s[0] for s in S); out = []; t = rnd.random(); acc = 0.
    for s in S:
        acc += s[0]*n/W
        while len(out) < acc - t: out.append(s)
    return out, W


def follow(st, S, W):
    """Each start: (weight, growing, relative error against Schroedinger's equation, contents at all its moments), contents divided by the first size."""
    X, seen = [], {}
    for s in S:
        if s not in seen:
            x = [told(st, y) for y in history(*s[1:])]; n = sqrt(sum(abs(z)**2 for z in x[0])); x = [[z/n for z in v] for v in x]
            assert abs(n*n/s[0] - 1) < .01             # two ways to compute the first answer
            err = max(sqrt(sum(abs(b - a*cexp(-1j*e*i*SIG))**2 for a, b, (_, _, e) in zip(x[0], v, st.lev))) for i, v in enumerate(x))
            seen[s] = (W/len(S), s[3] < 0, err, x)
        X.append(seen[s])
    return X


def outer(vs):
    """sum of c |v><v|"""
    return [[sum(c*v[i]*v[j].conjugate() for c, v in vs) for j in (0, 1)] for i in (0, 1)]


def trace(r): return (r[0][0] + r[1][1]).real


def law(F, b, k, lev):
    """R(b) and R(b+u), summed over the histories F and all their moments, u = k SIG."""
    u = k*SIG; m = len(lev)//2; ph = [cexp(-1j*u*(-(m - 1)*w/2 + e)) for e in (GAM, -GAM)]
    r0, r1, first, last = [], [], [], []; err = eta = whole = 0.
    for c, _, e, x in F:
        v0 = [(c, hand(b, z)) for z in x]; v1 = [(c, hand(b + u, z)) for z in x]
        r0 += v0; r1 += v1; first += v1[:k]; last += v0[-k:]
        for (_, p), (_, q) in zip(v0, v1[k:]):
            g = sqrt(sum(abs(y - z*t)**2 for y, z, t in zip(q, p, ph))); err += c*(g*g + 2*g*sqrt(abs(p[0])**2 + abs(p[1])**2))
        whole += c*len(x); eta += 4*e*(1 + 2*e)*c*len(x)
    r0, r1, first, last = map(outer, (r0, r1, first, last)); sub = lambda p, q: [[y - z for y, z in zip(a, b)] for a, b in zip(p, q)]
    return dict(ask=trace(r0), ask1=trace(r1), dist=tracenorm(r1, go(u, r0)), ends=trace(first) + trace(last), err=err, eta=eta, whole=whole, rest=tracenorm(sub(r1, first), go(u, sub(r0, last))),
                off=tracenorm(r1, go(u, r0, .8)), still=tracenorm(r1, r0), R=r0)


MARKS = (-.25, -.125, 0.)
GROUPS = (('growing', lambda g: g), ('shrinking', lambda g: not g), ('both', lambda g: True))
KS = (300, 600, 1000)


def tied(F, s, lev):
    """The old comparison: the mark b + s is asked at the moment s, the mark b at the moment 0.  Distance added over m marks / whole weight."""
    m = len(lev)//2; i = round(s/SIG); d = 0.
    for j in range(m):
        b = 2*pi*j/(m*w); d += tracenorm(outer([(c, hand(b + s, x[i])) for c, _, _, x in F]), go(s, outer([(c, hand(b, x[0])) for c, _, _, x in F])))
    return d/sum(c for c, *_ in F)


def accuracy(K=300):
    """Largest change of an answer, against the largest answer, if all steps are halved (the clock with one level)."""
    lev, start = make('one level'); v = []
    for fine in (1, 2):
        st = State(K, lev, start, reaches(K), fine)
        v.append([z for f in (-.7, -.2, .3, .8) for sg in (1, -1) for y in history(sg*SIDE, f, sg*sqrt(V(sg*SIDE, f)), .05)[::3] for z in told(st, y)])
    return max(abs(a - b) for a, b in zip(*v))/max(map(abs, v[0]))


def case(kind, K, n):
    lev, start = make(kind); st = State(K, lev, start, reaches(K)); rnd = random.Random(K)
    X = [x for side in (-SIDE, SIDE) for x in follow(st, *draw(st, rnd, side, 12, n))]; assert st.tail() < 1e-3, st.tail()
    G = [x for x in X if x[2] <= ETA]; total = sum(x[0] for x in X); res = {}
    few, many = min(len(x[3]) for x in G), max(len(x[3]) for x in G); assert few > 2*STEP
    print('%-9s K = %4d   good %.3f of the weight, growing %.2f of it; error of a history: median %.3f; %d to %d moments' % (
        kind, K, sum(x[0] for x in G)/total, sum(x[0] for x in G if x[1])/sum(x[0] for x in G), sorted(x[2] for x in X)[len(X)//2], few, many))
    for name, sel in GROUPS:
        F = [x for x in G if sel(x[1])]; O = [law(F, b, STEP, lev) for b in MARKS]
        for o in O:                                    # the theorem, for each mark: with the error measured along each history, and with eta
            assert o['dist'] <= o['ends'] + o['err'] + 1e-9*o['ask'] and o['dist'] <= o['ends'] + o['eta']
        ask = sum(o['ask'] for o in O); res[name] = {q: sum(o[q] for o in O)/ask for q in ('dist', 'ends', 'err', 'rest', 'off', 'still', 'eta')}
        res[name]['share'] = ask/sum(o['whole'] for o in O); res[name]['tied'] = tied(F, .5, lev)
        print('    %-9s  ' % name + '%.3f  |  %.4f   %.4f   %.4f  |  %.4f   |  %.4f   %.4f' % tuple(res[name][q] for q in ('share', 'dist', 'ends', 'err', 'rest', 'off', 'still')), flush=True)
    if len(lev) > 2:                                   # m marks account for all there is
        assert abs(sum(trace(law(G, 2*pi*j/(m*w), STEP, lev)['R']) for j in range(m))/sum(c*abs(z)**2 for c, _, _, x in G for v in x for z in v) - 1) < 1e-9
    res['R'] = [law(G, b, STEP, lev) for b in BS]
    return res


BS = [-.5 + .125*i for i in range(9)]


def main():
    t0 = time.time(); e = accuracy(); print('numerical error at K = 300: %.0e of the largest answer\n' % e); assert e < 2e-3
    print('R(b) = sum over the good histories and all their moments, at the mark b.  All in parts of tr R(b), three marks b added, u = %.2f' % (STEP*SIG))
    print('               asked  |     the law: distance <=       | distance  |  controls: distance')
    print('               /whole |  distance   ends    + errors   | without   |  g 20 %    rest not')
    print('                      |                                | the ends  |  too small moved')
    res = {('set', K): case('set', K, 72) for K in KS}
    res['one level'] = case('one level', 600, 72); res['random'] = case('random', 300, 36)
    top = res['set', KS[-1]]
    print('\nWhat the clock shows, and how far the rest has moved by its own law since the mark 0 (both, mod %.2f)' % (pi/GAM))
    print('mark b                 ' + ' '.join('%6.3f' % b for b in BS)); ang = {}
    for name, o in (('set, K = %d' % KS[-1], top), ('one level', res['one level']), ('random', res['random'])):
        z = [q['R'][0][1] for q in o['R']]; ang[name[:3]] = [round(-cmath.phase(x/z[4])/(2*GAM), 9) + 0. for x in z]
        print('%-12s share     ' % name + ' '.join('%6.3f' % (q['ask']/q['whole']) for q in o['R'])); print('             moved     ' + ' '.join('%6.3f' % x for x in ang[name[:3]]))
    print('\nThe part of the distance that does not come from the ends, and its power of K from %d to %d (clock set)' % (KS[0], KS[-1]))
    for n, _ in GROUPS:
        v = [res['set', K][n]['rest'] for K in KS]; p = math.log(v[0]/v[-1])/math.log(KS[-1]/KS[0]); print('  %-10s' % n + '  '.join('%.4f' % x for x in v) + '    K^-%.2f' % p)
        assert v[0] > v[1] > v[2] and p > .5, (n, v, p)
        for K in KS: o = res['set', K][n]; assert o['dist'] < .03 and o['ends'] < .05 and min(o['off'], o['still']) > 5*o['dist'], (n, K, o)   # the clock tells the time
        o = res['one level'][n]; assert o['still'] < 1e-12 and o['ends'] > .3 and o['dist'] > .04, (n, o)      # nothing changes with the mark
        assert res['random'][n]['ends'] > .25, n
    assert all(abs(x - b) < .01 for x, b in zip(ang['set'][2:7], BS[2:7]))
    print('Old comparison, mark tied to the moment .5, clock set, both, K = %s: ' % (KS,) + '  '.join('%.4f' % res['set', K]['both']['tied'] for K in KS))
    print('The term 4 eta (1 + 2 eta) of the theorem, with the eta of each history, clock set, both: ' + '  '.join('%.1f' % res['set', K]['both']['eta'] for K in KS))
    print('all checks passed'); print('%.0f s' % (time.time() - t0), file=sys.stderr)


if __name__ == '__main__': main()
