"""Which share of the starts fails, and a state that grows instead of swinging, in which all fail.
One heavy variable q, a content with two levels.  Floating point, standard library only.
    python3 growing.py          (about 5 s)

Equation:  K^-2 Psi'' = V(q) Psi + 2 K^-1 h(q) Psi,  Hamilton's function  ham = k^2 + V,  histories move with ham/2.
Starts: places m/sqrt K in k0 = [.5, 1], momenta n pi/(2 R K), packet exp(iK(k x + i x^2/2)) cut at R = .25.
Weight of a start = |told(0)|^2.  The weight of ALL momenta at a place is 4R * integral |gauss cut Psi|^2 (Parseval), exact.
Good start: |ham| <= delta, tube inside B, and |told(s) - phi(s)| <= eta |told(0)| at s = T/4 .. T, phi' = -i h(q(s)) phi.
Everything else at places in k0 counts as not good.  Two shares are printed:
    of B  = weight not good / integral over B of |Psi|^2        (what the theorem bounds)
    of k0 = weight not good / weight of all starts with a place in k0
"""
import cmath, math, random, time
R, T, DELTA, ETA = .25, .3, .3, .1
K0LO, K0HI = .5, 1.0

def h(q):
    z, x, y = 1.5 + q, 1.2*math.cos(3*q), .8*math.sin(2*q)
    return (z, complex(x, -y), complex(x, y), -z)          # h00 h01 h10 h11, self-adjoint

def solve(K, V, lo, hi, y0):
    """RK4 for (Psi, Psi'/K); returns spacing d and the lists of Psi and Psi'/K on lo + j d."""
    d = .5/K; m = 10; dq = d/m
    def f(q, y):
        v = V(q)[0]; a, b, c, e = h(q)
        return (K*y[2], K*y[3], K*v*y[0] + 2*(a*y[0] + b*y[1]), K*v*y[1] + 2*(c*y[0] + e*y[1]))
    n = int(round((hi - lo)/d)); y = y0; out = [y]; q = lo
    for _ in range(n):
        for _ in range(m):
            k1 = f(q, y); k2 = f(q + dq/2, tuple(a + dq/2*b for a, b in zip(y, k1)))
            k3 = f(q + dq/2, tuple(a + dq/2*b for a, b in zip(y, k2))); k4 = f(q + dq, tuple(a + dq*b for a, b in zip(y, k3)))
            y = tuple(a + dq/6*(b + 2*c + 2*e + g) for a, b, c, e, g in zip(y, k1, k2, k3, k4)); q += dq
        out.append(y)
    return d, out

def cut(r):
    rim = max(2*r/R**2 - 1, 0.); return max(1 - rim**3, 0.)**3

def told(K, lo, d, psi, q, p, M, c, A):
    rc = min(R, 7.5/math.sqrt(K*M.imag)); j0 = int(math.ceil((q - rc - lo)/d)); j1 = int(math.floor((q + rc - lo)/d))
    s0 = s1 = 0j; cc = c.conjugate(); Mc = M.conjugate()
    for j in range(j0, j1 + 1):
        x = lo + j*d - q
        w = cmath.exp(-1j*K*(A + p*x + .5*Mc*x*x))*cut(x*x)
        s0 += w*psi[j][0]; s1 += w*psi[j][1]
    return (cc*s0*d, cc*s1*d)

def history(V, q, p, steps=12):
    """Packet and content along the history; the content as a 2x2 matrix U with U(0) = 1.  States at steps/4 .. steps."""
    def f(y):
        q, p, M, c, A, u00, u01, u10, u11 = y; v, v1, v2 = V(q); a, b, cc, e = h(q)
        return (p, -.5*v1, -M*M - .5*v2, -.5*M*c, .5*p*p - .5*v, -1j*(a*u00 + b*u10), -1j*(a*u01 + b*u11), -1j*(cc*u00 + e*u10), -1j*(cc*u01 + e*u11))
    y = (q, p, 1j, 1 + 0j, 0., 1 + 0j, 0j, 0j, 1 + 0j); dt = T/steps; out = []
    for i in range(steps):
        k1 = f(y); k2 = f(tuple(a + dt/2*b for a, b in zip(y, k1))); k3 = f(tuple(a + dt/2*b for a, b in zip(y, k2))); k4 = f(tuple(a + dt*b for a, b in zip(y, k3)))
        y = tuple(a + dt/6*(b + 2*c + 2*e + g) for a, b, c, e, g in zip(y, k1, k2, k3, k4))
        if (i + 1) % (steps//4) == 0: out.append(y)
    return out

def norm2(v): return abs(v[0])**2 + abs(v[1])**2

def run(name, K, V, lo, hi, y0, Blo, Bhi):
    d, sol = solve(K, V, lo, hi, y0); psi = [(y[0], y[1]) for y in sol]
    scale = max(norm2(v) for v in psi)**-.5; psi = [(a*scale, b*scale) for a, b in psi]; sol = [tuple(a*scale for a in y) for y in sol]
    idx = lambda q: int(round((q - lo)/d))
    intB = d*sum(norm2(psi[j]) for j in range(idx(Blo), idx(Bhi) + 1))
    j0, j1 = idx(K0LO - R), idx(K0HI + R)
    P2 = sum(abs(sol[j][2])**2 + abs(sol[j][3])**2 for j in range(j0, j1 + 1))/sum(norm2(psi[j]) for j in range(j0, j1 + 1))
    rK = math.sqrt(K); total = good = frozen_good = near_w = 0.
    for m in range(int(math.ceil(K0LO*rK)), int(math.floor(K0HI*rK)) + 1):
        a = m/rK; ja = idx(a); n = int(R/d)
        total += 4*R*d*sum(math.exp(-K*(j*d)**2)*cut((j*d)**2)**2*norm2(psi[ja + j]) for j in range(-n, n + 1))
        v = V(a)[0]; dk = math.pi/(2*R*K); starts = []
        for nk in range(-int(3/dk), int(3/dk) + 1):
            k = nk*dk
            if abs(k*k + v) <= DELTA:
                x0 = told(K, lo, d, psi, a, k, 1j, 1 + 0j, 0.); starts.append((norm2(x0), k, x0))
        starts.sort(reverse=True); w_all = sum(s[0] for s in starts); near_w += w_all; seen = 0.
        for w, k, x0 in starts:
            if seen > .999*w_all: break                     # the rest counts as not good
            seen += w; ok = fr = True
            for (q, p, M, c, A, u00, u01, u10, u11) in history(V, a, k):
                if q - R < Blo or q + R > Bhi: ok = fr = False; break
                x = told(K, lo, d, psi, q, p, M, c, A)
                phi = (u00*x0[0] + u01*x0[1], u10*x0[0] + u11*x0[1])
                if norm2((x[0] - phi[0], x[1] - phi[1])) > ETA**2*w: ok = False
                if norm2((x[0] - x0[0], x[1] - x0[1])) > ETA**2*w: fr = False
            if ok: good += w
            if fr: frozen_good += w
    bad = total - good; OUT[name, K] = bad/total, (total - frozen_good)/total, math.sqrt(P2)
    print(f"{name:9s} K={K:4d}  P={math.sqrt(P2):5.2f}  starts in k0 / B: {total/intB:8.1e}   off the rule, of k0: {1 - near_w/total:6.3f}   "
          f"not good: of B {bad/intB:8.1e}, of k0 {bad/total:6.3f}   frozen content, of k0: {(total - frozen_good)/total:5.3f}", flush=True)

OUT = {}
random.seed(7)
rnd = lambda: complex(random.gauss(0, 1), random.gauss(0, 1))
t0 = time.time()
Vosc = lambda q: (-(1.2 + .4*q), -.4, 0.)                   # allowed everywhere
Vexp = lambda q: (.25 + .05*q, .05, 0.)                     # forbidden everywhere: the state grows like exp(K q / 2)
Vturn = lambda q: (-2*(q - .3), -2., 0.)                    # turning point at q = .3, outside k0 and inside B
y_rand = (rnd(), rnd(), rnd(), rnd())
for K in (50, 100, 200, 400, 800): run("random", K, Vosc, -.3, 1.8, y_rand, -.2, 1.7)
y_turn = (0j, 0j, rnd(), rnd())                             # zero at the left end: the part that falls into the forbidden region
for K in (50, 100, 200, 400, 800): run("standing", K, Vturn, -.1, 1.8, y_turn, -.1, 1.7)
for K in (50, 100, 200, 400): run("growing", K, Vexp, -.3, 1.8, tuple(a*math.exp(-.6*K) for a in y_rand), -.2, 1.7)
for name in ("random", "standing"):
    s = [OUT[name, K][0] for K in (50, 100, 200, 400, 800)]
    assert all(b < .6*a for a, b in zip(s, s[1:])) and s[-1] < .005, s      # the share falls, below 1/200 at K = 800
assert all(OUT["growing", K][0] > .999 and OUT["growing", K][2] < .7 for K in (50, 100, 200, 400))   # bounded momenta, and nothing is good
assert all(v[1] > .98 for v in OUT.values())                                # a content that stays as it was is refused everywhere
print(f"all checks passed  ({time.time() - t0:.0f} s)")
