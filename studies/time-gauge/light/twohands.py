"""One atom and two waves of light with different rates in one exact unchanging state.
The atom has the levels 0 and 0.8. The waves have the frequencies 1 and 0.618 and act on it with the strengths 0.2 and 0.15.
Both waves are asked for a phase. Then both hands go on together, each at the rate of its wave, for many rounds.
The state of the atom that the answers leave is compared with the solution of Schroedinger's equation in both classical waves."""
import math, cmath, random
OM, F, K, A, B = 0.8, 1.0, 0.618, 0.2, 0.15
def unchanging(n0, w):
    """the state with one exact energy near n0 quanta in each wave; n0-w ... n0+w quanta are kept"""
    m = 2*w+1; size = 2*m*m; l, k = A/math.sqrt(n0), B/math.sqrt(n0); rows = [dict() for _ in range(size)]
    at = lambda i, j, s: 2*(i*m+j)+s
    for i in range(m):
        for j in range(m):
            for s in (0, 1):
                r = rows[at(i, j, s)]; r[at(i, j, s)] = F*(i-w)+K*(j-w)+OM*s
                for a, b, x in ((1, 0, l*math.sqrt(n0-w+i+1)), (-1, 0, l*math.sqrt(n0-w+i)), (0, 1, k*math.sqrt(n0-w+j+1)), (0, -1, k*math.sqrt(n0-w+j))):
                    if 0 <= i+a < m and 0 <= j+b < m: r[at(i+a, j+b, 1-s)] = x
    times = lambda v: [sum(x*v[c] for c, x in r.items()) for r in rows]
    def solve(e, v):
        band = 2*m+1; M = [[0.0]*(3*band+2) for _ in range(size)]; v = v[:]      # M[r][c-r+band]
        for r in range(size):
            for c, x in rows[r].items(): M[r][c-r+band] = x
            M[r][band] -= e
        for c in range(size):
            last = min(size, c+band+1); p = max(range(c, last), key=lambda r: abs(M[r][c-r+band]))
            if p != c:
                x = [M[c][band+q] for q in range(2*band+1)]; y = [M[p][c-p+band+q] for q in range(2*band+1)]
                for q in range(2*band+1): M[c][band+q] = y[q]; M[p][c-p+band+q] = x[q]
                v[c], v[p] = v[p], v[c]
            head = M[c][band:band+2*band+1]
            for r in range(c+1, last):
                o = c-r+band; g = M[r][o]/head[0]
                if g:
                    R = M[r]; R[o:o+2*band+1] = [a-g*b for a, b in zip(R[o:o+2*band+1], head)]; v[r] -= g*v[c]
        for r in range(size-1, -1, -1):
            n = min(size-1-r, 2*band); v[r] = (v[r]-sum(a*b for a, b in zip(M[r][band+1:band+1+n], v[r+1:r+1+n])))/M[r][band]
        return v
    v = [0.0]*size; v[at(w, w, 0)] = 1.0; e = -0.02
    for _ in range(6):
        v = solve(e, v); n = math.sqrt(sum(x*x for x in v)); v = [x/n for x in v]; u = times(v); e = sum(a*b for a, b in zip(u, v))
        if math.sqrt(sum((a-e*b)**2 for a, b in zip(u, v))) < 1e-11: break
    rest = math.sqrt(sum((a-e*b)**2 for a, b in zip(u, v))); assert rest < 1e-10, rest
    edge = sum(v[at(i, j, s)]**2 for i in range(m) for j in range(m) for s in (0, 1) if i in (0, m-1) or j in (0, m-1)); assert edge < 1e-9, edge
    return v, e, m, l, k
def run(n0, w, rounds):
    v, e, m, l, k = unchanging(n0, w); c = n0-w; rng = random.Random(1)
    def shown(x, y):
        """the state of the atom if the hands are found at the angles x and y; counted from the middle of the block"""
        X = [cmath.exp(1j*(i-w)*x) for i in range(m)]; Y = [cmath.exp(1j*(j-w)*y) for j in range(m)]
        return [sum(X[i]*sum(Y[j]*v[2*(i*m+j)+s] for j in range(m)) for i in range(m)) for s in (0, 1)]
    def slope(t, z, x, y):
        g = 2*l*math.sqrt(c)*math.cos(x+F*t)+2*k*math.sqrt(c)*math.cos(y+K*t); return -1j*g*z[1], -1j*(OM*z[1]+g*z[0])
    out = {r: [0.0, 0.0] for r in rounds}; places = [(rng.randrange(m), rng.randrange(m)) for _ in range(6)]; steps = 160; move = 0.0
    for p, q in places:
        x, y = 2*math.pi*p/m, 2*math.pi*q/m; z = start = shown(x, y); h = 2*math.pi/F/steps; t = 0.0; one = None
        for n in range(1, max(rounds)*steps+1):
            a = slope(t, z, x, y); b = slope(t+h/2, [z[i]+h/2*a[i] for i in (0, 1)], x, y); d = slope(t+h/2, [z[i]+h/2*b[i] for i in (0, 1)], x, y); f = slope(t+h, [z[i]+h*d[i] for i in (0, 1)], x, y)
            z = [z[i]+h/6*(a[i]+2*b[i]+2*d[i]+f[i]) for i in (0, 1)]; t = n*h
            if n % steps == 0 and n//steps in out:
                s = [cmath.exp(-1j*e*t)*u for u in shown(x+F*t, y+K*t)]; o = out[n//steps]
                o[0] += sum(abs(s[i]-z[i])**2 for i in (0, 1))/len(places)
                o[1] += (abs(abs(s[0])**2-abs(start[0])**2)+abs(abs(s[1])**2-abs(start[1])**2))/2/len(places)
    return l, out
if __name__ == "__main__":
    last = None
    for n0 in (400, 1600, 6400, 25600):
        l, out = run(n0, 10, (1, 5, 20)); print("quanta %6d, strength of one %.5f:" % (n0, l), ", ".join("after %2d rounds error %.5f, change of the atom since the start %.2f" % (r, math.sqrt(a), b) for r, (a, b) in out.items()))
        err = math.sqrt(out[20][0]); assert last is None or err < last/3.5; last = err
        assert out[20][1] > 0.05
