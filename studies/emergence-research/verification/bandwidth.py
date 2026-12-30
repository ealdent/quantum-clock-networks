"""Reproduce the spectral-width curve in BANDWIDTH.md; all widths in radians."""
from dataclasses import dataclass
from functools import lru_cache
from math import pi, sin, cos, tan, atan
import numpy as np
import mpmath as mp
from scipy.optimize import brentq, linprog

ZERO = 1e-12


@dataclass
class Law:
    x: np.ndarray
    q: np.ndarray
    T: float  # S/M
    A: float
    D: float

    @property
    def threshold(self):
        return 1-self.A/self.T**2

    def slack(self, x):
        return x*(2*self.T-x)-self.A*(1-np.cos(x))-self.D*np.sin(x)

    def check(self, width, lp=False):
        assert min(self.x) >= -ZERO and max(self.x) < width+ZERO
        assert min(self.q) > -ZERO and abs(sum(self.q)-1)<ZERO
        assert abs(self.q@np.exp(1j*self.x)) < 3e-11
        assert abs(self.q@self.x**2-self.A) < 3e-10
        assert abs(self.T*(self.q@self.x)-self.A) < 3e-10
        assert max(abs(self.slack(self.x))) < 3e-10
        grid = np.linspace(0, width, 8001)
        assert min(self.slack(grid)) > -3e-10
        if lp:
            # A separate linear optimization. All analytic contact points are
            # included as well as a uniform grid to avoid discretization loss.
            y = np.r_[grid[::5],self.x]
            a = np.stack([np.ones_like(y),np.cos(y),np.sin(y)])
            cost = y*(2*self.T-y)
            res = linprog(cost,A_eq=a,b_eq=[1,0,0],method="highs",
                          options={'dual_feasibility_tolerance':1e-9,
                                   'primal_feasibility_tolerance':1e-9})
            assert res.success and abs(res.fun-self.A) < 3e-7


def zero(f, left, right):
    return brentq(f, left, right, xtol=2e-15, rtol=1e-15)


@dataclass
class Arc:
    n: int
    v: float

    def __post_init__(self):
        a = self.n*pi
        v = self.v
        self.T = t = a+pi+v
        self.u = u = zero(lambda z: 2*(a+z)*(cos(z)+cos(v)) -
                          (t-a-z)*(t+a+z)*sin(z), 0, pi/3)
        self.d = d = a+u
        self.r = d/t
        self.k = sin(v)/sin(u)
        self.L = tan(v)/tan(u)
        self.R = 2*d/sin(u)

    def law(self):
        t,d,v,u = self.T,self.d,self.v,self.u
        e = cos(u)/(cos(u)+cos(v))
        j = 1-e
        E = (e+self.r**2*j)/(1+self.r*self.k)
        I = self.k*E
        x = np.array([0.,t-d,t+d,2*t])
        q = np.array([e+E,j+I,j-I,e-E])/2
        keep = abs(q)>1e-13
        return Law(x[keep],q[keep],t,self.R*cos(v),-self.R*sin(v))


@lru_cache(None)
def edges(n):
    def f(v):
        z = Arc(n,v)
        return z.L-z.r
    def g(v):
        z = Arc(n,v)
        return z.L-1-z.r*(1-z.r)*z.k
    a = Arc(n,zero(f,0,pi/2))
    b = Arc(n,zero(g,0,pi/2))
    return a.T+a.d,2*a.T,2*b.T,a,b


def rising(width):
    # Handle the collinear phasors separately.
    b = width%(2*pi)
    if abs(b-pi)<1e-10:
        return Law(np.array([0.,pi,width]),
                   np.array([.5,width/(2*(width+pi)),pi/(2*(width+pi))]),
                   (width+pi)/2, width*pi/2,pi-width)
    lo,hi = (pi,pi+b) if b < pi else (b-pi,pi)
    def law(a):
        p = np.array([sin(a-b),sin(b),-sin(a)])
        p /= sum(p)
        x = np.array([0.,a,width])
        S = p@x**2
        T = S/(p@x)
        D = (2*T-2*a-S*sin(a))*cos(a)+(a*(2*T-a)-S*(1-cos(a)))*sin(a)
        return Law(x,p,T,S,D)
    def derivative(a):
        z = law(a)
        return (2*z.T-2*a)*sin(a)-a*(2*z.T-a)*cos(a)-z.A*(1-cos(a))
    # Near odd multiples the optimum is next to the collinear endpoint.
    # Include geometrically spaced brackets as well as regular ones.
    scale = np.geomspace(1e-8, 1., 90)
    grid = np.unique(np.r_[np.linspace(lo,hi,201), lo+(hi-lo)*scale,
                           hi-(hi-lo)*scale])
    f = np.array([derivative(a) for a in grid])
    candidates = [lo,hi]
    for i in np.where(f[:-1]*f[1:]<=0)[0]:
        candidates.append(zero(derivative,grid[i],grid[i+1]))
    best = max(map(law,candidates),key=lambda z:z.threshold)
    # A rounded coordinate within a few ulps of pi can give large relative
    # errors in sin(a). Refine both the coordinate and the small weight.
    if max(abs(best.slack(best.x))) < 1e-11:
        return best
    with mp.workdps(55):
        W = mp.mpf(width)
        def state(a):
            p = [mp.sin(a-W),mp.sin(W),-mp.sin(a)]
            p = [z/sum(p) for z in p]
            S = p[1]*a*a + p[2]*W*W
            T = S/(p[1]*a+p[2]*W)
            return p,T,S
        def slope(a):
            _,T,S = state(a)
            return (2*T-2*a)*mp.sin(a)-a*(2*T-a)*mp.cos(a)-S*(1-mp.cos(a))
        a = mp.findroot(slope,mp.mpf(float(best.x[1])),solver='newton')
        p,T,S = state(a)
        D = (2*T-2*a-S*mp.sin(a))*mp.cos(a)+(a*(2*T-a)-S*(1-mp.cos(a)))*mp.sin(a)
        return Law(np.array([0.,float(a),width]),np.array(p,dtype=float),float(T),float(S),float(D))


def solve(width):
    if width < pi:
        raise ValueError('Null signal is impossible.')
    if width <= 2*pi:
        return Law(np.array([0.,pi]),np.array([.5,.5]),pi,pi**2/2,0.)
    n = int(width/(2*pi))
    for i in range(max(1,n-1), n+1):
        L, U, C, arc, _ = edges(i)
        if L <= width <= U:
            return arc.law()
        if U < width <= C:
            return Arc(i,width/2-(i+1)*pi).law()
    return rising(width)


def scan():
    tested = 0
    nlp = 0
    for n in range(1,13):
        L,U,C,a,b = edges(n)
        assert (2*n+1)*pi < L < U-2*pi/3 and U < C < (2*n+3)*pi
        assert a.v < a.u and b.u < b.v
        assert len(a.law().x) == len(b.law().x) == 3
        assert len(solve((U+C)/2).x) == 4
        if n < 5:
            print(f'{n:2d} {L:.10f} {U:.10f} {C:.10f} {a.law().threshold:.10f}')
        widths = [L,U,C,(2*n+1)*pi,(2*n+2)*pi]
        for l,h in ((edges(n-1)[2] if n>1 else 2*pi,L),(L,U),(U,C)):
            widths.extend(np.linspace(l,h,15)[1:-1])
        values = []
        for w in sorted(widths):
            z = solve(w)
            do_lp = tested % 11 == 0
            z.check(w,lp=do_lp)
            values.append(z.threshold)
            tested += 1
            nlp += int(do_lp)
        assert min(np.diff(values))>-1e-11
    for n in [100,1000,10000]:
        L,U,C,a,b = edges(n)
        assert abs(a.v-atan(2/pi)) < 1/n
        assert abs(b.v-atan(2/pi)) < 1/n
        assert 0 < C-U < 3/n
    print(f'{tested} continuous-formula cases, {nlp} separate grid LP checks.')


if __name__ == '__main__':
    scan()
