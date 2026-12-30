"""Independent checks for ORIGIN and HIDDEN-LINE.

Use exact arithmetic for (15). Also build full projective realizations in
energy coordinates, including all completions at the endpoints, and test
random stationary and degenerate examples. Run without -O.
"""
from math import pi, sqrt
import numpy as np
import sympy as s

if not __debug__:
    raise RuntimeError("Use python without optimization")

rng = np.random.default_rng(211935)


def check(x, y, tol=2e-9):
    assert np.max(abs(np.asarray(x)-np.asarray(y))) < tol, (x, y)


def square(v):
    return v @ v.T


def skew(x, y):
    return y @ x.T - x @ y.T


def exact():
    g, x, j, y, k, e = [s.eye(6).col(i) for i in range(6)]
    p = s.Rational(1, 2)
    v = p*g + (x+y)/s.sqrt(8)
    b = j/2
    u = b+p*e
    P = (square(v)+square(u))/p
    D = s.sqrt(2)*skew(x,j)
    L = D + skew(e, -g+(x-y)/s.sqrt(2))
    A = P[:5,:5]
    assert P*P == P and A-A*A == square(b)[:5,:5]
    assert L*P == P*L and L*g == e
    t = s.Symbol("t")
    assert s.factor(L.charpoly(t).as_expr()) == t**2*(t**2+1)*(t**2+3)
    G = s.eye(6) - s.I*L/2
    a = (G[:5,:5].inv()*G[:5,5]).col_join(s.zeros(1, 1))
    z = e-a
    q = s.simplify((z.H*G*z)[0])
    assert q == s.Rational(3,8)
    R = square(g)+square(e)-skew(x,j)+skew(y,k)
    vi = R*v
    gamma = (b.T*vi)[0]
    assert gamma == -s.sqrt(2)/8
    X = R.T*((P*vi) - gamma*e + gamma*a)
    r = s.Symbol("r", real=True)
    W = X+gamma*s.I*r/q*z
    f = s.expand_complex((W.H*G*P*W)[0]).expand()
    h = s.expand(f+gamma**2*(q-r**2/q))
    assert f == s.Rational(45,512)-s.sqrt(2)*r/64+r**2/48
    assert h == s.Rational(51,512)-s.sqrt(2)*r/64-r**2/16
    assert s.diff(f,r).subs(r,q) < 0
    assert f.subs(r,q) == (93-6*s.sqrt(2))/1024
    assert s.diff(h,r).subs(r,-s.sqrt(2)/8) == 0
    assert h.subs(r,-s.sqrt(2)/8) == s.Rational(13,128)
    print("PASS exact two-plane projection, characteristic polynomial, quadratics and endpoints.")


class Model:
    def __init__(self, p, weights, rho):
        self.n = n = len(weights)
        self.p = p
        self.w = np.array(weights)
        self.rho = np.array(rho)
        self.omega = np.arange(1, 2*n, 2)
        check(sum(weights), p*(1-p))
        check(sum(self.rho**2*self.w), p*(1-p))
        self.g = g = np.eye(2*n+1)[0]
        self.J = J = np.zeros((n,len(g),len(g)))
        for i in range(n):
            J[i,2*i+2,2*i+1] = 1
            J[i,2*i+1,2*i+2] = -1
        self.D = D = sum(a*z for a,z in zip(rho,J))
        self.v = v = p*g.copy()
        v[1::2] = np.sqrt(weights)
        self.b = b = D@v
        self.A = A = (np.outer(v,v)+np.outer(b,b))/p
        self.P = np.block([[A,b[:,None]],[b[None,:],np.array([[p]])]])
        # Solve for the last column of the skew extension, using (5).
        self.l = (A@D-D@A)@b/(b@b)
        self.L = L = np.block([[D,self.l[:,None]],[-self.l[None,:],np.zeros((1,1))]])
        check(self.l[0],-1)
        check(A-A@A,np.outer(b,b))
        check(self.P@self.P,self.P)
        check(L@self.P,self.P@L)

    def rotation(self,t):
        return np.eye(len(self.g)) + sum(np.sin(w*t)*(-j)+(1-np.cos(w*t))*j@j
                                         for w,j in zip(self.omega,self.J))

    def theory(self,c,d0,extra):
        # A positive residual at zero deliberately introduces a degenerate preparation.
        signs = c*self.rho
        assert abs(c)*np.linalg.norm(self.L,2) < 1+1e-9
        a = []
        for i,z in enumerate(signs):
            k = c**2*sum(self.l[2*i+1:2*i+3]**2)
            if abs(z) >= 1-1e-12:
                check(k,0)
                a.append(0.)
            else:
                a.append(k/(1-z*z))
        a = np.array(a)
        r = 1-d0-a.sum()
        assert r>=-1e-10 and d0>=c*c-1e-10
        d = lambda t: d0 + np.dot(a,np.cos(self.omega*t)) + r*np.cos(extra*t)
        return signs,a,max(r,0.),d

    def realization(self,c,d0,split=0,complete=False,extra=None):
        extra = extra or (2*self.n+1)
        signs,a,r,d = self.theory(c,d0,extra)
        # Positive and negative spectral weights in a complex energy basis.
        U = np.zeros((len(self.g),len(self.g)),complex)
        U[0,0] = 1
        energies = [0]
        for i,(w,z) in enumerate(zip(self.omega,signs)):
            block = np.array([[1,1j],[1,-1j]])*np.sqrt(np.maximum(0, [1+z,1-z]))[:,None]/sqrt(2)
            U[2*i+1:2*i+3,2*i+1:2*i+3] = block
            energies.extend([w,-w])
        check(U.conj().T@U,np.eye(len(self.g))-1j*c*self.D)
        h = np.linalg.pinv(U.conj().T,rcond=1e-9)@(-1j*c*self.l)
        check([np.linalg.norm(h[i:i+2])**2 for i in range(1,len(h),2)],a)
        h = list(h)
        if r>1e-11:
            energies.extend([extra,-extra])
            h.extend(np.sqrt(r/2*np.array([1+split,1-split])))
        if d0-c*c>1e-11:
            energies.append(0)
            h.append(sqrt(d0-c*c))
        W = np.column_stack([np.pad(U,((0,len(h)-len(U)),(0,0))),h])
        check(W.conj().T@W,np.eye(W.shape[1])-1j*c*self.L)
        inv = np.linalg.pinv(W,rcond=1e-8)
        P = W@self.P@inv
        if complete:
            P += np.eye(len(P))-W@inv
        check(P,P.conj().T)
        check(P@P,P)
        check(P@W,W@self.P)
        check(P@W[:,0],W[:,:-1]@self.v)
        E = np.array(energies)
        T = W[:,:-1].conj().T@P@W[:,:-1]
        check(T.real,self.A)
        check(T@self.g,(np.eye(len(self.g))-1j*c*self.D)@self.v)
        assert np.linalg.eigvalsh(T).min()>-1e-9
        assert np.linalg.eigvalsh(W[:,:-1].conj().T@W[:,:-1]-T).min()>-1e-9

        def question(t):
            phase = np.exp(-1j*E*t)
            return P*phase[:,None]*phase.conj()[None,:]

        def yes(*dates):
            vec = W[:,0]
            for t in dates:
                vec = question(t)@vec
            return np.vdot(vec,vec).real

        def moments(times,coeff,identity):
            H = identity*np.eye(len(P))+sum(b*question(t) for b,t in zip(coeff,times))
            vec = W[:,0]
            result = []
            for _ in range(4):
                vec = H@vec
                result.append(vec[0])
            return np.array(result)
        return yes,moments,d

    def tensor(self,times,coeff,identity,d):
        R = [self.rotation(t) for t in times]
        v = identity*self.g + sum(z*r@self.v for z,r in zip(coeff,R))
        A = identity*np.eye(len(self.g)) + sum(z*r@self.A@r.T for z,r in zip(coeff,R))
        b = np.array([z*(r@self.b@v) for z,r in zip(coeff,R)])
        K = np.array([[d(t-s) for s in times] for t in times])
        return np.array([self.g@v,v@v,v@A@v,np.linalg.norm(A@v)**2 + b@K@b])

    def compare(self,*args,**kwargs):
        yes,moments,d = self.realization(*args,**kwargs)
        for _ in range(11):
            times = rng.uniform(-5,5,4)
            coeff = rng.normal(size=4)/3
            ident = rng.random()
            check(moments(times,coeff,ident),self.tensor(times,coeff,ident,d))
        t = pi/sqrt(7)
        # Recover a hidden-kernel value directly from the fourth residual.
        v = self.v+self.rotation(t)@self.v
        k,j = self.b@v,self.rotation(t)@self.b@v
        A = self.A+self.rotation(t)@self.A@self.rotation(t).T
        m4 = moments([0,t],[1,1],0)[-1].real
        if abs(k*j)>1e-7:
            check((m4-np.linalg.norm(A@v)**2-k*k-j*j)/(2*k*j),d(t))
        return yes


def numerical():
    M = Model(.5,[1/8,1/8],[sqrt(2),0])
    a = [pi/2,0,pi/2]
    small = M.compare(.5,.25,1,False)(*a)
    big = M.compare(.5,.25,-sqrt(2)/3,True)(*a)
    check(small,(93-6*sqrt(2))/1024)
    check(big,13/128)
    lo = M.compare(0,0,0,False)(*a)
    hi = M.compare(0,0,0,True)(*a)
    check(hi-lo,1/32)
    a1 = M.compare(1/sqrt(3),1/3,1,True)
    a2 = M.compare(-1/sqrt(3),1/3,0,False)
    for _ in range(50):
        t = rng.normal(size=6)
        check(a1(*t),a2(*t))
    print("PASS physical endpoint clocks and all three fourth-moment examples.")
    # Vary actual p, frequencies, slopes, asymmetry and hidden zero multiplicity.
    count = 0
    for n in range(1,6):
        for it in range(10):
            p = rng.uniform(.2,.8)
            w = rng.dirichlet(np.ones(n))*p*(1-p)
            rho = rng.normal(size=n)
            rho /= sqrt(np.dot(w,rho**2)/w.sum())
            m = Model(p,w,rho)
            c = rng.uniform(.05,.78)/np.linalg.norm(m.L,2)
            for g in [0,.1]:
                m.compare(c,c*c+g,rng.uniform(-1,1),it%2==1)
                count += 1
            # Saturated frequency pairs, including ground and mixed-sign clocks.
            r = np.sign(rho) if it%2 else np.ones(n)
            Model(p,w,r).compare(1.,1.,.5)
            count += 1
    print("PASS",count,"more matrix realizations,",11*count,"off-grid mixtures through degree four.")


if __name__ == "__main__":
    exact()
    numerical()
