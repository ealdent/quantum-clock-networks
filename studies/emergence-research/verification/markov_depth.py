"""Independent finite checks of MARKOV-DEPTH, MARKOV-SETTINGS and the last level."""
from fractions import Fraction as Q
from itertools import product
from math import pi, sqrt
import numpy as np
import mpmath as mp
from hidden_signs import fock, normpoly, eighth

if not __debug__:
    raise RuntimeError("Use Python without -O")


def close(x, y, error=8.e-11):
    gap = np.max(abs(np.asarray(x)-np.asarray(y)))
    assert gap < error, (gap,x,y)


def exact():
    p = [Q(1,2)]*2
    m = fock([1,3],p)
    new = ([0,1,3,6],m[1],m[2])
    for s in product([1,-1],repeat=2):
        assert normpoly(m,s)==normpoly(new,s)
        assert eighth(normpoly(m,(*s,s[0])),[0,2,0])==Q(1,8)
        assert eighth(normpoly(new,(*s,s[0])),[0,2,0])==Q(1,4)
    print("PASS exact all pair polynomials and 1/8 vs 1/4 at depth three.")


def build(E, weights, energies, rows):
    """Fermionic swap on all levels through k-1 and a unit top in an extra block.

    rows is an orthogonal matrix mapping the first coordinate of an abstract
    top sector to the active top vector, with arbitrary unused signs.
    """
    k, n = len(E), len(energies)
    H = np.array([sum(e for i,e in enumerate(E) if mask>>i&1)
                  for mask in range(2**k-1)]+list(energies))
    R = np.zeros((len(H),)*2)
    for x in range(2**k):
        for i,p in enumerate(weights):
            y = x ^ (1<<i)
            R[y,x] = sqrt(p)*(-1)**((x&((1<<i)-1)).bit_count())
    for j in range(n-1):
        R[2**k+j,2**k+j]=(-1)**j
    T = np.eye(len(H))
    T[-n:,-n:]=rows
    R = T@R@T.T
    close(R.T,R)
    close(R@R,np.eye(len(R)))
    return H,R


def op(m,t):
    H,R=m
    return np.exp(-1j*t*(H[:,None]-H[None,:]))*R


def records(m,dates):
    # Matrix of outcome states in lexicographic order, signs + then -.
    X = np.eye(len(m[0]),1)
    for t in dates:
        Y=op(m,t)@X
        X = np.stack([X+Y,X-Y],axis=2).reshape(len(X),-1)/2
    return X


def law(m,dates):
    return np.sum(abs(records(m,dates))**2,axis=0)


def table(E,p,dates):
    co = np.cos(np.outer(np.diff(dates),E))@p
    s = np.array(list(product((1,-1), repeat=len(dates))))
    return np.prod(1+s[:,1:]*s[:,:-1]*co,axis=1)/(2**len(dates))


def volume(E,p,ts):
    return np.linalg.det(np.exp(-1j*np.outer(E,ts))*np.sqrt(p)[:,None])


def changed(E,p,d,dates):
    k=len(E)
    m = build(E,p,[sum(E)+d],np.eye(1))
    close(law(m,dates),table(E,p,dates))
    out=dates+[dates[-2]]
    r=law(m,out)-table(E,p,out)
    surplus = 4.**(-k)*abs(volume(E,p,dates))**2*(1-np.cos(d*(dates[-1]-dates[-2])))
    s = np.array(list(product((1,-1), repeat=len(out))))
    close(4**k*r,s[:,-3]*s[:,-1]*(4**k*surplus),3e-9)
    close(abs(r).sum()/2,(2**k)*surplus)
    return surplus


def general(E,p,energies,rows,dates,t):
    # Distinguish complex overlap and spectator compression by sign averages.
    m=build(E,p,energies,rows)
    k=len(E)
    s=dates[-1]
    H,R=m
    def h(q):
        return np.exp(-1j*(np.array(energies)-sum(E))*q)*rows[:,0]
    eta=np.vdot(h(s),h(t))
    a=np.vdot(h(s),op(m,t)[-len(energies):,-len(energies):]@h(s))
    close(law(m,dates),table(E,p,dates))
    D=volume(E,p,dates)
    Delta=law(m,dates+[t])-table(E,p,dates+[t])
    signs=np.array(list(product((1,-1),repeat=k+1)))
    y=4**k*(Delta[::2]-Delta[1::2])
    close(y.mean(),abs(D)**2*a)
    A=[]
    for j in range(k):
        other = dates[:j]+dates[j+1:]+[t]
        A.append(2*np.real(np.conj(D)*volume(E,p,other)*(eta-1)))
    close(y,abs(D)**2*a+signs[::2,:k]@A)
    # The two EFE branches may differ. Their sum measures the real Gram defect.
    seq=dates+[dates[-2]]
    z=law(m,seq)-table(E,p,seq)
    z=z.reshape((-1,2,2,2))
    d=1-np.real(np.vdot(h(dates[-2]),h(dates[-1])))
    for middle in range(2):
        close(4**k*(z[:,0,middle,0]+z[:,1,middle,1]),2*d*abs(D)**2)


def exterior():
    rng = np.random.default_rng(7105)
    for k in range(2,7):
        E=np.arange(1.,k+1)
        p=np.full(k,1/k)
        close(changed(E,p,k/2,list(2*pi*np.arange(k)/k)),2*4.**(-k))
        for j in range(3):
            E=(2.**np.arange(k))*rng.choice([-1,1],size=k)
            p=rng.dirichlet(np.ones(k))
            dates=list(rng.normal(size=k))
            changed(E,p,7.25,dates)
            rows=np.linalg.qr(rng.normal(size=(4,4)))[0]
            general(E,p,[1.4,3.2,6.1,7.5],rows,dates,rng.normal())
    print("PASS k = 2,...,6. All outcome discrepancies, exact total variation formula,")
    print("     saturation, shifted levels, arbitrary top block and complex Gram channel.")


def interpolate(y, nodes, f):
    return sum(f(x)*mp.fprod((y-z)/(x-z) for z in nodes if z!=x) for x in nodes)


def offsets():
    with mp.workdps(85):
        rho=mp.sqrt(mp.mpf(".5"))
        for k in (1,2,3,5,10):
            b=k-mp.mpf(".5")+rho/2
            angles=[mp.pi*(j+1)/(3*k) for j in range(k)]
            nodes=[mp.sin(t/2)**2 for t in angles]
            V=mp.matrix([[mp.exp(1j*j*x) for j in range(2*k)] for t in angles for x in (-t,t)])
            r=mp.lu_solve(V,mp.matrix([mp.exp(1j*b*x) for t in angles for x in (-t,t)]))
            assert max(abs(mp.im(z)) for z in r) < mp.mpf("1e-60")
            f=lambda y:mp.cos(rho*mp.asin(mp.sqrt(y)))/mp.sqrt(1-y)
            h=lambda y:mp.sin(rho*mp.asin(mp.sqrt(y)))/mp.sqrt(y)
            for j in range(162):
                t=mp.pi*j/161
                y=mp.sin(t/2)**2
                P=sum(z*mp.exp(1j*i*t) for i,z in enumerate(r))
                sign=mp.fprod(y-x for x in nodes)
                assert mp.sign(1-abs(P)**2)==mp.sign(sign)
                Q0=mp.cos(t/2)*interpolate(y,nodes,f)+1j*mp.sin(t/2)*interpolate(y,nodes,h)
                assert abs(Q0-P*mp.exp(-1j*(k-mp.mpf(".5"))*t)) < mp.mpf("1e-56")
            for t in angles:
                for l in (0,1,10,1701):
                    x=t+2*mp.pi*l
                    P=sum(z*mp.exp(1j*i*x) for i,z in enumerate(r))
                    assert (abs(P-mp.exp(1j*b*x)) < mp.mpf("1e-51")) == (l==0)
    print("PASS 85-digit interpolation and alias checks through k = 10.")


if __name__=="__main__":
    exact()
    exterior()
    offsets()
