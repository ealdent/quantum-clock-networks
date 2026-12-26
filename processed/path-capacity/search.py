"""Numerical probes of the finite stationary equations. No global optimality test."""
import numpy as np
from scipy.optimize import least_squares, brentq
from scipy.special import softmax, logsumexp
from math import pi

def matrix(p, angles, t):
    d = 1/np.tan(angles)
    b = -1/(np.sin(angles)*np.sqrt(p[1:]*p[:-1]))
    return t*(np.diag((np.r_[d,0]+np.r_[0,d])/p)+np.diag(b,1)+np.diag(b,-1))

def unpack(z,L,n):
    p = softmax(np.r_[0,z[:n-1]])
    a = L*softmax(np.r_[0,z[n-1:-1]])
    t = np.exp(z[-1])
    k = matrix(p,a,t)
    val,v = np.linalg.eigh(k)
    w = softmax(-val)
    G = (v*w)@v.T
    return p,a,t,w,G,logsumexp(-val)

def residual(z,L,n):
    p,a,t,w,G,C = unpack(z,L,n)
    d = np.diag(G)
    return np.r_[np.log(d[1:]/p[1:])-np.log(d[0]/p[0]),
                 np.diag(G,1)/np.sqrt(d[:-1]*d[1:])-np.cos(a)]

def solve(L,n,start=None):
    if start is None:
        p = np.ones(n)
        p[1:-1] = min(.90,.50*L/(n-1))
        start = np.r_[np.log(p[1:]),np.zeros(n-2),np.log(.45/L)]
    sol = least_squares(residual,start,args=(L,n),bounds=(-10,10),
                        max_nfev=400,gtol=1e-13,xtol=1e-13,ftol=1e-13)
    p,a,t,w,G,C = unpack(sol.x,L,n)
    if np.max(abs(sol.fun))>1e-9 or max(a)>=pi/2 or min(a)<1e-5:
        return None
    if min(w)<1e-12:
        return None
    # Independent consistency tests on a reconstructed code.
    X = np.linalg.cholesky(G)/np.sqrt(p[:,None])
    rho = X.T@(p[:,None]*X)
    e,v = np.linalg.eigh(rho)
    H = (v*(-np.log(e)-C))@v.T
    J = p*np.sum((X@H)**2,axis=1)
    J[[0,-1]] *= 2
    assert abs(sum(a)-L)<1e-9 and np.max(abs(np.linalg.norm(X,axis=1)-1))<1e-8
    assert np.max(abs(np.diag(X@X.T,1)-np.cos(a)))<1e-8
    assert abs(-e@np.log(e)-C)<1e-8
    assert np.max(abs(J-2*t*t/p[0]))<1e-7
    assert abs(e@((np.log(e)+C)**2)-2*(n-1)*t*t/p[0])<1e-7
    assert np.max(abs(matrix(p,a,t)@np.diag(np.sqrt(p))@X-
                      np.diag(np.sqrt(p))@X@H))<1e-7
    assert np.sum(np.log(e)+C>1e-7)==int(np.ceil(L/pi-1e-8))
    return C,p,a,t,sol.x

def display(L,n):
    ans = solve(L,n)
    if ans is not None:
        C,p,a,t,_ = ans
        print(f'L={L:.9f} n={n:2d} bits={C/np.log(2):.10f} slope={2*t:.7f} p={p} angles={a}')
    return ans

def run():
    np.set_printoptions(precision=6,linewidth=150)
    print('Stationary candidates only. Slopes in nats per radian.')
    for L in [1.43,1.45,pi/2,2.4,2.6,pi,4.0,5.0,8.0,12.0]:
        for n in range(max(2,int(L/(pi/2))+2),int(L/1.1)+4):
            display(L,n)
    for n,lo,hi in [(2,1.43,1.45),(3,2.6,2.7),(4,3.7,3.9),(5,4.8,5.)]:
        def gap(L):
            return solve(L,n)[0]-solve(L,n+1)[0]
        c = brentq(gap,lo,hi)
        print(f'Candidate crossing {n}/{n+1} at {c:.12f}')
        display(c,n)
        display(c,n+1)
def probe(L,nmax,starts):
    """Multistart in full coordinates. Successes are feasible branch candidates."""
    if not np.isfinite(L) or L <= 0 or starts < 1 or nmax < 2:
        raise ValueError("Need finite L>0, starts>=1 and nmax>=2")
    rng = np.random.default_rng(25122026)
    best = None
    print(f"Local stationary search, L={L} n<={nmax}, {starts} starts per size")
    for n in range(max(2,int(L/(pi/2))+2),nmax+1):
        base = np.r_[np.log(np.full(n-2,min(.9,.5*L/(n-1)))),0.,
                     np.zeros(n-2),np.log(.45/L)]
        roots = []
        for j in range(starts):
            initial = base if j == 0 else base+rng.normal(0,.2,size=base.size)
            try:
                sol = solve(L,n,initial)
            except (ValueError, np.linalg.LinAlgError):
                continue
            if sol is None or any(np.max(abs(sol[-1]-z[-1])) < 1e-6 for z in roots):
                continue
            roots.append(sol)
            if best is None or sol[0] > best[0]:
                best = sol
        print(f"n={n} recovered {len(roots)} roots, bits",sorted(round(float(z[0]/np.log(2)),14) for z in roots))
    if best is None:
        print("No well-conditioned solution found in the requested search.")
        return
    C,p,a,t,z=best
    G=unpack(z,L,len(p))[4]
    print("Highest candidate found. Global comparison unverified.")
    print("bits",C/np.log(2),"slope in nats",2*t)
    print("prior",p,"edge angles",a)
    print("unit signal vectors, one per row")
    print(np.linalg.cholesky(G)/np.sqrt(p[:,None]))

if __name__=='__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('length',type=float,nargs='?',help="radians. Omit for the example suite")
    parser.add_argument('--max-n',type=int,default=6)
    parser.add_argument('--starts',type=int,default=4)
    args=parser.parse_args()
    if args.length is None:
        run()
    else:
        probe(args.length,args.max_n,args.starts)
