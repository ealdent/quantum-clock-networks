"""Finite stress tests of the analytic results in What_Survives_a_Clock_Change.pdf.
Run with Python 3 and NumPy. No network or data files required.
"""
import numpy as np
from functools import reduce
from itertools import product
rng = np.random.default_rng(45131)
def adj(x): return x.T.conj()
def herm(x): return (x+adj(x))/2
def sqroot(r):
    e,v=np.linalg.eigh(r)
    return (v*np.sqrt(np.maximum(e,0)))@adj(v)
def rand(d,k): return rng.standard_normal((d,k))+1j*rng.standard_normal((d,k))
def obs(d):
    o=herm(rand(d,d))
    return o/np.linalg.norm(o,2)
def povm(d,n):
    u=np.linalg.qr(rand(n*d,d))[0].reshape(n,d,d)
    return [adj(a)@a for a in u]
def expect(r,o): return np.trace(r@o).real
def check(a,b,tol=5e-10): np.testing.assert_allclose(a,b,atol=tol,rtol=0)
def coupling_test():
    for trial in range(500):
        d=int(rng.integers(2,10)); rank=int(rng.integers(1,d+1))
        u=rand(d,rank); r=u@adj(u); r=r/np.trace(r); s=sqroot(r)
        e,f=povm(d,5),povm(d,7)
        p=np.array([expect(r,a) for a in e]); q=np.array([expect(r,a) for a in f])
        pi=np.array([[expect(s@a@s,b) for b in f] for a in e])
        check(pi.sum(0),q); check(pi.sum(1),p)
        assert pi.min()>=-1.e-12
        v=w=cost=0.
        for _ in range(4):
            o=obs(d)
            x=np.array([expect(s@a@s,o) for a in e])/p
            y=np.array([expect(s@a@s,o) for a in f])/q
            k=expect(s@o@s,o)
            vx=k-p@(x*x); vy=k-q@(y*y)
            assert min(vx,vy)>=-1e-10
            z=np.sum(pi*(x[:,None]-y[None,:])**2)
            assert z<=(np.sqrt(max(0,vx))+np.sqrt(max(0,vy)))**2+1e-10
            v+=vx;w+=vy;cost+=z
        assert cost<=(np.sqrt(max(0,v))+np.sqrt(max(0,w)))**2+1e-10
    print("500 ensemble pairs with four Hermitian observables each, including singular states, passed.")

def tensor(a):return reduce(np.kron,a)
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]])
Z=np.diag([1.,-1.])
I=np.eye(2)
L=(Z-1j*Y)/2
def toy(n,g):
    d=2**n
    def site(a,i):return tensor([a if j==i else I for j in range(n)])
    xx=[site(X,i) for i in range(n)]
    yy=[site(-Y,i) for i in range(n)]
    zz=[site(Z,i) for i in range(n)]
    M=sum(yy)/n; B=sum(xx)/n
    vals,U=np.linalg.eigh((M@M+2*g*B).real)
    v=U[:,-1]
    w,T=np.linalg.eigh(M)
    Jp=T[:,w>0]
    phi=Jp@(adj(Jp)@v)*np.sqrt(2)
    check(np.linalg.norm(phi),1)
    H=sum(((2 if i==n-1 else 1)*(np.eye(d)+x)/2) for i,x in enumerate(xx))
    h,W=np.linalg.eigh(H); a=np.rint(h).astype(int);check(a,h)
    def ev(O,u):return np.vdot(u,O@u).real
    Q=sum(yy[:-1])/(n-1); R=sum(zz[:-1])/(n-1)
    J0=site(L,0)@site(L,1)@site(adj(L),n-1)
    J=-1j*(J0-adj(J0))
    P=(W*((-1.)**a))@adj(W)
    D=(W*((-1.)**(a//2)))@adj(W)
    check(D@D,np.eye(d)); check(D@J@D,J);check(D@R@R@D,Q@Q)
    mu=ev(Q,phi)
    sd=np.sqrt(max(0,ev(Q@Q,phi)-mu*mu))
    new=D@phi
    def entropy(u,t):
        u=W@(np.exp(-1j*t*a)*(adj(W)@u))
        p=(abs(u)**2).reshape(-1,2).sum(1)
        wt=np.array([i.bit_count() for i in range(d//2)])
        return -p@np.log2(np.maximum(p,1e-300))+p@wt
    gain=lambda u: (entropy(u,np.pi/2)-entropy(u,-np.pi/2))/(n-1)
    check(gain(phi),mu);check(gain(new),ev(Q,new))
    check(ev(J,new),ev(J,phi))
    bound=(sd+1/(n-1))/mu
    for t in np.linspace(0,6,13):
        A=R*np.cos(t)+Q*np.sin(t)
        assert abs(ev(A,new))<=bound+1e-10
        assert abs(entropy(new,t+np.pi)-entropy(new,t))/(n-1)<=bound+1e-10
    return mu,gain(new),ev(R@R,new)-ev(R,new)**2,ev(J,new)
def example():
    print('N    original     rephased     new variance    invariant J   (g=0.6)')
    for n in [3,5,7,9]:
        print('%d    % .6f    % .6f     % .6f       % .6f'%(n,*toy(n,.6)))
    print("Two-frequency rephasing, entropy and witness checks passed.")
if __name__=='__main__':
    coupling_test()
    example()

def gaussian_test():
    # Two filters. Direct quadrature of the matrix-valued window measurement
    # compared with the exact Fourier-space integral for the second moments.
    def windows(A,t,s):
        x,v=np.linalg.eigh(A)
        h=(2*np.pi*s*s)**(-.25)*np.exp(-(t[:,None]-x[None,:])**2/(4*s*s))
        return (v[None,:,:]*h[:,None,:])@adj(v)
    def norm(a):return np.linalg.norm(a)
    def comm(a,b):return a@b-b@a
    for trial in range(24):
        n=3
        u=rand(n,1+trial%3); r=u@adj(u);r/=np.trace(r).real
        S=sqroot(r); A,B=obs(n),obs(n)
        s=[.16,.35,.72][trial%3]
        t=np.linspace(-1-10*s,1+10*s,151)
        dt=t[1]-t[0]; h1=windows(A,t,s);h2=windows(B,t,s)
        G=S@h1[:,None]@h2[None,:]
        Gd=G.conj().swapaxes(-1,-2)
        check(np.sum(G@Gd,axis=(0,1))*dt**2,r,2.e-8)
        v1=norm(A@G-t[:,None,None,None]*G)**2*dt**2
        v2=norm(B@G-t[None,:,None,None]*G)**2*dt**2
        check(v1,s*s+norm(comm(A,S))**2,2.e-8)
        e,Q=np.linalg.eigh(A)
        damping=np.exp(-(e[:,None]-e[None,:])**2/(8*s*s))
        def av(X):return Q@(damping*(adj(Q)@X@Q))@adj(Q)
        exact=s*s+expect(r,B@B)+expect(r,av(B@B))-2*expect(S@B@S,av(B))
        check(exact,v2,2.e-8)
        b=max(norm(comm(A,S)),norm(comm(B,S)))
        c=norm(comm(A,B)@S)
        assert v2<=s*s+(b+c/(2*s)+np.sqrt(3)*b/(4*s*s))**2+2.e-8
    print('24 Gaussian ensemble integrations agree with the Fourier-space errors and satisfy the bound.')
if __name__=='__main__': gaussian_test()
