"""Independent dense physical-basis checks including the two-frequency witness."""
import numpy as np
from model import magnet,spin,moment_limit,entropy,purepair
from scipy.linalg import eigh
from functools import reduce
from itertools import product
from math import sqrt
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]])
Z=np.diag([1.,-1.])
I=np.eye(2)
def kron(arr):
    return reduce(np.kron,arr)
def check(a,b,tol=3.e-9):
    if not np.allclose(a,b,rtol=0,atol=tol):
        raise AssertionError(np.max(abs(a-b)))
def Ent(a):
    p=np.clip(a,0,1)
    p=p[p>1.e-15]
    return -p@np.log2(p)
def physical(n,g):
    d=2**n
    w=[1]*(n-1)+[2]
    idx=list(product((0,1),repeat=n))
    counted=np.array([sum(b[:-1]) for b in idx])
    def site(P,i):return kron([P if j==i else I for j in range(n)])
    M=-sum(site(Y,i) for i in range(n))/n
    B=sum(site(X,i) for i in range(n))/n
    L=M@M+2*g*B
    check(L.imag,0)
    e,U=eigh(L.real)
    # Use the largest eigenvector in the (nondegenerate for these small tests) full matrix.
    f=U[:,-1]
    ell,y,p,_=magnet(n,g)
    check(e[-1],ell)
    t,V=eigh(M)
    b=V[:,t>0]
    plus=b@(b.T.conj()@f)*sqrt(2)
    minus=plus.conj()
    check((plus+minus)/sqrt(2),f)
    check(np.vdot(plus,plus),1)
    check(np.vdot(plus,M@plus),y@p)
    H=sum(w[i]*(np.eye(d)+site(X,i))/2 for i in range(n))
    h,W=eigh(H)
    levels=np.rint(h).astype(int)
    check(levels,h)
    P=np.array([W[:,levels==j]@W[:,levels==j].conj().T for j in range(sum(w)+1)])
    iso=P.reshape(-1,d)
    check(iso.T.conj()@iso,np.eye(d))
    check(iso.imag,0)
    # Clock compensation at all data energies.
    for j,R in enumerate(P):check(H@R,j*R)
    A=(Z-1j*Y)/2
    O=site(A,0)@site(A,1)@site(A.conj().T,n-1)
    J=-1j*(O-O.conj().T)
    check(H@J,J@H)
    check(J.real,0)
    def obs(seed):
        hist=iso@seed
        D=hist.reshape(len(P),d)
        check(np.linalg.norm(hist),1)
        check(np.sum([np.vdot(v,J@v) for v in D]),np.vdot(seed,J@seed))
        S=[]
        for t0 in [-np.pi/2,-0.43,0,0.43,np.pi/2]:
            v=np.exp(-1j*t0*np.arange(len(P)))@D
            check(np.linalg.norm(v),1.)
            q=np.abs(v)**2
            pq=q.reshape(-1,2).sum(axis=1)
            S.append(Ent(pq)+q@counted)
            check(q@counted/(n-1),(1+np.vdot(seed,M@seed)*np.sin(t0))/2)
            if n==3:
                # Explicit q=2 disjoint support code, physical Schmidt amplitudes.
                code=np.zeros((9,2))
                code[0,0]=1
                code[4,1]=code[8,1]=1/np.sqrt(2)
                z=(kron([code,code,I])@v).reshape(3,3,3,3,2).transpose(0,2,1,3,4).reshape(9,18)
                check(Ent(np.linalg.eigvalsh(z@z.T.conj())),S[-1])
        return np.array(S),np.vdot(seed,J@seed).real
    sp,c=obs(plus)
    sm,cm=obs(minus)
    ss,cs=obs(f)
    check(cs,0)
    check(cm,-c)
    check(ss,ss[::-1])
    check(sp,sm[::-1])
    check(sp[-1]-sp[0],(n-1)*(y@p))
    if g<1: assert c>0
    return c
for n in (3,5,7):
    for g in (0.5,0.9,1.,1.4):
        j=physical(n,g)
        print('full-matrix N=%d g=%.1f  chirality=% .7f'%(n,g,j))

for n in (9,21,81,255,1025):
    for g in (0.12,.45,.8,.96,1.,1.2,2.4):
        d=spin(n,g);a=d['a'];x=d['x'];v=d['second']
        assert a*a<=v+1.e-12 and v<=a+1.e-12
        if g<=1: assert a>=1-g*g-2*g*sqrt(2/n)-1.e-10
        else: assert (1-x)**2+2*(g-1)*(1-x)<=2/n+1.e-10
print('35 variational inequalities checked')
# Ordinary two-qubit code. Compute entropy by direct singular values.
for g in [0,.27,.8,1]:
    m=sqrt(1-g*g)
    for t in np.linspace(-np.pi/2,np.pi/2,91):
        p=(1+m*np.sin(t))/2
        a=sqrt(1-p);b=sqrt(p)
        mat=np.array([[a,b/sqrt(2)],[b/sqrt(2),0]])
        check(Ent(np.linalg.svd(mat,compute_uv=False)**2),purepair(p),2.e-8)
print('364 pure two-qubit spectra checked')
for lam in (-1,0,1):
    e,c=moment_limit(lam)
    check(c,moment_limit(lam,3600)[1],2.e-5)
    print('window lambda=%d: limit E %.5f, |u| %.5f'%(lam,e,c))
    for n in (101,1001,10001,100001):
        g=1+lam*n**(-2/3)
        L,y,p,_=magnet(n,g)
        en=n**(4/3)*(1+g*g+2/n-L)
        b=n**(1/3)*(y@p)
        print('N=%6d scaled energy %.5f, scaled |Y| %.5f'%(n,en,b))
    assert abs(b-c)<.04 and abs(en-e)<.15
for g in (.8,1.2):
    a=spin(100001,g)['a']
    if g<1: check(a,sqrt(1-g*g),.0003)
    else: check(a*sqrt(100001),np.sqrt(2/np.pi)*(g/(g-1))**.25,.0003)
print('fixed-g limits within 0.0003 at N=100001')
