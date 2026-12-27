"""Uniform-control pair reductions in E1-E4, one-excitation sector only."""
import numpy as np
from functools import reduce

rng = np.random.default_rng(261218)
adj = lambda x: x.conj().T
proj = lambda x: np.outer(x, x.conj())
norm = np.linalg.norm

def randvec(n):
    z = rng.normal(size=n) + 1j*rng.normal(size=n)
    return z/norm(z)

def cube(factors,a):
    # Build all mediator nodes explicitly. All factors commute.
    k=len(factors)
    w=2**k
    d=len(factors[0])
    m=6*w*k
    size=w*(k+1)
    I=np.eye(d)
    D=np.zeros((size*d,size*d),complex)
    S=lambda i:slice(i*d,(i+1)*d)
    lap=np.zeros((w,w))
    cursor=w
    for u in range(w):
        D[S(u),S(u)]=(1+3*k*w)*I
        for i,op in enumerate(factors):
            v=u^(1<<i)
            if u>v:continue
            lap[u,v]=lap[v,u]=-1
            lap[u,u]+=1
            lap[v,v]+=1
            for sign in (1,-1):
                D[S(cursor),S(cursor)]=m*(2*I-sign*op)
                for n,sgn in ((u,1),(v,sign)):
                    D[S(cursor),S(n)]=D[S(n),S(cursor)]=sgn*np.sqrt(1.5*w*m)*I
                cursor+=1
    assert cursor==size
    D*=2
    assert np.linalg.eigvalsh(D)[0]>.999999
    green=np.linalg.inv(np.eye(w)+w*lap)
    r,t=green[0,0],green[0,-1]
    assert r<=3*t and t>=.5/w
    B=np.zeros((size*d,d),complex)
    B[S(0)]=np.sqrt(abs(a)/t)*I
    B[S(w-1)]=-np.sign(a)*B[S(0)]
    shift=abs(a)*r/t
    prod=reduce(np.matmul,factors)
    assert norm(adj(B)@np.linalg.solve(D,B)-(shift*I-a*prod))<1e-8
    return D,B,shift

def path(factors,a):
    k=len(factors)
    r=k/(k+1)
    d=len(factors[0])
    I=np.eye(d)
    D=np.zeros(((k+1)*d,(k+1)*d),complex)
    D[:d,:d]=I
    S=lambda i:slice(i*d,(i+1)*d)
    for i,op in enumerate(factors):
        inc=np.linalg.inv(I-r*r*op@adj(op))
        D[S(i),S(i)]+=r*r*adj(op)@inc@op
        D[S(i+1),S(i+1)]+=inc
        D[S(i+1),S(i)]-=r*inc@op
        D[S(i),S(i+1)]-=r*adj(op)@inc
    D*=k+1
    B=np.zeros(((k+1)*d,d),complex)
    B[S(0)]=np.sqrt((k+1)*abs(a)/(2*r**k))*I
    B[S(k)]=-np.sign(a)*B[S(0)]
    prod=reduce(np.matmul,factors[::-1])
    shift=abs(a)/r**k
    assert norm(adj(B)@np.linalg.solve(D,B)-(shift*I-a*(prod+adj(prod))/2))<1e-8
    assert np.linalg.eigvalsh(D)[0]>.999999
    return D,B,shift

def check(blocks,a0,G,V,target,v,s):
    d=len(G); n=d+sum(len(D) for D,_,_ in blocks)
    c=a0+sum(sh for _,_,sh in blocks)
    K=np.zeros((n,n),complex)
    K[:d,:d]=c*np.eye(d)
    u=d
    for D,B,_ in blocks:
        r=slice(u,u+len(D))
        K[r,r]=s*D
        K[r,:d]=np.sqrt(s)*B
        K[:d,r]=np.sqrt(s)*adj(B)
        u+=len(D)
    assert norm((G+V)@target)<1e-9
    delta=np.linalg.eigvalsh(G+V)[1]
    assert delta>.001
    Lam=0.75 if d==4 else 2.
    assert s>=max(v,delta,8*Lam,16*v*Lam/delta)
    energies,U=np.linalg.eigh(K+np.kron(np.eye(n//d),V))
    assert energies[0]>=-1.e-8 and energies[0]<delta/4
    assert energies[1]-energies[0]>=delta/4
    amp=U[:,0].reshape(n//d,d)
    trace=.5*np.abs(np.linalg.eigvalsh(amp.T@amp.conj()-proj(target))).sum()
    assert trace<16*Lam*(1+v/delta)/s
    return trace

def test_cube():
    I=np.eye(2)
    ops=[np.array(x) for x in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
    G=(np.eye(4)-sum(np.kron(p,p) for p in ops))/4
    blocks=[cube([np.kron(p,I),np.kron(I,p)],-.25) for p in ops]
    errors=[]
    for _ in range(3):
        u=randvec(2); V=np.kron(I,I-proj(u))
        errors.append([check(blocks,.25,G,V,np.kron(u,u),1,s) for s in (64,256,1024)])
    print('Cubes: 9 full graph spectra, largest trace error at s=64,256,1024',
          np.max(errors,axis=0).round(8))

def test_path():
    # A holds a, B holds (a,b). Both the records and their program have 8 entries.
    I=np.eye(8)
    P=np.diag([float(j//4==j//2%2) for j in range(8)])
    R=np.kron(P,I); U=np.kron(I,P)
    swaps=[]
    for size,div in [(2,4),(4,1)]:
        S=np.zeros((64,64))
        for i in range(64):
            r,u=divmod(i,8)
            dif=((r//div)%size-(u//div)%size)*div
            S[i,(r-dif)*8+(u+dif)]=1
        swaps.append(S)
    G=np.eye(64)-R+.5*R@U@(np.eye(64)-swaps[0]@swaps[1])
    blocks=[path([R],-1),path([R,U],.5),path([R,U]+swaps,-.5)]
    errors=[]
    for _ in range(2):
        a=randvec(2)
        b=np.concatenate([randvec(2),randvec(2)])/np.sqrt(2.)
        V=np.kron(I,np.kron(np.eye(2)-proj(a),np.eye(4))+np.kron(np.eye(2),np.eye(4)-proj(b)))
        u=np.kron(a,b); psi=P@u
        errors.append(check(blocks,1,G,V,np.kron(psi/norm(psi),u),2,2048))
    print('Paths: two coherent feedback programs, largest first-stage trace error',round(max(errors),8))

if __name__=='__main__':
    test_cube()
    test_path()
