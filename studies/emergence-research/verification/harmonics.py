"""Independent physical and exact algebra checks for HARMONICS.md.

The exact test uses rational matrices in non-normalized coordinates and
Laurent coefficient dictionaries. No truncation of frequency differences.
"""
from collections import defaultdict
from fractions import Fraction as Q
import numpy as np

if not __debug__:
    raise RuntimeError("Use Python without -O")


def rational(freq,lam):
    """Scaled eigenbasis (-i)^(j-1) prod_{k<j}(a_k b_k) (a_j e_+, b_j e_-)."""
    assert len(freq) == len(lam) and abs(lam[-1])==1
    n = 2*len(freq)
    E = [0]
    weights = [Q(1)]
    R = np.full((n,n),Q(0),dtype=object)
    prev = [(0,1,Q(1))]
    scale = Q(1)
    for k,(f,l) in enumerate(zip(freq,lam)):
        cur = []
        for sign in (1,-1):
            p = (1+sign*Q(l))/2
            if not p:
                assert k == len(freq)-1
                continue
            idx = len(E)
            weights.append(scale*p)
            E.append(sign*f)
            cur.append((idx,sign,p))
            for j,oldsign,_ in prev:
                R[idx,j]=Q(oldsign)
                R[j,idx]=Q(oldsign)*weights[idx]/weights[j]
        prev = cur
        scale *= (1-Q(l)**2)/4
    G = np.diag(weights)
    assert (R@R == np.eye(n,dtype=int)).all()
    assert (G@R == R.T@G).all()
    return E, R


def real_laurent(E,R,count):
    """Real part of <g,(R U_t R U_t^*)^k g> as a cosine series."""
    n = len(E)
    edges = [[(i,R[i,j]) for i in range(n) if R[i,j]] for j in range(n)]
    x = [defaultdict(Q) for _ in E]
    x[0][0] = Q(1)
    out = []
    for _ in range(count):
        for move in (1,0):
            y = [defaultdict(Q) for _ in E]
            for j,row in enumerate(x):
                for i,a in edges[j]:
                    for k,v in row.items():
                        y[i][k+move*(E[i]-E[j])] += a*v
            x = y
        z = defaultdict(Q)
        for k,v in x[0].items():
            z[abs(k)] += v
        out.append({k:v for k,v in z.items() if v})
    return out


def probe(E,R,order):
    z = [0,1,2,3,4,5,6,-1]
    A = R.copy()
    for i,f in enumerate(E):
        for j,h in enumerate(E):
            k = abs(f-h)
            A[i,j] *= z[k] if k<len(z) else 0
    return np.linalg.matrix_power(A,order)[0,0]


def exact():
    a = Q(1,3)
    x = rational([1,2,3,4],[a,0,-a,1])
    y = rational([1,2,3,4,1],[a,0,-a,-a,1])
    p = real_laurent(*x,6)
    q = real_laurent(*y,6)
    assert p[:5] == q[:5] and p[5] != q[5]
    assert probe(*y,10)-probe(*x,10)==Q(8192,81)
    for k in range(1,10):
        assert probe(*x,k)==probe(*y,k)
    print("PASS exact eight vs ten levels, cosine series through degree eleven and gap 8192/81.")
    for d in range(2,11):
        for freq in [list(range(1,d+1)),list(range(1,2*d,2))]:
            lam=[Q((5*k+3)%7-3,4) for k in range(d-1)]
            lam[0]=Q(2,3)
            p,q = [real_laurent(*rational(freq,lam+[m]),d+1) for m in [1,-1]]
            assert p[:d]==q[:d] and p[d]!=q[d]
    print("PASS exact terminal tests for 18 spectra, 2 to 10 layers, signs and zero imbalances.")


def check(a,b,eps=5.e-10):
    np.testing.assert_allclose(a,b,atol=eps,rtol=eps)


def exchange(x,y):
    return np.outer(x,y.conj())+np.outer(y,x.conj())


def physical(freq,lam,extra=(),weights=(),rng=None):
    # Unscaled complex energy basis. If the end is open, add a random
    # orthogonal projection on the unused part of the additional space.
    assert len(freq)==len(lam)
    E=[0]
    for f in freq:
        E.extend([f,-f])
    E.extend(extra)
    B=np.eye(len(E),dtype=complex)
    prev=B[0]
    R=np.zeros_like(B)
    for i,l in enumerate(lam):
        p,q = B[2*i+1:2*i+3]
        a,b = np.sqrt([(1+l)/2,(1-l)/2])
        x,y=a*p+b*q,1j*(b*p-a*q)
        R+=exchange(prev,x)
        prev=y
    if len(extra):
        assert abs(lam[-1])<1 and abs(sum(weights)-1)<1e-10
        M=len(extra)
        C=rng.normal(size=(M,M))+1j*rng.normal(size=(M,M))
        C[:,0]=np.sqrt(weights)
        D=np.linalg.qr(C)[0].T@B[-M:]
        R+=exchange(prev,D[0])
        for v in D[1:]:
            R+=rng.choice([-1,1])*np.outer(v,v.conj())
    else:
        # The unused one-dimensional eigenspace when |lambda|=1.
        R+=np.outer(prev,prev.conj())
    check(R,R.conj().T)
    check(R@R,B)
    return np.array(E),R


def matrix_relations():
    rng=np.random.default_rng(147839)
    cases=0
    for j in range(2,10):
        for _ in range(10):
            freq=np.cumsum([1]+list(rng.integers(1,5,j-1)))
            n,p=freq[-1],freq[-2]
            lam=rng.uniform(-.87,.87,j)
            t=rng.uniform(0,6)
            C,S=np.cos(freq*t),np.sin(freq*t)
            B=np.prod((1-lam[:-1]**2)*S[:-1]**2)
            e=(-1)**np.arange(j)
            h=lam*S
            Qj=-h[0]+e[:-2]@(C[:-2]*h[1:-1]+C[1:-1]*h[:-2])-e[-1]*C[-1]*h[-2]
            # Work in forward layers only to predict the coefficient of (10).
            z=np.arange(n+p+1,dtype=float)
            z[-1]=e[-1]*(n-p)
            mult=1.
            for i in range(1,j):
                dc=(z[freq[i]-freq[i-1]]+e[i]*z[freq[i]+freq[i-1]])/2
                mult*=dc*dc*(1-lam[i-1]**2)
            vals=[]
            for L in [-1,1,.0,.73,-.6]:
                lam[-1]=L
                extra=[p,n,-n,n+p+1,1,-1,-p,2]
                weights=rng.dirichlet(np.ones(len(extra)))
                E,R=physical(freq,lam,extra,weights,rng) if abs(L)<1 else physical(freq,lam)
                gap=E[:,None]-E[None,:]
                W=R@(R*np.exp(-1j*t*gap))
                m=np.linalg.matrix_power(W,j+1)[0,0].real
                kernel=np.cos(np.array(extra)*t)@weights
                # (4) with the denominator cleared
                residual=B*(e[-2]*S[-1]**2*(L**2*C[-2]+(1-L**2)*kernel)+2*L*S[-1]*Qj)
                def z_at(k):
                    return z[k] if k<len(z) else 0
                cost=sum(w*((z_at(abs(abs(i)-n))-e[-1]*z_at(abs(i)+n))/2)**2
                         for i,w in zip(extra,weights))
                Rf=R*np.vectorize(z_at,otypes=[float])(abs(gap))
                value=np.linalg.norm(np.linalg.matrix_power(Rf,j+1)[:,0])**2
                vals.append((m-residual,value-mult*(1-L**2)*cost))
                cases+=1
            for q in vals[1:]:
                check(q,vals[0],1e-9)
    print("PASS",cases,"full matrices including arbitrary residual completions at new and repeated frequencies.")


def first_last():
    rng=np.random.default_rng(49360)
    for j in range(2,9):
        freq=np.arange(1,2*j,2)
        lam=rng.uniform(-.7,.7,j)
        t=np.pi/2-.006
        C,S=np.cos(freq*t),np.sin(freq*t)
        B=np.prod((1-lam[:-1]**2)*S[:-1]**2)
        e=(-1)**np.arange(j)
        h=lam*S
        Qj=-h[0]+e[:-2]@(C[:-2]*h[1:-1]+C[1:-1]*h[:-2])-e[-1]*C[-1]*h[-2]
        scores=[]
        for m in [1,-1]:
            lam[-1]=m
            E,R=physical(freq,lam)
            Rt=R*np.exp(-1j*t*(E[:,None]-E[None,:]))
            schedule=[R,Rt]*((j+3)//2)
            schedule=schedule[:j+2]
            Y=schedule[-1]
            for P in schedule[-2:0:-1]:
                Y=(Y+P@Y@P)/2
            scores.append((R@Y)[0,0].real)
        check(scores[0]-scores[1],2**(-j)*4*B*S[-1]*Qj,1e-12)
    print("PASS first and last bit score from dephasing channels.")


if __name__=="__main__":
    exact()
    matrix_relations()
    first_last()

