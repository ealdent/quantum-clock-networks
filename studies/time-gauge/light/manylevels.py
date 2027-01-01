"""Does the course of matter with several levels in one classical wave fix its law?
The matter has the energy h and feels the force F(t) = 2 s cos t by the quantity d. Its state psi(t) is computed for a long time.
A second law with the differences M and D gives the same course exactly if (M + F(t) D) psi(t) = 0 at all times.
So one looks for linear relations between the numbers psi_i(t) and F(t) psi_i(t). The table of their mean products is
taken apart step by step, and the smallest number that is left is printed. Zero means that there is a second law."""
import math, random
def herm(k,rng):
    a=[[0j]*k for _ in range(k)]
    for i in range(k):
        a[i][i]=complex(rng.uniform(-1.5,1.5))
        for j in range(i): a[i][j]=complex(rng.gauss(0,.6),rng.gauss(0,.6)); a[j][i]=a[i][j].conjugate()
    return a
def run(h,d,s,psi,T=60.0,n=12000):
    k=len(h)
    def g(t,p):
        F=2*s*math.cos(t)
        return [-1j*sum((h[i][j]+F*d[i][j])*p[j] for j in range(k)) for i in range(k)]
    dt=T/n; G=[[0j]*(2*k) for _ in range(2*k)]; t=0
    for m in range(n):
        if m%10==0:
            F=2*s*math.cos(t); v=psi+[F*x for x in psi]
            for i in range(2*k):
                for j in range(2*k): G[i][j]+=v[i]*v[j].conjugate()*10/n
        a=g(t,psi); b=g(t+dt/2,[x+dt/2*y for x,y in zip(psi,a)]); c=g(t+dt/2,[x+dt/2*y for x,y in zip(psi,b)]); e=g(t+dt,[x+dt*y for x,y in zip(psi,c)])
        psi=[x+dt/6*(p+2*q+2*r+w) for x,p,q,r,w in zip(psi,a,b,c,e)]; t+=dt
    return G
def pivots(G):
    G=[r[:] for r in G]; n=len(G); idx=list(range(n)); out=[]
    while idx:
        p=max(idx,key=lambda i:G[i][i].real); out.append(G[p][p].real); idx.remove(p)
        if out[-1]<1e-15: break
        for i in idx:
            q=G[i][p]/G[p][p]
            for j in idx: G[i][j]-=q*G[p][j]
    return out
def unit(v):
    n=math.sqrt(sum(abs(x)**2 for x in v)); return [x/n for x in v]
rng=random.Random(4)
for k in (2,3,4):
    for _ in range(2):
        d=herm(k,rng)
        G=run(herm(k,rng),d,.9,unit([complex(rng.gauss(0,1),rng.gauss(0,1)) for _ in range(k)]))
        least=min(pivots(G)); print(k,"levels, all values of d different: smallest number %.1e"%least); assert least>1e-2
for _ in range(2):                       # three levels, d has the value zero twice, h at random
    d=[[1,0,0],[0,0,0],[0,0,0]]; G=run(herm(3,rng),d,.9,unit([complex(rng.gauss(0,1)) for _ in range(3)]))
    print("3 levels, d has one value twice: smallest number %.1e"%min(pivots(G)))
# Four levels as in Darkstate.lean: the first one acts on the three others, and d has the value zero twice.
def example(x,w2,s):
    w=[math.sqrt(a) for a in w2]; h=[[0.0]*4 for _ in range(4)]; d=[[0.0]*4 for _ in range(4)]
    for i in range(3): h[i+1][i+1]=x[i]; d[0][i+1]=d[i+1][0]=w[i]
    return h,d,unit([1]+[-s*w[i]*(1/(x[i]+1)+1/(x[i]-1)) for i in range(3)])
def weights(x):
    a=[1/(y+1) for y in x]; b=[1/(y-1) for y in x]
    w=[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]; return [v/sum(w) for v in w]
for x in ([-2,.5,3],[-3,.5,2],[-2,0.0,2]):
    for s in (.3,.9):
        h,d,psi=example(x,weights(x),s); p=min(pivots(run(h,d,s,psi)))
        o=min(pivots(run(h,d,s,unit([complex(rng.gauss(0,1)) for _ in range(4)]))))
        print("4 levels at 0 and",x,"strength",s,": smallest number %.1e for the chosen state, %.1e for another one"%(p,o)); assert p<1e-12 and o>1e-3
