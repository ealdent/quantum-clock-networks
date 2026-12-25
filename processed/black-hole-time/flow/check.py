"""Small exact operator tests in Q[sqrt(-d)], d=1 or 3. Standard library only."""
from fractions import Fraction as R
from itertools import permutations, product

if not __debug__:
    raise RuntimeError("enable assertions")


class Q:
    def __init__(self,x=0,y=0):
        self.x,self.y=R(x),R(y)
    def __add__(self,b):
        b=convert(b)
        return Q(self.x+b.x,self.y+b.y)
    __radd__=__add__
    def __neg__(self):
        return Q(-self.x,-self.y)
    def __sub__(self,b):
        return self+(-b)
    def __rsub__(self,b):
        return b+(-self)
    def __mul__(self,b):
        b=convert(b)
        return Q(self.x*b.x-d*self.y*b.y,self.x*b.y+self.y*b.x)
    __rmul__=__mul__
    def __eq__(self,b):
        b=convert(b)
        return self.x==b.x and self.y==b.y
    def conj(self):
        return Q(self.x,-self.y)


def convert(x):
    return x if isinstance(x,Q) else Q(x)


def mat(n,f):
    return [[convert(f(i,j)) for j in range(n)] for i in range(n)]


def mul(a,b):
    return mat(len(a),lambda i,j:sum(a[i][k]*b[k][j] for k in range(len(a))))


def trace(a):
    return sum(row[i] for i,row in enumerate(a))


def dot(a,b):
    return sum(a[i][j]*b[j][i] for i in range(len(a)) for j in range(len(a)))


def check_record(n):
    global d
    d=3 if n==3 else 1
    j=Q(0,1)
    # The visible memory and its splitting. No initialization or ready symbol.
    if n==3:
        z=[Q(1),(-1+j)*R(1,2),(-1-j)*R(1,2)]
        phase=[Q(1),Q(1),z[1]]
        group=[0,1,1]
        S=[[-1,0,0],[0,0,-1],[0,-1,0]]
    else:
        z=[Q(1),j,Q(-1),-j]
        phase=[Q(1),Q(1),Q(1),j]
        group=[0,1,2,1]
        S=[[-1,0,0,0],[0,0,0,-1],[0,0,1,0],[0,-1,0,0]]
    f,h=R(4,5),R(3,5)
    def u(k):
        v,m=divmod(k,n)
        return phase[m]*[f,z[m],h][v]
    def code_element(i,k):
        a,r=divmod(i,n)
        b,s=divmod(k,n)
        identity=([f,0,h][a]*[f,0,h][b]+int(a==b==1))
        flip=R([[0,4,0],[4,0,3],[0,3,0]][a][b],5)
        return (identity*int(r==s)-flip*S[r][s])/2
    N=3*n
    P=mat(N,code_element)
    K=mat(N,lambda i,k: [[0,4,0],[4,0,3],[0,3,0]][i//n][k//n]*int(i%n==k%n)
          + 5*S[i%n][k%n]*int(i//n==k//n))
    rho=mat(N,lambda i,k: u(i)*u(k).conj()*R(int(group[i%n]==group[k%n]),2*n))
    assert trace(rho)==1 and mul(P,P)==P and mul(P,rho)==rho
    assert mul(K,rho)==mat(N,lambda *_:0)
    dephase=lambda classify: mat(N,lambda i,k:rho[i][k]*int(classify(i)==classify(k)))
    pin=dephase(lambda i:i%n)
    assert dot(P,pin)==1-R(1,n)
    assert mul(K,pin)!=mul(pin,K)
    mem=mat(n,lambda i,k:sum(rho[t*n+i][t*n+k] for t in range(3)))
    assert all(mem[m][m]==R(1,n) for m in range(n))
    if n==4:
        assert mem==mat(n,lambda i,k:R(int(i==k),4))
    else:
        assert mem[1][2]*mem[2][1]==R(1,36)
        assert dot(mem,mem)==R(7,18)
    def exterior(state,m):
        return mat(3,lambda i,k:state[i*n+m][k*n+m]*n*int((i==0)==(k==0)))
    states=[exterior(rho,m) for m in range(n)]
    G=[[0]*n for _ in range(n)]
    for m,a in enumerate(states):
        assert a==exterior(pin,m)==exterior(dephase(lambda k:k//n==0),m)
        for r,b in enumerate(states):
            score=(4*dot(a,b)-(1+f**4+h**4))*R(1,2*h*h)
            assert score==(z[m]*z[r].conj()).x
            G[m][r]=score.x
    erased=dephase(lambda i:i//n==2)
    assert all(exterior(erased,m)==exterior(erased,0) for m in range(n))
    # Test actual spectral projectors in the accessible energy blocks.
    # The difference has eigenvalues ±r on each nonzero two-way block.
    if n==4:
        assert dot(states[0],states[0])==R(353,625)
        assert dot(states[0],states[1])==R(481,1250)
        assert dot(states[0],states[2])==R(128,625)
    def event(block,scale):
        # Projection onto the positive eigenvalue, 0 on its kernel.
        a=mat(len(block),lambda i,j:block[i][j]*(1/scale))
        a2=mul(a,a)
        assert mul(a2,a)==a and trace(a)==0
        e=mat(len(block),lambda i,j:(a2[i][j]+a[i][j])*R(1,2))
        assert trace(e)==1 and mul(e,e)==e
        assert dot(e,block)==scale
        return scale
    total=0
    for high in (True,False):
        inds=[i for i in range(N) if (i//n==0)==high]
        A=mat(len(inds),lambda i,j:rho[inds[i]][inds[j]]-pin[inds[i]][inds[j]])
        total+=event(A,(f*f/2 if high else 1-f*f/2)/n)
    assert total==R(1,n)
    capture=sum(event(mat(3,lambda i,k:(rho[i*n+m][k*n+m]-erased[i*n+m][k*n+m])*int(i!=0 and k!=0)),
                      h/(2*n)) for m in range(n))
    assert capture==R(3,10)
    print(f"{n} symbols. Optimal success against pointer collapse {(1+total)/2},"
          f" capture collapse {(1+capture)/2} with intact pointer.")
    best=max(sum(e[i]*e[k]*G[i][k] for i in range(n) for k in range(n))/n**2
             for e in product([-1,1],repeat=n))
    assert best=={3:R(4,9),4:R(1,2)}[n]
    symmetries=sum(all(G[i][k]==G[p[i]][p[k]] for i in range(n) for k in range(n))
                   for p in permutations(range(n)))
    assert symmetries==2*n
    print(f"{n} positions: signed Gram maximum {best}, pointer loss 1/{n}, "
          f"{symmetries} distance symmetries. Exact K, memory and collapse checks passed.")


def null_model():
    # General stationary trimer with unrelated scalar coupling strengths.
    count=0
    for g,b in product(range(1,6),repeat=2):
        K=mat(3,lambda i,k: [[0,g,0],[g,0,b],[0,b,0]][i][k])
        K2=mul(K,K)
        for s,t in product(range(-3,4),repeat=2):
            rho=mat(3,lambda i,k: 1000*int(i==k)+s*K[i][k]+t*K2[i][k])
            assert mul(K,rho)==mul(rho,K)
            pin=mat(3,lambda i,k:rho[i][k]*int((i==2)==(k==2)))
            assert (mul(K,pin)==mul(pin,K))==(s==0 and t==0)
            count+=1
    print(count,"stationary trimer and dephasing pairs passed.")


check_record(3)
check_record(4)
null_model()


def silent_observer():
    # Coordinate order is field bit then absorber bit. A real projective
    # measurement within the exactly degenerate middle pair, outcome averaged.
    count=0
    for i in range(1,11):
        r=R(i,10)
        u=1/(1+r)
        v=r*u
        for j in range(11):
            t=R(j,10)
            x,z=(1-t*t)/(1+t*t),2*t/(1+t*t)
            # Pinch by the projectors (I ± (x Z+z X))/2.
            f=a=0
            for sign in (1,-1):
                f+=v*(sign*z/2)**2
                a+=u*(sign*z/2)**2
                assert (1+sign*x)**2+z*z==2*(1+sign*x)
            assert f==r*a
            assert (f!=0 or a==0)
            count+=1
        # Energy-preserving but not unital. Reset |10> to |01>, retaining |01>.
        ref=(u*u,u*v,v*u,v*v)
        out=(ref[0], ref[1]+ref[2], 0, ref[3])
        assert sum(out)==1 and sum(ref[1:3])==sum(out[1:3])
        defect=sum(abs(m-n) for m,n in zip(out,ref))/2
        assert defect==u*v and (1+r)*defect==r*u
    print(count,"energy-respecting projective checks and 10 nonunital saturation cases.")


silent_observer()
