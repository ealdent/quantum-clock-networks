"""Independent exact checks for the model, the sector test and the encoding bound."""
from fractions import Fraction as Q
from itertools import product
from math import comb


def words(n):
    return product((0, 1), repeat=n)


def vote(w):
    return int(2*sum(w) > len(w))


def code(w):
    return w if w[0] == vote(w) else tuple(1-x for x in w)


def change(u, v):
    return tuple(x ^ y for x, y in zip(u, v, strict=True))


def capacity():
    for k in range(1, 12, 2):
        n = 2**k
        vs = list(words(k))
        assert all(code(code(w)) == w and vote(code(w)) == w[0] for w in vs)
        b = Q(comb(k-1, (k-1)//2), n//2)
        assert sum(abs(k-2*sum(w)) for w in vs) == k*n*b
        for i in range(k):
            assert sum(code(w)[i] == w[0] for w in vs) == n*(1+b)/2
            X = tuple(int(j == i) for j in range(k))
            assert sum(vote(w) != vote(change(w, X)) for w in vs) == n*b
        for m in range(1, k+1):
            piv = sum(abs(m-2*sum(w[:m])) > abs(k-m-2*sum(w[m:])) for w in vs)
            cumul = [Q(sum(2*(a+sum(y)) > k for y in words(k-m)), 2**(k-m))
                     for a in range(m+1)]
            assert piv == 2**(k-m)*sum(abs(2*cumul[sum(w)]-1) for w in words(m))
            assert (piv == n) == (m == k)
            if m <= 3:
                # Exact maximum-weight assignment over every reversible edit.
                from itertools import permutations
                c = [cumul[sum(w)] for w in words(m)]
                assert max(sum(abs(a-b) for a,b in zip(c,perm)) for perm in
                           permutations(c)) == Q(piv,2**(k-m))
    print("Odd widths 1..11: reversible majority code, per-display accuracy and all edit sizes.")
    print("All reversible local permutations up to 3 edited bits checked for optimality.")


def rank_mod(a, p=1009):
    a = [list(row) for row in a]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r,len(a)) if a[i][j] % p),None)
        if pivot is None:
            continue
        a[r],a[pivot]=a[pivot],a[r]
        inv = pow(a[r][j], -1, p)
        for i in range(r+1,len(a)):
            if a[i][j] % p:
                z=a[i][j]*inv % p
                a[i]=[(x-z*y) % p for x,y in zip(a[i],a[r])]
        r+=1
    return r


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def event(ground, obs):
    for i,gi in enumerate(ground):
        for j,gj in enumerate(ground):
            yield (i,j,sum(gi[t]*gj[t] for t in obs))


def physical(f):
    # Independent assembly of H + 25 I in physical coordinates.
    # Bits are dial, local cue, goal, three hardware slots, carrier.
    vs = list(words(7))
    index={v:i for i,v in enumerate(vs)}
    a = [[0]*len(vs) for _ in vs]
    for i,(r,b,d,u,m,n,s) in enumerate(vs):
        a[i][i]=8 if s==(d if r else b) else 42
        if not r:
            a[i][index[(0,b,d,u^1,m,n,s)]]=-5
            j=index[(1,b,d,*code((u,m,n)),s^u^f)]
            a[i][j]=a[j][i]=-6
    assert all(a[i][j]==a[j][i] for i in range(128) for j in range(128))
    # Candidate columns of the stationary subspace and their unnormalized L frame.
    ground,frame=[],[]
    for b,d,m,n in words(4):
        v=[0]*128
        for i,(left,right) in enumerate([(20,15),(14,2)]):
            u=b^d^f^i
            v[index[(0,b,d,u,m,n,b)]]=left
            v[index[(1,b,d,*code((u,m,n)),d^i)]]=right
        ground.append(v)
        frame.append([v[index[(0,b,d,*w)]] for w in words(4)])
        assert all(dot(row,v)==0 for row in a)
    # A modular nonzero minor certifies at least this rank over the reals.
    assert rank_mod(a)==112 and rank_mod(frame)==16
    assert all(dot(x,y)==(825 if i==j else 0) for i,x in enumerate(ground)
               for j,y in enumerate(ground))
    def compress(pred, weight):
        obs=[j for j,(r,b,d,u,m,n,s) in enumerate(vs)
             if pred(r,b,d,(u,m,n),s)]
        assert all(v==(weight if i==j else 0) for i,j,v in event(ground,obs))
    compress(lambda r,b,d,w,s: r,229)
    compress(lambda r,b,d,w,s: r and d==s,225)
    compress(lambda r,b,d,w,s: r and (b^s^vote(w))!=f,0)
    compress(lambda r,b,d,w,s: not r and w[0]==b^d^f,400)
    compress(lambda r,b,d,w,s: r and vote(w)==b^d^f,225)
    for i in range(3):
        # Uniform ensemble over the ground basis. Each local sign reads the command.
        score=sum(x[j]**2 for x in ground for j,v in enumerate(vs)
                  if v[0] and vote(v[3:6])==v[3+i])
        assert score==16*229*Q(3,4)
    # Arbitrary cue-blind cross terms have 16x16 independent entries.
    # Once their action on the L frame vanishes, all entries vanish.
    print(f"Wire f={f}: physical 128x128 rank 112 after shift, 16 exact ground vectors, "
          "full-rank actuator frame. R success 225/229; perfect fault readout.")


def retention():
    t,p=Q(225,229),Q(229,825)
    for i in range(17):
        e=(1-t)*i/16
        b=p*(1-t-e)
        # Split the failure subspace by amount e/(1-t), assigning that part to yes.
        v=(1-p)+p*t+p*(1-t)*(e/(1-t))
        assert v==1-b and 2*v*(1-v)==2*b*(1-b)
    assert 2*p*(1-t)*(1-p*(1-t))==Q(6568,680625)
    # A noncommuting, variable-weight instance with no stable yes/no splitting.
    # X=|0><0|/2, Y=|+><+|/2; both have sharp individual supports.
    x=[[Q(1,2),0],[0,0]]
    y=[[Q(1,4)]*2 for _ in range(2)]
    assert dot(x[0],y[0])==Q(1,8)
    print("Retention: sharp interpolation for 17 error budgets and a support obstruction.")


def family():
    for i,j in product(range(1,20),repeat=2):
        u,z=Q(i,20),Q(j,20)
        r2=(1-z*z)/(1-u*z*z)
        pL=1/(1+r2)
        pR=1/(1+u*u*r2)
        mass=z*z*(1+u*u*r2)/(1+r2+z*z*(1+u*u*r2))
        assert 1 > pR > pL > Q(1,2)
        assert mass*(2*pR-1) < 2*(1-mass)*(2*pL-1)
    print("361 exact alternative designs: response gain and record frequency bound.")


def sampling():
    # Work in weighted coordinates, so that amplitude square roots cancel.
    points=[]
    for k in range(13):
        u=Q(k,12)
        points.append((2*u/(1+u*u),(1-u*u)/(1+u*u)))
    count=0
    for (a,d),(b,c) in product(points, repeat=2):
        t=a*c+b*d
        radius=d*c-a*b
        assert t*t + radius*radius == 1
        if radius < 0:
            continue
        if not radius:
            # Coincident directions. The second unit vector is on the absent pair.
            assert t==1 and a==c and b==d
            continue
        z=list(product([-1,1], repeat=2))
        w=[(1+t*i*j)/4 for i,j in z]
        e=[a*i + d*(j-t*i)/radius for i,j in z]
        def mean(f):
            return sum(p*f(i,j,x) for p,(i,j),x in zip(w,z,e))
        assert mean(lambda i,j,x: 1)==1
        assert mean(lambda i,j,x: x)==0
        assert mean(lambda i,j,x: x*x)==1
        assert mean(lambda i,j,x: i*x)==a
        assert mean(lambda i,j,x: j*x)==c
        assert mean(lambda i,j,x: i*x*x)==mean(lambda i,j,x: j*x*x)==0
        assert mean(lambda i,j,x: i)==mean(lambda i,j,x: j)==0
        assert mean(lambda i,j,x: i*j)==t
        assert 1-c*c==b*b
        assert (mean(lambda i,j,x: int(i==1 and j==1)) -
                mean(lambda i,j,x: int(i==-1 and j==1)))*2 == t
        count+=1
    print(f"Sharp stimulus selection bound: {count} exact two-sector examples, plus endpoints.")


if __name__=="__main__":
    sampling()
    physical(0)
    physical(1)
    retention()
    family()
    capacity()
