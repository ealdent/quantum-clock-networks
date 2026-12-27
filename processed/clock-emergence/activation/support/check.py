"""Exact finite checks of the protected-position, unread-switch and routing results."""
from fractions import Fraction as Q
from itertools import product, permutations

# Unit quaternions in the basis I,-iX,-iY,-iZ. Simultaneous reversal of the
# axes leaves their pairwise dot products and all relevant conditions unchanged.
I = (1, 0, 0, 0)
X, Y, Z = (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
ZERO = (0, 0, 0, 0)


def mul(q, r):
    a,b,c,d = q
    w,x,y,z = r
    return (a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y,
            a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w)


def adj(q):
    a,b,c,d = q
    return (a,-b,-c,-d)


def times(c,q):
    return tuple(c*x for x in q)


def add(q,r):
    return tuple(x+y for x,y in zip(q,r))


def dot(q,r):
    return sum(x*y for x,y in zip(q,r))


def conj(u,v):
    return mul(mul(u,v),adj(u))


def planes():
    # Integer masses can be normalized by their sum. Test squared lengths
    # before taking the square root, so irrational optima are included.
    basis = [I,X,Y,Z]
    pairs = [(0,1,1),(1,0,1),(3,4,5),(4,3,5),(-5,12,13),(-12,-5,13)]
    rotations = {add(times(Q(a,d),i), times(Q(b,d),j))
                 for i,j in permutations(basis,2) for a,b,d in pairs}
    axes = [u for u in rotations if u[0] == 0]
    fixed = remote = 0
    for u in rotations:
        assert mul(u,adj(u)) == I
        t = abs(u[0])
        j = times(-1 if u[0] < 0 else 1, u)
        for a,b in product(range(8),repeat=2):
            total = add(times(a,I),times(b,j))
            d2 = a*a+b*b+2*a*b*t
            assert mul(adj(total),total) == times(d2,I)
            assert (d2 == (a+b)**2) == (a*b == 0 or t == 1)
            assert ((a+b)**2-d2) == 2*a*b*(1-t)
            fixed += 1
    for u,f in product(axes,repeat=2):
        midpoint = times(Q(1,2),add(u,conj(f,u)))
        t = abs(dot(u,f))
        assert dot(midpoint,midpoint) == t*t
        y = times(Q(1,t),midpoint) if t else I
        assert mul(y,adj(y)) == I and conj(f,y) == y and dot(u,y) == t
        assert (mul(f,u)==mul(u,f)) == (t==1)
        # For each trial correction test the upper bound by averaging over
        # the two settings. Then check that the chosen y attains it in both.
        for trial in (I,X,Y,Z,y):
            m0 = mul(adj(u),trial)
            m1 = mul(adj(u),conj(adj(f),trial))
            assert m0[0]+m1[0] <= 2*t
            if trial==y:
                assert m0==m1 and m0[0]==t
            remote += 1
    print(f'Protected cuts: {fixed} cases. Hidden control: {remote} paired tests.')


def edges(n, labels):
    # Prüfer decoding for the labeled tree enumeration.
    live = set(range(n))
    out = []
    for j,v in enumerate(labels):
        w = min(live-set(labels[j:]))
        out.append((w,v))
        live.remove(w)
    out.append(tuple(sorted(live)))
    return out


def test_tree():
    nt = tests = sectors = 0
    axes = (X,Y,Z,(0,Q(3,5),Q(4,5),0))
    for n in range(2,6):
        for labels in product(range(n),repeat=n-2):
            nt += 1
            links = edges(n,labels)
            for e,link in enumerate(links):
                for start,end in (link,link[::-1]):
                    # Orient the chosen cut from protected to accessible.
                    # The other links are oriented away from the calculation
                    # frame, a permissible convention for this test family.
                    order = [(e,start,end)]
                    seen = {start,end}
                    side = {end}
                    required = set()
                    while len(seen)<n:
                        for k,(u,v) in enumerate(links):
                            if (u in seen)==(v in seen):
                                continue
                            if v in seen:
                                u,v = v,u
                            seen.add(v)
                            order.append((k,u,v))
                            if u in side:
                                side.add(v)
                                required.add(k)
                    table = {}
                    for bits in range(1 << (n-1)):
                        if bits >> e & 1:
                            continue
                        tx,ty = {start:I},{start:I}
                        for k,u,v in order:
                            tx[v] = mul(axes[k] if (bits>>k)&1 else I,tx[u])
                            ty[v] = mul(axes[k] if k==e or (bits>>k)&1 else I,ty[u])
                        # Protected position fixes the logical map. The
                        # same table must intertwine every link exactly.
                        w = {v:mul(ty[v],adj(tx[v])) for v in range(n)}
                        assert {v for v in w if w[v] != I} == side
                        for k,u,v in order:
                            xrot = axes[k] if (bits>>k)&1 else I
                            yrot = axes[k] if k==e else xrot
                            assert mul(w[v],xrot)==mul(yrot,w[u])
                        table[bits] = w
                        sectors += 1
                    essential = {k for k in range(n-1) if k!=e
                                 and any(w != table[key^(1<<k)] for key,w in table.items())}
                    assert essential == required
                    assert bool(required)==(len(side)>1)
                    tests += 1
    print(f'Position and setting dependencies: {nt} trees, {tests} oriented cuts, '
          f'{sectors} settings.')


def phased_square():
    # Logical frame at the middle. Both protected positions are leaves.
    def step(i, x, repair):
        rotation = (X,Z)[i]
        sign = (-1)**(x>>i & 1)
        if i==0 and repair and x&2:
            sign = -sign
        return times(sign,rotation)

    for x in range(4):
        for repair in (False,True):
            for i in (0,1):
                assert mul(step(i,x^(1<<i),repair),step(i,x,repair))==I
            a = mul(step(0,x^2,repair),step(1,x,repair))
            b = mul(step(1,x^1,repair),step(0,x,repair))
            assert a == (b if repair else times(-1,b))
    print('Two inward switches: all four assignments with and without phase repair.')


def routing():
    # Weighted target with rank up to four and nontrivial logical frame.
    n = 0
    for weights in product(range(1,6), repeat=4):
        if max(weights)!=weights[0]:
            continue
        a = [Q(i,sum(weights)) for i in weights]
        u = [mul(i,(Q(3,5),Q(4,5),0,0)) for i in (I,X,Y,Z)]
        assert all(dot(ui,uj)==(i==j) for i,ui in enumerate(u)
                   for j,uj in enumerate(u))
        projection = ZERO
        for i in range(4):
            routed = mul(u[i],adj(u[0]))
            if not i:
                assert routed==I
            projection = add(projection,times(a[i],mul(adj(u[i]),routed)))
        assert projection==adj(u[0])
        assert sum(a[1:])==1-max(a)
        n += 1
    # For fixed port mass in the exact interval, rotate the two-dimensional
    # apparatus basis. A,B below are the unnormalized coefficient matrices.
    k = 0
    for aa,bb in ((4,3),(12,5),(15,8),(21,20),(7,7)):
        for C0,S0,D0 in ((1,0,1),(3,4,5),(4,3,5),(-5,12,13),(0,1,1)):
            C,S = Q(C0,D0),Q(S0,D0)
            A = add(times(C*aa,I),times(S*bb,X))
            B = add(times(-S*aa,I),times(C*bb,X))
            q = Q(dot(B,B),aa*aa+bb*bb)
            assert Q(bb*bb,aa*aa+bb*bb) <= q <= Q(aa*aa,aa*aa+bb*bb)
            assert dot(A,A)+dot(B,B)==aa*aa+bb*bb
            # Validate reconstruction including the logical rotation, without roots.
            m = mul(A,adj(A))
            w = mul(B,adj(A))
            assert add(times(C,m),times(-S,w))==times(aa,adj(A))
            assert add(times(S,m),times(C,w))==times(bb,mul(X,adj(A)))
            k+=1
    print(f'Routing: {n} four-rotation targets, {k} fixed-weight reconstructions.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled.')
    planes()
    test_tree()
    phased_square()
    routing()
