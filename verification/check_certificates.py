"""Finite checks for Sections 12, 10 and 11. Uses Python 3 standard library only.
Checks the written paths, counts and coefficients, without presupposing
the result. The reductions to these finite checks require the paper proof.
"""
from collections import Counter
from itertools import product, permutations
from math import sqrt, pi, cos, isclose


def assignments(n):
    return product((0,1), repeat=n)


def counts(n):
    return Counter(tuple(1 + x[i] - x[i-1] for i in range(n))
                   for x in assignments(n))


def local_digits(bits):
    return ''.join(str(2*x+y) for x,y in zip(bits,bits[1:]+bits[:1]))


def swap(edge, positions):
    u, v = map(list, edge)
    for j in positions:
        u[j-1], v[j-1] = v[j-1], u[j-1]
    return ''.join(u), ''.join(v)


def split(edge, positions, middle):
    """Apply a triangle inequality in the indicated partial transpose."""
    a,b=swap(edge,positions)
    route=[a]+middle+[b]
    return [swap(e,positions) for e in zip(route,route[1:])]


def encode(n,ones):
    return local_digits(tuple(int(i in ones) for i in range(1,n+1)))


def distances(n,flips):
    """Shortest flips on bit words with constant sector identified."""
    def label(x):
        return local_digits(x) if any(x) and not all(x) else 'O'
    vertices=set(map(label,assignments(n)))
    paths={(u,v):(0 if u==v else 100) for u in vertices for v in vertices}
    for x in assignments(n):
        for flip in flips:
            if len({x[i-1] for i in flip})==1:
                y=tuple(1-x[j] if j+1 in flip else x[j] for j in range(n))
                paths[label(x),label(y)]=1
    for w in vertices:
        for u in vertices:
            for v in vertices:
                paths[u,v]=min(paths[u,v],paths[u,w]+paths[w,v])
    return paths


def square_and_triangle():
    c=counts(4)
    assert sum(c.values())==16
    r=[(1,1),(0,2),(2,0)]
    s=[r[0],r[2],r[1]]
    block=[[c[x+y] for y in s] for x in r]
    assert block==[[2,1,1],[1,0,1],[1,1,0]]
    for k in [1,3]:
        rows={x[:2] for x in c if sum(x[:2])==k}
        cols={x[2:] for x in c if sum(x[:2])==k}
        assert len(rows)==len(cols)==2 and all(c[x+y]==1 for x in rows for y in cols)
    def det(m):
        (a,b,c),(d,e,f),(g,h,i)=m
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    assert det(block)==0 and isclose(det([[sqrt(x) for x in r] for r in block]),2-sqrt(2))
    print("Square middle block and rank jump confirmed.")
    target=counts(3)
    filtered=Counter()
    for x in assignments(3):
        local=tuple(1+x[j]-x[j-1] for j in range(3))
        amp=1/sqrt(8)
        for q in local:
            amp*=2**(-0.5 if q==1 else -0.25)
        filtered[local]+=amp
    assert all(isclose(filtered[v],sqrt(n/8)/2) for v,n in target.items())
    assert isclose(sum(a*a for a in filtered.values()),1/4)
    for k in range(3):
        def step(x):
            return tuple(q+(j==k)-(j==(k+1)%3) for j,q in enumerate(x))
        assert sorted(n*target[step(x)] for x,n in target.items() if target[step(x)])==[1,1,2,2]
    print("Triangle filter, success probability 1/4, and all edge weights confirmed.")


def check_paths():
    a,b,c=split(('000','333'),[2],['110','223'])
    three=split(a,[3],['122'])+[b]+split(c,[3],['211'])
    assert three==[('012','120'),('120','132'),('120','213'),('201','213'),('213','321')]
    d=distances(3,[(2,),(3,)])
    assert [d[e] for e in three]==[2,1,2,1,2]
    a,b=split(('0000','3333'),[2,3],['1010'])
    four=split(a,[4],['1202'])+split(b,[2],['0212'])
    assert four==[('0012','1200'),('1200','1332'),('1200','0012'),('0012','3213')]
    d=distances(4,[(1,2),(2,3),(3,4),(4,1)])
    assert [d[e] for e in four]==[2,1,2,1]
    d=distances(4,[(1,),(3,)])
    for invert in (False,True):
        def code(ones):
            return encode(4,set(range(1,5))-set(ones) if invert else ones)
        edge=code([]),code([1,3])
        assert swap(edge,[2,3])==(code([3]),code([1]))
        sub=split(edge,[2,3],[code([1,3])])
        assert [d[e] for e in sub]==[1,1]
        assert d['O',edge[1]]==2
    print("Partial transposes and flip paths confirmed for all endpoint patterns.")
    return three


def check_angles(three):
    # Track every named calibrated angle in both averaged inequalities.
    central=Counter()
    outer=Counter()
    for i,j,k in permutations([1,2,3]):
        full={i,j,k}
        one=lambda a: encode(3,[a])
        two=lambda a: encode(3,full-{a})
        def permuted(word):
            bits=next(x for x in assignments(3) if local_digits(x)==word)
            return encode(3,[l for l,x in zip((i,j,k),bits) if x])
        assert [(permuted(u),permuted(v)) for u,v in three]==[
            (one(k),one(j)),(one(j),two(i)),(one(j),two(j)),(one(i),two(j)),(two(j),two(k))]
        def x(m,n):
            assert m!=n and full-{m,n} <= {j,k}
            return ('x',m,n)
        central.update([('a',k),('a',j),x(j,i),('a',j),('b',j),x(i,j),('b',j),('b',k)])
        outer.update([x(k,i),x(j,i),x(j,i),('a',j),('b',j),x(i,j),x(i,j),x(i,k)])
    for cnt,ca,cb in [(central,6,2),(outer,2,6)]:
        assert len(cnt)==12
        assert all(n==(cb if key[0]=='x' else ca) for key,n in cnt.items())
    M=(1+sqrt(2))/4
    print("Angular weights checked. Mean upper bound",M*cos(pi/16))


if __name__=="__main__":
    square_and_triangle()
    check_angles(check_paths())
