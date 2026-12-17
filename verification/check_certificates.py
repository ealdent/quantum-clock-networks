"""Finite checks for Sections 12, 10 and 11. Uses Python 3 standard library only.
Checks the written paths, counts and coefficients, without presupposing
the result. The reductions to these finite checks require the paper proof.
"""
from collections import Counter
from itertools import pairwise, product, permutations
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


ARCS = frozenset({1, 2, 3})
O = 'O'  # Common normalized sector of the two constant words.


def angle_leg(p, q, calibrated):
    """Derive the Section 11 angle and check its contrast before averaging."""
    if q == O:
        p, q = q, p
    if p == O:
        assert q != O and len(q) in (1, 2)
        # U_m is one flip from 000, V_m is one flip from 111.
        origin = frozenset() if len(q) == 1 else ARCS
        changed = origin ^ q
        name = ('eta' if len(q) == 1 else 'zeta', *changed)
    else:
        small, large = sorted((p, q), key=len)
        assert len(small) == 1 and len(large) == 2
        changed = small ^ large
        name = ('xi', *small, *(ARCS - large))
    assert len(changed) == 1, (p, q, 'expected a single flip')
    assert changed <= calibrated, (p, q, 'uncalibrated contrast', changed)
    return name


def check_angles(three):
    central, outer = Counter(), Counter()
    U = {m: frozenset({m}) for m in ARCS}
    V = {m: ARCS - U[m] for m in ARCS}
    for i, j, k in permutations(ARCS):
        # Decode the five actual Section 10 terms under this relabelling.
        high = {local_digits(bits): frozenset(m for m, bit in zip((i, j, k), bits) if bit)
                for bits in assignments(3)}
        ends = [(high[u], high[v]) for u, v in three]
        assert ends == [(U[k], U[j]), (U[j], V[i]), (U[j], V[j]),
                        (U[i], V[j]), (V[j], V[k])]
        for counts, first, fifth in [(central, O, O), (outer, V[i], U[i])]:
            via = [(first,), (), (O,), (), (fifth,)]
            for (start, end), middle in zip(ends, via, strict=True):
                for p, q in pairwise((start, *middle, end)):
                    counts[angle_leg(p, q, {j, k})] += 1

    for counts, a, b in [(central, 6, 2), (outer, 2, 6)]:
        expected = {(kind, m): a for kind in ('eta', 'zeta') for m in ARCS}
        expected.update({('xi', m, n): b for m, n in permutations(ARCS, 2)})
        assert counts == expected
    # The positive combination in Section 11 has coefficients sqrt(2), 1
    # on the central and outer means. Both constraints meet at (r, r).
    x, y = (3 * sqrt(2) - 1) / 16, (3 - sqrt(2)) / 16
    assert min(x, y) > 0
    r = pi / 16
    for label, coefficient in [(('eta', 1), sqrt(2)), (('xi', 1, 2), 1)]:
        assert isclose(x * central[label] + y * outer[label], coefficient)
    assert isclose((x + y) * pi / 2, (1 + sqrt(2)) * r)
    M = (1 + sqrt(2)) / 4
    upper = M * cos(r)
    assert isclose(upper, 0.591956281431, abs_tol=1e-12, rel_tol=0)
    print("Angular weights checked. Mean upper bound", upper)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("These checks require assertions. Run Python without -O.")
    square_and_triangle()
    check_angles(check_paths())
