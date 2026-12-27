"""Independent exact return-flow checks. Only integer and rational arithmetic."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random


def overlap(entries, length, d, x, y):
    """D for a real matrix K with entries divided by length. x,y are site masks."""
    columns = defaultdict(list)
    for a,i,z in entries:
        columns[(i & ~x,a & y)].append(((i & x,a & ~y),z))
    gram = defaultdict(int)
    for col in columns.values():
        for (p,u),(q,v) in product(col, repeat=2):
            gram[p,q]+=u*v
    return Q(sum(u*u for u in gram.values()), length**4*d*2**(x.bit_count()+y.bit_count()))


def transpose(a):
    return list(zip(*a))


def mul(a,b):
    return [[sum(i*j for i,j in zip(r,c)) for c in transpose(b)] for r in a]


def sub(a,b):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]


def norm2(a):
    return sum(x*x for r in a for x in r)


def signs(d,mask):
    for a,b in product((i for i in range(d) if i & ~mask==0),repeat=2):
        yield [[(1-2*((b & j).bit_count() % 2)) if i==j^a else 0 for j in range(d)]
               for i in range(d)]


def direct(k,l,x,y):
    """Average over a complete basis of probes, keeping both legs inside separately."""
    d=len(k)
    out=mul(k,transpose(k))
    total=bare=0
    for u in signs(d,x):
        z=mul(mul(k,u),transpose(k))
        for v in signs(d,y):
            c=sub(mul(z,v),mul(v,z))
            total+=norm2(c)
            bare+=norm2(mul(mul(out,c),out))
    norm=2*d*l**4*4**(x.bit_count()+y.bit_count())
    return Q(total,norm),Q(bare,norm*l**8)


def verify(k,l,full=False):
    d=len(k)
    assert mul(mul(k,transpose(k)),k)==[[l*l*z for z in row] for row in k]
    entries=[(a,i,k[a][i]) for a,i in product(range(d),repeat=2) if k[a][i]]
    alpha=Q(norm2(k),l*l*d)
    labs=[1 << i for i in range(d.bit_length()-1)]
    # K and transpose are identical only in special cases.
    flipped=[(i,a,z) for a,i,z in entries]
    D={}
    for x,y in product(range(d),repeat=2):
        D[x,y]=alpha-overlap(entries,l,d,x,y)
        assert D[x,y]==alpha-overlap(flipped,l,d,y,x)
        assert 0<=D[x,y]<=alpha
    for x in range(d):
        assert max(D[0,x],D[x,0])<=alpha*(1-alpha)
        y=d-1-x
        cut=D[x,y]
        assert cut==D[y,x]
        crossing=[D[i,j] for i,j in product(labs,repeat=2) if i & x and j & y]
        if crossing:
            assert max(crossing)<=cut<=sum(crossing)
    for i,j in permutations(labs,2):
        if full:
            g,h=direct(k,l,i,j)
            assert D[i,j]==g+D[i,0]
            assert 0<=g-h<=D[0,j]
        # Every reverse cut carries at least this much weight.
        for x in range(d):
            if x & j and not x & i:
                assert D[i,j]<=sum(D[a,b] for a,b in product(labs,repeat=2)
                                    if a & x and not b & x)
    return D


def permutation(perm):
    return [[int(i==j) for j in perm] for i in range(len(perm))]


def phase_lifts():
    # A monomial matrix is represented by (destination, exponent of i) per column.
    def compose(u,v):
        return tuple((u[i][0],(u[i][1]+x)%4) for i,x in v)
    def inverse(u):
        return tuple((j,(-x)%4) for _,j,x in sorted((i,j,x) for j,(i,x) in enumerate(u)))
    count=0
    for z in product(range(4),repeat=4):
        for s in (0,1):
            u=tuple((i^s,z[i]) for i in range(2))
            v=tuple((i^s^1,z[2+i]) for i in range(2))
            w=compose(inverse(u),v)
            assert tuple(i for i,_ in w)==(1,0)
            assert compose(compose(u,w),inverse(u))==compose(compose(v,w),inverse(v))
            count+=1
    print(f"{count} phase lifts of two classically silent reverse maps: common phase transported.")


def main():
    count=0
    for m in range(1,5):
        for domain in combinations(range(4),m):
            for image in permutations(range(4),m):
                pairs=set(zip(domain,image))
                verify([[int((i,j) in pairs) for i in range(4)] for j in range(4)],1,True)
                count+=1
    print(f"{count} nonempty two-bit partial permutations: all cut, adjoint and direct tests.")
    rng=Random(8123)
    for trial in range(48):
        # Dense rational reflections, with controlled loss of rank at the input.
        v=[rng.randint(1,4) for _ in range(8)]
        l=sum(x*x for x in v)
        cols=list(range(8))
        rng.shuffle(cols)
        k=[[(l*(i==j)-2*v[i]*v[j]) if t>=trial%8 else 0
            for t,j in enumerate(cols)] for i in range(8)]
        verify(k,l,trial<4)
    print("48 rational three-bit maps spanning every positive rank: balanced cuts and return bounds.")
    ring=permutation([((i<<1) & 7) | (i>>2) for i in range(8)])
    D=verify(ring,1,True)
    for i,j in ((1,2),(2,4),(4,1)):
        assert (D[i,j],D[j,i])==(Q(3,4),0)
    print("Three-cell shift: directional strengths 3/4 on the cycle, zero on its reverse.")
    parity=[[int(i==j and ((i>>1)==0 or (i>>1)==3)) for j in range(8)] for i in range(8)]
    D=verify(parity,1)
    assert D[1,0]==0 and D[6,0]==Q(1,4)
    assert direct(parity,1,1,6)==(Q(1,4),0)
    assert direct(parity,1,6,1)==(0,0)
    print("Restricted identity: raw difference 1/4, both compressed signals zero.")
    phase_lifts()


if __name__=="__main__":
    main()
