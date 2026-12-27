"""Rational tests and rank certificates by reduction of Gaussian rationals."""
from itertools import combinations, product
from collections import deque
from fractions import Fraction as Q

P = 1009
assert all(P % d for d in range(2, 33))
i = next(a for a in range(P) if (a*a+1) % P == 0)


def scalar(n, d=1):
    return n * pow(d, -1, P) % P


def mat(rows):
    return [[x % P for x in r] for r in rows]


def eye(n):
    return [[int(j == k) for k in range(n)] for j in range(n)]



def mul(a, b):
    c = list(zip(*b))
    return [[sum(x*y for x, y in zip(r, s, strict=True)) % P for s in c] for r in a]


def add(a, b, scale=1):
    return [[(x+scale*y) % P for x, y in zip(r, s, strict=True)] for r, s in zip(a,b,strict=True)]


def adj2(a):
    (x, y), (z, w) = a
    return mat([[w,-y],[-z,x]])


def rot(axis):
    x, y, z, d = axis
    assert x*x + y*y + z*z == d*d
    return [[scalar(i*z,d),scalar(y+i*x,d)],[scalar(-y+i*x,d),scalar(-i*z,d)]]


def eliminate(rows, width):
    basis = {}
    for a in rows:
        a = a[:]
        for j in range(width):
            x = a[j] % P
            if not x:
                continue
            if j in basis:
                a = [(b-x*c) % P for b,c in zip(a,basis[j],strict=True)]
            else:
                inv = pow(x,-1,P)
                basis[j] = [b*inv % P for b in a]
                break
    return basis


def inverse(A):
    n = len(A)
    B = eliminate([x+y for x, y in zip(A,eye(n))], n)
    assert len(B) == n
    C = [B[k] for k in range(n)]
    for j in reversed(range(n)):
        for k in range(j):
            C[k] = [(a-C[k][j]*b) % P for a,b in zip(C[k],C[j])]
    ans = [r[n:] for r in C]
    assert mul(A,ans) == eye(n)
    return ans


def frames(n, edges, gates, x, root):
    T = [None]*n
    T[root] = eye(2)
    todo = deque([root])
    while todo:
        v = todo.popleft()
        for j, (a,b) in enumerate(edges):
            if v not in (a,b):
                continue
            w = a+b-v
            if T[w] is not None:
                continue
            U = gates[j] if a == v else adj2(gates[j])
            T[w] = mul(U,T[v]) if (x >> j) & 1 else T[v]
            todo.append(w)
    assert all(T)
    return T


def compressed(edges, axes):
    n, m = 1+len(edges),len(edges)
    N = 2*n
    gates = list(map(rot,axes))
    blocks = [[[0]*N for _ in range(N)] for _ in range(4)]
    for x in range(1 << m):
        T = [frames(n,edges,gates,x,r) for r in range(n)]
        for v in range(n):
            W = [sum((t[v][j] for t in T),[]) for j in range(2)]
            # T^dagger columns are rows of stacked inverses transposed.
            WT = [row for t in T for row in adj2(t[v])]
            for j,k in product(range(2), repeat=2):
                outer = [[r[j]*a % P for a in W[k]] for r in WT]
                blocks[2*j+k] = add(blocks[2*j+k], outer)
    G = add(blocks[0],blocks[3])
    inv = inverse(G)
    B = [mul(inv, A) for A in blocks]
    assert add(B[0],B[3]) == eye(N)

    def system():
        for A in B[:3]:
            for j,k in product(range(N),repeat=2):
                row = [0]*(N*N)
                for l in range(N):
                    row[j*N+l] += A[l][k]
                    row[l*N+k] -= A[j][l]
                yield row
    return len(eliminate(system(), N*N)), N*N-1


X, Y, Z = (1,0,0,1),(0,1,0,1),(0,0,1,1)
B,C,D,E = (3,4,0,5),(2,3,6,7),(4,-4,7,9),(-3,4,12,13)


def shape(edges):
    """Neighbor-parenthesization, minimized over all roots."""
    def term(v, parent):
        return '(' + ''.join(sorted(term(a+b-v,v) for a,b in edges
                                     if v in (a,b) and a+b-v != parent)) + ')'
    return min(term(v,-1) for v in range(len(edges)+1))


def trees(maxsize):
    group = [()]
    for n in range(2,maxsize+1):
        nxt = {}
        for tree in group:
            for v in range(n-1):
                larger = tree+((v,n-1),)
                nxt.setdefault(shape(larger),larger)
        group = list(nxt.values())
        yield n, group


def certify():
    assert compressed([(0,1)], [X]) == (13,15)
    assert compressed([(0,1),(1,2)], [X,Z]) == (35,35)
    print("Three positions with the original two axes: rank 35/35.")
    witnesses = [X,B,C,D,E,(2,6,9,11),(8,4,1,9)]
    for n, group in trees(7):
        if n == 2:
            continue
        assert len(group) == [1,2,3,6,11][n-3]
        for edges in group:
            rank, upper = compressed(edges, witnesses[:n-1])
            assert rank == upper, (edges,rank,upper)
        print(f"{n} vertices: {len(group)} unlabeled shapes, every rank {upper}/{upper}.",flush=True)


def system_rows(n, edges, gates, pinned=None):
    """Use a spanning tree to solve transport. Retain every other equation."""
    m = len(edges)
    W = 2*(1 << m)
    T = [frames(n,edges,gates,x,0) for x in range(1 << m)]
    def row(v, x, j):
        r = [0]*W
        r[2*x:2*x+2] = T[x][v][j]
        return r
    for x in range(1 << m):
        for k,(a,b) in enumerate(edges):
            rhs = mul(gates[k], T[x][a]) if (x>>k)&1 else T[x][a]
            for j in range(2):
                if T[x][b][j] != rhs[j]:
                    r = row(b,x,j)
                    r[2*x:2*x+2] = [(u-v)%P for u,v in zip(T[x][b][j],rhs[j])]
                    yield r
                if pinned is not None and not (x>>k)&1:
                    v = pinned[k]
                    yield [a-b for a,b in zip(row(v,x,j),row(v,x^(1<<k),j))]
        if pinned is None:
            for v in range(n):
                for k,l in combinations([j for j,e in enumerate(edges) if v in e],2):
                    u,w = 1<<k,1<<l
                    if x & (u|w):
                        continue
                    for j in range(2):
                        yield [a-b-c+d for a,b,c,d in zip(row(v,x,j),row(v,x|u,j),
                                row(v,x|w,j),row(v,x|u|w,j))]


def kernels():
    ts, pins, assignments = 0,0,0
    for n,group in trees(5):
        for edges in group:
            m = n-1
            gates = [rot(A) for A in [X,Z,B,C][:m]]
            width = 2 << m
            assert width-len(eliminate(system_rows(n,edges,gates),width)) == 2*n
            ts += 1
            for contacts in product(*edges):
                heads = [a+b-v for (a,b),v in zip(edges,contacts)]
                dim = width-len(eliminate(system_rows(n,edges,gates,contacts),width))
                assert dim == (2 if len(set(heads)) == m else 0)
                pins += 1
                if dim == 0:
                    continue
                root, = set(range(n))-set(heads)
                for x in range(1<<m):
                    T = frames(n,edges,gates,x,root)
                    for j,(a,b) in enumerate(edges):
                        S = frames(n,edges,gates,x^(1<<j),root)
                        assert T[contacts[j]] == S[contacts[j]]
                        assert T[heads[j]] != S[heads[j]]
                    assignments += 1
    for n in (3,4,5):
        edges = [(j,(j+1)%n) for j in range(n)]
        gates = [rot(A) for A in [X,Z,B,C,D][:n]]
        width = 2 << n
        assert len(eliminate(system_rows(n,edges,gates),width)) == width
    # Necessity of nonparallel axes for the marked-contact root claim.
    rows = system_rows(3, ((0,1),(1,2)), [rot(X),rot(X)], (0,2))
    assert 8-len(eliminate(rows,8)) == 2
    print(f"Transport reduction: {ts} small trees, {pins} endpoint configurations, "
          f"{assignments} rooted switch words, 3 forbidden cycles and a commuting control.")


def star():
    # The exact symmetry uses only the real projectors, even on irrational axes.
    def plane(a):
        v = a[:3]
        d = sum(x*x for x in v)
        return [Q(int(j==k))-Q(v[j]*v[k], d) for j in range(3) for k in range(j,3)]
    planes = [plane(a) for a in (X,Y,(1,1,0),(1,-1,0))]
    assert all(a+b == c+d for a,b,c,d in zip(*planes))
    ps = [plane(a) for a in (X,B,C,D,E,(2,6,9),(8,4,1))]
    rows = [[scalar(v.numerator,v.denominator) for v in r] for r in ps]
    assert len(eliminate(rows[:6],6)) == len(eliminate(rows,6)) == 6
    # Determine a rational relation with last coefficient -1 by exact elimination.
    a = [list(r) for r in zip(*ps)]
    for j in range(6):
        k = next(k for k in range(j,6) if a[k][j])
        a[j],a[k] = a[k],a[j]
        a[j] = [x/a[j][j] for x in a[j]]
        for k in range(6):
            if k != j:
                a[k] = [x-a[k][j]*y for x,y in zip(a[k],a[j])]
    weights = [r[-1] for r in a]+[-1]
    assert all(sum(x*y for x,y in zip(weights,col)) == 0 for col in zip(*ps))
    print("Four- and seven-leaf star relations verified over the rationals.")


def exercise_known_root():
    # Path rooted at its middle.  Sector probabilities (z1+z2)^2/8.
    weights = {(a,b): Q((a+b)**2,8) for a,b in product((-1,1),repeat=2)}
    assert sum(weights.values()) == 1
    assert sum(p for (a,b),p in weights.items() if a == b) == 1
    for j in (0,1):
        assert sum(p for x,p in weights.items() if x[j] == 1) == Q(1,2)
    # Center X-basis switch states: uniform maps to (z1+z2)/sqrt2.
    # At the leaves a controlled copy of the path bit and a sign suffice.
    gates = [rot(X),rot(Z)]
    for v in [1,2]:
        j = v-1
        for k in range(2):
            c = [1 if ((x>>j)&1) == k else 0 for x in range(4)]
            d = [(1 if k==0 else -1) if x == 3*k else 0 for x in range(4)]
            # normalizing c requires sqrt(2). d has integer amplitudes.
            assert sum(t*t for t in c) == 2*sum(t*t for t in d) == 2
            for x in range(4):
                if d[x]:
                    assert frames(3,[(0,1),(0,2)],gates,x,0)[v] == (gates[j] if k else eye(2))
    # Squared average overlap for two roots at graph distance d.
    for n,group in trees(5):
        for edges in group:
            gates = list(map(rot,[X,Z,B,C][:n-1]))
            for r,s in combinations(range(n),2):
                paths = [frames(n,edges,gates,x,r)[s] for x in range(1<<(n-1))]
                distance = sum(paths[1<<j]!=eye(2) for j in range(n-1))
                total = [[0]*2 for _ in range(2)]
                for a in paths:
                    total = add(total,a,scalar(1,len(paths)))
                assert mul(adj2(total),total) == [[scalar(x,2**distance) for x in row] for row in eye(2)]
    print("Known-origin pair construction and overlap identities passed.")


def check_reader():
    # Real quaternions in the basis (I, iX, iZ, (iX)(iZ)).
    # Reconstruct the returned carrier for each word before taking the Gram matrix.
    def times(u,v):
        a,b,c,d = u
        e,f,g,h = v
        return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
                a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)
    def adj(u):
        a,b,c,d = u
        return a,-b,-c,-d
    def dot(u,v):
        return sum(a*b for a,b in zip(u,v))
    units = eye(4)
    words = list(product((0,1),repeat=2))
    probed = [[units[0],units[a],units[2*b]] for a,b in words]
    target = [[4,2,2],[2,4,1],[2,1,4]]
    for v in range(3):
        for r in range(3):
            amps = [[times(adj(u),times(t[v],adj(t[r]))) for u in t] for t in probed]
            high = [tuple(sum((-1)**(a+b)*z[w][j] for (a,b),z in zip(words,amps))
                          for j in range(4)) for w in range(3)]
            for w,l in product(range(3),repeat=2):
                total = sum(dot(z[w],z[l]) for z in amps)
                assert total == target[w][l]
                if r == 0:
                    assert Q(dot(high[w],high[l]),4) == int(v != 0 and w == l == 3-v)
    def characteristic(t):
        return (t-4)*((t-4)*(t-3)-1)-4*(t-3)-4*(t-4)-8
    assert characteristic(Q('7.11902667')) < 0 < characteristic(Q('7.11902668'))
    # For a perfect record the numerical floor exceeds 38.56%. At 99%
    # accuracy the amplitude bound guarantees more than 22.7% failure.
    assert Q('5.74456')**2 < 33 < Q('5.74457')**2
    L = 1-(9+Q('5.74457'))/24
    assert L > Q('0.3856')
    assert Q('0.61788')**2 < L*Q('0.99')
    assert Q('0.14143')**2 > Q('0.02')
    assert (Q('0.61788')-Q('0.14143'))**2 > Q('0.227')
    print("Reader: all 9 root/reading pairs, both projection tests and rational bounds.")

if __name__ == '__main__':
    check_reader()
    kernels()
    star()
    exercise_known_root()
    certify()
