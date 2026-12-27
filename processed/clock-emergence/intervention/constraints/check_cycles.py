"""Enumerate small balanced binary cycle tables, independent of the constructive proof."""
from itertools import product
from collections import defaultdict


def table(vertices):
    return tuple(tuple(int(2*x+y == k) for k in range(4))
                 for x,y in zip(vertices, vertices[1:]+vertices[:1]))


def add(a,b):
    return tuple(tuple(x+y for x,y in zip(s,t)) for s,t in zip(a,b))


def test(m, nmax):
    # Ordinary closed strings use one row per edge. Twisted strings use two.
    bits = tuple(product((0,1), repeat=m))
    ordinary = tuple(table(x) for x in bits)
    twisted = tuple(tuple((0,1,1,0) if t else (1,0,0,1) for t in x)
                    for x in bits if sum(x)%2)
    allrows = [ {((0,0,0,0),)*m:0} ]
    total = 0
    for n in range(1,nmax+1):
        best = {}
        for cost,words in ((0,ordinary),(2,twisted)):
            need = 1 if cost==0 else 2
            if n<need:
                continue
            for pool,v in allrows[n-need].items():
                for x in words:
                    k = add(pool,x)
                    best[k] = min(v+cost, best.get(k,n+1))
        allrows.append(best)
        feasible = 0
        # Generate every table directly from vertex counts and edge contingency counts.
        for ones in product(range(n+1),repeat=m):
            edges = []
            for a,b in zip(ones,ones[1:]+ones[:1]):
                edges.append([(n-a-b+c,b-c,a-c,c)
                              for c in range(max(0,a+b-n),min(a,b)+1)])
            for t in product(*edges):
                feasible+=1
                violation = max(0, n - min(sum((u[0]+u[3]) if w[1] else (u[1]+u[2])
                                               for u,w in zip(t,z)) for z in twisted))
                assert violation == best[t] and violation%2==0
        assert len(best)==feasible
        total += feasible
    print("Cycle of length", m, "through", nmax, "atoms per setting:",
          total, "balanced tables. Exact minimum nonclosing mass verified.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    for bounds in [(3,5),(4,4),(5,3)]:
        test(*bounds)
