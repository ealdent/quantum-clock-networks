"""Exact checks of the switching model. Only integer and rational arithmetic."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def prufer(word):
    n = len(word) + 2
    deg = [1 + word.count(i) for i in range(n)]
    edges = []
    for b in word:
        a = deg.index(1)
        edges.append((a, b))
        deg[a] = 0
        deg[b] -= 1
    return edges + [tuple(i for i in range(n) if deg[i])]


def component(e, edges):
    reached = {e[0]}
    for _ in edges:
        for f in edges:
            if f != e and reached.intersection(f):
                reached.update(f)
    return sum(1 << i for i in reached)


def tree_checks():
    nt = nc = 0
    for n in range(2, 7):
        full = (1 << n) - 1
        for word in product(range(n), repeat=n-2):
            edges = prufer(word)
            nt += 1
            pairs = [2**a + 2**b for a,b in edges]
            sides = [component(e,edges) for e in edges]
            def out(i, j):
                return (full ^ sides[i]) if sides[i] & pairs[j] else sides[i]
            outer = [(out(i,j),out(j,i)) for i,j in combinations(range(n-1), 2)]
            best = [n+1] * (full+1)
            best[0] = 0
            for support in range(1, full+1):
                nc += 1
                ok = not any(support & a and support & b for a,b in outer)
                assert ok == (support.bit_count()==1 or support in pairs)
                split = [s for s in sides if (s & support) and (support & ~s)]
                assert ok == (len(split) <= 1)
                best[support] = 1 + min(best[support & ~c] for c in
                    pairs + [1 << i for i in range(n)] if c & support)
            maximum = max(len(a) for k in range(n//2+1)
                          for a in combinations(pairs,k) if sum(a).bit_count()==2*k)
            assert best[full] == n - maximum
    print("Tree check:", nt, "labelled trees, sizes 2 through 6,", nc, "nonempty supports.")


def gap2(terms):
    # terms contain prior mass of k, and conditional mass across the cut.
    assert sum(w for w,a in terms)==1
    A=B=C=0
    for w,a in terms:
        b=1-a
        c2=a*a+b*b
        A+=w*b*b/c2
        B+=w*a*b/c2
        C+=w*a*a/c2
    det=A*C-B*B
    assert A+C==1
    D=sum(p*q*(a-z)**2/((a*a+(1-a)**2)*(z*z+(1-z)**2))
          for ((p,a),(q,z)) in combinations(terms,2))
    mu=sum(w*a for w,a in terms)
    assert D==det and D >= sum(w*(a-mu)**2 for w,a in terms)
    return (A-C)**2+4*B*B


def readouts():
    # Four symbols. The left end can report 0 or 1 and the right 2 or 3.
    # The middle can report any. Test a fixed denominator, permitting zero cells.
    d=6
    best=0
    count=0
    for left,right in product(range(d+1),repeat=2):
        for i in range(d+1):
            for j in range(d+1-i):
                for k in range(d+1-i-j):
                    rows=((left,d-left,0,0),(i,j,k,d-i-j-k),(0,0,right,d-right))
                    mass=tuple(map(sum,zip(*rows)))
                    scores=[gap2([(F(m,3*d),F(a,m)) for m,a in zip(mass,rows[r]) if m])
                            for r in (0,2)]
                    assert min(scores) <= F(2,9)
                    best=max(best,min(scores))
                    count+=1
    assert best==F(2,9) and count==comb(d+3,3)*(d+1)**2
    assert gap2([(F(1,6),F(1)),(F(1,3),F(1,2)),(F(1,2),F(0))])==F(2,9)
    assert gap2([(F(1,3),F(0)),(F(2,3),F(1,2))])==F(5,9)
    assert gap2([(F(1,3),F(1)),(F(2,3),F(0))])==F(1,9)
    print("Three positions:", count, "rational dial matrices, optimal worst squared gap", best)


def mul(q,p):
    # quaternion units represent three pairwise anticommuting qubit rotations
    a,b,c,d=q
    x,y,z,t=p
    return (a*x-b*y-c*z-d*t, a*y+b*x+c*t-d*z,
            a*z+c*x+d*y-b*t, a*t+d*x+b*z-c*y)


def adj(q):
    return (q[0],-q[1],-q[2],-q[3])


def norm2(q):
    return sum(a*a for a in q)


def square():
    A=(2,1,0,0)
    B=(2,0,0,1)
    comm=tuple(x-y for x,y in zip(mul(A,B),mul(B,A)))
    assert F(norm2(comm),norm2(A)*norm2(B))==F(4,25)
    W=mul(adj(B),mul(adj(A),mul(B,A)))
    assert norm2(W)==625 and W[0]==23
    # For every nonzero rational triple with denominator 10, compare the two
    # actual quaternion products, including their scalar parts.
    for a in range(11):
        for b in range(11-a):
            U=(10-a,a,0,0)
            V=(10-b,0,0,b)
            assert (mul(U,V)==mul(V,U)) == (a*b==0)
    print("Unmeasured square: squared commutator 4/25, real part of return 23/25.")


def reach():
    # Projector for the target isometry has two orthogonal side labels.
    # Use signed permutation rotation [[0,1],[-1,0]] on the second side.
    count = 0
    for denominator in range(2,21):
        for h in range((denominator+1)//2,denominator):
            p=F(h,denominator)
            def validation(r):
                return p*r+(1-p)*(1-r)
            assert validation(p)==p*p+(1-p)**2
            for budget in range(denominator+1):
                t=min(F(budget,denominator),1-p)
                best=max(validation(F(j,denominator)) for j in range(denominator+1)
                         if abs(j-h)<=budget)
                assert best==validation(p)+(2*p-1)*t
                count+=1
    # Every tree split admits a simultaneous reference position on all heavy
    # sides, ties permitted. Compare to brute force minimization at each edge.
    cases=0
    for n in range(2,7):
        for word in product(range(n),repeat=n-2):
            edges=prufer(word)
            masks=[component(e,edges) for e in edges]
            for weights in (list(range(1,n+1)),[1]*n,[n]+[1]*(n-1)):
                total=sum(weights)
                candidates=(1<<n)-1
                for side in masks:
                    w=sum(a for j,a in enumerate(weights) if side & (1<<j))
                    if 2*w > total:
                        candidates &= side
                    elif 2*w < total:
                        candidates &= ~side
                assert candidates
                cases+=1
    print("Optimal inaccessible-carrier ceilings:",count,"budget cases and",
          cases,"weighted reference-position checks.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    tree_checks()
    readouts()
    square()
    reach()
