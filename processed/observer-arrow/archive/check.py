"""Finite exchange, conditional channel comparison and record tests. No dependencies."""
from itertools import product
from fractions import Fraction as Q
from math import factorial


def transfer(x):
    s, b = sum(x), sum(i*i for i in x)
    F = [Q((s+i)**2, 2*(s*s+b)) for i in x]
    assert all(Q(1,2)<f<1 for f in F)
    return F


def star(x):
    """Apply the full spin exchange in the occupied magnetization sector."""
    n, s = len(x), sum(x)
    weights = [1+Q(s,i) for i in x]
    eigen = n*sum(weights) - n - 1
    # One common scale for the sum over singlet matchings.
    u = {}
    for z in product(range(2), repeat=2*n-1):
        if sum(z)!=n-1:
            continue
        free = [i for i in range(n) if z[i]==0]
        k = len(free)
        u[z] = (-1)**sum(z[n:])*sum(x[i] for i in free)*factorial(k-1)*factorial(n-k)
    norm = sum(a*a for a in u.values())
    assert norm == (factorial(n-1)**2 * n *
                    (s*s + sum(i*i for i in x))) // 2
    seen,stack=set(),[next(iter(u))]
    while stack:
        z=stack.pop()
        if z in seen:
            continue
        seen.add(z)
        value=0
        for i,j in product(range(n), range(n,2*n-1)):
            y=list(z)
            y[i],y[j]=z[j],z[i]
            y=tuple(y)
            value += weights[i]*(u[z]-u[y])
            if z!=y:
                assert u[z]*u[y]<0
                stack.append(y)
        assert value == eigen*u[z]
    assert seen==set(u)
    # Total spin-raising kills the candidate, ruling out higher spin.
    for z in product(range(2),repeat=2*n-1):
        if sum(z)==n-2:
            assert not sum(u[z[:j]+(1,)+z[j+1:]] for j,r in enumerate(z) if not r)
    # The down column is a global inversion with a common sign.
    v = {tuple(1-i for i in z):(-1)**(n-1)*a for z,a in u.items()}
    for j,f in enumerate(transfer(x)):
        # Check the visibility on the diagonal and the off-diagonal operators.
        eta=(4*f-1)/3
        assert Q(sum((1-2*z[j])*a*a for z,a in u.items()),norm) == eta
        assert Q(sum(a*v[z[:j]+(1,)+z[j+1:]] for z,a in u.items() if z[j]==0),norm) == eta


def preorder(n):
    count=0
    pairs=[(a,b) for a,b in product(range(n),repeat=2) if a!=b]
    for flags in product(range(2),repeat=len(pairs)):
        R={(a,a) for a in range(n)} | {k for k,s in zip(pairs,flags) if s}
        if any((a,d) not in R for a,b in R for c,d in R if b==c):
            continue
        F=[transfer([1+int((a,b) in R) for b in range(n)]) for a in range(n)]
        assert R=={(a,b) for a,b in product(range(n),repeat=2)
                   if all(row[a]<=row[b] for row in F)}
        count+=1
    return count


def corrections(n):
    # Product Pauli laws, restricted to the stronger coordinates.
    f = [transfer([1]+[2]*j+[1]*(n-j-2)+[2]) for j in range(n-1)]
    labels=list(product(range(4),repeat=n-1))
    from math import prod
    def law(which):
        return {z:prod(row[which] if not a else (1-row[which])/3
                       for row,a in zip(f,z)) for z in labels}
    p,q=law(-1),law(0)
    win=[z for z in labels if p[z]>q[z]]
    gap=sum(p[z]-q[z] for z in win)
    assert gap > 0 and gap*2==sum(abs(p[z]-q[z]) for z in labels)
    for k in labels:
        corrected=sum(q[tuple(a^b for a,b in zip(z,k))] for z in win)
        assert corrected<=sum(q[z] for z in win)
    return len(labels)


def record(U):
    # Target first, old memory second. Test a memory-only binary report.
    assert all(sum(U[i][k]*U[j][k] for k in range(4))==int(i==j)
               for i,j in product(range(4),repeat=2))
    g=abs(sum((-1)**(i%2+j//2)*U[i][j]**2
              for i,j in product(range(4),repeat=2)))/4
    a=sum((U[i][j]+U[i+2][j+2])**2 for i,j in product(range(2),repeat=2))/8
    # Equivalent to 1-a >= (2+g-2 sqrt(1-g))/4.
    x=2+g-4*(1-a)
    assert x<=0 or x*x<=4*(1-g)
    return g,a


def pointer():
    count=0
    for v in product(range(-2,3),repeat=4):
        h=sum(x*x for x in v)
        if not h:
            continue
        U=[[Q(i==j)-Q(2*v[i]*v[j],h) for j in range(4)] for i in range(4)]
        record(U)
        count+=1
    for k in range(21):
        r=Q(k,20)
        c,s=(1-r*r)/(1+r*r),2*r/(1+r*r)
        g,a=record([[Q(1),0,0,0],[0,c,s,0],[0,-s,c,0],[0,0,0,Q(1)]])
        assert g==s*s and 4*(1-a)==2+g-2*c
        if c>=s:
            # The weak test has two diagonal blocks divided by sqrt(2).
            b=(c+s)**2/2-(c-s)**2/2
            assert (1-2*s*s)**2==1-b*b and 1-2*s*s>=0
    return count


if __name__=="__main__":
    m=0
    for n in range(2,6):
        for w in product((1,2),repeat=n):
            star(w)
            m+=1
    print("Exact exchange eigenvectors, sector connectivity and both visibility tests:",m)
    counts=[preorder(n) for n in range(2,5)]
    assert counts==[4,29,355]
    print("All preorders including ties and incomparability, 2..4 observers:",counts)
    print("Product Bell correction tests:",sum(corrections(n) for n in range(2,6)))
    print("Closed-memory reflections:",pointer(),"/ 21 optimal partial exchanges.")

