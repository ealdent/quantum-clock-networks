"""Fraction-only checks of the internal test, its assumptions and its controls."""
from fractions import Fraction as Q
from itertools import product, combinations

def green(x, y):
    return min(x,y) - x*y

def response(g, c, d, T):
    def phi(x):
        return ((1-x)*(c+d-g)/2 + x*c
                + sum(green(x,y)*w for y,w in T))
    return 4*(phi(Q(3,4))-phi(Q(1,4)))

def interior():
    trials=0
    for i in range(1,16):
        x = Q(i,16)
        w = 4*(green(Q(3,4),x)-green(Q(1,4),x))
        if i<=4:
            assert w == -2*x
        for a,b,g,k in product(range(-2,3),repeat=4):
            T = [(x,Q(1,3)),(Q(1,9),Q(7,13))]
            f = response(Q(g),a,b,T)
            assert f == g + a-b+w/3-Q(14,117)
            assert response(Q(g+k),a,b,T) == f + k
            trials+=1
    print(trials,"interior gain responses with unequal charges allowed.")

def detector():
    count=0
    for eta in (Q(0),Q(1,4),Q(1,2),Q(3,4),Q(9,10)):
        a,b=(1+eta)/4,(1-eta)/4
        tau=(a,b,b,a)
        assert min(tau)>0 and a+b == Q(1,2)
        for r,s in product(range(11),repeat=2):
            p=(Q(r,10),1-Q(r,10))
            q=(Q(s,10),1-Q(s,10))
            tv=sum(abs(i-j) for i,j in zip(p,q))/2
            # All rank-two diagonal choices within each spectral block.
            # The upper bound for general subspaces is proved in the note.
            best=Q(1,2)
            for u,v in zip(p,q):
                best+=max((u-v)*sum(tau[j] for j in choice)/2
                          for choice in combinations(range(4),2))
            assert best == Q(1,2)+eta*tv/2
            count+=1
    print(count,"optimal one-bit decisions, including zero bias and identical distributions.")

def clipped():
    count=0
    for k,x,B in product(range(12),range(-30,31),range(1,16)):
        k,x,B=Q(k,3),Q(x,7),Q(B,2)
        def cap(y):
            return min(y*y,B)
        assert (cap(x+k)+cap(x-k))/2 >= min(k*k,B/2)
        count+=1
    for v in map(Q,range(1,11)):
        for i in range(1,50):
            e=v*i/50
            w=1-e/v
            assert w*(v+e)+(1-w)*e==v
    assert Q(1,2)+Q(1,2)*(1-Q(1,4))/4 == Q(19,32)
    print(count,"clipped kick inequalities and 490 equal-threshold mixtures.")

def projection():
    # Exact two-path check on disjoint support via translation.
    # This discretization is only a control for the continuum formula.
    trials=0
    for n in range(1,17):
        for i in range(1,8):
            # A unit vector (x,y) gives orthogonal translated paths.
            t=Q(i,7)
            x,y=(1-t*t)/(1+t*t),2*t/(1+t*t)
            branches=([x,y]+[0]*(n-1), [0]*(n+1)+[x,y])
            a=branches[0]+[0,0]
            b=branches[1]
            assert sum(u*u for u in a)==sum(u*u for u in b)==1
            assert sum(u*v for u,v in zip(a,b))==0
            # Coherent (a+b)/sqrt 2 and projected have the same diagonal.
            assert all((u+v)**2==u*u+v*v for u,v in zip(a,b))
            assert sum((a[j]+b[j])*(a[j+n+1]+b[j+n+1]) for j in [0,1])==1
            trials+=1
    print(trials,"two-bin coherences with unchanged reading statistics.")

if __name__ == "__main__":
    interior()
    detector()
    clipped()
    projection()
