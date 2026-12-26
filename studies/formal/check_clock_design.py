"""Optimize the equal-prior decision independently via all slope changes."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product


def law(h, k):
    return Counter(x+y for x, y in product(h, k))


def ceiling(sizes, alpha):
    return sum(m*min(1,m*alpha) for m in sizes.values())/sum(sizes.values())


def threshold(a,b):
    n = max(i for i in range(min(a,b)) if i*(i+1)*(2*i+1) <= 3*a*b)
    k = n+1
    miss = Q(k*k-1, 3*a*b)
    return k, miss, (miss+Q(1,k))/2


def staircase(a, b):
    s = law(range(a),range(b))
    k, miss, error = threshold(a,b)
    assert 1-ceiling(s,Q(1,k)) == miss
    # A piecewise linear function on a segment has a minimum at an endpoint.
    grid = {Q(0),Q(1),*(Q(1,m) for m in s.values())}
    optimum = min((1-ceiling(s,t)+t)/2 for t in grid)
    assert error == optimum
    assert (k == min(a,b) or 3*a*b <= k*(k+1)*(2*k+1))


def ordered(h,k):
    a,b = len(h),len(k)
    u, v = law(h,k), law(range(a),range(b))
    for i,j in product(range(a),range(b)):
        assert u[h[i]+k[j]] <= v[i+j] == min(a,b,i+j+1,a+b-1-i-j)
    if min(a,b) >= 2:
        # Equality at a sufficiently small threshold is a stronger condition
        # than equality at one selected operating point with saturation.
        same = sum(m*m for m in u.values()) == sum(m*m for m in v.values())
        uniform = len({seq[t+1]-seq[t] for seq in (h,k) for t in range(len(seq)-1)}) == 1
        assert same == uniform
        for alpha in (Q(1,min(a,b)),Q(1,2),Q(1,3),Q(1,5)):
            tie = all(u[h[i]+k[j]] == v[i+j] or alpha*u[h[i]+k[j]] >= 1
                      for i,j in product(range(a),range(b)))
            assert tie == (ceiling(u,alpha) == ceiling(v,alpha))


if __name__ == "__main__":
    for a,b in product(range(1,25),repeat=2):
        staircase(a,b)
    examples = [(0,)+q for n in range(7) for q in combinations(range(1,7),n)]
    for h,k in product(examples,repeat=2):
        ordered(h,k)
    print("576 rectangular ladder pairs. Exact optimal risk matches every possible change of slope.")
    print("4096 ordered spectrum pairs. Every cell respects the ladder bound.")
    l = law(range(3),range(4))
    w = law(range(3),(0,1,3,4))
    for alpha in (Q(1,2),Q(1,3)):
        print(f"At {alpha} the 3 by 4 ladder detects {ceiling(l,alpha)}, the uneven one {ceiling(w,alpha)}.")
    for a,b in [(2,2),(3,3),(6,6),(3,20),(6,1000),(100,100)]:
        k,miss,error = threshold(a,b)
        print(f"{a} by {b}. False alarm {Q(1,k)}, miss {miss}, worst equal-prior error {error}.")
