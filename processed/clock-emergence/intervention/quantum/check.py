"""Exact arithmetic checks for the conserved-basis intervention bounds."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product, chain

if not __debug__:
    raise RuntimeError("Run without -O")


def check_bells(d):
    # Integer pairs for Gaussian integer amplitudes after stripping 1/sqrt(d).
    # Covers powers of the fourth root of unity exactly.
    assert d in (2, 4)
    powers = ((1, 0), (0, 1), (-1, 0), (0, -1))
    def coord(u, j, a, b):
        return powers[4*j*a//d % 4] if b == (a+u)%d else (0, 0)
    rng = range(d)
    def inner(c1, c2):
        real = imag = 0
        for a,b in product(rng, repeat=2):
            x,y = coord(*c1,a,b)
            t,z = coord(*c2,a,b)
            real += x*t+y*z
            imag += x*z-y*t
        return real,imag
    labels = tuple(product(rng, repeat=2))
    for a,b in product(labels, repeat=2):
        assert inner(a,b) == (d*int(a==b),0)
    # Direct average over the projectors onto the zero-shift phase modes.
    for a,b,c,f in product(rng, repeat=4):
        re = im = 0
        for j in rng:
            x,y=coord(0,j,a,b)
            t,z=coord(0,j,c,f)
            re += x*t+y*z
            im += x*z-y*t
        assert (re,im)==(d*int(a==b==c==f),0)


def ratio(x,y):
    assert 0<=x<=y
    return x/y if y else Q(0)


def example(d,p,e,binary):
    q = Q(1,d)
    b = q if binary else q*q
    cap = min(p,q,p*b+e,(b*p+(1-q)*e)/(1-q+b))
    # The sharing coin says active with probability s. On its complement,
    # the lab can mark a fraction of zero-shift outcomes as active.
    y = max(Q(0), (cap-q*p)/(1-q))
    s = p-y
    x = cap-b*s-y
    take = ratio(y,(1-s)*q)
    divert = ratio(x,s*(q-b))
    assert x+y<=e
    # Raw table (D, shift, phase, local label). -1 means no claimed transfer.
    table=defaultdict(Q)
    for u,j in product(range(d),repeat=2):
        def add(a,k,w):
            assert w>=0
            if w:
                table[a,u,j,k] += w/(d*d)
        if binary:
            add(0,j,s)
        elif u==0 and j:
            add(0,j,s*divert)
            add(0,0,s*(1-divert))
        else:
            add(0,0,s)
        active = (1-s)*take if u==0 else 0
        add(-1,j,active)
        add(-1,-1,1-s-active)

    assert sum(table.values())==1
    active=err=score=Q(0)
    unconditional=defaultdict(Q)
    for (a,u,j,k),w in table.items():
        unconditional[a,u,j]+=w
        if k!=-1:
            active+=w
            if u==0 and j==k:
                score+=w
        if (a==-1)!=(k==-1) or (not binary and k!=a):
            err+=w
    assert active==p and err==x+y<=e and score==cap
    for u,j in product(range(d),repeat=2):
        assert unconditional[0,u,j]==s/(d*d)
        assert unconditional[-1,u,j]==(1-s)/(d*d)
    if p:
        assert (score==p)==(p<=q and e>=p)
    # Move half the bad active mass to its assigned target mode. Since the
    # Bell modes are orthogonal, total variation equals trace distance.
    fixed=defaultdict(Q,unconditional)
    gain=Q(0)
    for (a,u,j,k),w in table.items():
        if k!=-1 and (u!=0 or j!=k):
            fixed[a,u,j]-=w/2
            fixed[a,0,k]+=w/2
            gain+=w/2
    assert gain==(p-cap)/2
    assert min(fixed.values())>=0 and sum(fixed.values())==1
    assert sum(abs(w-unconditional[key]) for key,w in fixed.items())==2*gain
    assert sum(w for (a,u,j),w in fixed.items() if a==0)==s


def run():
    for d in (2,4):
        check_bells(d)
    n=0
    for d,binary in product((2,3,4,5,8), (False,True)):
        q=Q(1,d)
        b=q if binary else q*q
        grid=[Q(i,16) for i in range(17)]
        for p in set(chain(grid,(q,b))):
            # Include the crossover and saturation points off-grid.
            end=min(p,(q*(1-q+b)-b*p)/(1-q))
            for e in sorted(set(chain(grid,(p*(q-b),end)))):
                example(d,p,e,binary)
                n+=1
    print("Checked exact Bell projector sums in dimensions 2 and 4.")
    print(f"{n} exact dial constructions in dimensions 2, 3, 4, 5, 8 reached the bounds, including nonzero defects where available.")


if __name__=="__main__":
    run()
