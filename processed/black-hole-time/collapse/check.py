"""Exact-arithmetic checks for the static exterior interference test."""
from fractions import Fraction as F
from itertools import product


def squared_bound(p, q, d):
    return d*(p+q-d) if d <= min(p,q) else p*q


def validate(p,q,u,v,target,attain=False):
    # Compare (sqrt(a)+sqrt(b))^2 with target without numerical square roots.
    assert 0 <= u <= p and 0 <= v <= q
    a,b = (p-u)*v, u*(q-v)
    diff = target-a-b
    assert diff >= 0 and diff**2 >= 4*a*b
    if attain:
        assert diff**2 == 4*a*b


def grid():
    tested = 0
    attained = 0
    for j in range(1,19):
        for k in range(1,20-j):
            p,q = F(j,20), F(k,20)
            for a,b in product(range(j+1),range(k+1)):
                u,v=F(a,20),F(b,20)
                validate(p,q,u,v,squared_bound(p,q,u+v))
                tested+=1
            for h in range(1+j+k):
                d=F(h,20)
                if d < min(p,q):
                    u,v = d*(q-d)/(p+q-2*d),d*(p-d)/(p+q-2*d)
                else:
                    u,v = (p,F()) if p<=q else (F(),q)
                assert u+v<=d
                validate(p,q,u,v,squared_bound(p,q,d),True)
                attained+=1
    print("Weighted disturbance:",tested,"grid bounds,",attained,"exact optima.")


def flag_construction():
    n=0
    for s in [F(1), F(2,3), F(1,100)]:
        for i in range(1,11):
            low=s*i/20
            high=s-low
            c2=low*high
            for j in range(11):
                t=F(j,10)
                p=t*low+(1-t)*high
                q=s-p
                assert low<=min(p,q) and c2<=p*q
                for k in range(21):
                    d=s*k/20
                    upper=min(c2,squared_bound(p,q,d))
                    lower=c2/(p*q)*squared_bound(p,q,d)
                    assert 0<=lower<=upper and squared_bound(low,high,d)==upper
                    n+=1
    print("Flagged and unflagged envelope:",n,"rational cases.")


def two_outcome_effects():
    # Rows represent E_(sign,retained report) in the order 00,01,10,11.
    # Balanced p=q=1/2. alpha=beta chosen so sin(alpha)=3/5.
    effects=[]
    for sign in [-1,1]:
        for a,b in [(F(4,5),F(3,5)),(F(3,5),F(4,5))]:
            e=(a*a/2,sign*a*b/2,sign*a*b/2,b*b/2)
            assert e[0]*e[3]==e[1]*e[2] and min(e[0],e[3])>=0
            effects.append(e)
    assert tuple(map(sum,zip(*effects)))==(1,0,0,1)
    prob=lambda rho,e: sum(x*y for x,y in zip(rho,e))
    source=(F(1,2),F(3,10),F(3,10),F(1,2))
    dephased=(F(1,2),0,0,F(1,2))
    observed=sum(prob(source,e)-prob(dephased,e) for e in effects[2:])
    err=sum(e[3]/2 if j%2==0 else e[0]/2 for j,e in enumerate(effects))
    assert err==F(9,25) and observed==F(36,125)
    assert observed**2==4*source[1]**2*err*(1-err)
    # Matched flag pairs with the same masses and full visibility as source.
    a,b,x=F(1,20),F(9,20),F(3,20)
    assert a*b==x*x and a+b==source[0] and 2*x==source[1]
    assert (1-2*abs(a-b))/2==2*a==F(1,10)
    assert (2*x)**2==squared_bound(a+b,a+b,2*a)
    print("Positive four-outcome test and fixed-visibility record costs 1/2 vs 1/10 verified.")


def rank2_spectra():
    # Exterior blocks have eigenvalues a_i^2,b_i^2. The common hidden basis
    # can rotate by the rational unit circle. For two-by-two matrices,
    # trace norm squared is the Frobenius norm squared plus twice |det|.
    n=0
    for x,y,z,t in product(range(4),repeat=4):
        if x<y or z<t:
            continue
        a,b,c,d=map(lambda k:F(k,6),(x,y,z,t))
        lo,hi=(a*d+b*c)**2,(a*c+b*d)**2
        vals=[]
        for j in range(9):
            r=F(j,8)
            u,v=(1-r*r)/(1+r*r),2*r/(1+r*r)
            assert u*u+v*v==1
            X=(a*c*u,-a*d*v,b*c*v,b*d*u)
            norm2=sum(w*w for w in X)+2*abs(X[0]*X[3]-X[1]*X[2])
            assert lo<=norm2<=hi
            vals.append(norm2)
            n+=1
        assert max(vals)==hi and min(vals)==lo
    print("Hidden-space spectral endpoints:",n,"rank-at-most-two cases.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    grid()
    flag_construction()
    two_outcome_effects()
    rank2_spectra()
