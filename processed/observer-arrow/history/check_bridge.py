"""Finite-temperature interval certificate for the coupled witness.

One effective clock spin (the separate K_z factor cancels) and five
writable spins. Use both archive signs and one tag sign, with its partner
obtained by exact global spin reversal. Matrix Taylor remainders bounded
in operator norm. No floating-point arithmetic.
"""
from fractions import Fraction as Q
from math import factorial

N=64
ORDER=83
DEN=4
RADIUS=50


def spin(i,j):
    return 1-2*((i>>j)&1)


def exp_block(log,flip=4):
    assert flip in (0,4)
    # Matrix K = -4 H. Clock flip + four adjacent pair flips.
    diag=[]
    for row in range(N):
        z=[spin(row,j) for j in range(6)]
        diag.append(6*(sum(a*b for a,b in zip(z,z[1:])) + z[3] + log*z[5]))
    assert max(map(abs,diag))+4+4<=RADIUS
    out=dict(norm=0,x=0,clock_log=0,tag_target=0,tag_log=0,tag_command=0,
             memory_log=0,clock_memory=0)
    # Scaled Taylor sum via a reverse Horner recursion on each basis vector.
    # P_k = (N!/k!) d^(N-k) I + K P_{k+1}, with N = ORDER and d = DEN.
    for i in range(N):
        v=[0]*N
        v[i]=1
        scale=1
        for k in range(ORDER,0,-1):
            v=[diag[j]*v[j]+flip*v[j^1]+v[j^6]+v[j^12]+v[j^24]+v[j^48] for j in range(N)]
            scale*=k*DEN
            v[i]+=scale
        assert scale==factorial(ORDER)*DEN**ORDER
        out["norm"]+=v[i]
        out["x"]+=v[i^1]
        for key,sign in (("clock_log",log*spin(i,0)),("tag_target",spin(i,4)),
                         ("tag_log",log),("tag_command",spin(i,3)),
                         ("memory_log",log*spin(i,1)),("clock_memory",spin(i,0)*spin(i,1))):
            out[key]+=sign*v[i]
    return {k:Q(v,scale) for k,v in out.items()}


def bounds():
    a,b=exp_block(1),exp_block(-1)
    e=Q(RADIUS,DEN)**(ORDER+1)/factorial(ORDER+1)/(1-Q(RADIUS,DEN*(ORDER+2)))
    err=2*N*e
    den=a["norm"]+b["norm"]
    assert den>err
    intervals={}
    for k in a:
        if k=="norm":
            continue
        num=a[k]+b[k]
        assert num>err
        intervals[k]=((num-err)/(den+err),(num+err)/(den-err))
    # z = tanh(1), evaluated independently from exp(2).
    y=sum(Q(2**k,factorial(k)) for k in range(35))
    err2=Q(2**35,factorial(35))/(1-Q(2,36))
    intervals["z"]=((y-1)/(y+1),(y+err2-1)/(y+err2+1))
    x0,x1=intervals["x"]
    z0,z1=intervals["z"]
    d=intervals["clock_log"][0]
    assert z0-x1 > z0*(1-z1*z1)*d*d/(3+(1-z1*z1)*d*d)
    r=Q(16,25)
    intervals["pair_gap"]=((z0-x1)*r*(2+r)/8,(z1-x0)*r*(2+r)/8)
    for k in ("clock_log","tag_log","memory_log"):
        intervals[k+"_accuracy"]=tuple((1+t)/2 for t in intervals[k])
    scale=10**8
    for k,(lo,hi) in intervals.items():
        p=int(lo*scale)
        assert Q(p,scale)<=lo<=hi<Q(p+1,scale)
        print(f"{k} in [{p},{p+1}] / {scale}")
    n=12
    s=((1+r)/2)**n
    gap=(z0-x1)/2*s*(1-1/(1+r)**2)
    assert gap>Q(1,500) and intervals["pair_gap"][0]>Q(1,100)
    assert intervals["tag_target"][0]>Q(1,2)
    print("Certified for n=12: unperturbed whole-list lead > 1/500, pair gap > 1/100.")


def remote():
    # Joint.md: bit 0 is now the conserved display L, not the effective clock.
    a,b=exp_block(1,0),exp_block(-1,0)
    e=Q(RADIUS,DEN)**(ORDER+1)/factorial(ORDER+1)/(1-Q(RADIUS,DEN*(ORDER+2)))
    err=2*N*e
    den=a["norm"]+b["norm"]
    assert den>err
    scale=10**8
    for key in ("clock_log","tag_target","tag_log","memory_log"):
        num=a[key]+b[key]
        assert num>err
        lo,hi=(num-err)/(den+err),(num+err)/(den-err)
        p=int(lo*scale)
        assert Q(p,scale)<=lo<=hi<Q(p+1,scale)
        name="display_archive" if key=="clock_log" else key
        print(f"Remote model: {name} in [{p},{p+1}] / {scale}")
        if key=="clock_log":
            assert lo*Q(891,7225)>Q(1,20)
            assert lo*Q(675,2312)*Q(41,50)**12*(1-Q(25,41)**2)>Q(1,250)
            print("Certified remote score gap > 1/20; n=12 whole-list lead > 1/250.")


if __name__=="__main__":
    remote()
    bounds()
